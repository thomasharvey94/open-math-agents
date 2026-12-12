import Mathlib

/-!
# Battery capacity and rate tests for flat grid demand

This extends the storage identity in Left to Solve arxiv-2611.18946,
https://lefttosolve.com/p/arxiv-2611.18946, from Section II-B, equation (2) of
Brainard, Reagan and Regev, https://arxiv.org/abs/2611.18946.

A trace x records usable energy at boundaries 0,...,N. Positive output discharges.
Flows are energies per equal-duration slot. The model is lossless. The end
state equals the initial state. All proofs here are independent of external axioms.
-/

namespace Storage
noncomputable section
open Finset

abbrev Trace := ℕ → ℝ

def output (x : Trace) (t : ℕ) := x t - x (t+1)
def grid (d x : Trace) (t : ℕ) := d t - output x t
def total (d : Trace) (n : ℕ) := ∑ t ∈ range n, d t
def average (d : Trace) (n : ℕ) := total d n / n

/-- Cumulative demand above the constant mean, from the start through boundary t. -/
def swing (d : Trace) (n t : ℕ) := total d t - t * average d n

/-- Energy bounds apply at all boundaries, rate bounds at each slot. -/
structure Schedule (n : ℕ) (B C D : ℝ) (x : Trace) : Prop where
  energy : ∀ t, t ≤ n → 0 ≤ x t ∧ x t ≤ B
  rate : ∀ t, t < n → -C ≤ output x t ∧ output x t ≤ D
  cycle : x n = x 0

def Flat (n : ℕ) (d x : Trace) := ∃ a : ℝ, ∀ t, t < n → grid d x t = a

theorem total_succ (d : Trace) (t : ℕ) : total d (t+1) = total d t + d t :=
  sum_range_succ d t

/-- The cumulative-flow law, in zero-based slot coordinates. -/
theorem flow_law (x : Trace) (n : ℕ) : total (output x) n = x 0 - x n := by
  induction n with
  | zero => simp [total]
  | succ i ih => rw [total_succ,ih,output]; ring

theorem grid_law (d x : Trace) (n : ℕ) : total (grid d x) n = total d n - (x 0 - x n) := by
  rw [← flow_law]
  simp [total,grid,sum_sub_distrib]

theorem avg_total {n : ℕ} (hn : 0 < n) (d : Trace) :
    (n : ℝ) * average d n = total d n := by
  rw [average,mul_comm,div_mul_cancel₀ _ (by positivity)]

theorem swing_zero (n : ℕ) (d : Trace) : swing d n 0 = 0 := by simp [swing,total]

theorem swing_end {n : ℕ} (hn : 0 < n) (d : Trace) : swing d n n = 0 := by
  rw [swing,avg_total hn,sub_self]

theorem swing_succ (n t : ℕ) (d : Trace) :
    swing d n (t+1) = swing d n t + (d t - average d n) := by
  rw [swing,swing,total_succ,Nat.cast_succ]
  ring

variable {n : ℕ} {B C D : ℝ} {x d : Trace}

theorem Schedule.net_total (h : Schedule n B C D x) (d : Trace) :
    total (grid d x) n = total d n := by
  rw [grid_law,h.cycle,sub_self,sub_zero]

theorem Flat.unique_level (flat : Flat n d x) (h : Schedule n B C D x) (hn : 0 < n) :
    ∀ t, t < n → grid d x t = average d n := by
  obtain ⟨a,ha⟩ := flat
  have amount : total (grid d x) n = (n : ℝ)*a := by
    unfold total
    rw [sum_congr (g:=fun _ => a) rfl (fun t ht => ha t (mem_range.mp ht))]
    simp
  have eq : a = average d n := by
    apply mul_left_cancel₀ (show (n : ℝ) ≠ 0 by positivity)
    rw [avg_total hn,← amount,h.net_total]
  exact fun t ht => (ha t ht).trans eq

theorem Flat.unique_trace (flat : Flat n d x) (h : Schedule n B C D x) (hn : 0 < n) :
    ∀ t, t ≤ n → x t = x 0 - swing d n t := by
  intro t
  induction t with
  | zero => intro _; rw [swing_zero,sub_zero]
  | succ t ih =>
    intro ht
    have net := flat.unique_level h hn t ht
    rw [grid,output] at net
    rw [swing_succ]
    linarith [ih (by omega)]

def flatTrace (n : ℕ) (d : Trace) (start : ℝ) : Trace := fun t => start - swing d n t

theorem flat_output (n : ℕ) (d : Trace) (start : ℝ) (t : ℕ) :
    output (flatTrace n d start) t = d t - average d n := by
  simp only [output,flatTrace,swing_succ]
  ring

/-- Fixed initial energy gives an exact test and a unique trace through N. -/
theorem flat_fixed_iff (hn : 0 < n) (d : Trace) (B C D start : ℝ) :
    (∃ x, Schedule n B C D x ∧ x 0 = start ∧ Flat n d x) ↔
      (∀ t, t < n → -C ≤ d t - average d n ∧ d t - average d n ≤ D) ∧
      (∀ t, t ≤ n → 0 ≤ start - swing d n t ∧ start - swing d n t ≤ B) := by
  constructor
  · rintro ⟨x,h,init,flat⟩
    constructor
    · intro t ht
      have net := flat.unique_level h hn t ht
      rw [grid] at net
      rw [show d t - average d n = output x t by linarith]
      exact h.rate t ht
    · intro t ht
      rw [← init,← flat.unique_trace h hn t ht]
      exact h.energy t ht
  · rintro ⟨rate,energy⟩
    refine ⟨flatTrace n d start,⟨energy,?_,?_⟩,?_,average d n,?_⟩
    · intro t ht; rw [flat_output]; exact rate t ht
    · simp [flatTrace,swing_end hn,swing_zero]
    · simp [flatTrace,swing_zero]
    · intro t _; rw [grid,flat_output]; ring

/-- The highest cumulative swing is the lowest possible starting energy. -/
def high (d : Trace) (n : ℕ) :=
  (range (n+1)).sup' (by simp) (swing d n)

def low (d : Trace) (n : ℕ) :=
  (range (n+1)).inf' (by simp) (swing d n)

def capacity (d : Trace) (n : ℕ) := high d n - low d n

theorem le_high (d : Trace) {t n : ℕ} (ht : t ≤ n) : swing d n t ≤ high d n :=
  le_sup' (swing d n) (mem_range.mpr (by omega))

theorem low_le (d : Trace) {t n : ℕ} (ht : t ≤ n) : low d n ≤ swing d n t :=
  inf'_le (swing d n) (mem_range.mpr (by omega))

theorem starting_band (hn : 0 < n) (d : Trace) (B C D start : ℝ) :
    (∃ x, Schedule n B C D x ∧ x 0 = start ∧ Flat n d x) ↔
    (∀ t, t < n → -C ≤ d t - average d n ∧ d t - average d n ≤ D) ∧
       high d n ≤ start ∧ start ≤ B + low d n := by
  rw [flat_fixed_iff hn]
  apply and_congr_right
  intro _
  constructor
  · intro energy
    constructor
    · apply sup'_le
      intro t ht
      exact sub_nonneg.mp (energy t (by simpa using ht)).1
    · rw [← sub_le_iff_le_add']
      apply le_inf'
      intro t ht
      linarith [(energy t (by simpa using ht)).2]
  · rintro ⟨lo,hi⟩ t ht
    constructor <;> linarith [le_high d ht,low_le d ht]

/-- Exact sizing rule when starting energy can be chosen. -/
theorem capacity_iff (hn : 0 < n) (d : Trace) (B C D : ℝ) :
    (∃ x, Schedule n B C D x ∧ Flat n d x) ↔
    (∀ t, t < n → -C ≤ d t - average d n ∧ d t - average d n ≤ D) ∧ capacity d n ≤ B := by
  constructor
  · rintro ⟨x,h,flat⟩
    obtain ⟨rate,l,u⟩ := (starting_band hn d B C D (x 0)).mp ⟨x,h,rfl,flat⟩
    exact ⟨rate,by unfold capacity; linarith⟩
  · rintro ⟨rate,size⟩
    unfold capacity at size
    obtain ⟨x,h,_,flat⟩ := (starting_band hn d B C D (high d n)).mpr ⟨rate,le_rfl,by linarith⟩
    exact ⟨x,h,flat⟩

end
end Storage
#print axioms Storage.capacity_iff
#print axioms Storage.starting_band

