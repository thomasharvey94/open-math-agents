import Storage

/-!
# Exact dispatch feasibility for a grid-import band

Forward interval propagation and backward reconstruction. Per-slot output bounds
and boundary energy bounds may vary over time. Inputs are exact forecasts.
-/

namespace Storage
noncomputable section

structure Limits where
  minEnergy : Trace
  maxEnergy : Trace
  minOutput : Trace
  maxOutput : Trace

namespace Limits
variable (a : Limits) (start : ℝ)

def lower : ℕ → ℝ
  | 0 => start
  | t+1 => max (a.minEnergy (t+1)) (lower t - a.maxOutput t)

def upper : ℕ → ℝ
  | 0 => start
  | t+1 => min (a.maxEnergy (t+1)) (upper t - a.minOutput t)

structure Walk (n : ℕ) (x : Trace) : Prop where
  initial : x 0 = start
  energy : ∀ t, t ≤ n → a.minEnergy t ≤ x t ∧ x t ≤ a.maxEnergy t
  rate : ∀ t, t < n → a.minOutput t ≤ output x t ∧ output x t ≤ a.maxOutput t

/-- Test the initial state, every per-slot output band, and every propagated energy interval. -/
structure Clear (n : ℕ) : Prop where
  initial : a.minEnergy 0 ≤ start ∧ start ≤ a.maxEnergy 0
  rate : ∀ t, t < n → a.minOutput t ≤ a.maxOutput t
  fits : ∀ t, t ≤ n → a.lower start t ≤ a.upper start t

variable {a start} {n : ℕ} {x : Trace}

theorem Walk.bounds (h : a.Walk start n x) :
    ∀ t, t ≤ n → a.lower start t ≤ x t ∧ x t ≤ a.upper start t := by
  intro t
  induction t with
  | zero => intro _; simp [lower,upper,h.initial]
  | succ t ih =>
    intro ht
    obtain ⟨l,u⟩ := ih (by omega)
    obtain ⟨lo,hi⟩ := h.rate t ht
    obtain ⟨el,eh⟩ := h.energy _ ht
    unfold output at lo hi
    rw [lower,upper,max_le_iff,le_min_iff]
    exact ⟨⟨el,by linarith⟩,⟨eh,by linarith⟩⟩

theorem Walk.clear (h : a.Walk start n x) : a.Clear start n := by
  refine ⟨by simpa [h.initial] using h.energy 0 (Nat.zero_le _),?_,?_⟩
  · exact fun t ht => (h.rate t ht).1.trans (h.rate t ht).2
  · exact fun t ht => (h.bounds t ht).1.trans (h.bounds t ht).2

theorem Clear.prefix (h : a.Clear start (n+1)) : a.Clear start n :=
  ⟨h.initial,fun t ht => h.rate t (by omega),fun t ht => h.fits t (by omega)⟩

/-- Choose the smallest reachable predecessor that can lead to y. -/
def predecessor (a : Limits) (start : ℝ) (t : ℕ) (y : ℝ) :=
  max (a.lower start t) (y + a.minOutput t)

theorem Clear.backward (h : a.Clear start (n+1)) {y : ℝ}
    (hy : a.lower start (n+1) ≤ y ∧ y ≤ a.upper start (n+1)) :
    let z := a.predecessor start n y
    (a.lower start n ≤ z ∧ z ≤ a.upper start n) ∧
    (a.minOutput n ≤ z-y ∧ z-y ≤ a.maxOutput n) ∧
    (a.minEnergy (n+1) ≤ y ∧ y ≤ a.maxEnergy (n+1)) := by
  rw [lower,upper,max_le_iff,le_min_iff] at hy
  obtain ⟨⟨emin,l⟩,⟨emax,u⟩⟩ := hy
  have rate := h.rate n (by omega)
  have fits := h.fits n (by omega)
  simp only [predecessor]
  refine ⟨⟨le_max_left _ _,max_le fits (by linarith)⟩,⟨?_,?_⟩,emin,emax⟩
  · linarith [le_max_right (a.lower start n) (y+a.minOutput n)]
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith) (by linarith)

/-- The same recursion can construct a schedule, not just certify existence. -/
def recover (a : Limits) (start : ℝ) : ℕ → ℝ → Trace
  | 0, y => fun _ => y
  | t+1, y => fun i =>
    if i = t+1 then y else a.recover start t (a.predecessor start t y) i

theorem recover_last (a : Limits) (start : ℝ) (n : ℕ) (y : ℝ) : a.recover start n y n = y := by
  cases n <;> simp [recover]

theorem Clear.construct (h : a.Clear start n) {y : ℝ}
    (hy : a.lower start n ≤ y ∧ y ≤ a.upper start n) :
    a.Walk start n (a.recover start n y) := by
  induction n generalizing y with
  | zero =>
    have e : y = start := le_antisymm hy.2 hy.1
    subst y
    refine ⟨rfl,?_,fun t ht => by omega⟩
    intro t ht
    obtain rfl : t = 0 := by omega
    exact h.initial
  | succ n ih =>
    let z := a.predecessor start n y
    obtain ⟨between,rate,energy⟩ := h.backward hy
    have prev : a.Walk start n (a.recover start n z) := ih h.prefix between
    have keep (i : ℕ) (hi : i ≤ n) : a.recover start (n+1) y i = a.recover start n z i := by
      simp only [recover,if_neg (show i ≠ n+1 by omega),z]
    refine ⟨(keep _ (by omega)).trans prev.initial,?_,?_⟩
    · intro t ht
      by_cases eq : t = n+1
      · subst t; rw [recover_last]; exact energy
      · rw [keep t (by omega)]; exact prev.energy t (by omega)
    · intro t ht
      by_cases eq : t = n
      · subst t
        rw [output,keep n le_rfl,recover_last,recover_last]
        exact rate
      · rw [output,keep t (by omega),keep (t+1) (by omega)]
        exact prev.rate t (by omega)

/-- Exact characterization, including all possible final energy targets. -/
theorem reachable_iff (a : Limits) (start y : ℝ) (n : ℕ) :
    (∃ x, a.Walk start n x ∧ x n = y) ↔
    a.Clear start n ∧ a.lower start n ≤ y ∧ y ≤ a.upper start n := by
  constructor
  · rintro ⟨x,h,rfl⟩
    exact ⟨h.clear,h.bounds n le_rfl⟩
  · rintro ⟨h,hy⟩
    exact ⟨_,h.construct hy,recover_last _ _ _ _⟩

end Limits

/-- Combine equipment limits with a chosen range for grid imports.
Nonnegative lower grid bounds disallow exports. -/
def gridLimits (d floor cap : Trace) (B C D : ℝ) : Limits :=
  ⟨fun _ => 0,fun _ => B,fun t => max (-C) (d t - cap t),fun t => min D (d t - floor t)⟩

def Fits (n : ℕ) (B C D start : ℝ) (d floor cap : Trace) (x : Trace) : Prop :=
  Schedule n B C D x ∧ x 0 = start ∧ ∀ t, t < n → floor t ≤ grid d x t ∧ grid d x t ≤ cap t

theorem fits_iff (n : ℕ) (B C D start : ℝ) (d floor cap x : Trace) :
    Fits n B C D start d floor cap x ↔
    (gridLimits d floor cap B C D).Walk start n x ∧ x n = start := by
  constructor
  · rintro ⟨s,first,bands⟩
    refine ⟨⟨first,s.energy,?_⟩,s.cycle.trans first⟩
    intro i hi
    obtain ⟨l,u⟩ := bands i hi
    unfold grid at l u
    exact ⟨max_le (s.rate i hi).1 (by linarith),le_min (s.rate i hi).2 (by linarith)⟩
  · rintro ⟨w,last⟩
    have rates := w.rate
    simp only [gridLimits,max_le_iff,le_min_iff] at rates
    refine ⟨⟨w.energy,fun i hi => ⟨(rates i hi).1.1,(rates i hi).2.1⟩,last.trans w.initial.symm⟩,
      w.initial,?_⟩
    intro i hi
    obtain ⟨⟨_,l⟩,⟨_,u⟩⟩ := rates i hi
    unfold grid
    constructor <;> linarith

theorem grid_iff (n : ℕ) (B C D start : ℝ) (d floor cap : Trace) :
    let a := gridLimits d floor cap B C D
    (∃ x, Fits n B C D start d floor cap x) ↔
      a.Clear start n ∧ a.lower start n ≤ start ∧ start ≤ a.upper start n := by
  simp only [fits_iff]
  exact Limits.reachable_iff _ _ _ _

theorem grid_construct (n : ℕ) (B C D start : ℝ) (d floor cap : Trace) :
    let a := gridLimits d floor cap B C D
    a.Clear start n → a.lower start n ≤ start → start ≤ a.upper start n →
      Fits n B C D start d floor cap (a.recover start n start) := by
  intro a h lo hi
  exact (fits_iff _ _ _ _ _ _ _ _ _).mpr ⟨h.construct ⟨lo,hi⟩,Limits.recover_last _ _ _ _⟩

end
end Storage
#print axioms Storage.Limits.reachable_iff
#print axioms Storage.grid_iff
#print axioms Storage.grid_construct

