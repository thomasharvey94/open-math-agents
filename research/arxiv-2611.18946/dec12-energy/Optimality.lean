import Storage

/-!
# Checking a dispatch for minimum sum of squared imports

The certificate uses one freely chosen scalar per time boundary. Each local
condition can be checked independently. A telescoping comparison proves a
quantitative gap against every other feasible dispatch.
-/
namespace Storage
noncomputable section
open Finset

def score (n : ℕ) (d x : Trace) := ∑ t ∈ range n, (grid d x t)^2
def mismatch (n : ℕ) (d x : Trace) := ∑ t ∈ range n, (grid d x t - average d n)^2
def distance (n : ℕ) (y x : Trace) := ∑ t ∈ range n, (output y t - output x t)^2

variable {n : ℕ} {B C D : ℝ} {x y d p : Trace}

theorem Schedule.score_identity (s : Schedule n B C D x) (hn : 0 < n) (d : Trace) :
    score n d x = (n : ℝ) * (average d n)^2 + mismatch n d x := by
  have net := s.net_total d
  rw [← avg_total hn d] at net
  have eq (t : ℕ) : (grid d x t - average d n)^2 =
      (grid d x t)^2 - 2 * average d n * grid d x t + (average d n)^2 := by ring
  unfold score mismatch
  simp only [eq,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  unfold total at net
  rw [net]
  ring

theorem Schedule.score_min_iff (s : Schedule n B C D x) (hn : 0 < n) (d : Trace) :
    score n d x = (n : ℝ) * (average d n)^2 ↔ Flat n d x := by
  rw [s.score_identity hn,add_eq_left]
  constructor
  · intro zero
    refine ⟨average d n,fun t ht => ?_⟩
    have le : (grid d x t - average d n)^2 ≤ mismatch n d x :=
      single_le_sum (f:=fun i => (grid d x i - average d n)^2)
        (fun i _ => sq_nonneg _) (mem_range.mpr ht)
    nlinarith
  · intro flat
    apply sum_eq_zero
    intro t ht
    rw [flat.unique_level s hn t (mem_range.mp ht),sub_self]
    norm_num

/-- A rising boundary price requires a full store. A falling price requires
an empty store. A difference between grid imports and the slot price
requires saturation of the corresponding output bound. -/
structure Certificate (n : ℕ) (B C D : ℝ) (d x p : Trace) : Prop where
  feasible : Schedule n B C D x
  full : ∀ t, t < n → p t < p (t+1) → x t = B
  empty : ∀ t, t < n → p (t+1) < p t → x t = 0
  discharge : ∀ t, t < n → p (t+1) < grid d x t → output x t = D
  charge : ∀ t, t < n → grid d x t < p (t+1) → output x t = -C

namespace Certificate

private theorem rate_term (cert : Certificate n B C D d x p) (alt : Schedule n B C D y)
    (i : ℕ) (hi : i < n) :
    0 ≤ (grid d x i - p (i+1)) * (output x i - output y i) := by
  rcases lt_trichotomy (p (i+1)) (grid d x i) with lt|eq|gt
  · exact mul_nonneg (sub_nonneg.mpr lt.le)
      (sub_nonneg.mpr ((alt.rate i hi).2.trans_eq (cert.discharge i hi lt).symm))
  · rw [eq,sub_self,zero_mul]
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr gt.le)
      (sub_nonpos.mpr ((cert.charge i hi gt).trans_le (alt.rate i hi).1))

private theorem energy_term (cert : Certificate n B C D d x p) (alt : Schedule n B C D y)
    (i : ℕ) (hi : i < n) :
    0 ≤ (p i - p (i+1)) * (y i - x i) := by
  rcases lt_trichotomy (p i) (p (i+1)) with lt|eq|gt
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr lt.le)
      (sub_nonpos.mpr ((alt.energy i hi.le).2.trans_eq (cert.full i hi lt).symm))
  · rw [eq,sub_self,zero_mul]
  · exact mul_nonneg (sub_nonneg.mpr gt.le)
      (sub_nonneg.mpr ((cert.empty i hi gt).trans_le (alt.energy i hi.le).1))

private theorem local_gap (cert : Certificate n B C D d x p) (alt : Schedule n B C D y)
    (i : ℕ) (hi : i < n) :
    (grid d x i)^2 + (output y i - output x i)^2 +
      (2 * p (i+1) * (y (i+1) - x (i+1)) - 2 * p i * (y i - x i)) ≤ (grid d y i)^2 := by
  have rate := cert.rate_term alt i hi
  have energy := cert.energy_term alt i hi
  simp only [grid,output] at rate ⊢
  linarith only [rate,energy]

/-- Price differences between the endpoints account for a changed starting charge. -/
theorem comparison (cert : Certificate n B C D d x p) (alt : Schedule n B C D y) :
    score n d x + distance n y x + 2 * (p n - p 0) * (y 0 - x 0) ≤ score n d y := by
  let v := fun i => 2*p i*(y i-x i)
  have gain : (∑ i ∈ range n, ((grid d x i)^2 + (output y i - output x i)^2 +
      (v (i+1) - v i))) ≤ score n d y :=
    sum_le_sum (fun i hi => cert.local_gap alt i (mem_range.mp hi))
  rw [sum_add_distrib,sum_add_distrib,sum_range_sub] at gain
  have eq : v n - v 0 = 2 * (p n - p 0) * (y 0 - x 0) := by
    simp only [v,alt.cycle,cert.feasible.cycle]
    ring
  rw [eq] at gain
  exact gain

/-- Either the initial charge is prescribed or the price also closes its cycle. -/
theorem gap (cert : Certificate n B C D d x p) (alt : Schedule n B C D y)
    (ends : y 0 = x 0 ∨ p n = p 0) :
    score n d x + distance n y x ≤ score n d y := by
  have inequality := cert.comparison alt
  rcases ends with e|e <;> simpa [e] using inequality

theorem optimal (cert : Certificate n B C D d x p) (alt : Schedule n B C D y)
    (ends : y 0 = x 0 ∨ p n = p 0) : score n d x ≤ score n d y := by
  have nonneg : 0 ≤ distance n y x := sum_nonneg (fun i _ => sq_nonneg _)
  exact (le_add_of_nonneg_right nonneg).trans (cert.gap alt ends)

theorem unique_output (cert : Certificate n B C D d x p) (alt : Schedule n B C D y)
    (ends : y 0 = x 0 ∨ p n = p 0) (tie : score n d y = score n d x) :
    ∀ i, i < n → output y i = output x i := by
  intro i hi
  have le : (output y i-output x i)^2 ≤ distance n y x :=
    single_le_sum (f:=fun j => (output y j-output x j)^2)
      (fun j _ => sq_nonneg _) (mem_range.mpr hi)
  have bound := cert.gap alt ends
  nlinarith

theorem unique_trace (cert : Certificate n B C D d x p) (alt : Schedule n B C D y)
    (init : y 0 = x 0) (tie : score n d y = score n d x) :
    ∀ i, i ≤ n → y i = x i := by
  intro i
  induction i with
  | zero => exact fun _ => init
  | succ t ih =>
    intro ht
    have eq := cert.unique_output alt (Or.inl init) tie t ht
    rw [output,output,ih (by omega)] at eq
    linarith

end Certificate
end
end Storage
#print axioms Storage.Schedule.score_min_iff
#print axioms Storage.Certificate.comparison
#print axioms Storage.Certificate.unique_trace

