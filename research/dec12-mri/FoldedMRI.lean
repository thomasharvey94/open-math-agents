import Mathlib

/-! A half-field translate of any finite insert in a discrete Fourier model.
The common normalization is absorbed by the input coefficients. -/
namespace FoldedMRI
open Finset

noncomputable section

variable {I : Type}

/-- The horizontal phase and intensity are absorbed in a. The vertical
phase for row y is z^y. The shifted support is indexed without wrapping. -/
def collect (t : Finset I) (a : I → ℂ) (y : I → ℕ)
    (z : ℂ) (offset : ℕ) : ℂ :=
  ∑ i ∈ t, a i * z ^ (y i + offset)

theorem translate (t : Finset I) (a : I → ℂ) (y : I → ℕ)
    (z : ℂ) (h : ℕ) :
    collect t a y z h = collect t a y z 0 * z ^ h := by
  simp only [collect, sum_mul, Nat.add_zero, pow_add, mul_assoc]

theorem folded (t : Finset I) (a : I → ℂ) (y : I → ℕ)
    (b root : ℂ) (h q : ℕ) (phase : root ^ h = -1) :
    b + collect t a y (root ^ (2*q)) 0 =
    b + collect t a y (root ^ (2*q)) h := by
  have sign : (root ^ (2*q)) ^ h = 1 := by
    rw [← pow_mul, Nat.mul_comm (2*q) h, pow_mul, phase, pow_mul,
        neg_one_sq, one_pow]
  rw [translate t a y _ h, sign, mul_one]

theorem contrast (t : Finset I) (a : I → ℂ) (y : I → ℕ)
    (b root : ℂ) (h q : ℕ) (phase : root ^ h = -1) :
    (b + collect t a y (root ^ (2*q+1)) 0) - (b + collect t a y (root ^ (2*q+1)) h) =
    2 * collect t a y (root ^ (2*q+1)) 0 := by
  have sign : (root ^ (2*q+1)) ^ h = -1 := by
    rw [← pow_mul, Nat.mul_comm (2*q+1) h, pow_mul, phase, pow_succ, pow_mul,
        neg_one_sq, one_pow, one_mul]
  rw [translate t a y _ h, sign]
  ring

/-- Nontrivial null directions after one extra line. At its frequency,
z and its inverse give a real coefficient z+z⁻¹ on the unit circle. -/
def defect (w c : ℂ) (h : ℕ) := (1 - w ^ h) * (1 - c*w + w^2)

theorem blind_even (w c : ℂ) (h : ℕ) (phase : w ^ h = 1) :
    defect w c h = 0 := by simp [defect,phase]

theorem blind_extra (w : ℂ) (h : ℕ) (nz : w ≠ 0) :
    defect w (w+w⁻¹) h = 0 := by
  unfold defect
  rw [add_mul,inv_mul_cancel₀ nz]
  ring

/-- The same test applies to an entire complex line endowed with its L2 metric. -/
theorem disjoint {X : Type} [MetricSpace X] (a b m : X)
    (r : ℝ) (ha : dist a m ≤ r) (hb : dist b m ≤ r) :
    dist a b / 2 ≤ r := by
  rw [dist_comm b m] at hb
  linarith [dist_triangle a m b]

theorem half {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (a b : X) :
    ∃ m : X, dist a m = dist a b / 2 ∧ dist b m = dist a b / 2 := by
  refine ⟨(1/2:ℝ) • (a+b),?_,?_⟩
  · rw [dist_eq_norm,dist_eq_norm,show a - (1/2:ℝ) • (a+b) = (1/2:ℝ) • (a-b) by module,
        norm_smul, Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    ring
  · rw [dist_comm a b,dist_eq_norm,dist_eq_norm,
        show b - (1/2:ℝ) • (a+b) = (1/2:ℝ) • (b-a) by module,
        norm_smul, Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    ring

end
end FoldedMRI
#print axioms FoldedMRI.folded
#print axioms FoldedMRI.contrast
#print axioms FoldedMRI.blind_even
#print axioms FoldedMRI.blind_extra
#print axioms FoldedMRI.disjoint
#print axioms FoldedMRI.half
