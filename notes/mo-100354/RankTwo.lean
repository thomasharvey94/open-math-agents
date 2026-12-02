import Mathlib

/-!
# Exact spectrum for the all-ones design in MathOverflow 100354

Source question by aslan (CC BY-SA 3.0), https://mathoverflow.net/questions/100354.
For every real noise realization, the characteristic polynomial factors into
two explicit linear factors and a power of the spectral variable.
-/
namespace GaussianEdges
open Matrix Polynomial Finset
noncomputable section

abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
def ones (n : ℕ) : M n := fun _ _ => 1
def symprod {n} (W : M n) := (ones n)ᵀ * W + Wᵀ * ones n
def sums {n} (W : M n) (i : Fin n) := ∑ k, W k i
def center {n} (W : M n) := ∑ i, sums W i
def radius {n} (W : M n) := Real.sqrt ((n:ℝ) * ∑ i, (sums W i)^2)

private def U {n} (W : M n) : Matrix (Fin n) (Fin 2) ℝ :=
  fun i => ![1, sums W i]
private def V {n} (W : M n) : Matrix (Fin 2) (Fin n) ℝ :=
  ![sums W, fun _ => 1]

private theorem uv {n} (W : M n) : U W * V W = symprod W := by
  ext i j
  rw [Matrix.mul_apply]
  simp [U,V,symprod,ones,sums,Matrix.mul_apply,Fin.sum_univ_two,add_comm]

private theorem vu {n} (W : M n) :
    V W * U W = !![center W, ∑ i, (sums W i)^2; (n:ℝ), center W] := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [U, V, center, sq]

theorem all_ones_charpoly {n : ℕ} (hn : 2≤n) (W : M n) :
    (symprod W).charpoly =
      X^(n-2)*(X-C (center W + radius W))*(X-C (center W - radius W)) := by
  have h := Matrix.charpoly_mul_comm_of_le (U W) (V W) (by simpa using hn)
  rw [uv, vu, Matrix.charpoly_fin_two] at h
  simp only [Fintype.card_fin] at h
  rw [h]
  simp [Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two, sub_mul, mul_sub]
  have hr : radius W ^ 2 = (n:ℝ) * ∑ i, (sums W i)^2 :=
    Real.sq_sqrt (by positivity)
  have hp := congrArg (Polynomial.C : ℝ → ℝ[X]) hr
  simp at hp
  linear_combination X^(n-2) * hp

theorem all_ones_roots {n : ℕ} (hn : 2≤n) (W : M n) (x : ℝ) :
    (symprod W).charpoly.IsRoot x ↔
      (x=0 ∧ 2<n) ∨ x=center W+radius W ∨ x=center W-radius W := by
  rw [all_ones_charpoly hn, Polynomial.IsRoot.def]
  simp only [eval_mul,eval_pow,eval_X,eval_sub,eval_C,mul_eq_zero,
    pow_eq_zero_iff', sub_eq_zero]
  have e : n-2≠0 ↔ 2<n := by omega
  aesop

end
end GaussianEdges

#print axioms GaussianEdges.all_ones_charpoly
#print axioms GaussianEdges.all_ones_roots
