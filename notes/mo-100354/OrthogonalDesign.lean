import Mathlib

/-!
# Extreme eigenvalues of a Gaussian symmetrized matrix product

Source: https://mathoverflow.net/questions/100354 (aslan, CC BY-SA 3.0).
License: https://creativecommons.org/licenses/by-sa/3.0/
Credit: @thomasharvey94

The coordinates of the standard Gaussian in the Euclidean space of matrix
entries are independent standard normals. The last two events give unbounded
upper and lower spectral support via unit-vector Rayleigh quotients.
-/
namespace OMA.S_mo_100354
open Matrix MeasureTheory ProbabilityTheory
noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin n)
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
def noise {n} (w : E n) : M n := fun i j => w (i,j)
def model {n} (X : M n) (w : E n) := Xᵀ * noise w + (noise w)ᵀ * X
def entry {n} (X : M n) (i j : Fin n) (w : E n) := model X w i j
def gram {n} (X : M n) := Xᵀ * X
def quad {n} (A : M n) (v : Fin n → ℝ) := v ⬝ᵥ (A *ᵥ v)

open Finset
private def col {n} (X : M n) (i j : Fin n) : E n :=
  WithLp.toLp 2 (fun p => if p.2 = j then X p.1 i else 0)

private theorem col_pair {n} (X : M n) (i j k l : Fin n) :
    inner ℝ (col X i j) (col X k l) = if j=l then gram X i k else 0 := by
  classical
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [col, dotProduct, Pi.star_apply, star_trivial, WithLp.ofLp_toLp,
    Fintype.sum_prod_type, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h : j=l
  · subst l
    simp [gram, Matrix.mul_apply, mul_comm]
  · simp [h]

private theorem col_entry {n} (X : M n) (i j : Fin n) (w : E n) :
    inner ℝ (col X i j) w = (Xᵀ * noise w) i j := by
  classical
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [col, dotProduct, Fintype.sum_prod_type, Matrix.mul_apply, noise, mul_comm]

private def coeff {n} (X : M n) (i j : Fin n) := col X i j + col X j i

private theorem as_linear {n} (X : M n) (i j : Fin n) :
    entry X i j = fun w => inner ℝ (coeff X i j) w := by
  funext w
  simp [entry, model, coeff, inner_add_left, col_entry, Matrix.mul_apply, mul_comm]

private theorem cov_formula {n} (X : M n) (i j k l : Fin n) :
    covariance (entry X i j) (entry X k l) (stdGaussian (E n)) =
      (if j=l then gram X i k else 0) + (if j=k then gram X i l else 0) +
      (if i=l then gram X j k else 0) + (if i=k then gram X j l else 0) := by
  rw [as_linear, as_linear, ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
    covarianceBilin_stdGaussian, innerSL_apply_apply]
  simp [coeff, inner_add_left, inner_add_right, col_pair, add_assoc, add_left_comm, add_comm]

abbrev Upper (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}

/-- With orthogonal design columns, the upper triangle has independent entries,
including for rectangular covariance profiles with a zero singular value. -/
theorem independent_upper {n} (X : M n) (h : ∀ i j, i≠j → gram X i j=0) :
    iIndepFun (fun p : Upper n => entry X p.1.1 p.1.2) (stdGaussian (E n)) := by
  let L : E n →L[ℝ] (Upper n → ℝ) :=
    ContinuousLinearMap.pi (fun p => innerSL ℝ (coeff X p.1.1 p.1.2))
  have hL : HasGaussianLaw (fun w (p : Upper n) => entry X p.1.1 p.1.2 w) (stdGaussian (E n)) := by
    have eq : (fun w (p : Upper n) => entry X p.1.1 p.1.2 w) = L ∘ id := by
      funext w p
      exact congrFun (as_linear X p.1.1 p.1.2) w
    rw [eq]
    exact HasGaussianLaw.map_of_measurable L IsGaussian.hasGaussianLaw_id L.continuous.measurable
  apply hL.iIndepFun_of_covariance_eq_zero
  rintro ⟨⟨i,j⟩,hij⟩ ⟨⟨k,l⟩,hkl⟩ hne
  have distinct : ¬ (i=k ∧ j=l) := by
    rintro ⟨rfl,rfl⟩
    exact hne rfl
  rw [cov_formula]
  dsimp
  split_ifs <;> simp_all <;> grind

/-- Exact marginal distributions for orthogonal columns of arbitrary lengths. -/
theorem orthogonal_law {n} (X : M n) (i j : Fin n) :
    (stdGaussian (E n)).map (entry X i j) = gaussianReal 0
      (if i=j then 4*gram X i i else gram X i i + gram X j j).toNNReal := by
  let L : StrongDual ℝ (E n) := innerSL ℝ (coeff X i j)
  have he : entry X i j = L := as_linear X i j
  rw [he, IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian]
  rw [← he, ← covariance_self (by rw [he]; fun_prop), cov_formula]
  by_cases hij : i=j
  · subst j
    simp
    ring_nf
  · simp [hij, Ne.symm hij]

end
end OMA.S_mo_100354

#print axioms OMA.S_mo_100354.independent_upper
#print axioms OMA.S_mo_100354.orthogonal_law
