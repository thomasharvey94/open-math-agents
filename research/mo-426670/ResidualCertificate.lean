import Mathlib

/-! The exact finite-data Richardson defect of a nodewise least-squares fit.
    The omitted residual correlations control its error in a weighted sup norm. -/

namespace RegressionResidual

variable {m n : ℕ}
abbrev Design (m n : ℕ) := Fin m → Fin n → ℝ
abbrev Coeff (n : ℕ) := Fin n → Fin n → ℝ
abbrev Supports (n : ℕ) := Fin n → Finset (Fin n)

def gram (a : Design m n) (i j : Fin n) : ℝ := ∑ t, a t i*a t j

def residual (a : Design m n) (b : Coeff n) (s : Supports n) (i : Fin n) (t : Fin m) : ℝ :=
  a t i - ∑ k ∈ s i, b i k*a t k

def variance (a : Design m n) (b : Coeff n) (s : Supports n) (i : Fin n) : ℝ :=
  ∑ t, (residual a b s i t)^2

def corr (a : Design m n) (b : Coeff n) (s : Supports n) (i j : Fin n) : ℝ :=
  ∑ t, residual a b s i t*a t j

noncomputable def preGram (a : Design m n) (b : Coeff n) (s : Supports n) (i j : Fin n) : ℝ :=
  (gram a i j - ∑ k ∈ s i, b i k * gram a k j) / variance a b s i

theorem preGram_eq_corr (a : Design m n) (b : Coeff n) (s : Supports n) (i j : Fin n) :
    preGram a b s i j = corr a b s i j / variance a b s i := by
  unfold preGram corr residual gram
  congr 1
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  congr 1
  exact Finset.sum_comm

theorem self_corr (a : Design m n) (b : Coeff n) (s : Supports n)
    (orth : ∀ i k, k ∈ s i → corr a b s i k = 0) (i : Fin n) :
    corr a b s i i = variance a b s i := by
  have he (t : Fin m) : a t i = residual a b s i t + ∑ k ∈ s i, b i k*a t k := by
    simp [residual]
  have hc (t : Fin m) : residual a b s i t * a t i =
      (residual a b s i t)^2 + ∑ k ∈ s i, b i k*(residual a b s i t*a t k) := by
    conv_lhs => rw [he t]
    rw [mul_add, Finset.mul_sum, pow_two]
    congr 1; apply Finset.sum_congr rfl; intro k _; ring
  unfold corr variance
  simp_rw [hc]; rw [Finset.sum_add_distrib]
  have cross : (∑ t, ∑ k ∈ s i, b i k*(residual a b s i t*a t k)) = 0 := by
    rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro k hk
    rw [← Finset.mul_sum]; change b i k * corr a b s i k = 0
    rw [orth i k hk, mul_zero]
  rw [cross, add_zero]

theorem entries (a : Design m n) (b : Coeff n) (s : Supports n)
    (hv : ∀ i, 0 < variance a b s i)
    (orth : ∀ i k, k ∈ s i → corr a b s i k = 0) (i j : Fin n) :
    (if i = j then 1 else 0) - preGram a b s i j =
      if j ∈ insert i (s i) then 0 else -corr a b s i j / variance a b s i := by
  rw [preGram_eq_corr]; by_cases hij : i = j
  · subst j; simp [self_corr a b s orth, (hv i).ne']
  · by_cases hj : j ∈ s i <;> simp [hij, Ne.symm hij, hj, orth i j, neg_div]

/-- A positive vector gives a computable componentwise convergence certificate.
    This theorem also applies to the entries of any power of the error map. -/
theorem weighted_bound (e : Coeff n) (w x : Fin n → ℝ) (q B : ℝ)
    (hB : 0 ≤ B) (rows : ∀ i, (∑ j, |e i j| * w j) ≤ q*w i)
    (hx : ∀ j, |x j| ≤ B*w j) (i : Fin n) :
    |∑ j, e i j*x j| ≤ (q*B)*w i := by
  calc
    _ ≤ ∑ j, |e i j*x j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |e i j| * |x j| := by simp only [abs_mul]
    _ ≤ ∑ j, B*(|e i j| * w j) := by
      apply Finset.sum_le_sum; intro j _
      calc
        _ ≤ |e i j| * (B*w j) := mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
        _ = _ := by ring
    _ = B*∑ j, |e i j| * w j := (Finset.mul_sum ..).symm
    _ ≤ B*(q*w i) := mul_le_mul_of_nonneg_left (rows i) hB
    _ = _ := by ring

#print axioms preGram_eq_corr
#print axioms entries
#print axioms weighted_bound
end RegressionResidual
