import OMAStatements.S_mo_143288

open OMA.S_mo_143288
open scoped BigOperators Matrix

namespace GraphPreconditioner

variable {n m : ℕ}

noncomputable def featureEnergy (S : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) : ℝ :=
  (∑ a, ∑ b, B a b * mass S a * mass S b * (y a - y b)^2) / 2

def featureMassEnergy (S : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) : ℝ :=
  ∑ a, degree S B a * mass S a * (y a)^2

private lemma feature_young (S : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ)
    (hS : ∀ i a, 0 ≤ S i a) (hB : ∀ a b, 0 ≤ B a b)
    (u : ℝ) (mu y : Fin m → ℝ) :
    u * featureEnergy S B mu ≤
      (1 + u) * (featureEnergy S B (mu - y) + u * featureEnergy S B y) := by
  unfold featureEnergy
  simp only [Pi.sub_apply, mul_add, ← mul_div_assoc, Finset.mul_sum, ← add_div,
    ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  let s := (mu a - y a) - (mu b - y b)
  let t := y a - y b
  have e : mu a - mu b = s + t := by dsimp [s,t]; ring
  have h : u * (s+t)^2 ≤ (1+u)*(s^2+u*t^2) := by
    nlinarith only [sq_nonneg (s-u*t)]
  have hw : 0 ≤ B a b * mass S a * mass S b :=
    mul_nonneg (mul_nonneg (hB _ _) (Finset.sum_nonneg fun i _ => hS i a))
      (Finset.sum_nonneg fun i _ => hS i b)
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left h hw]

private lemma variance_shift (S : Matrix (Fin n) (Fin m) ℝ)
    (hS : ∀ i a, 0 ≤ S i a) (x : Fin n → ℝ) (a : Fin m) (y : ℝ) :
    varianceAt S x a y =
      varianceAt S x a (mean S x a) + mass S a * (y - mean S x a)^2 := by
  have hcent : (∑ i, S i a * (x i - mean S x a)) = 0 := by
    have hmass : (∑ i, S i a*x i) = mass S a * mean S x a := by
      by_cases hzero : mass S a = 0
      · have hs (i : Fin n) : S i a = 0 := by
          have hi : S i a ≤ mass S a :=
            Finset.single_le_sum (fun j _ => hS j a) (Finset.mem_univ i)
          exact le_antisymm (hi.trans_eq hzero) (hS i a)
        simp [hzero,hs]
      · unfold mean
        field_simp
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass, mass, sub_self]
  have hterm (i : Fin n) :
      S i a * (x i - y)^2 = S i a * (x i - mean S x a)^2 +
        2 * (mean S x a - y) * (S i a * (x i - mean S x a)) +
        S i a * (y - mean S x a)^2 := by ring
  simp only [varianceAt,hterm,Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    hcent,mul_zero,add_zero,mass]

/-- An upper bound for the normalized feature Laplacian sharpens the lift comparison. -/
theorem normalized_lift_bound (S : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) (hS : ∀ i a, 0 ≤ S i a) (hB : ∀ a b, 0 ≤ B a b)
    (u : ℝ) (hu : 0 ≤ u)
    (hupper : ∀ w, featureEnergy S B w ≤ u * featureMassEnergy S B w)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    liftEnergy S B x (mean S x) ≤ (1 + u) * liftEnergy S B x y := by
  let V := ∑ a, degree S B a * varianceAt S x a (mean S x a)
  have hV : 0 ≤ V := by
    apply Finset.sum_nonneg
    intro a _
    apply mul_nonneg
    · apply Finset.sum_nonneg
      intro b _
      exact mul_nonneg (hB _ _) (Finset.sum_nonneg fun i _ => hS i b)
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (hS i a) (sq_nonneg _)
  have hE : liftEnergy S B x (mean S x) = V + featureEnergy S B (mean S x) := rfl
  have hF : liftEnergy S B x y =
      V + featureMassEnergy S B (mean S x - y) + featureEnergy S B y := by
    simp only [liftEnergy, featureMassEnergy, featureEnergy, V, Pi.sub_apply,
      variance_shift S hS x _ (y _), mul_add, Finset.sum_add_distrib]
    congr 2
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hQnonneg (z : Fin m → ℝ) : 0 ≤ featureEnergy S B z := by
    apply div_nonneg _ (by norm_num)
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (hB a b) (Finset.sum_nonneg fun i _ => hS i a))
        (Finset.sum_nonneg fun i _ => hS i b)) (sq_nonneg _)
  have hY := feature_young S B hS hB u (mean S x) y
  have hU := hupper (mean S x - y)
  rw [hE,hF]
  rcases hu.eq_or_lt with hzero | hpos
  · have hEq (z : Fin m → ℝ) : featureEnergy S B z = 0 := by
      have hz := hupper z
      rw [← hzero, zero_mul] at hz
      exact le_antisymm hz (hQnonneg z)
    simp only [hEq,← hzero,add_zero,one_mul]
    apply le_add_of_nonneg_right
    apply Finset.sum_nonneg
    intro a _
    apply mul_nonneg _ (sq_nonneg _)
    apply mul_nonneg _ (Finset.sum_nonneg fun i _ => hS i a)
    exact Finset.sum_nonneg fun b _ => mul_nonneg (hB a b) (Finset.sum_nonneg fun i _ => hS i b)
  · have hy := hY.trans (mul_le_mul_of_nonneg_left
      (add_le_add hU (le_refl (u * featureEnergy S B y))) (by positivity : 0 ≤ 1 + u))
    have hz : featureEnergy S B (mean S x) ≤
        (1 + u) * (featureMassEnergy S B (mean S x - y) + featureEnergy S B y) := by
      apply le_of_mul_le_mul_left _ hpos
      convert hy using 1
      ring
    linarith only [hz, mul_nonneg hu hV]

/-- Multiplicative bounds for a fixed approximate inverse survive congruence by a map. -/
theorem approximate_action_bounds {V W : Type*} (C : V → W) (exactEnergy approxEnergy : W → ℝ)
    (baseEnergy : V → ℝ) (lo hi epsilon : ℝ) (he : 0 ≤ epsilon) (hε : epsilon ≤ 1)
    (hexact : ∀ x, lo * baseEnergy x ≤ exactEnergy (C x) ∧
      exactEnergy (C x) ≤ hi * baseEnergy x)
    (happrox : ∀ y, (1-epsilon) * exactEnergy y ≤ approxEnergy y ∧
      approxEnergy y ≤ (1+epsilon) * exactEnergy y) (x : V) :
    (1-epsilon)*lo * baseEnergy x ≤ approxEnergy (C x) ∧
      approxEnergy (C x) ≤ (1+epsilon)*hi * baseEnergy x := by
  constructor
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hexact x).1 (sub_nonneg.mpr hε)).trans (happrox (C x)).1
  · rw [mul_assoc]
    exact (happrox (C x)).2.trans (mul_le_mul_of_nonneg_left (hexact x).2 (by positivity))

end GraphPreconditioner
