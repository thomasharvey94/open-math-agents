import Mathlib

/-! A survey predictor determined by the mask law alone. The design supplies
conditional selection probabilities; no covariance enters its coefficients. -/

open Finset Matrix
open scoped Matrix

namespace BlindRisk
noncomputable section

abbrev People := Fin 100
abbrev Weights := People → ℝ
abbrev Covariance := Matrix People People ℝ

def quad (C : Covariance) (a : Weights) : ℝ := a ⬝ᵥ C *ᵥ a

/-- Sum predictor residual when the prediction is 100 times the weighted sum.
Choosing a basis vector selects one participant; choosing the zero vector predicts zero. -/
def loss (C : Covariance) (a : Weights) : ℝ := quad C (1 - (100:ℝ) • a)

def total (C : Covariance) := quad C 1
def rowSum (C : Covariance) (i : People) := ∑ j, C i j
def e (i : People) : Weights := Pi.single i 1

private lemma basis_form (C : Covariance) (i j : People) : e i ⬝ᵥ C *ᵥ e j = C i j := by
  simp [e]

private lemma symmetry (C : Covariance) (hc : C.PosSemidef) (i j : People) : C j i = C i j := by
  simpa using congrFun (congrFun hc.isHermitian i) j

private lemma covariance_le_one (C : Covariance) (hc : C.PosSemidef)
    (hd : ∀ i, C i i=1) (i j : People) : C i j ≤ 1 := by
  have h := hc.dotProduct_mulVec_nonneg (e i-e j)
  change 0 ≤ (e i-e j) ⬝ᵥ C *ᵥ (e i-e j) at h
  simp only [Matrix.mulVec_sub,sub_dotProduct,dotProduct_sub,basis_form,hd,symmetry C hc i j] at h
  linarith

private lemma expansion (C : Covariance) (hc : C.PosSemidef) (a : Weights) :
    loss C a = total C - 200*(∑ i, a i*rowSum C i) + 10000*quad C a := by
  have left : (1 : Weights) ⬝ᵥ C *ᵥ a = ∑ i, a i*rowSum C i := by
    simp only [Matrix.mulVec,dotProduct,Pi.one_apply,one_mul,rowSum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [symmetry C hc i j,mul_comm]
  have right : a ⬝ᵥ C *ᵥ (1:Weights) = ∑ i, a i*rowSum C i := by
    simp [Matrix.mulVec,dotProduct,rowSum]
  simp only [loss,quad,total,Matrix.mulVec_sub,sub_dotProduct,dotProduct_sub,
    Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul,left,right]
  ring

private lemma mixture_variance (C : Covariance) (hc : C.PosSemidef)
    (hd : ∀ i, C i i=1) (a : Weights) (ha : ∀ i, 0 ≤ a i) (hs : ∑ i,a i ≤ 1) :
    quad C a ≤ ∑ i,a i := by
  have hrow (i : People) : (C *ᵥ a) i ≤ 1 := by
    apply le_trans _ hs
    change (∑ j,C i j*a j) ≤ ∑ j,a j
    apply sum_le_sum
    intro j _
    exact mul_le_of_le_one_left (ha j) (covariance_le_one C hc hd i j)
  change (∑ i,a i*((C *ᵥ a) i)) ≤ ∑ i,a i
  apply sum_le_sum
  intro i _
  exact mul_le_of_le_one_right (ha i) (hrow i)

/-- The actual randomized rule incurs the squared error of a zero prediction
with leftover probability, and of picking each single observation otherwise. -/
def randomLoss (C : Covariance) (a : Weights) : ℝ :=
  (1 - ∑ i,a i)*total C + ∑ i, a i * loss C (e i)

private lemma random_expansion (C : Covariance) (hc : C.PosSemidef)
    (hd : ∀ i,C i i=1) (a : Weights) :
    randomLoss C a = total C - 200*(∑ i,a i*rowSum C i) + 10000*(∑ i,a i) := by
  have he (i : People) : loss C (e i) = total C - 200*rowSum C i + 10000 := by
    rw [expansion C hc]
    have h : (∑ j, e i j * rowSum C j) = rowSum C i := by
      change e i ⬝ᵥ rowSum C = _
      simp [e]
    rw [h,quad,basis_form,hd]; ring
  simp_rw [randomLoss,he,mul_add,mul_sub]
  simp only [sum_add_distrib,sum_sub_distrib,← sum_mul]
  have h : (∑ i,a i*(200*rowSum C i))=200*(∑ i,a i*rowSum C i) := by
    rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  rw [h]; ring

theorem conditional_average (C : Covariance) (hc : C.PosSemidef) (hd : ∀ i,C i i=1)
    (a : Weights) (ha : ∀ i,0 ≤ a i) (hs : ∑ i,a i ≤ 1) : loss C a ≤ randomLoss C a := by
  rw [expansion C hc,random_expansion C hc hd]
  linarith [mixture_variance C hc hd a ha hs]

variable {W : Type*} [Fintype W]

private lemma balance_sum (p : W → ℝ) (a : W → Weights)
    (balance : ∀ i, ∑ w,p w*a w i = 1/200) (f : People → ℝ) :
    (∑ w,p w*(∑ i,a w i*f i)) = (1/200:ℝ)*(∑ i,f i) := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [← mul_assoc]
  rw [← sum_mul,balance]

theorem randomized_exact (C : Covariance) (hc : C.PosSemidef) (hd : ∀ i,C i i=1)
    (p : W → ℝ) (mass : ∑ w,p w=1) (a : W → Weights)
    (balance : ∀ i, ∑ w,p w*a w i = 1/200) :
    ∑ w,p w*randomLoss C (a w) = 5000 := by
  have rows : (∑ i,rowSum C i)=total C := by simp [total,quad,Matrix.mulVec,dotProduct,rowSum]
  have hc1 := balance_sum p a balance (rowSum C)
  have hm1 := balance_sum p a balance (fun _ => 1)
  simp only [mul_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hm1
  have combine (w : W) :
      p w*randomLoss C (a w) = p w*total C - 200*(p w*(∑ i,a w i*rowSum C i)) +
          10000*(p w*(∑ i,a w i)) := by rw [random_expansion C hc hd]; ring
  simp_rw [combine]
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,← mul_sum,mass,hc1,hm1,rows]
  ring

/-- For an allocation supported on observed coordinates, the resulting observable
predictor has mean squared error at most 5000 for every unit-diagonal covariance. -/
theorem deterministic_bound (obs : W → Finset People) (p : W → ℝ) (hp : ∀ w,0 ≤ p w)
    (mass : ∑ w,p w=1) (a : W → Weights) (ha : ∀ w i,0 ≤ a w i)
    (hs : ∀ w, ∑ i,a w i ≤ 1) (support : ∀ w i,i ∉ obs w → a w i=0)
    (balance : ∀ i, ∑ w,p w*a w i = 1/200) :
    (∀ w (x y : Weights), (∀ i ∈ obs w, x i=y i) → a w ⬝ᵥ x = a w ⬝ᵥ y) ∧
    ∀ C : Covariance, C.PosSemidef → (∀ i,C i i=1) → ∑ w,p w*loss C (a w) ≤ 5000 := by
  constructor
  · intro w x y heq
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ obs w
    · rw [heq i hi]
    · simp [support w i hi]
  · intro C hc hd
    rw [← randomized_exact C hc hd p mass a balance]
    exact sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left
      (conditional_average C hc hd (a w) (ha w) (hs w)) (hp w))

#print axioms randomized_exact
#print axioms deterministic_bound
end
end BlindRisk
