import Mathlib

/-! Scalar identities supporting the least-favourable Gaussian prior in mo-275752.
The finite-risk proof starts after decomposing each outcome as common signal
plus independent noise. These theorems are independent of the survey data. -/
namespace SurveyRisk
open Finset
noncomputable section

def linearLoss {n : ℕ} (obs : Finset (Fin n)) (v d k : Fin n → ℝ) (a : ℝ) : ℝ :=
  (a - ∑ i ∈ obs, k i*v i)^2 + ∑ i ∈ obs, d i*(k i)^2

theorem factor_minimum {n : ℕ} (obs : Finset (Fin n)) (v d : Fin n → ℝ)
    (hd : ∀ i, 0 < d i) (a : ℝ) :
    IsLeast (Set.range (fun k => linearLoss obs v d k a))
      (a^2 / (1 + ∑ i ∈ obs, (v i)^2/d i)) := by
  let h := ∑ i ∈ obs, (v i)^2/d i
  have hnon : 0 ≤ h := sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (hd i).le)
  have hp : 0 < 1+h := by linarith
  let t := a/(1+h)
  have ha : a = t*(1+h) := by dsimp [t]; field_simp
  let k0 := fun i => t*v i/d i
  have hk : (∑ i ∈ obs, k0 i*v i) = t*h := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i _ => by dsimp [k0];ring
  have ha2 : a^2/(1+h) = t^2*(1+h) := by
    calc
      _ = (t*(1+h))^2 / (1+h) := by nth_rw 1 [ha]
      _ = _ := by field_simp
  have gap (k : Fin n → ℝ) : linearLoss obs v d k a - a^2/(1+h) =
      (∑ i ∈ obs, (k i-k0 i)*v i)^2 + ∑ i ∈ obs, d i*(k i-k0 i)^2 := by
    have hs : (∑ i ∈ obs, (k i-k0 i)*v i) = (∑ i ∈ obs, k i*v i)-t*h := by
      simp only [sub_mul,sum_sub_distrib,hk]
    have hs2 : (∑ i ∈ obs, d i*(k i-k0 i)^2) =
      (∑ i ∈ obs, d i*(k i)^2) - 2*t*(∑ i ∈ obs, k i*v i)+t^2*h := by
      simp only [h,mul_sum,← sum_sub_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      dsimp [k0]
      have hdi := (hd i).ne'
      field_simp
      ring
    rw [hs,hs2,ha2,linearLoss]
    nth_rw 1 [ha]
    ring
  constructor
  · refine ⟨k0,?_⟩
    have e := gap k0
    simp at e
    linarith
  · rintro _ ⟨k,rfl⟩
    have e := gap k
    have hp' := sum_nonneg (s := obs) (f := fun i => d i*(k i-k0 i)^2)
      (fun i _ => mul_nonneg (hd i).le (sq_nonneg _))
    linarith [sq_nonneg (∑ i ∈ obs, (k i-k0 i)*v i)]

theorem mixture_lower {ι : Type*} (s : Finset ι) (p a d : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hd : ∀ i ∈ s, 0 < d i)
    (hD : 0 < ∑ i ∈ s, p i*d i) :
    (∑ i ∈ s, p i*a i)^2 / (∑ i ∈ s, p i*d i) ≤ ∑ i ∈ s, p i*(a i)^2/d i := by
  let t := (∑ i ∈ s, p i*a i)/(∑ i ∈ s, p i*d i)
  have pt (i) (hi : i ∈ s) : 2*t*(p i*a i)-t^2*(p i*d i) ≤ p i*(a i)^2/d i := by
    apply (le_div_iff₀ (hd i hi)).mpr
    nlinarith [mul_nonneg (hp i hi) (sq_nonneg (a i-t*d i))]
  have e := sum_le_sum pt
  simp only [sum_sub_distrib, ← mul_sum] at e
  apply le_trans (b := 2*t*(∑ i ∈ s,p i*a i)-t^2*(∑ i ∈ s,p i*d i)) _ e
  dsimp [t]
  field_simp
  nlinarith

end
end SurveyRisk

namespace SurveyRisk
open Finset Matrix
noncomputable section

theorem correlation_entry {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (psd : C.PosSemidef) (unit : ∀ i, C i i = 1) (i j : Fin n) : |C i j| ≤ 1 := by
  have hsym : C j i = C i j := by
    simpa using congrFun (congrFun psd.isHermitian i) j
  have plus := psd.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have minus := psd.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp [Matrix.mulVec_add, add_dotProduct, dotProduct_add, unit, hsym] at plus
  simp [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, unit, hsym] at minus
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem covariance_upper {n : ℕ} (C K : Matrix (Fin n) (Fin n) ℝ)
    (psd : C.PosSemidef) (unit : ∀ i, C i i = 1) :
    ∑ i, ∑ j, K i j*C i j ≤ ∑ i, ∑ j, |K i j| := by
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  calc
    _ ≤ |K i j*C i j| := le_abs_self _
    _ = |K i j| * |C i j| := abs_mul _ _
    _ ≤ |K i j| * 1 := mul_le_mul_of_nonneg_left (correlation_entry C psd unit i j) (abs_nonneg _)
    _ = |K i j| := mul_one _

end
end SurveyRisk

#print axioms SurveyRisk.factor_minimum
#print axioms SurveyRisk.mixture_lower
#print axioms SurveyRisk.correlation_entry
#print axioms SurveyRisk.covariance_upper
