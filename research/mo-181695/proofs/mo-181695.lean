import OMAStatements.S_mo_181695
import Mathlib.Tactic

open Finset

namespace ModeAngle

private theorem residual_bound {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (R S : E →L[ℝ] E) (hR : R.toLinearMap.IsSymmetric)
    (b : OrthonormalBasis ι ℝ E) (eig : ι → ℝ) (he : ∀ i, R (b i) = eig i • b i)
    (v : E) (μ δ : ℝ) (hS : S v = μ • v) (t : Finset ι) (hd : 0 < δ)
    (hg : ∀ i ∈ t, δ ≤ |eig i - μ|) :
    Real.sqrt (∑ i ∈ t, (inner ℝ (b i) v)^2) * δ ≤ ‖(R-S) v‖ := by
  classical
  have coord (i : ι) :
      inner ℝ (b i) ((R-S) v) = (eig i-μ) * inner ℝ (b i) v := by
    have hs : inner ℝ (R (b i)) v = inner ℝ (b i) (R v) := hR _ _
    rw [show (R-S) v = R v - S v from rfl,inner_sub_right,← hs,he,hS,
      real_inner_smul_left,real_inner_smul_right,sub_mul]
  have point (i : ι) (hi : i ∈ t) :
      δ^2 * (inner ℝ (b i) v)^2 ≤ (inner ℝ (b i) ((R-S) v))^2 := by
    have h := sq_le_sq' (by linarith [abs_nonneg (eig i - μ)]) (hg i hi)
    rw [sq_abs] at h
    rw [coord,mul_pow]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have squares : δ^2 * (∑ i ∈ t, (inner ℝ (b i) v)^2) ≤ ‖(R-S) v‖^2 := calc
    _ = ∑ i ∈ t, δ^2 * (inner ℝ (b i) v)^2 := Finset.mul_sum ..
    _ ≤ ∑ i ∈ t, (inner ℝ (b i) ((R-S) v))^2 := sum_le_sum point
    _ ≤ ∑ i, (inner ℝ (b i) ((R-S) v))^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := b.sum_sq_inner_right _
  have hsum : 0 ≤ ∑ i ∈ t, (inner ℝ (b i) v)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hsqrt := Real.sq_sqrt hsum
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,hsqrt,mul_comm]
  exact squares

end ModeAngle

theorem OMA.solution : type_of% @OMA.S_mo_181695.main := by
  intro E ι _ _ _ R S hR b eig he v μ δ hv hS t hd hg
  apply (le_div_iff₀ hd).mpr
  apply (ModeAngle.residual_bound R S hR b eig he v μ δ hS t hd hg).trans
  simpa [hv] using (R-S).le_opNorm v
