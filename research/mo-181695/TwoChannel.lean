import Mathlib

namespace TwoChannel

/-- The population matrix is diag(4,1); the sample covariance has off-diagonal
entry 2r. The equations give its leading eigenvector (1,t) and its squared
leakage after Euclidean normalization. -/
theorem calibration (r : ℝ) :
    let g := Real.sqrt (9 + 16*r^2)
    let μ := (5+g)/2
    let t := 4*r/(3+g)
    4 ≤ μ ∧ 4+2*r*t = μ ∧ 2*r+t = μ*t ∧
      t^2/(1+t^2) = (g-3)/(2*g) ∧ (5-g)/2 < μ := by
  let g := Real.sqrt (9+16*r^2)
  let t := 4*r/(3+g)
  have hsq : g^2 = 9+16*r^2 := Real.sq_sqrt (by positivity)
  have hgn : 0 ≤ g := Real.sqrt_nonneg _
  have hg : 3 ≤ g := by nlinarith [sq_nonneg r]
  have hdn : 3+g ≠ 0 := by linarith
  have ht : t*(3+g) = 4*r := by dsimp [t]; field_simp
  have hquad : t^2*(3+g) = g-3 := by
    apply mul_right_cancel₀ hdn
    calc
      t^2*(3+g)*(3+g) = (t*(3+g))^2 := by ring
      _ = (4*r)^2 := by rw [ht]
      _ = (g-3)*(3+g) := by nlinarith [hsq]
  change 4 ≤ (5+g)/2 ∧ 4+2*r*t = (5+g)/2 ∧ 2*r+t = (5+g)/2*t ∧
    t^2/(1+t^2) = (g-3)/(2*g) ∧ (5-g)/2 < (5+g)/2
  refine ⟨by linarith, ?_, by nlinarith [ht], ?_, by linarith⟩
  · nlinarith [congrArg (fun x : ℝ => x*t) ht, hquad]
  · apply (div_eq_div_iff (by positivity) (by linarith)).mpr
    nlinarith [hquad]

end TwoChannel
