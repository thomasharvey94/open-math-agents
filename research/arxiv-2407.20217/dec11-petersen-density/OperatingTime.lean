import Mathlib

/-! An integral comparison used to pass from an exponential-lifetime
calculation to discounted operating hours and increasing failure rates. -/
open MeasureTheory
namespace NetworkOperatingTime

/-- Across a single sign change, a decreasing positive weight preserves an
integrated advantage. The measure may already be restricted to a mission horizon. -/
theorem weighted_advantage {μ : Measure ℝ} {D w : ℝ → ℝ} {c : ℝ}
    (hD : Integrable D μ) (hweighted : Integrable (fun t => w t * D t) μ)
    (hc : 0 ≤ w c) (hdecr : Antitone w)
    (hearly : ∀ t, t ≤ c → 0 ≤ D t) (hlate : ∀ t, c < t → D t ≤ 0)
    (htotal : 0 ≤ ∫ t, D t ∂μ) : 0 ≤ ∫ t, w t * D t ∂μ := by
  have hpoint (t : ℝ) : w c * D t ≤ w t * D t := by
    by_cases h : t ≤ c
    · exact mul_le_mul_of_nonneg_right (hdecr h) (hearly t h)
    · exact mul_le_mul_of_nonpos_right (hdecr (le_of_not_ge h)) (hlate t (lt_of_not_ge h))
  calc
    0 ≤ w c * ∫ t, D t ∂μ := mul_nonneg hc htotal
    _ = ∫ t, w c * D t ∂μ := (integral_const_mul _ _).symm
    _ ≤ ∫ t, w t * D t ∂μ := integral_mono (hD.const_mul _) hweighted hpoint

end NetworkOperatingTime
