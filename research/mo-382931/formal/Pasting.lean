import Mathlib

namespace OMA.Mo382931

open Set

/-- For a common interface value, matching the normal slopes is equivalent
to differentiability across the interface. The hypotheses are actual
one-sided derivatives of the reconstructed scalar field. -/
theorem differentiableAt_iff_slopes_match
    {u : ℝ → ℝ} {x left right : ℝ}
    (hl : HasDerivWithinAt u left (Iic x) x)
    (hr : HasDerivWithinAt u right (Ici x) x) :
    DifferentiableAt ℝ u x ↔ left = right := by
  constructor
  · intro hu
    have h := hu.hasDerivAt
    calc
      left = derivWithin u (Iic x) x := (hl.derivWithin (uniqueDiffWithinAt_Iic x)).symm
      _ = deriv u x := h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic x)
      _ = derivWithin u (Ici x) x :=
        (h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici x)).symm
      _ = right := hr.derivWithin (uniqueDiffWithinAt_Ici x)
  · intro h
    rw [← h] at hr
    have hj := hl.union hr
    rw [Iic_union_Ici] at hj
    exact (hasDerivWithinAt_univ.mp hj).differentiableAt

end OMA.Mo382931
