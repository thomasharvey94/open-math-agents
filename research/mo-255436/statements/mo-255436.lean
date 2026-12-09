import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Covariance of clipped Gaussian variables

Source: EmmGee, https://mathoverflow.net/questions/255436 (23 November 2016).
Credit: @DanielSiwecki

The source asks for an expression or useful estimate of the expected product
of two clipped centered Gaussian variables with prescribed covariance.
Joint Gaussianity is not assumed, as the source discussion notes that the
marginals and covariance do not specify the joint law. This proposed bound
is valid for every coupling of the given Gaussian marginals, and tends to
zero for the error from the original covariance as the clipping level grows.

For a centered Gaussian of standard deviation s > 0, the squared L2 error
of clipping at t >= 0 equals
2 * ((s^2 + t^2) * Q(t/s) - s*t*phi(t/s)), where Q is the upper standard
Gaussian tail and phi its density. For s = 0 the error is zero. Expand the
product difference into two terms, use |clip(x,t)| <= |x|, then apply
Cauchy-Schwarz to each term. This gives the bound in main, in addition to
the immediate bound t^2 on the absolute clipped covariance. The theorem is
a proposed quantitative answer to the source question; the proof remains
for subsequent verification.
-/

namespace OMA.S_mo_255436

open MeasureTheory ProbabilityTheory

noncomputable def clip (x t : Real) : Real := max (-t) (min x t)

noncomputable def tail (z : Real) : Real :=
  ((gaussianReal 0 1) (Set.Ioi z)).toReal

noncomputable def clippingRMS (s t : Real) : Real :=
  if s = 0 then 0 else
    Real.sqrt (2 * ((s ^ 2 + t ^ 2) * tail (t / s) -
      s * t * gaussianPDFReal 0 1 (t / s)))

theorem main : forall (mu : Measure (Real × Real)) (v1 v2 : NNReal)
    (alpha t : Real), IsProbabilityMeasure mu -> 0 <= t ->
    Measure.map Prod.fst mu = gaussianReal 0 v1 ->
    Measure.map Prod.snd mu = gaussianReal 0 v2 ->
    integral mu (fun x => x.1 * x.2) = alpha ->
    let s1 := Real.sqrt (v1 : Real)
    let s2 := Real.sqrt (v2 : Real)
    let c := integral mu (fun x => clip x.1 t * clip x.2 t)
    abs c <= t ^ 2 /\
    abs (c - alpha) <= s2 * clippingRMS s1 t + s1 * clippingRMS s2 t := by
  sorry

end OMA.S_mo_255436
