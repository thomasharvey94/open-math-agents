import Mathlib

/-!
Rigorous evaluation of the half-integer fluid moment from MathOverflow.
Source: https://mathoverflow.net/questions/282060
Credit: @thomasharvey94

The ₂F₀ components are defined by the positive-shape Gamma representation
associated with Tricomi U (DLMF 13.4.4). The Boolean selects the positive-base
component or the magnitude from the negative-base side of a lateral value.
The sign of the latter in the reconstructed imaginary part depends on both
the chosen lateral approach and the parity of ℓ.
-/

open Set MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_282060

noncomputable def gammaKernel (m : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-x) * x^m)

/-- The power on the positive side, or the magnitude of the imaginary
component on the negative side, for the exponent `ℓ+1/2`. -/
noncomputable def branchPower (negative : Bool) (ℓ : ℕ) (u : ℝ) : ℝ≥0∞ :=
  let w := max 0 (if negative then -u else u)
  ENNReal.ofReal (w^ℓ * Real.sqrt w)

/-- The integer-shape Gamma integral for one nonnegative component of ₂F₀. -/
noncomputable def twoFzeroComponent (m ℓ : ℕ) (negative : Bool) (z : ℝ) : ℝ≥0∞ :=
  (∫⁻ x in Ioi (0 : ℝ),
    gammaKernel (m+1) x * branchPower negative ℓ (1-z*x)) /
      ((m+1).factorial : ℝ≥0∞)

/-- The source moment with the normalizer pulled outside the integral. -/
noncomputable def fluidMoment (m ℓ : ℕ) (negative : Bool) (α ε : ℝ) : ℝ≥0∞ :=
  (∫⁻ t in Ioo (0 : ℝ) α, ENNReal.ofReal (t^m) *
    ∫⁻ x in Ioi (0 : ℝ),
      gammaKernel (m+1) x * branchPower negative ℓ (1-((t-1)/ε)*x)) /
    ((m+1).factorial : ℝ≥0∞)

noncomputable def truncatedComponent (m ℓ : ℕ) (negative : Bool) (z R : ℝ) : ℝ≥0∞ :=
  (∫⁻ x in Ioc (0 : ℝ) R, gammaKernel (m+1) x * branchPower negative ℓ (1-z*x)) /
    ((m+1).factorial : ℝ≥0∞)

/-- The Gamma representation gives a controlled truncated integral for either
lateral component. The moment reduces to an expectation under independent
Gamma and exponential weights, with an (m)-independent kernel at `α=1`. -/
theorem main :
    (∀ (m ℓ : ℕ) (negative : Bool) (z R : ℝ), (m+ℓ+2 : ℕ) < R →
      truncatedComponent m ℓ negative z R ≤ twoFzeroComponent m ℓ negative z ∧
      twoFzeroComponent m ℓ negative z ≤ truncatedComponent m ℓ negative z R +
        ENNReal.ofReal (((1+|z|)^(ℓ+1)) *
          (Real.exp (-R)*R^(m+ℓ+2)/(1-((m+ℓ+2:ℕ):ℝ)/R))) /
          ((m+1).factorial : ℝ≥0∞)) ∧
    (∀ (m ℓ : ℕ) (negative : Bool) (α ε : ℝ), 0 < α → 0 < ε →
      (∫⁻ t in Ioo (0 : ℝ) α, ENNReal.ofReal (t^m) *
        twoFzeroComponent m ℓ negative ((t-1)/ε)) =
      ENNReal.ofReal (α^(m+1)) *
        (∫⁻ y in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
          gammaKernel m y * gammaKernel 0 s *
          branchPower negative ℓ (1+(s+(1-α)*y)/ε)) /
        ((m+1).factorial : ℝ≥0∞)) ∧
    (∀ (m ℓ : ℕ) (negative : Bool) (ε : ℝ), 0 < ε →
      (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t^m) *
        twoFzeroComponent m ℓ negative ((t-1)/ε)) =
      (∫⁻ s in Ioi (0 : ℝ), gammaKernel 0 s * branchPower negative ℓ (1+s/ε)) /
        ((m : ℝ≥0∞)+1)) := by sorry

end OMA.S_mo_282060
