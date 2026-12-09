import Mathlib

/-!
A singular half-line wave shooting scheme with a scattering-phase bound.
Source: https://mathoverflow.net/questions/277737
Credit: @thomasharvey94
-/

open Filter Set MeasureTheory
open scoped Topology ENNReal Function

namespace OMA.S_mo_277737

noncomputable def potential (x : ℝ) : ℝ := 1 / Real.sinh x ^ 2
noncomputable def coth (x : ℝ) : ℝ := Real.cosh x / Real.sinh x
noncomputable def tail (x : ℝ) : ℝ := 2 / (Real.exp (2 * x) - 1)
noncomputable def regularPower : ℝ := (1 + Real.sqrt 5) / 2

def PhaseEquation (k : ℝ) (phase : ℝ → ℝ) : Prop :=
  ∀ x, 0 < x → HasDerivAt phase (k - potential x / k * Real.sin (phase x) ^ 2) x

def AmplitudeEquation (k : ℝ) (phase logAmplitude : ℝ → ℝ) : Prop :=
  ∀ x, 0 < x → HasDerivAt logAmplitude
    (potential x / k * (Real.sin (phase x) * Real.cos (phase x))) x

noncomputable def phaseShift (k : ℝ) (phase : ℝ → ℝ) (x : ℝ) : ℝ := phase x - k * x

noncomputable def wave (phase logAmplitude : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (logAmplitude x) * Real.sin (phase x)

noncomputable def waveSlope (k : ℝ) (phase logAmplitude : ℝ → ℝ) (x : ℝ) : ℝ :=
  k * Real.exp (logAmplitude x) * Real.cos (phase x)

noncomputable def originFactor (x : ℝ) : ℝ := Real.sinh x ^ regularPower

noncomputable def originWeight (x : ℝ) : ℝ := originFactor x ^ 2

noncomputable def originFlux (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x in 0..t, originWeight x * u x) / originWeight t

/-- A regular initialization and scattering-phase enclosure for the half-line
equation with the repulsive inverse-sinh-squared potential. Positive-energy
reconstructed waves solve the equation and are not square integrable. -/
theorem main :
    (∀ (k : ℝ) (u u' u'' : ℝ → ℝ),
      (∀ x, 0 < x → HasDerivAt u (u' x) x) →
      (∀ x, 0 < x → HasDerivAt u' (u'' x) x) → ∀ x, 0 < x →
        HasDerivAt (fun y => originFactor y * u y)
          (originFactor x * (u' x + regularPower * coth x * u x)) x ∧
        (HasDerivAt (fun y => originFactor y * (u' y + regularPower * coth y * u y))
            ((potential x - k ^ 2) * (originFactor x * u x)) x ↔
          u'' x + 2 * regularPower * coth x * u' x + (k ^ 2 + regularPower ^ 2) * u x = 0)) ∧
    (∀ (q a : ℝ), 0 < q → 0 < a → q * a ^ 2 / 2 < 1 / 2 →
      ∀ (u : ℝ → ℝ), ContinuousOn u (Icc 0 a) →
      (∀ t ∈ Icc 0 a, u t = 1 - q * ∫ x in 0..t, originFlux u x) →
        0 < u a ∧ -(q * a) / (1 - q * a ^ 2) ≤ (-q * originFlux u a) / u a ∧
          (-q * originFlux u a) / u a ≤ 0) ∧
    (∀ k > 0, ∀ phase : ℝ → ℝ, PhaseEquation k phase →
      ∃ L : ℝ, Tendsto (phaseShift k phase) atTop (𝓝 L) ∧
        ∀ x, 0 < x → phaseShift k phase x - tail x / k ≤ L ∧ L ≤ phaseShift k phase x) ∧
    (∀ k ε x : ℝ, 0 < k → 0 < ε → Real.log (1 + 2/(k*ε)) / 2 ≤ x → tail x / k ≤ ε) ∧
    (∀ k x z : ℝ, 0 < k → 0 < x → 0 ≤ z → z ≤ k*x →
      0 ≤ k - potential x / k * Real.sin z ^ 2 ∧ k - potential x / k * Real.sin z ^ 2 ≤ k) ∧
    (∀ k > 0, ∀ phase logAmplitude : ℝ → ℝ,
      PhaseEquation k phase → AmplitudeEquation k phase logAmplitude →
      (∀ x, 0 < x → HasDerivAt (wave phase logAmplitude) (waveSlope k phase logAmplitude x) x ∧
        HasDerivAt (waveSlope k phase logAmplitude)
          ((potential x - k ^ 2) * wave phase logAmplitude x) x) ∧
      (∃ (δ R : ℝ), 0 < R ∧ Tendsto (phaseShift k phase) atTop (𝓝 δ) ∧
        Tendsto (fun x => wave phase logAmplitude x - R * Real.sin (k * x + δ)) atTop (𝓝 0)) ∧
      ¬ IntegrableOn (fun x => wave phase logAmplitude x ^ 2) (Ioi 0)) := by sorry

end OMA.S_mo_277737
