import Mathlib

/-!
# Bayesian inversion of a parameterized diffusion field from finite sensor data

Source: https://mathoverflow.net/questions/448933
Credit: @thomasharvey94

The parameterization T sends prior coefficients to a diffusion field; for the
uniform KL model its domain is the countable product of [-1,1] and its value
is the affine series of spatial modes. A constant field is a special case.
The PDE solve produces a state, and the observation map reads only the chosen
sensors from that state. These maps are kept separate. W whitens the data
noise (W Γ Wᵀ = I). The observation variable y used below is in whitened
coordinates, so use W y_raw for readings in physical units.

The theorem identifies the normalized coefficient and field posteriors and
checks the joint-law identity on arbitrary measurable observation and field
events. It also bounds the effect of uniformly perturbing likelihoods, as
can occur after truncating the parameter series or refining a forward solve.

Background: A. M. Stuart, Acta Numerica 19 (2010), doi:10.1017/S0962492910000061;
Ch. Schwab and A. M. Stuart, Inverse Problems 28 (2012), doi:10.1088/0266-5611/28/4/045003.
-/
namespace OMA.S_mo_448933

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

abbrev Readings (m : ℕ) := Fin m → ℝ

/-- Joint density of independent standard Gaussian errors in whitened sensor coordinates. -/
noncomputable def likelihood {m : ℕ} (pred y : Readings m) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i, gaussianPDFReal (pred i) 1 (y i))

noncomputable def evidence {A : Type*} [MeasurableSpace A]
    (π : Measure A) (w : A → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ a, w a ∂π

noncomputable def posterior {A : Type*} [MeasurableSpace A]
    (π : Measure A) (w : A → ℝ≥0∞) : Measure A :=
  (evidence π w)⁻¹ • π.withDensity w

theorem main : ∀ {Z A U : Type*} [MeasurableSpace Z] [MeasurableSpace A] [MeasurableSpace U]
    (μ : Measure Z) [IsProbabilityMeasure μ] (T : Z → A) (solve : A → U)
    {m : ℕ} (sensor : U → Readings m) (W : Readings m ≃L[ℝ] Readings m),
    Measurable T → Measurable solve → Measurable sensor →
    let G := fun a => W (sensor (solve a))
    let π := μ.map T
    let L := fun y a => likelihood (G a) y
    (∀ a, (∫⁻ y, L y a) = 1) ∧
    (∀ y, 0 < evidence π (L y) ∧ evidence π (L y) ≤ 1 ∧
      IsProbabilityMeasure (posterior π (L y)) ∧
      (posterior μ (fun z => L y (T z))).map T = posterior π (L y) ∧
      (∀ s, posterior π (L y) s = 0 ↔ π s = 0)) ∧
    (∀ s : Set A, MeasurableSet s → Measurable (fun y => posterior π (L y) s) ∧
      ∀ B : Set (Readings m), MeasurableSet B →
        (∫⁻ z in T ⁻¹' s, ∫⁻ y in B, L y (T z) ∂volume ∂μ) =
          ∫⁻ y in B, evidence π (L y) * posterior π (L y) s) ∧
    ∀ y (G' : A → Readings m), Measurable G' → ∀ c : ℝ≥0,
      (∀ a, likelihood (G' a) y ≤ c * L y a ∧ L y a ≤ c * likelihood (G' a) y) →
      ∀ s : Set A, MeasurableSet s →
        posterior π (fun a => likelihood (G' a) y) s ≤ (c : ℝ≥0∞)^2 * posterior π (L y) s := by
  sorry

end OMA.S_mo_448933
