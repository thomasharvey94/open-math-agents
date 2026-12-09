import Mathlib

/-!
# Functional weak convergence of the sequential maximum-likelihood estimator

Source: https://mathoverflow.net/questions/335530
Credit: @thomasharvey94

The path tests use the usual increasing time changes for Skorokhod J₁.
The Brownian law is Mathlib's real Brownian motion, and the limit scale is
the one-parameter sandwich scale. When the information identity holds,
its square is inverse Fisher information as in the source question.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace OMA.S_mo_335530

universe u v w

abbrev Time := Set.Icc (0 : ℝ) 1
abbrev Path := Time → ℝ

/-- The bounds, right limits, and left limits are on the closed unit
interval. At an endpoint where a side is empty, its limit is vacuous. -/
def IsCadlag (x : Path) : Prop :=
  (∃ M : ℝ, 0 ≤ M ∧ ∀ t, |x t| ≤ M) ∧
  (∀ t, Tendsto x (𝓝[Ioi t] t) (𝓝 (x t))) ∧
  (∀ t, ∃ l : ℝ, Tendsto x (𝓝[Iio t] t) (𝓝 l))

/-- The usual Skorokhod J₁ distance with uniform time-change discrepancy.
Increasing order isomorphisms of the closed interval are homeomorphisms.
Extended real suprema keep the formula defined on arbitrary paths. -/
noncomputable def j1Distance (x y : Path) : ℝ≥0∞ :=
  ⨅ timeChange : Time ≃o Time,
    max (⨆ t : Time, edist ((timeChange t : Time) : ℝ) (t : ℝ))
      (⨆ t : Time, edist (x t) (y (timeChange t)))

/-- Unit bounded-Lipschitz tests for the J₁ topology on càdlàg paths.
Values of a test outside those paths have no effect on the claimed limit. -/
def IsPathTest (F : Path → ℝ) : Prop :=
  (∀ x, |F x| ≤ 1) ∧
  (∀ x y, IsCadlag x → IsCadlag y →
    ENNReal.ofReal |F x-F y| ≤ j1Distance x y)

/-- Weak convergence expressed by bounded-Lipschitz path expectations,
with the required almost-sure path property and scalar measurability. -/
def PathLawsConverge {Ω : Type u} {ΩB : Type v} [MeasurableSpace Ω] [MeasurableSpace ΩB]
    (P : Measure Ω) (Q : Measure ΩB) (X : ℕ → Ω → Path) (Z : ΩB → Path) : Prop :=
  (∀ n, ∀ᵐ ω ∂P, IsCadlag (X n ω)) ∧
  (∀ᵐ ω ∂Q, IsCadlag (Z ω)) ∧
  ∀ F : Path → ℝ, IsPathTest F →
    (∀ n, AEMeasurable (fun ω => F (X n ω)) P) ∧
    AEMeasurable (fun ω => F (Z ω)) Q ∧
    Tendsto (fun n => ∫ ω, F (X n ω) ∂P) atTop
      (𝓝 (∫ ω, F (Z ω) ∂Q))

/-- Local likelihood regularity, with explicitly measurable derivatives,
an integrable second-derivative envelope, and eventual interior score roots. -/
structure RegularFit {Obs : Type w} {Ω : Type u} [MeasurableSpace Obs] [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → Obs)
    (logLik score second : Obs → ℝ → ℝ) (θ r : ℝ) (estimate : ℕ → Ω → ℝ) : Prop where
  radius_pos : 0 < r
  observation_measurable : ∀ k, Measurable (X k)
  independent : iIndepFun X P
  same_law : ∀ k, IdentDistrib (X k) (X 0) P P
  logLik_measurable : Measurable (Function.uncurry logLik)
  score_measurable : Measurable (Function.uncurry score)
  second_measurable : Measurable (Function.uncurry second)
  derivatives : ∀ᵐ x ∂(P.map (X 0)),
    ContinuousOn (second x) (Icc (θ-r) (θ+r)) ∧
      ∀ u ∈ Icc (θ-r) (θ+r),
        HasDerivAt (logLik x) (score x u) u ∧
        HasDerivAt (score x) (second x u) u
  domination : ∃ envelope : Obs → ℝ, Integrable envelope (P.map (X 0)) ∧
    ∀ᵐ x ∂(P.map (X 0)), ∀ u ∈ Icc (θ-r) (θ+r), |second x u| ≤ envelope x
  estimator_measurable : ∀ k, Measurable (estimate k)
  consistent : ∀ᵐ ω ∂P, Tendsto (fun k => estimate k ω) atTop (𝓝 θ)
  score_root : ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
    (∑ i ∈ Finset.range k, score (X i ω) (estimate k ω)) = 0
  score_centered : (∫ ω, score (X 0 ω) θ ∂P) = 0
  score_square_integrable : Integrable (fun ω => (score (X 0 ω) θ)^2) P
  score_variance_pos : 0 < (∫ ω, (score (X 0 ω) θ)^2 ∂P)
  information_pos : 0 < -(∫ ω, second (X 0 ω) θ ∂P)

theorem main :
    ∀ {Obs : Type w} {Ω : Type u} {ΩB : Type v}
      [MeasurableSpace Obs] [MeasurableSpace Ω] [MeasurableSpace ΩB]
      (P : Measure Ω) (Q : Measure ΩB) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
      (X : ℕ → Ω → Obs) (logLik score second : Obs → ℝ → ℝ)
      (θ r : ℝ) (estimate : ℕ → Ω → ℝ) (B : ℝ≥0 → ΩB → ℝ),
      RegularFit P X logLik score second θ r estimate → IsBrownianReal B Q →
    let V := ∫ ω, (score (X 0 ω) θ)^2 ∂P
    let I := -(∫ ω, second (X 0 ω) θ ∂P)
    PathLawsConverge P Q
      (fun n ω t => (t : ℝ) * Real.sqrt n *
        (estimate (⌊(n : ℝ)*(t : ℝ)⌋₊) ω - θ))
      (fun ω t => (Real.sqrt V/I) * B ⟨(t : ℝ),t.2.1⟩ ω) := by
  sorry

end OMA.S_mo_335530
