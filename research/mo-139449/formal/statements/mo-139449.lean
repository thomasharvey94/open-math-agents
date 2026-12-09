import Mathlib

/-!
Two-way angular diffusion with half-range inflow in a material slab.
Source: https://mathoverflow.net/questions/139449
Credit: @thomasharvey94

The source equation has absorption one, angular diffusion one, and zero volume
forcing. Its two half-range traces are the inflow data at the two slab faces.
-/

open Filter Set Metric MeasureTheory
open scoped Topology NNReal BigOperators

namespace OMA.S_mo_139449

abbrev Cell (N M : ℕ) := Fin N × Fin M
abbrev State (N M : ℕ) := Cell N M → ℝ

def previous {n : ℕ} (i : Fin n) : Option (Fin n) :=
  if h : 0 < i.val then some ⟨i.val - 1, by omega⟩ else none

def next {n : ℕ} (i : Fin n) : Option (Fin n) :=
  if h : i.val + 1 < n then some ⟨i.val + 1, h⟩ else none

noncomputable def angleStep (M : ℕ) : ℝ := 2 / M
noncomputable def spaceStep (N : ℕ) : ℝ := 1 / N
noncomputable def angleFace (M j : ℕ) : ℝ := -1 + j * angleStep M
noncomputable def ordinate {M : ℕ} (j : Fin M) : ℝ := -1 + (j.val + (1/2 : ℝ)) * angleStep M

noncomputable def angularRate (M : ℕ) (η : ℝ) (j : ℕ) : ℝ :=
  η * (1 - angleFace M j ^ 2) / (angleStep M)^2

/-- Spatial weights use positive and negative parts separately. Angular faces
at -1 and 1 have zero conductance. -/
noncomputable def rate {N M : ℕ} (η : ℝ) (c : Cell N M) (d : Fin 4) : ℝ :=
  ![max (ordinate c.2) 0 / spaceStep N, max (-ordinate c.2) 0 / spaceStep N,
    angularRate M η c.2.val, angularRate M η (c.2.val + 1)] d

def neighbor {N M : ℕ} (c : Cell N M) (d : Fin 4) : Option (Cell N M) :=
  ![(previous c.1).map (fun i => (i, c.2)), (next c.1).map (fun i => (i, c.2)),
    (previous c.2).map (fun j => (c.1, j)), (next c.2).map (fun j => (c.1, j))] d

def neighborValue {N M : ℕ} (u : State N M) (c : Cell N M) (d : Fin 4) : ℝ :=
  ((neighbor c d).map u).getD 0

noncomputable def capacity {N M : ℕ} (η : ℝ) (c : Cell N M) : ℝ := ∑ d, rate η c d

noncomputable def diagonal {N M : ℕ} (σ η : ℝ) (c : Cell N M) : ℝ := σ + capacity η c

noncomputable def activeRate {N M : ℕ} (η : ℝ) (c : Cell N M) (d : Fin 4) : ℝ :=
  if (neighbor c d).isSome then rate η c d else 0

noncomputable def margin {N M : ℕ} (σ η : ℝ) (c : Cell N M) : ℝ :=
  diagonal σ η c - ∑ d, activeRate η c d

noncomputable def forcing {N M : ℕ} (η : ℝ) (left right : Fin M → ℝ)
    (source : State N M) (c : Cell N M) : ℝ :=
  source c + (if (neighbor c 0).isNone then rate η c 0 * left c.2 else 0) +
    (if (neighbor c 1).isNone then rate η c 1 * right c.2 else 0)

noncomputable def incoming {N M : ℕ} (η : ℝ) (u : State N M) (c : Cell N M) : ℝ :=
  ∑ d, rate η c d * neighborValue u c d

noncomputable def applySlab {N M : ℕ} (σ η : ℝ) (u : State N M) : State N M :=
  fun c => diagonal σ η c * u c - incoming η u c

noncomputable def sweep {N M : ℕ} (σ η : ℝ) (b u : State N M) : State N M :=
  fun c => (b c + incoming η u c) / diagonal σ η c

def angleDiffusion (μ : ℝ) : ℝ := 1 - μ ^ 2

noncomputable def slabEnergy (f : ℝ → ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ μ in (-1 : ℝ)..1, μ * (f s μ)^2 / 2

noncomputable def slabMass (f : ℝ → ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ μ in (-1 : ℝ)..1, (f s μ)^2

noncomputable def slabDissipation (fμ : ℝ → ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ μ in (-1 : ℝ)..1, angleDiffusion μ * (fμ s μ)^2

/-- A smooth extension of a classical solution on the closed slab. `s`
denotes the propagation coordinate and `μ` the direction cosine. -/
structure ClassicalSlab (σ η : ℝ) (f fs fμ fluxμ : ℝ → ℝ → ℝ) : Prop where
  cont : Continuous (Function.uncurry f)
  cont_s : Continuous (Function.uncurry fs)
  cont_μ : Continuous (Function.uncurry fμ)
  cont_flux : Continuous (Function.uncurry fluxμ)
  streaming : ∀ s μ, HasDerivAt (fun t => f t μ) (fs s μ) s
  angular : ∀ s μ, HasDerivAt (f s) (fμ s μ) μ
  angular_flux : ∀ s μ, HasDerivAt (fun ν => angleDiffusion ν * fμ s ν) (fluxμ s μ) μ
  equation : ∀ s ∈ Icc (0 : ℝ) 1, ∀ μ ∈ Icc (-1 : ℝ) 1,
    μ * fs s μ = η * fluxμ s μ - σ * f s μ

/-- Conservative angular diffusion and sign-appropriate upwind transport in
the closed material slab. Mixed inflow yields a convergent, order-preserving
iteration with residual certificates. The continuous energy identity gives
classical uniqueness, and the grazing direction constrains initial traces. -/
theorem main :
    (∀ (N M : ℕ) (σ η : ℝ), 0 < σ → 0 ≤ η →
      ∀ (left right : Fin M → ℝ) (q : State N M),
        let b := forcing η left right q
        ∃ u : State N M, applySlab σ η u = b ∧
          (∀ v, applySlab σ η v = b → v = u) ∧
          (∀ x : State N M, Tendsto (fun m => (sweep σ η b)^[m] x) atTop (𝓝 u)) ∧
          ((∀ j, 0 ≤ left j) → (∀ j, 0 ≤ right j) → (∀ c, 0 ≤ q c) → ∀ c, 0 ≤ u c) ∧
          (∀ x, ‖x-u‖ ≤ ‖applySlab σ η x-b‖/σ) ∧
          (∀ x R, 0 ≤ R → (∀ c, |applySlab σ η x c - b c| ≤ margin σ η c * R) → ‖x-u‖ ≤ R) ∧
          (∀ x base boundary, 0 ≤ base →
            (∀ c, |applySlab σ η x c - b c| ≤ base + (margin σ η c - σ) * boundary) →
              ‖x-u‖ ≤ max (base/σ) boundary) ∧
          (∀ c : Cell N M, σ ≤ margin σ η c ∧
            margin σ η c = σ + (if (neighbor c 0).isNone then rate η c 0 else 0) +
              (if (neighbor c 1).isNone then rate η c 1 else 0)) ∧
          (∀ c, ordinate c.2 = 0 →
            (σ + angularRate M η c.2.val + angularRate M η (c.2.val+1)) * u c = q c +
              angularRate M η c.2.val * neighborValue u c 2 +
              angularRate M η (c.2.val+1) * neighborValue u c 3)) ∧
    (∀ (σ η : ℝ) (f fs fμ fluxμ : ℝ → ℝ → ℝ), ClassicalSlab σ η f fs fμ fluxμ →
      (∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt (slabEnergy f) (-(η * slabDissipation fμ s + σ * slabMass f s)) s) ∧
      (∀ s r : ℝ, s ∈ Icc (0 : ℝ) 1 → HasDerivAt (fμ s) r 0 → η * r = σ * f s 0)) ∧
    (∀ (σ η : ℝ), 0 < σ → 0 ≤ η → ∀ (f fs fμ fluxμ : ℝ → ℝ → ℝ),
      ClassicalSlab σ η f fs fμ fluxμ →
      (∀ μ ∈ Ioc (0 : ℝ) 1, f 0 μ = 0) → (∀ μ ∈ Ico (-1 : ℝ) 0, f 1 μ = 0) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ μ ∈ Icc (-1 : ℝ) 1, f s μ = 0) ∧
    (∀ (σ η : ℝ), 0 < σ → ∀ c : ℝ, c ≠ 0 →
      ∀ (f fs fμ fluxμ : ℝ → ℝ → ℝ), ClassicalSlab σ η f fs fμ fluxμ →
      (∀ μ ∈ Icc (-1 : ℝ) 1, f 0 μ = c) → False) := by sorry

end OMA.S_mo_139449
