import Mathlib

/-!
# A bracketed finite-volume solve for advected enthalpy

Source: https://mathoverflow.net/questions/155580
Credit: @thomasharvey94

For positive `λ(T)` and divergence-free fixed mass flux, divide the
source equation by `λ(T)` and use the increasing primitive with derivative
`h'(T) / λ(T)`. The finite-volume scheme uses two-point diffusion and
upwinding for that primitive. An anchored positive diffusion graph is the
usual connected grid with a Dirichlet boundary face in each component.
-/

open Filter
open scoped BigOperators Topology

namespace OMA.S_mo_155580

abbrev Field (ι : Type*) := ι → ℝ
abbrev Faces (ι : Type*) := ι → ι → ℝ

/-- Any nonempty cut meets a positive Dirichlet anchor or diffusion edge. -/
def Anchored {ι : Type*} [Fintype ι] (D : Faces ι) (g : Field ι) : Prop :=
  ∀ S : Finset ι, S.Nonempty →
    (∃ i ∈ S, 0 < g i) ∨ ∃ i ∈ S, ∃ j ∉ S, 0 < D i j

structure Valid {ι : Type*} [Fintype ι] (D A : Faces ι) (g b : Field ι) : Prop where
  diffusion_nonneg : ∀ i j, 0 ≤ D i j
  diffusion_symm : ∀ i j, D i j = D j i
  transport_nonneg : ∀ i j, 0 ≤ A i j
  dirichlet_nonneg : ∀ i, 0 ≤ g i
  outflow_nonneg : ∀ i, 0 ≤ b i
  anchored : Anchored D g

noncomputable def diagonal {ι : Type*} [Fintype ι] (D A : Faces ι) (g b : Field ι)
    (H : ℝ → ℝ) (i : ι) (s : ℝ) : ℝ :=
  (g i + ∑ j, D i j)*s + (b i + ∑ j, A i j)*H s

noncomputable def incoming {ι : Type*} [Fintype ι] (D A : Faces ι) (H : ℝ → ℝ)
    (q T : Field ι) (i : ι) : ℝ := q i + ∑ j, (D i j*T j + A j i*H (T j))

noncomputable def residual {ι : Type*} [Fintype ι] (D A : Faces ι) (g b : Field ι)
    (H : ℝ → ℝ) (q T : Field ι) : Field ι :=
  fun i => diagonal D A g b H i (T i) - incoming D A H q T i

def IsStep {ι : Type*} [Fintype ι] (D A : Faces ι) (g b : Field ι)
    (H : ℝ → ℝ) (q : Field ι) (update : Field ι → Field ι) : Prop :=
  ∀ T i, diagonal D A g b H i (update T i) = incoming D A H q T i

theorem main :
    ∀ {ι : Type*} [Fintype ι] (D A : Faces ι) (g b : Field ι)
      (H : ℝ → ℝ) (q : Field ι),
      Valid D A g b → Continuous H → Monotone H →
      (∀ X Y, residual D A g b H q X ≤ residual D A g b H q Y → X ≤ Y) ∧
      ∃ update : Field ι → Field ι,
        IsStep D A g b H q update ∧ Monotone update ∧
        ∀ L U : Field ι, residual D A g b H q L ≤ 0 → 0 ≤ residual D A g b H q U →
          ∃ T : Field ι, residual D A g b H q T = 0 ∧
            (∀ Y, residual D A g b H q Y = 0 → Y = T) ∧
            (∀ k : ℕ, (update^[k]) L ≤ T ∧ T ≤ (update^[k]) U) ∧
            Tendsto (fun k : ℕ => (update^[k]) L) atTop (𝓝 T) ∧
            Tendsto (fun k : ℕ => (update^[k]) U) atTop (𝓝 T) := by
  sorry

end OMA.S_mo_155580
