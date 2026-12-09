import Mathlib

/-!
# Explicit higher-order Poincaré constants

Source: https://mathoverflow.net/questions/206512
Credit: @thomasharvey94

This states a computable bound for the strongly Lipschitz domains in the source.
The constant uses rectangular boundary charts and a tree in the overlap graph.
The normalization by the source's diameter bound is given by dividing the
first-order constant by that bound before raising it to the required power.
-/

open Set MeasureTheory Bornology
open scoped ENNReal NNReal

namespace OMA.S_mo_206512

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))
abbrev Base (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Index (d : ℕ) := Fin (d+1) → ℕ

def horizontal {d : ℕ} (x : Space d) : Base d :=
  WithLp.toLp 2 (fun i => x i.castSucc)

def vertical {d : ℕ} (x : Space d) : ℝ := x (Fin.last d)

def box {d : ℕ} (lower upper : Space d) : Set (Space d) :=
  {x | ∀ i, lower i < x i ∧ x i < upper i}

/-- The graph condition is expressed in orthonormal coordinates. -/
def LipschitzBoundary {d : ℕ} (G : Set (Space d)) : Prop :=
  ∀ x ∈ frontier G, ∃ r h : ℝ, 0 < r ∧ 0 < h ∧
    ∃ shift : Base d → ℝ, shift 0 = 0 ∧
    ∃ L : ℝ≥0, LipschitzWith L shift ∧
    ∃ rotate : Space d ≃ₗᵢ[ℝ] Space d,
      ∀ y : Space d, ‖horizontal y‖ < r → |vertical y| < h →
        (rotate y+x ∈ G ↔ shift (horizontal y) < vertical y)

structure Chart (d : ℕ) where
  lower : Space d
  upper : Space d
  nonempty : ∀ i, lower i < upper i
  center : Space d
  rotate : Space d ≃ₗᵢ[ℝ] Space d
  shift : Base d → ℝ
  slope : ℝ≥0
  lipschitz : LipschitzWith slope shift

noncomputable def Chart.map {d : ℕ} (A : Chart d) (x : Space d) : Space d :=
  A.rotate (WithLp.toLp 2 (Fin.snoc (fun i => x i.castSucc)
    (vertical x + A.shift (horizontal x)))) + A.center

def Chart.patch {d : ℕ} (A : Chart d) : Set (Space d) :=
  A.map '' box A.lower A.upper

noncomputable def Chart.localBound {d : ℕ} (A : Chart d) : ℝ :=
  Real.sqrt (d+1) * (1+A.slope) * ∑ i, (A.upper i-A.lower i)

noncomputable def Chart.mass {d : ℕ} (A : Chart d) : ℝ :=
  ∏ i, (A.upper i-A.lower i)

noncomputable def overlap {d : ℕ} (A B : Chart d) : ℝ :=
  volume.real (A.patch ∩ B.patch)

structure Cover {d : ℕ} (G : Set (Space d)) (N : ℕ) where
  chart : Fin N → Chart d
  union_eq : (⋃ i, (chart i).patch) = G
  root : Fin N
  parent : Fin N → Fin N
  overlapLower : Fin N → ℝ
  root_fixed : parent root = root
  reaches_root : ∀ i, (parent^[N]) i = root
  edge_pos : ∀ i, i ≠ root → 0 < overlapLower i
  edge_lower : ∀ i, i ≠ root → overlapLower i ≤ overlap (chart i) (chart (parent i))

noncomputable def invExponent (p : ℝ≥0∞) : ℝ := p.toReal⁻¹

noncomputable def Cover.pathCost {d N : ℕ} {G : Set (Space d)}
    (C : Cover G N) (p : ℝ≥0∞) (i : Fin N) : ℝ :=
  ∑ k ∈ Finset.range N,
    let j := (C.parent^[k]) i
    if j = C.root then 0 else
      ((C.chart j).localBound + (C.chart (C.parent j)).localBound) /
        (C.overlapLower j) ^ invExponent p

noncomputable def Cover.patchCost {d N : ℕ} {G : Set (Space d)}
    (C : Cover G N) (p : ℝ≥0∞) (i : Fin N) : ℝ :=
  (C.chart i).localBound + (C.chart i).mass ^ invExponent p * C.pathCost p i

noncomputable def Cover.bound {d N : ℕ} {G : Set (Space d)}
    (C : Cover G N) (p : ℝ≥0∞) : ℝ :=
  if p = ∞ then 2 * (Finset.univ.sup' ⟨C.root, Finset.mem_univ _⟩ (C.patchCost p))
  else 2 * (∑ i, C.patchCost p i ^ p.toReal) ^ invExponent p

def degree {d : ℕ} (α : Index d) : ℕ := ∑ i, α i

def indices (d k : ℕ) : Finset (Fin (d+1) → Fin (k+1)) :=
  Finset.univ.filter fun α => (∑ i, (α i).val) = k

def IsWeakPartial {d : ℕ} (G : Set (Space d)) (i : Fin (d+1))
    (u v : Space d → ℝ) : Prop :=
  ∀ φ : Space d → ℝ, (∀ k : ℕ, ContDiff ℝ k φ) → HasCompactSupport φ → tsupport φ ⊆ G →
    (∫ x in G, u x * fderiv ℝ φ x (WithLp.toLp 2 (Pi.single i 1))) =
       -(∫ x in G, v x * φ x)

structure MeanZeroDerivatives {d : ℕ} (G : Set (Space d)) (p : ℝ≥0∞) (m : ℕ)
    (D : Index d → Space d → ℝ) : Prop where
  lp : ∀ α, degree α ≤ m → MemLp (D α) p (volume.restrict G)
  derivative : ∀ α, degree α < m → ∀ i,
    IsWeakPartial G i (D α) (D (α + Pi.single i 1))
  mean_zero : ∀ α, degree α < m → (∫ x in G, D α x) = 0

noncomputable def seminorm {d : ℕ} (G : Set (Space d)) (p : ℝ≥0∞) (k : ℕ)
    (D : Index d → Space d → ℝ) : ℝ≥0∞ :=
  let localNorm := fun α : Fin (d+1) → Fin (k+1) =>
    eLpNorm (D fun i => (α i).val) p (volume.restrict G)
  if p = ∞ then (indices d k).sup localNorm
  else (∑ α ∈ indices d k, localNorm α ^ p.toReal) ^ invExponent p

theorem main : ∀ (d : ℕ) (G : Set (Space d)),
    IsBounded G → IsOpen G → IsConnected G → LipschitzBoundary G →
    (∃ N, Nonempty (Cover G N)) ∧
    (∀ (N : ℕ) (C : Cover G N) (p : ℝ≥0∞) (m j : ℕ),
      1 ≤ p → j ≤ m → ∀ D : Index d → Space d → ℝ,
        MeanZeroDerivatives G p m D →
        seminorm G p j D ≤
          ENNReal.ofReal (((d+1 : ℕ) : ℝ) ^ invExponent p * C.bound p) ^ (m-j) *
            seminorm G p m D) := by
  sorry

end OMA.S_mo_206512
