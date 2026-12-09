import Mathlib

/-!
# Can a mesh Laplacian decide surface intersection?

Source: https://mathoverflow.net/questions/456431
Credit: @thomasharvey94

An intrinsic mesh description is unchanged by translation. With embedded vertices,
retained modes and an energy budget for the omitted modes, surface contact has an
exact existential test. All positions are in the same world coordinate system.
-/

namespace OMA.S_mo_456431

noncomputable section

abbrev Point := EuclideanSpace ℝ (Fin 3)
abbrev Row (m : ℕ) := Fin m → ℝ
abbrev Coeff (m : ℕ) := Fin m → Point

def energy {m : ℕ} (C : Coeff m) : ℝ := ∑ i, ‖C i‖ ^ 2
def power {m : ℕ} (a : Row m) : ℝ := ∑ i, a i ^ 2
def shift {m : ℕ} (a : Row m) (C : Coeff m) : Point := ∑ i, a i • C i
def radius {m : ℕ} (E : ℝ) (a : Row m) : ℝ := E * Real.sqrt (power a)

structure Mesh (n m : ℕ) where
  vertex : Fin n → Point
  face : Set (Fin 3 → Fin n)
  /-- Omitted eigenfunctions divided by the square roots of their positive weights. -/
  modes : Fin n → Row m

structure Sample {n m : ℕ} (A : Mesh n m) where
  corners : Fin 3 → Fin n
  isFace : corners ∈ A.face
  weight : Fin 3 → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1

def nominal {n m : ℕ} {A : Mesh n m} (u : Sample A) : Point :=
  ∑ i, u.weight i • A.vertex (u.corners i)

def row {n m : ℕ} {A : Mesh n m} (u : Sample A) : Row m :=
  fun j => ∑ i, u.weight i * A.modes (u.corners i) j

def surface {n m : ℕ} (A : Mesh n m) (C : Coeff m) : Set Point :=
  {p | ∃ u : Sample A, p = nominal u + shift (row u) C}

def canContact {n m p k : ℕ} (A : Mesh n m) (B : Mesh p k) (E F : ℝ) : Prop :=
  ∃ (C : Coeff m) (D : Coeff k), energy C ≤ E ^ 2 ∧ energy D ≤ F ^ 2 ∧
    (surface A C ∩ surface B D).Nonempty

/-- For every nonempty bounded surface one can change contact with a congruent
copy by changing only its position; every pairwise distance stays the same. -/
def intrinsicObstruction : Prop :=
  ∀ (S : Set Point) (K : ℝ), S.Nonempty → (∀ x ∈ S, ‖x‖ ≤ K) →
    ∃ t : Point, (S ∩ S).Nonempty ∧ Disjoint S ((fun x => x + t) '' S) ∧
      ∀ x y : Point, dist (x + t) (y + t) = dist x y

theorem main : intrinsicObstruction ∧
    (∀ (m : ℕ) (a : Row m) (E : ℝ), 0 ≤ E → ∀ d : Point,
      (∃ C : Coeff m, energy C ≤ E ^ 2 ∧ shift a C = d) ↔ ‖d‖ ≤ radius E a) ∧
    (∀ (n m p k : ℕ) (A : Mesh n m) (B : Mesh p k) (E F : ℝ),
      0 ≤ E → 0 ≤ F → (canContact A B E F ↔
      ∃ (u : Sample A) (v : Sample B),
        dist (nominal u) (nominal v) ≤ radius E (row u) + radius F (row v))) := by
  sorry

end
end OMA.S_mo_456431
