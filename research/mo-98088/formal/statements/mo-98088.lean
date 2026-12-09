import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Approximating population-weighted Euclidean Steiner trees

Matteo Mainetti, “Node-Weighted Euclidean Steiner Trees” (27 May 2012),
https://mathoverflow.net/questions/98088.

Distinguish one terminal as root and index the remaining terminals by `Fin n`.
A rooted topology has an edge from its parent to each leaf or branching point.
A branch label selects a free Euclidean coordinate. For a full labelled tree,
use each nonroot terminal exactly once and distinct labels for the branches.
The price of an edge is the square root of the product of the two cut masses.
Zero-length edges allow coincident junctions and terminals.

The first bound certifies a layout-independent lower cost using terminal loads.
The load at the distinguished terminal is minus the sum on the other terminals.
The second bound gives a finite search algorithm. For any family of topologies
and any finite net of a box containing the terminals, one grid layout competes
with every unrestricted Euclidean layout in that family. The additive error
is twice the net radius times the sum of the comparison tree's edge prices.
Taking the family of all labelled full topologies applies this to a global
topology search. The bounds themselves also hold for partial search families.
-/

namespace OMA.S_mo_98088

open scoped InnerProductSpace

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

inductive Tree (n s : ℕ)
  | tip (i : Fin n)
  | fork (j : Fin s) (left right : Tree n s)
  deriving DecidableEq

variable {n s d : ℕ}

/-- Sum of a terminal quantity on the child side of the incoming edge. -/
def total {A : Type*} [Add A] (q : Fin n → A) : Tree n s → A
  | .tip i => q i
  | .fork _ l r => total q l + total q r

noncomputable def price (W : ℝ) (w : Fin n → ℝ) (T : Tree n s) : ℝ :=
  Real.sqrt (total w T * (W - total w T))

noncomputable def cost (W : ℝ) (w : Fin n → ℝ) (p : Fin n → Point d)
    (y : Fin s → Point d) : Tree n s → Point d → ℝ
  | .tip i, a => price W w (.tip i : Tree n s) * dist a (p i)
  | .fork j l r, a => price W w (.fork j l r) * dist a (y j) +
      cost W w p y l (y j) + cost W w p y r (y j)

noncomputable def priceSum (W : ℝ) (w : Fin n → ℝ) : Tree n s → ℝ
  | .tip i => price W w (.tip i : Tree n s)
  | .fork j l r => price W w (.fork j l r) + priceSum W w l + priceSum W w r

def feasible (W : ℝ) (w : Fin n → ℝ) (z : Fin n → Point d) : Tree n s → Prop
  | .tip i => ‖z i‖ ≤ price W w (.tip i : Tree n s)
  | .fork j l r => ‖total z (.fork j l r)‖ ≤ price W w (.fork j l r) ∧
      feasible W w z l ∧ feasible W w z r

def inBox (a b : ℝ) (v : Point d) : Prop := ∀ i, a ≤ v i ∧ v i ≤ b

def labels : Tree n s → List (Fin n)
  | .tip i => [i]
  | .fork _ l r => labels l ++ labels r

def full (T : Tree n s) : Prop := (labels T).Perm (List.ofFn id)

/-- All labelled binary trees up to the indicated height. -/
def trees (n s : ℕ) : ℕ → Finset (Tree n s)
  | 0 => Finset.univ.image Tree.tip
  | h + 1 =>
    Finset.univ.image Tree.tip ∪
      ((Finset.univ : Finset (Fin s)) ×ˢ (trees n s h ×ˢ trees n s h)).image
        (fun q => Tree.fork q.1 q.2.1 q.2.2)

noncomputable def fullTrees (n s : ℕ) : Finset (Tree n s) := by
  classical
  exact (trees n s n).filter full

theorem main : ∀ (n s d : ℕ) (rootWeight : ℝ) (w : Fin n → ℝ)
    (p : Fin n → Point d) (root : Point d),
    let W := rootWeight + ∑ i, w i
    (∀ (T : Tree n s) (z : Fin n → Point d), feasible W w z T →
      ∀ y, total (fun i => ⟪p i, z i⟫_ℝ) T - ⟪root, total z T⟫_ℝ ≤
        cost W w p y T root) ∧
    (∀ (family : Finset (Tree n s)), family.Nonempty →
      ∀ (a b δ : ℝ), a ≤ b → 0 ≤ δ → inBox a b root → (∀ i, inBox a b (p i)) →
      ∀ (grid : Finset (Point d)),
        (∀ v, inBox a b v → ∃ g ∈ grid, dist g v ≤ δ) →
        ∃ T ∈ family, ∃ y : Fin s → Point d, (∀ j, y j ∈ grid) ∧
          ∀ U ∈ family, ∀ u : Fin s → Point d,
            cost W w p y T root ≤ cost W w p u U root + 2 * δ * priceSum W w U) ∧
    (∀ T : Tree n s, T ∈ fullTrees n s ↔ full T) ∧
    (0 ≤ W → (∃ U : Tree n s, full U) →
      ∀ (a b δ : ℝ), a ≤ b → 0 < δ → inBox a b root → (∀ i, inBox a b (p i)) →
      ∃ (grid : Finset (Point d)) (T : Tree n s), T ∈ fullTrees n s ∧
        (∀ v, inBox a b v → ∃ g ∈ grid, dist g v ≤ δ) ∧
        ∃ y : Fin s → Point d, (∀ j, y j ∈ grid) ∧
          ∀ U : Tree n s, full U → ∀ u : Fin s → Point d,
            cost W w p y T root ≤ cost W w p u U root + δ * (2 * (n : ℝ) - 1) * W) := by
  sorry

end OMA.S_mo_98088
