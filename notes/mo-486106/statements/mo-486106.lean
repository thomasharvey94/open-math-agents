import Mathlib

/-!
# Simultaneous left-right orbit of a set of matrices

MathOverflow question by Ben, CC BY-SA 4.0.
Source: https://mathoverflow.net/questions/486106
License: https://creativecommons.org/licenses/by-sa/4.0/
Credit: @thomasharvey94

The source asks for a polynomial-time decision algorithm. We give a reduction
from INDEPENDENT SET with one identity matrix and one matrix unit for each
oriented edge. The matrices X and Y are separate and use ordinary transpose.
The predicate applies to an arbitrary input family; the encoded subfamily
already decides independent set for every requested size at least two.
-/

namespace OMA.S_mo_486106

open Matrix

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def feasible {n : ℕ} (F : Set (Square n)) (r : ℕ) : Prop :=
  ∃ X Y : Matrix (Fin r) (Fin n) ℂ,
    (∀ A ∈ F, ∃ c : ℂ, X*A*Y.transpose = c • (1 : Square r)) ∧
    ∃ A ∈ F, X*A*Y.transpose = 1

def graphFamily {n : ℕ} (G : SimpleGraph (Fin n)) : Set (Square n) :=
  insert 1 {A | ∃ i j, G.Adj i j ∧ A = Matrix.single i j 1}

theorem main : ∀ {n r : ℕ}, 2 ≤ r → r ≤ n → ∀ G : SimpleGraph (Fin n),
    (∀ A ∈ graphFamily G, A ≠ 0) ∧
    (feasible (graphFamily G) r ↔
      ∃ S : Finset (Fin n), S.card = r ∧ G.IsIndepSet (S : Set (Fin n))) := by
  sorry

end OMA.S_mo_486106
