import Mathlib

/-!
Fast application of a sparse stochastic resolvent
Source: https://mathoverflow.net/questions/102017
Credit: @thomasharvey94

Columns of M are probability vectors. D is its diagonal and R=M-D. The
reachability hypothesis means every starting vertex has an off-diagonal path
to a vertex whose diagonal is positive. Without eventual absorption the inverse
in the question may fail to exist. Applying R to a vector uses only its
positive entries, and visits is an explicit finite sum with no inversion.
-/

open Matrix Finset Filter
open scoped BigOperators Topology

namespace OMA.S_mo_102017

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Vec (n : ℕ) := Fin n → ℝ

noncomputable def mass {n : ℕ} (v : Vec n) : ℝ := ∑ i, v i
noncomputable def l1 {n : ℕ} (v : Vec n) : ℝ := ∑ i, |v i|
noncomputable def colMass {n : ℕ} (R : Mat n) (j : Fin n) : ℝ := ∑ i, R i j
noncomputable def visits {n : ℕ} (R : Mat n) (x : Vec n) (m : ℕ) : Vec n :=
  ∑ k ∈ Finset.range m, R ^ k *ᵥ x

/-- Every state can follow positive-weight off-diagonal edges to a state
with positive diagonal absorption. A positive entry of `R^k` witnesses the path. -/
def ReachesAbsorption {n : ℕ} (d : Vec n) (R : Mat n) : Prop :=
  ∀ j, ∃ (k : ℕ) (i : Fin n), 0 < d i * (R ^ k) i j

/-- A column-stochastic input matrix admits an inverse-free, certifiably accurate
sparse solve whenever each vertex can reach positive diagonal absorption. -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ M : Mat n,
    (∀ i j, 0 ≤ M i j) → (∀ j, colMass M j = 1) →
    let d : Vec n := fun i => M i i
    let D := Matrix.diagonal d
    let R := M - D
    let K := D * (1 - R)⁻¹
    ReachesAbsorption d R →
      (1 - R).det ≠ 0 ∧ (∀ i j, 0 ≤ K i j) ∧ (∀ j, colMass K j = 1) ∧
      (∀ x z : Vec n,
        let res := x - (1 - R) *ᵥ z
        l1 (K *ᵥ x - D *ᵥ z) ≤ l1 res ∧
          ((∀ i, 0 ≤ res i) → l1 (K *ᵥ x - D *ᵥ z) = mass res)) ∧
      ∃ (L : ℕ) (ρ : ℝ), 0 < L ∧ 0 ≤ ρ ∧ ρ < 1 ∧
        ∀ (x : Vec n) (m : ℕ),
          l1 (K *ᵥ x - D *ᵥ visits R x (L * m)) ≤ ρ ^ m * l1 x := by sorry

end OMA.S_mo_102017
