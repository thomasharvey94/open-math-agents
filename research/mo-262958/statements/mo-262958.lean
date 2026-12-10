import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic

/-!
# Destination aggregation for an asymmetric transportation linear program

Source: https://mathoverflow.net/q/262958. Credit: @thomasharvey94.
Classical context: P. Zipkin, "Error Bounds for Aggregated Convex Transportation
Problems", Columbia University working paper, 1980.

Within each destination group, q gives demand shares and p gives the fraction
served by each source. Whole groups may have different total demand. Zero-share
columns permit different group sizes. Costs are arbitrary finite real tariffs.
-/
namespace OMA.S_mo_262958

open scoped BigOperators

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Assignment (m n : ℕ) := Fin n → Vec m
def law {n : ℕ} (q : Vec n) : Prop := (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1

def mass {m n : ℕ} (q : Vec n) (p : Assignment m n) (i : Fin m) : ℝ :=
  ∑ j, q j*p j i

def meanCost {m n : ℕ} (q : Vec n) (c : Assignment m n) (i : Fin m) : ℝ :=
  ∑ j, q j*c j i

def full {m n : ℕ} (q : Vec n) (c p : Assignment m n) : ℝ :=
  ∑ j, q j*(∑ i, p j i*c j i)

def coarse {m n : ℕ} (q : Vec n) (c : Assignment m n) (u : Vec m) : ℝ :=
  ∑ i, u i*meanCost q c i

def total {g : ℕ} (w f : Vec g) : ℝ := ∑ b, w b*f b

def supply {m n g : ℕ} (w : Vec g) (q : Fin g → Vec n)
    (p : Fin g → Assignment m n) (i : Fin m) : ℝ :=
  total w fun b => mass (q b) (p b) i

def planCost {m n g : ℕ} (w : Vec g) (q : Fin g → Vec n)
    (c p : Fin g → Assignment m n) : ℝ :=
  total w fun b => full (q b) (c b) (p b)

theorem main : ∀ m n g : ℕ, ∀ (w : Vec g) (q : Fin g → Vec n)
    (c p : Fin g → Assignment m n), (∀ b, 0 ≤ w b) → (∀ b, law (q b)) →
    (∀ b j, law (p b j)) →
    (∀ b, law (mass (q b) (p b))) ∧
    (∀ b, ∀ u : Vec m, full (q b) (c b) (fun _ => u) = coarse (q b) (c b) u ∧
      mass (q b) (fun _ => u) = u) ∧
    (∀ e : Fin g → Vec n, (∀ b j i, meanCost (q b) (c b) i - c b j i ≤ e b j) →
      total w (fun b => coarse (q b) (c b) (mass (q b) (p b))) -
        planCost w q c p ≤ total w (fun b => ∑ j, q b j*e b j)) ∧
    (∀ (a : Vec m) (v : Fin g → Vec n), (∀ b j i, a i + v b j ≤ c b j i) →
      (∑ i, supply w q p i*a i) + total w (fun b => ∑ j, q b j*v b j) ≤
        planCost w q c p) ∧
    (∀ (e : Fin g → Vec n) (pick : Fin g → Fin n → Fin m),
      (∀ b j, meanCost (q b) (c b) (pick b j) - c b j (pick b j) = e b j) →
      let r : Fin g → Assignment m n := fun b j i => if pick b j = i then 1 else 0
      total w (fun b => coarse (q b) (c b) (mass (q b) (r b))) -
        planCost w q c r = total w (fun b => ∑ j, q b j*e b j)) ∧
    (∀ (a : Vec m) (u : Vec g) (v : Fin g → Vec n),
      (∀ b i, a i + u b ≤ meanCost (q b) (c b) i) →
      (∀ b j i, a i + v b j ≤ c b j i) →
      (∀ b, ∃ i, ∀ j, c b j i = a i + v b j) →
      planCost w q c p = (∑ i, supply w q p i*a i) + total w u →
      ∀ r : Fin g → Assignment m n, (∀ b j, law (r b j)) →
        supply w q r = supply w q p → planCost w q c p ≤ planCost w q c r) ∧
    (∀ H : Fin g → Fin n → Vec n,
      (∀ b j k i, c b k i - c b j i ≤ H b j k) →
      total w (fun b => coarse (q b) (c b) (mass (q b) (p b))) -
        planCost w q c p ≤ total w (fun b => ∑ j, q b j*(∑ k, q b k*H b j k))) := by
  sorry

end OMA.S_mo_262958
