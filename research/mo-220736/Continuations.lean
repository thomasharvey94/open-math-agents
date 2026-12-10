import Mathlib

namespace RoadCounts

variable {E T : Type*} [Fintype E] [DecidableEq E] [Fintype T]

/-- At one occupied road/time cell, each incoming prefix type contributes a
finite number of occurrences, as does each outgoing choice (with end as a choice).
Equal margins admit an exact pairing of all occurrences in both directions. -/
theorem pair_prefix_slots {P Q : Type*} [Fintype P] [Fintype Q]
    (multiplicity : P → ℕ) (destination : Q → ℕ)
    (balanced : ∑ p, multiplicity p = ∑ q, destination q) :
    Nonempty (((p : P) × Fin (multiplicity p)) ≃ ((q : Q) × Fin (destination q))) := by
  exact ⟨Fintype.equivOfCardEq (by simpa using balanced)⟩

abbrev Matrix (E : Type*) := E → E → ℕ

def links (x : Matrix E) := ∑ a, ∑ b, x a b

structure Feasible (left right : E → ℕ) (allow : E → E → Prop) (x : Matrix E) : Prop where
  row : ∀ a, ∑ b, x a b ≤ left a
  col : ∀ b, ∑ a, x a b ≤ right b
  support : ∀ a b, x a b ≠ 0 → allow a b

def coverCost (left right : E → ℕ) (L R : Finset E) :=
  (∑ a, if a ∈ L then left a else 0) + (∑ b, if b ∈ R then right b else 0)

/-- The weight of any compatible vertex cover bounds all integral continuations. -/
theorem cover_bounds_links {left right : E → ℕ} {allow : E → E → Prop} {x : Matrix E}
    (f : Feasible left right allow x) (L R : Finset E)
    (cover : ∀ a b, allow a b → a ∈ L ∨ b ∈ R) : links x ≤ coverCost left right L R := by
  have entry (a b : E) : x a b ≤
      (if a ∈ L then x a b else 0) + (if b ∈ R then x a b else 0) := by
    by_cases h : x a b = 0
    · simp [h]
    rcases cover a b (f.support a b h) with ha | hb
    · simp [ha]
    · simp [hb]
  have row (a : E) : (∑ b, if a ∈ L then x a b else 0) ≤
      (if a ∈ L then left a else 0) := by
    by_cases h : a ∈ L <;> simp [h, f.row]
  have col (b : E) : (∑ a, if b ∈ R then x a b else 0) ≤
      (if b ∈ R then right b else 0) := by
    by_cases h : b ∈ R <;> simp [h, f.col]
  calc
    links x ≤ ∑ a, ∑ b, ((if a ∈ L then x a b else 0) +
        (if b ∈ R then x a b else 0)) :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => entry a b
    _ = (∑ a, ∑ b, if a ∈ L then x a b else 0) +
        (∑ b, ∑ a, if b ∈ R then x a b else 0) := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun a b => if b ∈ R then x a b else 0)]
    _ ≤ coverCost left right L R := add_le_add
      (Finset.sum_le_sum fun a _ => row a) (Finset.sum_le_sum fun b _ => col b)

def newStarts (right : E → ℕ) (x : Matrix E) := ∑ b, (right b - ∑ a, x a b)

omit [DecidableEq E] in
theorem starts_add_links {left right : E → ℕ} {allow : E → E → Prop} {x : Matrix E}
    (f : Feasible left right allow x) : newStarts right x + links x = ∑ b, right b := by
  unfold newStarts links
  rw [Finset.sum_comm (f := x), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => Nat.sub_add_cancel (f.col b)

def starts (first : ℕ) (right : T → E → ℕ) (x : T → Matrix E) :=
  first + ∑ t, newStarts (right t) (x t)

def occupancy (first : ℕ) (right : T → E → ℕ) := first + ∑ t, ∑ b, right t b

omit [DecidableEq E] in
theorem all_starts_add_links (first : ℕ) {left right : T → E → ℕ}
    {allow : T → E → E → Prop} {x : T → Matrix E}
    (f : ∀ t, Feasible (left t) (right t) (allow t) (x t)) :
    starts first right x + ∑ t, links (x t) = occupancy first right := by
  unfold starts occupancy
  rw [Nat.add_assoc, ← Finset.sum_add_distrib]
  exact congrArg (first + ·) (Finset.sum_congr rfl fun t _ => starts_add_links (f t))

/-- A feasible matching and equal-cost cover at each time boundary attain the global
minimum number of observed starts. The starts count includes all first-slice occupancies. -/
theorem certified_minimum (first : ℕ) {left right : T → E → ℕ}
    {allow : T → E → E → Prop} (best : T → Matrix E)
    (fb : ∀ t, Feasible (left t) (right t) (allow t) (best t))
    (L R : T → Finset E) (cover : ∀ t a b, allow t a b → a ∈ L t ∨ b ∈ R t)
    (tight : ∀ t, links (best t) = coverCost (left t) (right t) (L t) (R t)) :
    starts first right best = occupancy first right - ∑ t, links (best t) ∧
    ∀ x, (∀ t, Feasible (left t) (right t) (allow t) (x t)) →
      starts first right best ≤ starts first right x := by
  have hb := all_starts_add_links first fb
  constructor
  · omega
  · intro x fx
    have hx := all_starts_add_links first fx
    have hle : (∑ t, links (x t)) ≤ ∑ t, links (best t) := by
      apply Finset.sum_le_sum
      intro t _
      rw [tight]
      exact cover_bounds_links (fx t) (L t) (R t) (cover t)
    omega

end RoadCounts
