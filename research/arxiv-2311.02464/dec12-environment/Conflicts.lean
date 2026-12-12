import Transect

/-!
A cut test in terms of conflicting measurements.
Each loop is a reading that would have to be faulty on its own.
Each other edge is a left/right pair that cannot both be valid.
-/

namespace Transect.Survey
open scoped Classical
variable {I : Type*} (q : Survey I)

/-- In a cut, each genuine left reading must fit before the peak,
each right reading must fit after it, and each opposite pair must fit
in the maximum allowed distance between the two readings. -/
def Fits (bad : Finset I) (left : Set I) (H : ℝ) : Prop :=
  (∀ i, q.Good bad i → i ∈ left → H ≤ q.cap i + q.K * (q.length + q.d i q.origin)) ∧
  (∀ j, q.Good bad j → j ∉ left → H ≤ q.cap j + q.K * q.d q.origin j) ∧
  ∀ i j, q.Good bad i → q.Good bad j → i ∈ left → j ∉ left →
    2 * H ≤ q.cap i + q.cap j + q.K * q.d i j

theorem checks_iff_fits (bad : Finset I) (left : Set I) (H : ℝ) :
    q.Checks bad left H ↔ q.Fits bad left H := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i hi hil
      have hr : ¬ q.Good bad q.origin := fun z => z.1 rfl
      have hh := h i q.origin
      simp [A, B, hi, hi.1, hil, hr] at hh
      linarith
    · intro j hj hjr
      have hh := h q.origin j
      simp [A, B, hj, hjr] at hh
      linarith
    · intro i j hi hj hil hjr
      have hh := h i j
      simp [A, B, hi, hi.1, hj, hil, hjr] at hh
      linarith
  · rintro ⟨hl, hr, hb⟩ i j
    have hK := q.Kpos.le
    have hL := mul_nonneg hK q.length_nonneg
    have h₁ := mul_le_mul_of_nonneg_left (q.triangle i j q.origin) hK
    have h₂ := mul_le_mul_of_nonneg_left (q.triangle q.origin i j) hK
    have h₃ := mul_le_mul_of_nonneg_left (q.lower j) hK
    have h₄ := mul_le_mul_of_nonneg_left (q.upper i) hK
    have h₅ := mul_le_mul_of_nonneg_left (q.triangle q.origin j q.origin) hK
    rw [q.diag] at h₅
    unfold A B
    by_cases hil : q.Good bad i ∧ i ∈ left
    · rw [if_neg hil.1.1, if_pos hil]
      split
      · next hjr => linarith [hb i j hil.1 hjr.1 hil.2 hjr.2]
      · linarith [hl i hil.1 hil.2]
    · rw [if_neg hil]
      by_cases hi : i = q.origin
      · subst i
        rw [if_pos rfl]
        split
        · next hjr => linarith [hr j hjr.1 hjr.2]
        · linarith
      · rw [if_neg hi]
        split
        · next hjr => linarith [hr j hjr.1 hjr.2]
        · linarith

/-- An edge means that at least one of these two readings must be discarded.
A singleton obstruction is encoded by an edge from an index to itself. -/
def Conflict (left : Set I) (H : ℝ) (i j : I) : Prop :=
  i ≠ q.origin ∧ j ≠ q.origin ∧
  ((i = j ∧ ((i ∈ left ∧ q.cap i + q.K * (q.length + q.d i q.origin) < H) ∨
             (i ∉ left ∧ q.cap i + q.K * q.d q.origin i < H))) ∨
   (i ∈ left ∧ j ∉ left ∧ q.cap i + q.cap j + q.K * q.d i j < 2 * H))

def Covers (bad : Finset I) (left : Set I) (H : ℝ) : Prop :=
  ∀ i j, q.Conflict left H i j → i ∈ bad ∨ j ∈ bad

theorem fits_iff_cover (bad : Finset I) (left : Set I) (H : ℝ) :
    q.Fits bad left H ↔ q.Covers bad left H := by
  constructor
  · rintro ⟨hl, hr, hb⟩ i j ⟨hi, hj, edge⟩
    by_cases h₁ : i ∈ bad
    · exact Or.inl h₁
    by_cases h₂ : j ∈ bad
    · exact Or.inr h₂
    have gi : q.Good bad i := ⟨hi, h₁⟩
    have gj : q.Good bad j := ⟨hj, h₂⟩
    exfalso
    rcases edge with ⟨_, (⟨hil, h⟩ | ⟨hir, h⟩)⟩ | ⟨hil, hjr, h⟩
    · exact (not_lt.mpr (hl i gi hil)) h
    · exact (not_lt.mpr (hr i gi hir)) h
    · exact (not_lt.mpr (hb i j gi gj hil hjr)) h
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i hi hil
      by_contra! hh
      exact (h i i ⟨hi.1, hi.1, Or.inl ⟨rfl, Or.inl ⟨hil, hh⟩⟩⟩).elim hi.2 hi.2
    · intro j hj hjr
      by_contra! hh
      exact (h j j ⟨hj.1, hj.1, Or.inl ⟨rfl, Or.inr ⟨hjr, hh⟩⟩⟩).elim hj.2 hj.2
    · intro i j hi hj hil hjr
      by_contra! hh
      exact (h i j ⟨hi.1, hj.1, Or.inr ⟨hil, hjr, hh⟩⟩).elim hi.2 hj.2

variable [Fintype I]

theorem possible_of_cover {bad : Finset I} {left : Set I} {H : ℝ}
    (h : q.Covers bad left H) : q.Possible bad H := by
  have hch := (q.checks_iff_fits bad left H).mpr ((q.fits_iff_cover bad left H).mpr h)
  obtain ⟨p, x, hp, hx, ha, hb⟩ := (q.localize bad left H).mp hch
  refine ⟨p, x, q.tent x H, hp, hx, q.tent_regular x H, ?_, ?_⟩
  · intro i hi
    exact max_le (q.cap_nonneg i) (q.cone_le ha hb i hi)
  · simp [tent]

/-- Allow any prescribed family of failures, including correlated failures. -/
theorem possible_iff_cover (allowed : Finset I → Prop) (H : ℝ) :
    (∃ bad, allowed bad ∧ q.Possible bad H) ↔
    ∃ left, q.Ordered left ∧ ∃ bad, allowed bad ∧ q.Covers bad left H := by
  constructor
  · rintro ⟨bad, ok, h⟩
    obtain ⟨left, ho, hc⟩ := (q.possible_iff bad H).mp h
    exact ⟨left, ho, bad, ok, (q.fits_iff_cover bad left H).mp
      ((q.checks_iff_fits bad left H).mp hc)⟩
  · rintro ⟨left, _, bad, ok, hc⟩
    exact ⟨bad, ok, q.possible_of_cover hc⟩

/-- A list of disjoint conflicts is a verifiable lower bound on the number of faults. -/
def DisjointConflicts (left : Set I) (H : ℝ) {n : ℕ} (e : Fin n → I × I) : Prop :=
  (∀ k, q.Conflict left H (e k).1 (e k).2) ∧
  ∀ a b, a ≠ b → (e a).1 ≠ (e b).1 ∧ (e a).1 ≠ (e b).2 ∧
    (e a).2 ≠ (e b).1 ∧ (e a).2 ≠ (e b).2

omit [Fintype I] in
theorem card_le_of_disjoint {left : Set I} {H : ℝ} {bad : Finset I} {n : ℕ}
    {e : Fin n → I × I} (he : q.DisjointConflicts left H e) (hc : q.Covers bad left H) :
    n ≤ bad.card := by
  have choose_hit (a : Fin n) : ∃ k : ↥bad, k.val = (e a).1 ∨ k.val = (e a).2 := by
    rcases hc _ _ (he.1 a) with h | h
    · exact ⟨⟨_, h⟩, Or.inl rfl⟩
    · exact ⟨⟨_, h⟩, Or.inr rfl⟩
  choose hit hhit using choose_hit
  have inj : Function.Injective hit := by
    intro a b hab
    by_contra hne
    obtain ⟨h₁,h₂,h₃,h₄⟩ := he.2 a b hne
    have eq : (hit a).val = (hit b).val := congrArg Subtype.val hab
    rcases hhit a with ha | ha <;> rcases hhit b with hb | hb <;>
      rw [ha, hb] at eq <;> contradiction
  simpa using Fintype.card_le_of_injective hit inj

#print axioms possible_iff_cover
#print axioms card_le_of_disjoint

end Transect.Survey
