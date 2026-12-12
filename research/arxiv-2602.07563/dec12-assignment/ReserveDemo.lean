import ReserveStaff

/-! Exact response thresholds for the fictional response-times.json.
Job order: pump, meter, filter, panel. Worker order: Alex to Fran. -/
namespace ReserveStaff.Demo
open Finset

def times : Fin 4 → Fin 6 → Option ℕ :=
  ![![some 12, some 18, some 28, some 35, none, none],
    ![some 14, some 16, some 19, none, some 32, none],
    ![none, none, some 10, some 17, some 23, some 38],
    ![none, some 29, none, some 11, some 13, some 26]]

def onTime (minutes : ℕ) (j : Fin 4) : Finset (Fin 6) :=
  univ.filter fun w => (times j w).any (· ≤ minutes)

def enough (minutes q : ℕ) : Bool :=
  decide (∀ s ∈ (univ : Finset (Fin 4)).powerset,
    s = ∅ ∨ s.card + q ≤ (s.biUnion (onTime minutes)).card)

theorem enough_iff (minutes q : ℕ) : enough minutes q ↔ Robust (onTime minutes) q := by
  rw [robust_iff]
  simp only [enough, mem_powerset, subset_univ, true_implies,
    decide_eq_true_eq]
  constructor
  · intro ok s hs
    exact (ok s).resolve_left hs.ne_empty
  · intro ok s
    rcases s.eq_empty_or_nonempty with h|h
    · exact .inl h
    · exact .inr (ok s h)

theorem mono {x y q : ℕ} (le : x ≤ y) (ok : Robust (onTime x) q) :
    Robust (onTime y) q := by
  intro off bad
  obtain ⟨f,inj,elig⟩ := ok off bad
  refine ⟨f,inj,fun j => ?_⟩
  obtain ⟨h,ne⟩ := mem_sdiff.mp (elig j)
  refine mem_sdiff.mpr ⟨?_,ne⟩
  simp only [onTime,mem_filter,mem_univ,true_and] at h ⊢
  cases e : times j (f j) with
  | none => simp [e] at h
  | some t =>
    simp [e] at h
    simpa using h.trans le

theorem threshold (b q : ℕ) (lo : enough (b-1) q = false) (hi : enough b q = true) (m : ℕ) :
    Robust (onTime m) q ↔ b ≤ m := by
  constructor
  · intro h
    by_contra! small
    have e := (enough_iff (b-1) q).mpr (mono (by omega) h)
    simp [lo] at e
  · intro h
    exact mono h ((enough_iff _ _).mp hi)

theorem everyone (m : ℕ) : Robust (onTime m) 0 ↔ 16 ≤ m :=
  threshold 16 0 (by decide +kernel) (by decide +kernel) m

theorem one (m : ℕ) : Robust (onTime m) 1 ↔ 19 ≤ m :=
  threshold 19 1 (by decide +kernel) (by decide +kernel) m

theorem two (m : ℕ) : Robust (onTime m) 2 ↔ 32 ≤ m :=
  threshold 32 2 (by decide +kernel) (by decide +kernel) m

theorem impossible {q : ℕ} (large : 3 ≤ q) (m : ℕ) : ¬ Robust (onTime m) q := by
  intro h
  have hc := (robust_iff _ _).mp h univ univ_nonempty
  have hbound := (card_le_univ (univ.biUnion (onTime m)))
  simp only [card_univ, Fintype.card_fin] at hc hbound
  omega

end ReserveStaff.Demo
#print axioms ReserveStaff.Demo.everyone
#print axioms ReserveStaff.Demo.one
#print axioms ReserveStaff.Demo.two
#print axioms ReserveStaff.Demo.impossible
