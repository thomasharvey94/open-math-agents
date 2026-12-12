import Conflicts

/-!
Ordered surveys need only a linear number of cuts.
A witness for one cut establishes that the threshold may be reached.
Disjoint conflicts for all cuts establish the opposite direction.
-/

namespace Transect.Survey
open scoped Classical
variable {n : ℕ} (q : Survey (Fin n))

def Sequential : Prop := ∀ i j, i ≤ j → q.d j i ≤ 0

def initial (k : Fin (n+1)) : Set (Fin n) := {i | i.val < k.val}

theorem initial_of_ordered (h : q.Sequential) {left : Set (Fin n)} (hl : q.Ordered left) :
    ∃ k : Fin (n+1), left = initial k := by
  let S := Finset.univ.filter (fun i => i ∈ left)
  have mem (i : Fin n) : i ∈ S ↔ i ∈ left := by simp [S]
  by_cases hS : S.Nonempty
  · let j := S.max' hS
    have hj : j ∈ left := (mem j).mp (S.max'_mem hS)
    refine ⟨j.succ, Set.ext fun i => ?_⟩
    change i ∈ left ↔ i.val < j.val + 1
    constructor
    · intro hi
      have hle : i ≤ j := S.le_max' i ((mem i).mpr hi)
      exact Nat.lt_succ_of_le hle
    · intro hi
      exact hl i j (h i j (Nat.le_of_lt_succ hi)) hj
  · refine ⟨0, Set.ext fun i => ?_⟩
    change i ∈ left ↔ i.val < 0
    exact ⟨fun hi => (hS ⟨i, (mem i).mpr hi⟩).elim, fun hi => (Nat.not_lt_zero i.val hi).elim⟩

theorem sequential_iff (h : q.Sequential) (allowed : Finset (Fin n) → Prop) (H : ℝ) :
    (∃ bad, allowed bad ∧ q.Possible bad H) ↔
    ∃ k : Fin (n+1), ∃ bad, allowed bad ∧ q.Covers bad (initial k) H := by
  constructor
  · intro hp
    obtain ⟨left, ho, hb⟩ := (q.possible_iff_cover allowed H).mp hp
    obtain ⟨k, rfl⟩ := q.initial_of_ordered h ho
    exact ⟨k, hb⟩
  · rintro ⟨k, bad, hb, hc⟩
    exact ⟨bad, hb, q.possible_of_cover hc⟩

/-- One conflict more than the fault budget, at every possible cut,
excludes any compatible field attaining H anywhere on the route. -/
theorem exclude (h : q.Sequential) {faults : ℕ} {H : ℝ}
    (e : Fin (n+1) → Fin (faults+1) → Fin n × Fin n)
    (he : ∀ k, q.DisjointConflicts (initial k) H (e k)) :
    ∀ bad : Finset (Fin n), bad.card ≤ faults → ¬q.Possible bad H := by
  intro bad hbad hp
  obtain ⟨k, b, hb, hc⟩ := (q.sequential_iff h (fun b => b.card ≤ faults) H).mp
    ⟨bad, hbad, hp⟩
  have hn := q.card_le_of_disjoint (he k) hc
  exact Nat.not_succ_le_self faults (hn.trans hb)

#print axioms sequential_iff
#print axioms exclude

end Transect.Survey
