import RiskDemoBase

namespace OMA.S_arxiv_2407_20217.Risk.Demo
open Finset Network

/-- On the four-site example it suffices to exhibit paths of length at most
two from a chosen central site. -/
def step (T : Finset (Fin 6)) (a b : Fin 4) : Prop :=
  a = b ∨ ∃ i ∈ T, Endpoints (links i) a b

def rooted (T : Finset (Fin 6)) (root : Fin 4) : Prop :=
  ∀ v, ∃ w, step T root w ∧ step T w v

theorem connected {T : Finset (Fin 6)} (root : Fin 4) (ok : rooted T root) :
    ConnectedWith links T := by
  have edge {a b : Fin 4} (s : step T a b) : Path links T a b := by
    rcases s with rfl|e
    · exact .refl
    · exact Relation.ReflTransGen.single e
  have reach (v : Fin 4) : Path links T root v := by
    obtain ⟨w,x,y⟩ := ok v
    exact (edge x).trans (edge y)
  exact fun x y => (backwards (reach x)).trans (reach y)

/-- A nonempty proper part with no surviving link across its boundary
certifies disconnection. -/
theorem cut {A : Finset (Fin 6)} {S : Scenario 8} (part : Finset (Fin 4))
    (proper : part.Nonempty ∧ part ≠ univ)
    (closed : ∀ i ∈ up A hits S, (links i).1 ∈ part ↔ (links i).2 ∈ part) :
    outage links A hits S := by
  intro all
  obtain ⟨a,ha⟩ := proper.1
  apply proper.2
  apply eq_univ_of_forall
  intro b
  have path := all a b
  induction path with
  | refl => exact ha
  | tail _ step ih =>
    obtain ⟨i,hi,eq|eq⟩ := step
    · have cross := closed i hi
      rw [eq] at cross
      exact cross.mp ih
    · have cross := closed i hi
      rw [eq] at cross
      exact cross.mpr ih

/-- Every cheaper scenario than a unit cover is contained in the set of
events with zero price. Check only the largest such scenario. -/
theorem plan {A : Finset (Fin 6)} (P : Scenario 8) {k : ℕ} (E : Fin k → Scenario 8)
    (M : Fin k → ℕ) (target : ℕ)
    (safe : ConnectedWith links (up A hits Pᶜ))
    (adverse : ∀ j, outage links A hits (E j))
    (usage : ∀ i, (∑ j, if i ∈ E j then M j else 0) ≤ units i)
    (total : (∑ j, M j) = target) (small : target ≤ 10000)
    (value : (∑ i, if i ∈ P then units i else 0) = target) :
    IsGreatest {x : ℝ | ∃ p, Law p caps ∧ loss (outage links A hits) p = x}
      (target / (10000 : ℝ)) := by
  obtain ⟨hc,hw,matchCost,result⟩ := certificate P E M target
    (fun _ sub bad => persists (Subset.refl A) sub bad safe) adverse usage total small value
  rw [← result]
  exact worst hc hw matchCost

end OMA.S_arxiv_2407_20217.Risk.Demo
