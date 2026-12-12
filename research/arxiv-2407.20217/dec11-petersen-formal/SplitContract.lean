import SplitStep
import CutBoundary

namespace OMA.S_arxiv_2407_20217.Split
open Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Net V E} {v : V} {a b : E}

def inc (E : Type) : E ↪ Option E := ⟨some,fun _ _ h => Option.some.inj h⟩

def back (v : V) : Option V → V
  | none => v
  | some x => x

omit [Fintype V] in
theorem collapse (safe : Safe G v a b) (i : E) :
    Prod.map (back v) (back v) (splitNet G v a b (some i)) = G i := by
  by_cases chosen : i=a ∨ i=b
  · have touch : Touch G v i := by
      rcases chosen with rfl|rfl
      · exact safe.left
      · exact safe.right
    by_cases left : (G i).1 = v
    · simp [splitNet,chosen,shift,left,back]
      rw [← left]
    · simp [splitNet,chosen,shift,left,back]
      rw [← touch.resolve_left left]
  · simp [splitNet,chosen,back]

/-- With the auxiliary edge intact, contracting it recovers the old
network for every physical failure pattern. -/
theorem contract (safe : Safe G v a b) (D : Finset E) :
    Working G D ↔ Working (splitNet G v a b) (D.map (inc E)) := by
  classical
  rw [working_iff,working_iff]
  have live (i) : some i ∈ D.map (inc E) ↔ i ∈ D := by
    change inc E i ∈ D.map (inc E) ↔ _
    simp
  have fst (i) : back v (splitNet G v a b (some i)).1 = (G i).1 :=
    congrArg Prod.fst (collapse safe i)
  have snd (i) : back v (splitNet G v a b (some i)).2 = (G i).2 :=
    congrArg Prod.snd (collapse safe i)
  constructor
  · intro test S closed x y
    have both : some v ∈ S ↔ none ∈ S := closed none (by simp [inc])
    have mem (z : Option V) : back v z ∈ trace S ↔ z ∈ S := by
      cases z with
      | none => exact trace_mem.trans both
      | some i => exact trace_mem
    have ok : Closed G D (trace S) := by
      intro i hi
      rw [← fst i,← snd i,mem,mem]
      exact closed _ (mt (live i).mp hi)
    exact (mem x).symm.trans ((test _ ok _ _).trans (mem y))
  · intro test S closed x y
    let T := univ.filter (fun z => back v z ∈ S)
    have good : Closed (splitNet G v a b) (D.map (inc E)) T := by
      rintro (_|i) hi
      · simp only [T,splitNet,mem_filter,mem_univ,true_and]
        exact Iff.rfl
      · simpa only [T,mem_filter,mem_univ,true_and,fst,snd] using closed i (mt (live i).mpr hi)
    have h := test T good (some x) (some y)
    simp only [T,mem_filter,mem_univ,true_and] at h
    exact h

end OMA.S_arxiv_2407_20217.Split
#print axioms OMA.S_arxiv_2407_20217.Split.contract
