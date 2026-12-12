import SplitWeight
import CubicCore

namespace OMA.S_arxiv_2407_20217.Split
open Finset GeneralChains CutShift
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A weighted representation on exactly the candidate types used in H1. -/
def Model (G : Net V E) (x : E → ℕ) (K : Kernel) (y : PetersenEdge → ℕ) :=
  Cubic K ∧ (∑ i, y i) = (∑ i, x i) ∧
    (∀ k, deletionCoefficient K y k = coeff G x k) ∧
    ((∀ i, 0 < y i) → (∀ i, 0 < x i) ∧ Fintype.card V = 10)

theorem ten (G : Net V E) (x : E → ℕ) (strong : Strong G)
    (nv : Fintype.card V = 10) (ne : Fintype.card E = 15) :
    ∃ K y, Model G x K y := by
  classical
  let v : V ≃ PetersenVertex := Fintype.equivOfCardEq (by rw [nv]; decide)
  let e : E ≃ PetersenEdge := Fintype.equivOfCardEq (by rw [ne]; decide)
  let K : Kernel := fun j => (v (G (e.symm j)).1, v (G (e.symm j)).2)
  let y (j) := x (e.symm j)
  have eq (i) : K (e i) = (v (G i).1,v (G i).2) := by simp [K]
  have weights (i) : y (e i) = x i := by simp [y]
  have test := rename_working G K v e eq
  refine ⟨K,y,⟨?_,?_⟩,Equiv.sum_comp e.symm x,?_,?_⟩
  · intro u
    obtain ⟨w,rfl⟩ := v.surjective u
    have deg := exactly_three strong nv ne w
    have d : 3 = ∑ i, ends (v w) (K i).1 (K i).2 := by
      rw [← Equiv.sum_comp e]
      simpa [degree,ends,eq] using deg.symm
    simpa only [ends,sum_add_distrib,sum_boole,Nat.cast_id] using d.symm
  · intro B small
    have back : (B.map e.symm.toEmbedding).map e.toEmbedding = B := by ext; simp
    have ok := (strong_iff G).mp strong (B.map e.symm.toEmbedding) (by simpa using small)
    have lifted := (test _).mp ok
    rw [back] at lifted
    exact lifted
  · intro k
    have same := weight_transfer G K x y e.toEmbedding weights
      (fun j out => (out (e.symm j) (e.apply_symm_apply _)).elim) test k
    exact same.symm
  · intro pos
    exact ⟨fun i => by rw [← weights]; exact pos _,nv⟩

end OMA.S_arxiv_2407_20217.Split
#print axioms OMA.S_arxiv_2407_20217.Split.ten
