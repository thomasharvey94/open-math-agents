import CubicCore
import CutBoundary

namespace OMA.S_arxiv_2407_20217.Girth
open Finset GeneralChains CutShift Split

variable {K : Kernel} {a b : PetersenVertex}

def Adj (K : Kernel) (a b : PetersenVertex) : Prop := ∃ i, Endpoints (K i) a b

theorem Adj.symm (h : Adj K a b) : Adj K b a := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,hi.symm⟩

def TriangleFree (K : Kernel) : Prop :=
  ∀ a b c, Adj K a b → Adj K b c → ¬Adj K c a

def SquareFree (K : Kernel) : Prop :=
  ∀ a b c d, Adj K a b → Adj K b c → Adj K c d → Adj K d a → a=c ∨ b=d

def internal (K : Kernel) (S : Finset PetersenVertex) :=
  univ.filter fun i => (K i).1 ∈ S ∧ (K i).2 ∈ S

theorem strong (h : Cubic K) : Strong K := (strong_iff K).mpr h.2

theorem ten : Fintype.card PetersenVertex = 10 := by decide

/-- Each label crossing the boundary of S contributes one incidence, and each
internal label contributes two, including a loop if present. -/
theorem volume (h : Cubic K) (S : Finset PetersenVertex) :
    boundary K S + 2*(internal K S).card = 3*S.card := by
  have inc : ∑ v ∈ S, degree K v = 3*S.card := by
    have d : ∀ v, degree K v = 3 := exactly_three (strong h) ten (by decide)
    simp [d,Nat.mul_comm]
  have inside : (internal K S).card = ∑ i, if (K i).1 ∈ S ∧ (K i).2 ∈ S then 1 else 0 := by
    simp only [sum_boole,Nat.cast_id,internal]
  rw [← inc,inside,mul_sum]
  unfold degree boundary
  rw [← sum_add_distrib,sum_comm (s := S)]
  apply sum_congr rfl
  intro i _
  simp only [ends,sum_add_distrib,sum_ite_eq, cost]
  by_cases x : (K i).1 ∈ S <;> by_cases y : (K i).2 ∈ S <;> simp [x,y]

theorem small_set (h : Cubic K) (S : Finset PetersenVertex)
    (occ : S.Nonempty) (small : S.card < 10) :
    3 + 2*(internal K S).card ≤ 3 * S.card := by
  have proper : S ≠ univ := by
    rintro rfl
    simp at small
  rw [← volume h S]
  exact Nat.add_le_add_right (strong h S occ proper) _

/-- Three incident ports at every junction and survival of any two failed
labels rule out loops and parallel links. -/
theorem simple (h : Cubic K) :
    (∀ i, (K i).1 ≠ (K i).2) ∧ (∀ i j, Endpoints (K j) (K i).1 (K i).2 → i=j) := by
  constructor
  · intro i eq
    let S : Finset PetersenVertex := {(K i).1}
    have cap := small_set h S (by simp [S]) (by simp [S])
    have pos : 0 < (internal K S).card :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by simp [S,eq]⟩⟩
    rw [show S.card = 1 by simp [S]] at cap
    omega
  · intro i j pair
    by_contra diff
    let S : Finset PetersenVertex := {(K i).1,(K i).2}
    have few : S.card ≤ 2 := (card_insert_le _ _).trans (by simp)
    have cap := small_set h S (by simp [S]) (by omega)
    have inside : {i,j} ⊆ internal K S := by
      apply insert_subset
      · simp [internal,S]
      · rcases pair with eq|eq <;> simp [internal,S,eq]
    have many := card_le_card inside
    rw [show ({i,j} : Finset PetersenEdge).card = 2 by simp [diff]] at many
    omega

theorem irreflexive (h : Cubic K) (v : PetersenVertex) : ¬Adj K v v := by
  rintro ⟨i,eq|eq⟩ <;> exact (simple h).1 i (by rw [eq])

open Classical in
noncomputable def neighbors (K : Kernel) (a : PetersenVertex) :=
  univ.filter (Adj K a)

@[simp] theorem mem_neighbors : b ∈ neighbors K a ↔ Adj K a b := by
  classical
  simp [neighbors]

private def opposite (K : Kernel) (a : PetersenVertex) (i : PetersenEdge) :=
  if (K i).1 = a then (K i).2 else (K i).1

private theorem crosses {i : PetersenEdge} (hi : i ∈ cut K {a}) :
    Endpoints (K i) a (opposite K a i) := by
  have diff := (mem_filter.mp hi).2
  simp only [mem_singleton] at diff
  by_cases left : (K i).1 = a
  · exact .inl (by rw [← left]; simp [opposite])
  · have right : (K i).2 = a := by tauto
    exact .inr (by simp only [opposite,if_neg left]; rw [← right])

theorem three_neighbors (h : Cubic K) (v : PetersenVertex) : (neighbors K v).card = 3 := by
  have inc : (cut K {v}).card = 3 := by
    have few := volume h {v}
    rw [card_singleton,boundary_card] at few
    have enough := strong h {v} (by simp) (by
      intro eq
      have size := congrArg Finset.card eq
      simp at size)
    rw [boundary_card] at enough
    omega
  rw [← inc]
  symm
  apply card_bij (fun i _ => opposite K v i)
  · intro i hi
    exact mem_neighbors.mpr ⟨i,crosses hi⟩
  · intro i hi j hj same
    apply (simple h).2
    have left := crosses hi
    have right := crosses hj
    rw [← same] at right
    rcases left with eq|eq
    · rw [eq]; exact right
    · rw [eq]; exact right.symm
  · intro w hw
    have ne : v ≠ w := by
      rintro rfl
      exact irreflexive h v (mem_neighbors.mp hw)
    obtain ⟨i,eq|eq⟩ := mem_neighbors.mp hw
    · exact ⟨i,by simp [cut,eq,ne.symm],by simp [opposite,eq]⟩
    · exact ⟨i,by simp [cut,eq,ne.symm],by simp [opposite,eq,ne.symm]⟩

end OMA.S_arxiv_2407_20217.Girth

#print axioms OMA.S_arxiv_2407_20217.Girth.simple
#print axioms OMA.S_arxiv_2407_20217.Girth.three_neighbors
