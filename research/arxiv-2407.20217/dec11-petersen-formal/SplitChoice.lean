import NetworkStatement

namespace OMA.S_arxiv_2407_20217.Split
open Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
abbrev Net (V E : Type) := E → V × V

def cost (S : Finset V) (a b : V) : ℕ := if a ∈ S ↔ b ∈ S then 0 else 1
def boundary (G : Net V E) (S : Finset V) := ∑ i, cost S (G i).1 (G i).2
def Strong (G : Net V E) := ∀ S : Finset V, S.Nonempty → S ≠ univ → 3 ≤ boundary G S
def ends (v a b : V) : ℕ := (if a=v then 1 else 0) + (if b=v then 1 else 0)
def degree (G : Net V E) (v : V) := ∑ i, ends v (G i).1 (G i).2
def Touch (G : Net V E) (v : V) (i : E) := (G i).1 = v ∨ (G i).2 = v

variable {G : Net V E} {v : V}

theorem total_degree (G : Net V E) : ∑ v, degree G v = 2 * Fintype.card E := by
  unfold degree ends
  rw [sum_comm]
  simp [sum_add_distrib,Nat.mul_comm]

theorem crowded (G : Net V E) (size : Fintype.card E = Fintype.card V + 5)
    (small : Fintype.card V < 10) : ∃ v, 4 ≤ degree G v := by
  by_contra! bad
  have h : (∑ v, degree G v) ≤ ∑ _v : V, 3 := sum_le_sum fun v _ => Nat.le_of_lt_succ (bad v)
  rw [total_degree,sum_const,card_univ,smul_eq_mul] at h
  omega

theorem submodular (G : Net V E) (S T : Finset V) :
    boundary G (S ∪ T) + boundary G (S ∩ T) ≤ boundary G S + boundary G T := by
  unfold boundary
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [cost,mem_union,mem_inter]
  by_cases a : (G i).1 ∈ S <;> by_cases b : (G i).2 ∈ S <;>
    by_cases c : (G i).1 ∈ T <;> by_cases d : (G i).2 ∈ T <;> simp [a,b,c,d]

structure Safe (G : Net V E) (v : V) (a b : E) : Prop where
  diff : a ≠ b
  left : Touch G v a
  right : Touch G v b
  avoid : ∀ S, v ∉ S → boundary G S = 3 →
    cost S (G a).1 (G a).2 = 1 → cost S (G b).1 (G b).2 ≠ 1

private theorem other (busy : 4 ≤ degree G v) (a : E) : ∃ b, a ≠ b ∧ Touch G v b := by
  by_contra! bad
  have two : degree G v ≤ ∑ i, if i = a then 2 else 0 := by
    apply sum_le_sum
    intro i _
    by_cases h : i = a
    · simp only [h,ends,if_true]
      split_ifs <;> decide
    · have absent := bad i (Ne.symm h)
      unfold Touch at absent
      simp [ends,h,not_or.mp absent]
  simp at two
  omega

/-- The largest size-three cut shore avoiding v and crossing a given
incident label contains all such shores. This includes parallel links. -/
private theorem envelope (strong : Strong G) (a : E) (ha : Touch G v a)
    (existsCut : ∃ S, v ∉ S ∧ boundary G S = 3 ∧ cost S (G a).1 (G a).2 = 1) :
    ∃ M, v ∉ M ∧ boundary G M = 3 ∧ cost M (G a).1 (G a).2 = 1 ∧
      ∀ T, v ∉ T → boundary G T = 3 → cost T (G a).1 (G a).2 = 1 → T ⊆ M := by
  classical
  let family := univ.filter (fun S : Finset V =>
    v ∉ S ∧ boundary G S = 3 ∧ cost S (G a).1 (G a).2 = 1)
  obtain ⟨A,hA⟩ := existsCut
  obtain ⟨M,hM,maximal⟩ := exists_max_image family card
    (show family.Nonempty from ⟨A,mem_filter.mpr ⟨mem_univ _,hA⟩⟩)
  obtain ⟨out,three,cross⟩ := (mem_filter.mp hM).2
  refine ⟨M,out,three,cross,?_⟩
  intro T vt bt ct
  have vu : v ∉ M ∪ T := by simp [out,vt]
  have vi : v ∉ M ∩ T := by simp [out]
  have both : (M ∩ T).Nonempty ∧ cost (M ∪ T) (G a).1 (G a).2 = 1 := by
    rcases ha with l|r
    · have x : (G a).2 ∈ M := by simpa [cost,l,out] using cross
      have y : (G a).2 ∈ T := by simpa [cost,l,vt] using ct
      exact ⟨⟨_,mem_inter.mpr ⟨x,y⟩⟩,by simp [cost,l,out,vt,x]⟩
    · have x : (G a).1 ∈ M := by simpa [cost,r,out] using cross
      have y : (G a).1 ∈ T := by simpa [cost,r,vt] using ct
      exact ⟨⟨_,mem_inter.mpr ⟨x,y⟩⟩,by simp [cost,r,out,vt,x]⟩
  have low := strong _ both.1 (fun eq => vi (eq.symm ▸ mem_univ _))
  have enough : (M ∪ T).Nonempty :=
    both.1.mono (fun i hi => mem_union_left _ (mem_inter.mp hi).1)
  have up := strong _ enough (fun eq => vu (eq.symm ▸ mem_univ _))
  have equality : boundary G (M ∪ T) = 3 := by
    have := submodular G M T
    omega
  have size := maximal (M ∪ T) (mem_filter.mpr ⟨mem_univ _,vu,equality,both.2⟩)
  have eq : M = M ∪ T := eq_of_subset_of_card_le subset_union_left size
  exact fun i hi => eq.symm ▸ mem_union_right M hi

theorem safe_pair (strong : Strong G) (busy : 4 ≤ degree G v) :
    ∃ a b, Safe G v a b := by
  classical
  have has : Nonempty E := by
    by_contra h
    have empty : (univ : Finset E) = ∅ := eq_empty_of_forall_notMem fun i _ => h ⟨i⟩
    simp [degree,empty] at busy
  obtain ⟨i⟩ := has
  obtain ⟨a,_,ha⟩ := other busy i
  obtain ⟨b,ab,hb⟩ := other busy a
  by_cases ok : Safe G v a b
  · exact ⟨a,b,ok⟩
  have witness : ∃ S, v ∉ S ∧ boundary G S = 3 ∧ cost S (G a).1 (G a).2 = 1 := by
    by_contra! bad
    exact ok ⟨ab,ha,hb,fun S out three cross => (bad S out three cross).elim⟩
  obtain ⟨M,vm,bm,am,all⟩ := envelope strong a ha witness
  have free : ∃ j, Touch G v j ∧ cost M (G j).1 (G j).2 ≠ 1 := by
    by_contra! bad
    have d : degree G v ≤ boundary G M := by
      apply sum_le_sum
      intro j _
      by_cases t : Touch G v j
      · have h := bad j t
        rw [h]
        unfold ends
        split_ifs <;> first | decide | simp_all [cost]
      · simp [ends,not_or.mp t]
    omega
  obtain ⟨j,hj,no⟩ := free
  refine ⟨a,j,fun e => no (e ▸ am),ha,hj,?_⟩
  intro T vt bt ct crosses
  have inc := all T vt bt ct
  apply no
  rcases hj with l|r
  · have x : (G j).2 ∈ T := by simpa [cost,l,vt] using crosses
    simp [cost,l,vm,inc x]
  · have x : (G j).1 ∈ T := by simpa [cost,r,vt] using crosses
    simp [cost,r,vm,inc x]

end OMA.S_arxiv_2407_20217.Split
#print axioms OMA.S_arxiv_2407_20217.Split.safe_pair
