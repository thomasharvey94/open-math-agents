import CutShiftMove

namespace OMA.S_arxiv_2407_20217.CutShift
open Network Finset
variable {n m : ℕ} {G H : MultiGraph n m} {e f i j : Fin m}

def Robust (G : MultiGraph n m) := ∀ e, ConnectedWith G (univ.erase e)

def Bond (G : MultiGraph n m) (i j : Fin m) :=
  i ≠ j ∧ ¬ConnectedWith G ((univ.erase i).erase j)

def SameStates (G H : MultiGraph n m) := ∀ S, ConnectedWith G S ↔ ConnectedWith H S

theorem SameStates.robust (h : SameStates G H) (r : Robust G) : Robust H :=
  fun i => (h _).mp (r i)

theorem SameStates.bond (h : SameStates G H) (i j) : Bond G i j ↔ Bond H i j :=
  and_congr Iff.rfl (h _).not

theorem Bond.cut (r : Robust G) (ij : Bond G i j) : Nonempty (PairCut G i j) :=
  cut_of_bond (r i) (r j) ij.2

theorem Bond.symm (h : Bond G i j) : Bond G j i :=
  ⟨h.1.symm,by rw [Finset.erase_right_comm]; exact h.2⟩

/-- Taking the symmetric difference of two cuts which share a link gives
the third cut. This characterizes the series classes of a bridgeless graph. -/
theorem Bond.trans_of_ne (r : Robust G) (left : Bond G i f) (right : Bond G f j)
    (ne : i ≠ j) : Bond G i j := by
  obtain ⟨a⟩ := left.cut r
  obtain ⟨b⟩ := right.cut r
  let d := flip a.side b.side
  have diff : d (G i).1 ≠ d (G i).2 := by
    apply flip_unequal a.first
    exact b.internal i left.1 ne
  refine ⟨ne,fun conn => diff ((connected_iff _ _).mp conn d ?_ _ _)⟩
  intro z hz
  have zj := (mem_erase.mp hz).1
  have zi := (mem_erase.mp (mem_erase.mp hz).2).1
  by_cases h : z=f
  · subst z
    exact flip_pair a.second b.first
  · unfold d flip
    rw [a.internal z zi h,b.internal z h zj]

/-- In label order, i is the most recent previous member of j's series class. -/
def Previous (G : MultiGraph n m) (i j : Fin m) :=
  i < j ∧ Bond G i j ∧ ∀ k, k < j → Bond G k j → k ≤ i

theorem Previous.unique {a b c : Fin m} (x : Previous G a c) (y : Previous G b c) : a=b :=
  le_antisymm (y.2.2 a x.1 x.2.1) (x.2.2 b y.1 y.2.1)

theorem Previous.different (r : Robust G) (old : Previous G i j) (later : Previous G f e)
    (lt : j < e) : i ≠ f := by
  intro eq
  subst f
  have pair := old.2.1.symm.trans_of_ne r later.2.1 lt.ne
  exact old.1.not_ge (later.2.2 j lt pair)

theorem SameStates.previous (h : SameStates G H) (i j) : Previous G i j ↔ Previous H i j := by
  unfold Previous
  simp_rw [h.bond]

/-- A series junction with orientations chosen along the ordered chain. -/
def Joined (G : MultiGraph n m) (i j : Fin m) :=
  ∃ v, (G i).1 = v ∧ (G j).2 = v ∧
    (∀ t, (G t).1 = v → t = i) ∧ (∀ t, (G t).2 = v → t = j)

/-- Reorient the freshly inserted link so its currently free end is first. -/
def splice (G : MultiGraph n m) (e f t : Fin m) :=
  if t=e then (move G e f t).swap else move G e f t

theorem splice_states (cut : PairCut G e f) : SameStates G (splice G e f) := by
  intro S
  rw [consolidate cut S,connected_iff,connected_iff]
  have same (c) : Respects (move G e f) S c ↔ Respects (splice G e f) S c := by
    apply forall_congr'
    intro t
    by_cases ht : t=e
    · simp only [splice,if_pos ht,Prod.fst_swap,Prod.snd_swap]
      exact imp_congr Iff.rfl eq_comm
    · simp [splice,ht]
  simp_rw [same]

theorem splice_joined (cut : PairCut G e f) : Joined (splice G e f) f e := by
  have ef := cut.distinct
  refine ⟨(G e).1,by simp [splice,move,ef.symm],by simp [splice,move],?_,?_⟩
  · intro t ht
    by_cases te : t=e
    · subst t
      simp [splice,move,avoids cut.nonloop] at ht
    · have old : (move G e f t).1 = (G e).1 := by simpa [splice,te] using ht
      exact ((midpoint (f:=f) cut.nonloop t).1.mp old).resolve_left te
  · intro t ht
    by_contra te
    exact (midpoint (f:=f) cut.nonloop t).2 (by simpa [splice,te] using ht)

theorem splice_preserves (old : Joined G i j) (ei : e ≠ i) (ej : e ≠ j) (fi : f ≠ i) :
    Joined (splice G e f) i j := by
  obtain ⟨v,hi,hj,first,second⟩ := old
  have av : (G e).1 ≠ v := fun h => ei (first _ h)
  have bv : (G e).2 ≠ v := fun h => ej (second _ h)
  have eq (z : Fin n) : collapse G e z = v ↔ z = v := by
    by_cases h : z = (G e).1 <;> simp [collapse,h,av,bv]
  refine ⟨v,?_,?_,?_,?_⟩
  · simp [splice,move,ei.symm,fi.symm,eq,hi]
  · by_cases jf : j=f
    · subst f; simp [splice,move,ej.symm,eq,hj]
    · simp [splice,move,ej.symm,jf,eq,hj]
  · intro t h
    by_cases te : t=e
    · subst t
      have bad : (G f).1 = v := by simpa [splice,move,eq] using h
      exact (fi (first _ bad)).elim
    · by_cases tf : t=f
      · simp [splice,move,tf,show f ≠ e by exact tf ▸ te,av] at h
      · exact first _ (by simpa [splice,move,te,tf,eq] using h)
  · intro t h
    by_cases te : t=e
    · simp [splice,move,te,av] at h
    · by_cases tf : t=f
      · subst t
        exact second _ (by simpa [splice,move,te,eq] using h)
      · exact second _ (by simpa [splice,move,te,tf,eq] using h)

end OMA.S_arxiv_2407_20217.CutShift
