import GirthSimple

namespace OMA.S_arxiv_2407_20217.Girth
open Finset GeneralChains CutShift

variable {K : Kernel}

theorem two_more (h : Cubic K) {a b : PetersenVertex} (ab : Adj K a b) :
    ∃ x y, Adj K a x ∧ Adj K a y ∧ x ≠ b ∧ y ≠ b ∧ x ≠ y := by
  have size : ((neighbors K a).erase b).card = 2 := by
    rw [card_erase_of_mem (mem_neighbors.mpr ab), three_neighbors h]
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp size
  have mx := mem_erase.mp (show x ∈ (neighbors K a).erase b by rw [eq]; simp)
  have my := mem_erase.mp (show y ∈ (neighbors K a).erase b by rw [eq]; simp)
  exact ⟨x,y,mem_neighbors.mp mx.2,mem_neighbors.mp my.2,mx.1,my.1,ne⟩

/-- Label a junction, its three neighbors and the two further neighbors on
each branch. The absence of short cycles will make these ten labels distinct. -/
structure Frame (K : Kernel) where
  root : PetersenVertex
  arm : Fin 3 → PetersenVertex
  leaf : Fin 3 → Bool → PetersenVertex
  arm_inj : Function.Injective arm
  leaf_inj : ∀ i, Function.Injective (leaf i)
  branch : ∀ i, Adj K root (arm i)
  tip : ∀ i b, Adj K (arm i) (leaf i b)
  outside : ∀ i b, leaf i b ≠ root

theorem frame_exists (h : Cubic K) : Nonempty (Frame K) := by
  let root : PetersenVertex := (false,0)
  let f : Fin 3 ≃ ↥(neighbors K root) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,three_neighbors h])).symm
  let arm := fun i => (f i).val
  have branch : ∀ i, Adj K root (arm i) := fun i => mem_neighbors.mp (f i).property
  choose x y data using fun i => two_more h (branch i).symm
  let leaf (i : Fin 3) (b : Bool) := if b then y i else x i
  refine ⟨⟨root,arm,leaf,fun _ _ e => f.injective (Subtype.ext e),?_,branch,?_,?_⟩⟩
  · intro i a b
    have ne := (data i).2.2.2.2
    cases a <;> cases b <;> simp [leaf,ne,ne.symm]
  · intro i b
    cases b
    · exact (data i).1
    · exact (data i).2.1
  · intro i b
    cases b
    · exact (data i).2.2.1
    · exact (data i).2.2.2.1

abbrev Slot := Unit ⊕ (Fin 3 ⊕ (Fin 3 × Bool))

namespace Frame
variable (F : Frame K)

def node : Slot → PetersenVertex
  | .inl _ => F.root
  | .inr (.inl i) => F.arm i
  | .inr (.inr (i,b)) => F.leaf i b

theorem root_ne_arm (h : Cubic K) (i : Fin 3) : F.root ≠ F.arm i := by
  intro e
  exact irreflexive h F.root (by have adj := F.branch i; rw [← e] at adj; exact adj)

theorem leaf_ne_arm (tri : TriangleFree K) (i j : Fin 3) (b : Bool) :
    F.leaf i b ≠ F.arm j := by
  intro e
  exact tri _ _ _ (F.branch i) (F.tip i b) (by rw [e]; exact (F.branch j).symm)

theorem arm_unique (sq : SquareFree K) {i j : Fin 3} {t : Bool}
    (a : Adj K (F.leaf i t) (F.arm j)) : i = j := by
  apply F.arm_inj
  exact (sq _ _ _ _ (F.branch i) (F.tip i t) a (F.branch j).symm).resolve_left
    (F.outside i t).symm

theorem node_bijective (h : Cubic K) (tri : TriangleFree K) (sq : SquareFree K) :
    Function.Bijective F.node := by
  refine (Fintype.bijective_iff_injective_and_card F.node).mpr ⟨?_,by decide⟩
  rintro (⟨⟩|i|⟨i,t⟩) (⟨⟩|j|⟨j,s⟩) e
  · rfl
  · exact (F.root_ne_arm h j e).elim
  · exact (F.outside j s e.symm).elim
  · exact (F.root_ne_arm h i e.symm).elim
  · rw [F.arm_inj (show F.arm i = F.arm j from e)]
  · exact (F.leaf_ne_arm tri j i s e.symm).elim
  · exact (F.outside i t e).elim
  · exact (F.leaf_ne_arm tri i j t e).elim
  · change F.leaf i t = F.leaf j s at e
    have same : i = j := F.arm_unique sq (t := t) (by rw [e]; exact (F.tip j s).symm)
    subst j
    rw [F.leaf_inj i e]

end Frame
end OMA.S_arxiv_2407_20217.Girth

#print axioms OMA.S_arxiv_2407_20217.Girth.Frame.node_bijective
