import Trail
import Construct

namespace OMA.S_arxiv_2407_20217.Assemble
open PositiveChains

theorem Trail.symm {n m : ℕ} {G : MultiGraph n m} {S : Finset (Fin m)} {a b : Fin n}
    (h : Trail G S a b) : Trail G S b a := by
  obtain ⟨vs,es,left,right,steps⟩ := h
  refine ⟨fun k => vs (S.card-k),Fin.revPerm.trans es,by simpa using right,by simpa using left,?_⟩
  intro j
  have index : (Fin.revPerm j).val = S.card-(j.val+1) := by
    simp [Fin.rev]
  have next : (Fin.revPerm j).val+1 = S.card-j.val := by omega
  have reversed := (steps (Fin.revPerm j)).symm
  rw [next,index] at reversed
  exact reversed

/-- If every physical link lies on one of the specified routes, then their
ordered edge lists and intermediate sites give bijections of the original
labels. Repetitions are ruled out by the link budget and connectivity. -/
theorem join {n : ℕ} (_hn : 10 ≤ n) (G : MultiGraph n (n+5)) (conn : ConnectedWith G Finset.univ)
    (x : PetersenEdge → ℕ) (pos : ∀ i, 0 < x i) (sumx : ∑ i, x i = n+5)
    (node : PetersenVertex → Fin n) (S : PetersenEdge → Finset (Fin (n+5)))
    (sizes : ∀ i, (S i).card = x i) (cover : ∀ j, ∃ i, j ∈ S i)
    (paths : ∀ i, Trail G (S i) (node (petersenEdge i).1) (node (petersenEdge i).2)) :
    ∃ (w : RawVertex x ≃ Fin n) (j : NewEdge x ≃ Fin (n+5)),
      ∀ i, Endpoints (G (j i)) (w (chainVertex x i.1 i.2.val)) (w (chainVertex x i.1 (i.2.val+1))) := by
  classical
  unfold Trail at paths
  choose vs es data using paths
  let label (i : NewEdge x) : Fin (n+5) :=
    (es i.1 ⟨i.2.val,by rw [sizes]; exact i.2.isLt⟩).val
  have onto : Function.Surjective label := by
    intro j
    obtain ⟨e,he⟩ := cover j
    obtain ⟨k,hk⟩ := (es e).surjective ⟨j,he⟩
    refine ⟨⟨e,⟨k.val,by rw [← sizes]; exact k.isLt⟩⟩,?_⟩
    exact congrArg Subtype.val hk
  have bij : Function.Bijective label :=
    (Fintype.bijective_iff_surjective_and_card label).mpr ⟨onto,by rw [card_newEdge,sumx,Fintype.card_fin]⟩
  let site : RawVertex x → Fin n := Sum.elim node (fun z => vs z.1 (z.2.val+1))
  have aligned (e : PetersenEdge) (k : ℕ) (hk : k ≤ x e) :
      site (chainVertex x e k) = vs e k := by
    by_cases zero : k = 0
    · subst k
      exact (data e).1.symm
    by_cases last : k = x e
    · have endpoint := (data e).2.1
      rw [sizes] at endpoint
      simpa [chainVertex,site,last,(pos e).ne'] using endpoint.symm
    have middle : k-1 < x e-1 := by omega
    simp [chainVertex,site,zero,middle,show k-1+1=k by omega]
  have ends (i : NewEdge x) :
      Endpoints (G (label i)) (site (chainVertex x i.1 i.2.val))
        (site (chainVertex x i.1 (i.2.val+1))) := by
    rw [aligned _ _ i.2.isLt.le,aligned _ _ i.2.isLt]
    exact (data i.1).2.2 ⟨i.2.val,by rw [sizes]; exact i.2.isLt⟩
  have all : Function.Surjective site := by
    intro z
    let root : RawVertex x := .inl (false,0)
    have path := conn (site root) z
    induction path with
    | refl => exact ⟨root,rfl⟩
    | tail _ step _ =>
      obtain ⟨j,_,h⟩ := step
      obtain ⟨i,rfl⟩ := onto j
      rcases h with dir|rev <;> rcases ends i with forward|backward
      · exact ⟨_,congrArg Prod.snd (forward.symm.trans dir)⟩
      · exact ⟨_,congrArg Prod.snd (backward.symm.trans dir)⟩
      · exact ⟨_,congrArg Prod.fst (forward.symm.trans rev)⟩
      · exact ⟨_,congrArg Prod.fst (backward.symm.trans rev)⟩
  have siteBij : Function.Bijective site :=
    (Fintype.bijective_iff_surjective_and_card site).mpr ⟨all,by
      rw [card_rawVertex x pos,sumx,Nat.add_sub_cancel,Fintype.card_fin]⟩
  exact ⟨Equiv.ofBijective site siteBij,Equiv.ofBijective label bij,ends⟩

end OMA.S_arxiv_2407_20217.Assemble

#print axioms OMA.S_arxiv_2407_20217.Assemble.Trail.symm
#print axioms OMA.S_arxiv_2407_20217.Assemble.join
