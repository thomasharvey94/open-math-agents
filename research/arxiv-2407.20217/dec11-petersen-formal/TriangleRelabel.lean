import Relabel
import TriangleTypes

namespace OMA.S_arxiv_2407_20217

namespace MultiGraphRelabel

/-- The number of separately labeled links between the given unordered pair of vertices. -/
noncomputable def endpointCount {n m : ℕ} (G : MultiGraph n m) (a b : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => Endpoints (G i) a b).card

private theorem card_filter_subtype {X : Type} [Fintype X] (P : X → Prop) [DecidablePred P] :
    Fintype.card {i // P i} = (Finset.univ.filter P).card := by
  let e : {i // P i} ≃ (Finset.univ.filter P) :=
    Equiv.subtypeEquivRight fun i => by simp
  exact (Fintype.card_congr e).trans (Fintype.card_coe _)

/-- A vertex relabeling that matches all endpoint multiplicities extends to a relabeling
of individual physical edges, even when either graph contains loops or parallel edges. -/
theorem of_endpointCounts {n m n' m' : ℕ} (G : MultiGraph n m) (H : MultiGraph n' m')
    (v : Fin n ≃ Fin n') (hcount : ∀ a b, endpointCount G a b = endpointCount H (v a) (v b)) :
    Nonempty (MultiGraphRelabel G H) := by
  classical
  let f (i : Fin m) := Sym2.mk (v (G i).1) (v (G i).2)
  let g (j : Fin m') := Sym2.mk (H j).1 (H j).2
  have cards (t : Sym2 (Fin n')) : Fintype.card {i // f i = t} = Fintype.card {j // g j = t} := by
    obtain ⟨⟨a',b'⟩,ht⟩ := Sym2.mk_surjective t
    change Sym2.mk a' b' = t at ht
    subst t
    obtain ⟨a,rfl⟩ := v.surjective a'
    obtain ⟨b,rfl⟩ := v.surjective b'
    rw [card_filter_subtype,card_filter_subtype]
    have src (i : Fin m) : f i = Sym2.mk (v a) (v b) ↔ Endpoints (G i) a b := by
      rcases hg : G i with ⟨x,y⟩
      simp [f,hg,Endpoints]
    have dst (i : Fin m') : g i = Sym2.mk (v a) (v b) ↔ Endpoints (H i) (v a) (v b) := by
      rcases hg : H i with ⟨x,y⟩
      simp [g,hg,Endpoints]
    simpa only [src,dst,endpointCount] using hcount a b
  let b (t) : {i // f i = t} ≃ {j // g j = t} := Fintype.equivOfCardEq (cards t)
  let e := (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight b).trans (Equiv.sigmaFiberEquiv g))
  refine ⟨ofEndpoints v e ?_⟩
  intro i
  have eq : g (e i) = f i := (b (f i) ⟨i,rfl⟩).property
  exact Sym2.mk_eq_mk_iff.mp (show Sym2.mk (H (e i)).1 (H (e i)).2 =
    Sym2.mk (v (G i).1) (v (G i).2) from eq)

end MultiGraphRelabel

namespace ThreeSites

private theorem disjoint_pairs (p : Fin 3 × Fin 3) :
    ¬ (Endpoints p 0 1 ∧ Endpoints p 0 2) ∧
    ¬ (Endpoints p 0 1 ∧ Endpoints p 1 2) ∧
    ¬ (Endpoints p 0 2 ∧ Endpoints p 1 2) := by
  revert p
  unfold Endpoints
  decide

theorem loopless_of_bundleSizes {G : MultiGraph 3 8} (sizes : BundleSizes G) (i : Fin 8) :
    (G i).1 ≠ (G i).2 := by
  let A := bundle G 0 1
  let B := bundle G 0 2
  let C := bundle G 1 2
  have ab : Disjoint A B := Finset.disjoint_left.mpr fun {j} h t =>
    (disjoint_pairs _).1 ⟨mem_bundle.mp h,mem_bundle.mp t⟩
  have ac : Disjoint A C := Finset.disjoint_left.mpr fun {j} h t =>
    (disjoint_pairs _).2.1 ⟨mem_bundle.mp h,mem_bundle.mp t⟩
  have bc : Disjoint B C := Finset.disjoint_left.mpr fun {j} h t =>
    (disjoint_pairs _).2.2 ⟨mem_bundle.mp h,mem_bundle.mp t⟩
  have total : A.card+B.card+C.card = 8 := by
    change (bundle G 0 1).card + (bundle G 0 2).card + (bundle G 1 2).card = 8
    unfold BundleSizes at sizes
    dsimp only at sizes
    omega
  have all : A∪B∪C = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨ac,bc⟩),
      Finset.card_union_of_disjoint ab,total]
    decide
  have hi : i ∈ A∪B∪C := by rw [all]; simp
  rcases Finset.mem_union.mp hi with ab | two
  · rcases Finset.mem_union.mp ab with a | b
    · rcases mem_bundle.mp a with eq|eq <;> simp [eq]
    · rcases mem_bundle.mp b with eq|eq <;> simp [eq]
  · rcases mem_bundle.mp two with eq|eq <;> simp [eq]

private def referenceCount (x y : Fin 3) : ℕ :=
  if x = y then 0 else if x ≠ 2 ∧ y ≠ 2 then 2 else 3

private theorem normalise (G : MultiGraph 3 8) (sizes : BundleSizes G) :
    ∃ u : Equiv.Perm (Fin 3), ∀ a b, (bundle G (u a) (u b)).card = referenceCount a b := by
  have loopless := loopless_of_bundleSizes sizes
  have diagonal (a : Fin 3) : (bundle G a a).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    rcases mem_bundle.mp hi with h|h <;> exact loopless i (by rw [h])
  have ordered (a b : Fin 3) : (bundle G b a).card = (bundle G a b).card := by
    congr 1
    ext i
    simp only [mem_bundle,Endpoints,or_comm]
  obtain ⟨h01,h02,h12⟩ | ⟨h01,h02,h12⟩ | ⟨h01,h02,h12⟩ := sizes
  · refine ⟨Equiv.refl _,?_⟩
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [referenceCount,diagonal,h01,h02,h12,ordered 0 1,ordered 0 2,ordered 1 2]
  · refine ⟨Equiv.swap 1 2,?_⟩
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [referenceCount,Equiv.swap_apply_def,diagonal,h01,h02,h12,ordered 0 1,ordered 0 2,ordered 1 2]
  · refine ⟨Equiv.swap 0 2,?_⟩
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [referenceCount,Equiv.swap_apply_def,diagonal,h01,h02,h12,ordered 0 1,ordered 0 2,ordered 1 2]

/-- All eight-link triangle networks with pair multiplicities 3,3,2 are isomorphic. -/
theorem relabel_of_bundleSizes (G H : MultiGraph 3 8) (hG : BundleSizes G) (hH : BundleSizes H) :
    Nonempty (MultiGraphRelabel G H) := by
  obtain ⟨u,h⟩ := normalise G hG
  obtain ⟨v,j⟩ := normalise H hH
  apply MultiGraphRelabel.of_endpointCounts G H (u.symm.trans v)
  intro a b
  have bridge (T : MultiGraph 3 8) (a b : Fin 3) :
      MultiGraphRelabel.endpointCount T a b = (bundle T a b).card := by
    classical
    unfold MultiGraphRelabel.endpointCount
    congr 1
    ext i
    simp [mem_bundle]
  rw [bridge,bridge]
  simpa using (h (u.symm a) (u.symm b)).trans (j (u.symm a) (u.symm b)).symm

theorem balanced_of_bundleSizes {G H : MultiGraph 3 8} (hG : BundleSizes G) (hH : BundleSizes H)
    (witness : BalancedWeakSubdivision H) : BalancedWeakSubdivision G :=
  (relabel_of_bundleSizes G H hG hH).elim fun r => r.balancedWeakSubdivision_iff.mpr witness

end ThreeSites
end OMA.S_arxiv_2407_20217

#print axioms OMA.S_arxiv_2407_20217.MultiGraphRelabel.of_endpointCounts
#print axioms OMA.S_arxiv_2407_20217.ThreeSites.balanced_of_bundleSizes
