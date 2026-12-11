import CutShiftCompression
import ChainCount
import GroupFailures
import RankSix

namespace OMA.S_arxiv_2407_20217.CutShift
open Finset Network ChainCount
variable {n m : ℕ} {G : MultiGraph n m} (r : Robust G)

noncomputable def route (i : Fin m) : ↥(roots G) := ⟨leader r i,leader_root r i⟩

noncomputable def width (e : ↥(roots G)) := Fintype.card {i // route r i = e}

theorem width_pos (e : ↥(roots G)) : 0 < width r e :=
  Fintype.card_pos_iff.mpr ⟨⟨e.val,Subtype.ext (leader_fixed r e.property)⟩⟩

noncomputable def physical : Link (width r) ≃ Fin m :=
  (Equiv.sigmaCongrRight (fun e : ↥(roots G) =>
    (Fintype.equivFin {i // route r i = e}).symm)).trans (Equiv.sigmaFiberEquiv (route r))

theorem width_sum : ∑ e, width r e = m := by
  have size := Fintype.card_congr (physical r)
  simpa [Link,Fintype.card_sigma] using size

theorem representative (a : Link (width r)) : leader r (physical r a) = a.1.val := by
  obtain ⟨e,k⟩ := a
  exact congrArg Subtype.val (((Fintype.equivFin {i // route r i = e}).symm k).property)

def allowed (G : MultiGraph n m) (tag : Fin n → Fin n) (A : Finset ↥(roots G)) :=
  CoreConnected G tag (A.image Subtype.val)

open Classical in
noncomputable def coreCoeff (tag : Fin n → Fin n) (k : ℕ) : ℕ :=
  ∑ A ∈ ((univ : Finset ↥(roots G)).powersetCard k).filter (allowed G tag),
    ∏ e ∈ A, width r e

variable (tag : Fin n → Fin n)
    (test : ∀ D : Finset (Fin m), ConnectedWith G Dᶜ ↔
      Set.InjOn (leader r) ↑D ∧ CoreConnected G tag (D.image (leader r)))

include test in
theorem core_test (T : Finset (Link (width r))) :
    ConnectedWith G (univ \ T.map (physical r).toEmbedding) ↔
      singleBreaks (width r) T ∧ allowed G tag (support (width r) T) := by
  let D := T.map (physical r).toEmbedding
  change ConnectedWith G Dᶜ ↔ _
  have eq : D.image (leader r) = (support (width r) T).image Subtype.val := by
    unfold D support
    rw [map_eq_image,image_image,image_image]
    apply image_congr
    intro a _
    exact representative r a
  rw [test,eq]
  apply and_congr_left
  intro _
  constructor
  · intro h a ha b hb same
    have link : physical r a = physical r b := h (mem_map_of_mem _ ha) (mem_map_of_mem _ hb)
      (by simp [representative,same])
    exact (physical r).injective link
  · intro h i hi j hj same
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hj
    simp only [Equiv.toEmbedding_apply,representative] at same
    rw [h ha hb (Subtype.ext same)]

open Classical in
include test in
theorem core_count (k : ℕ) :
    (((univ : Finset (Link (width r))).powersetCard k).filter
      (fun T => ConnectedWith G (univ \ T.map (physical r).toEmbedding))).card =
      coreCoeff r tag k :=
  count_of_connectivity_iff (width r) k _ (allowed G tag) (core_test r tag test)

include test in
theorem core_formula (surplus : m = n + 5) (p : ℝ) :
    reliability G p = ∑ k ∈ range 7, (coreCoeff r tag k : ℝ) * p^(m-k) * (1-p)^k := by
  classical
  have cells : 0 < n := Nat.zero_lt_of_lt (G ⟨0,by omega⟩).1.isLt
  rw [reliability_of_failure_counts G (physical r) _ (core_count r tag test) p]
  symm
  apply sum_subset (range_mono (by omega))
  intro k _ hk
  have big : 6 < k := by simp only [mem_range] at hk; omega
  have zero : coreCoeff r tag k = 0 := by
    rw [← core_count r tag test,card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro T ht
    obtain ⟨size,conn⟩ := mem_filter.mp ht
    have len := (mem_powersetCard.mp size).2
    have live : n ≤ (univ \ T.map (physical r).toEmbedding).card + 1 := by
      let _ : Nonempty (Fin n) := ⟨⟨0,cells⟩⟩
      simpa using PositiveChains.card_vertices_le_operating_edges _ G conn
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_map,len] at live
    have cap : k ≤ m := by
      have h := card_le_univ T
      rwa [len,Fintype.card_congr (physical r),Fintype.card_fin] at h
    omega
  simp [zero]

theorem small_core_polynomial (surplus : m = n + 5) :
    ∃ tag : Fin n → Fin n,
      (roots G).card = (univ.image tag).card + 5 ∧
      (univ.image tag).card ≤ 10 ∧ (roots G).card ≤ 15 ∧
      (∀ i ∈ roots G, ∀ j ∈ roots G, CoreConnected G tag {i,j}) ∧
      (∀ p : ℝ, reliability G p =
        ∑ k ∈ range 7, (coreCoeff r tag k : ℝ) * p^(m-k) * (1-p)^k) := by
  obtain ⟨c,size,v,e,good,h⟩ := compress r surplus
  exact ⟨c,size,v,e,good,core_formula r c h surplus⟩

end OMA.S_arxiv_2407_20217.CutShift

#print axioms OMA.S_arxiv_2407_20217.CutShift.small_core_polynomial
