import CorePolynomial
import PairBound
import BridgeRemoval

namespace OMA.S_arxiv_2407_20217.PairDesign
open Finset Balance CutShift Network
variable {n m : ℕ} {G : MultiGraph n m}

open Classical in
noncomputable def successful (G : MultiGraph n m) (k : ℕ) :=
  ((univ : Finset (Fin m)).powersetCard k).filter (fun D => ConnectedWith G Dᶜ)

@[simp] theorem success {k : ℕ} {D : Finset (Fin m)} :
    D ∈ successful G k ↔ D.card = k ∧ ConnectedWith G Dᶜ := by
  classical
  simp [successful]

open Classical in
theorem label_count {E : Type} [Fintype E] [DecidableEq E] (G : MultiGraph n m)
    (e : E ≃ Fin m) (k : ℕ) :
    (successful G k).card = (((univ : Finset E).powersetCard k).filter
      (fun T => ConnectedWith G (univ \ T.map e.toEmbedding))).card := by
  classical
  symm
  apply card_bij (fun T _ => T.map e.toEmbedding)
  · intro T ht
    obtain ⟨h,ok⟩ := mem_filter.mp ht
    exact success.mpr ⟨(card_map _).trans (mem_powersetCard.mp h).2,ok⟩
  · exact fun _ _ _ _ eq => map_injective _ eq
  · intro S hs
    obtain ⟨size,ok⟩ := success.mp hs
    have back : (S.map e.symm.toEmbedding).map e.toEmbedding = S := by ext; simp
    refine ⟨S.map e.symm.toEmbedding,mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _,by rw [card_map,size]⟩,?_⟩,back⟩
    rw [back]
    exact ok

theorem robust_pairs (r : Robust G) (surplus : m = n + 5) :
    ((successful G 2).card : ℤ) = pairCount univ (fun i => (width r i : ℤ)) := by
  classical
  obtain ⟨tag,_,_,_,good,test⟩ := compress r surplus
  rw [label_count G (physical r),core_count r tag test]
  have all : ∀ A ∈ (univ : Finset ↥(roots G)).powersetCard 2, allowed G tag A := by
    intro A hA
    obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hA).2
    unfold allowed
    rw [image_insert,image_singleton]
    exact good _ a.property _ b.property
  unfold coreCoeff
  rw [filter_eq_self.mpr all]
  simp only [pairCount,Nat.cast_sum,Nat.cast_prod]

def Ideal (G : MultiGraph n m) := ∃ r : Robust G, (roots G).card = 15 ∧
  BalancedAt univ (m / 15 : ℕ) (fun i => (width r i : ℤ))

theorem robust_limit (r : Robust G) (surplus : m = n + 5) (large : 15 ≤ m) :
    ((successful G 2).card : ℤ) ≤ target m ∧
    (((successful G 2).card : ℤ) = target m ↔ Ideal G) := by
  obtain ⟨_,_,_,_,slots⟩ := core_bound r surplus
  have bound := cap (width r) m large (by simpa using slots) (width_sum r)
  rw [robust_pairs r surplus]
  rw [Fintype.card_coe] at bound
  exact ⟨bound.1, bound.2.trans ⟨fun h => ⟨r,h⟩,fun ⟨_,h⟩ => h⟩⟩

/-- A working spanning tree misses at least six links. After moving a bridge
to one spare route, losing the bridge and another spare is now survivable. -/
theorem strict_repair (conn : ConnectedWith G univ) (surplus : m = n + 5) (bad : ¬Robust G) :
    ∃ H : MultiGraph n m, Robust H ∧
      (successful G 2).card < (successful H 2).card ∧
      (∀ S, ConnectedWith G S → ConnectedWith H S) := by
  classical
  unfold Robust at bad
  push Not at bad
  obtain ⟨e,cut⟩ := bad
  obtain ⟨T,_,works,small⟩ := spanning_links (G e).1 conn
  have plenty : 1 < Tᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
  obtain ⟨f,hf,i,hi,ne⟩ := one_lt_card.mp plenty
  have eT := Bridge.required (e:=e) cut works
  have spare : ConnectedWith G (univ.erase f) :=
    extend_connected (fun j hj => mem_erase.mpr
      ⟨fun eq => mem_compl.mp hf (eq ▸ hj),mem_univ _⟩) works
  obtain ⟨keep,_⟩ := bridge_states (e:=e) cut spare
  obtain ⟨H,more,r⟩ := protect_all (move G e f) f (keep _ spare)
  have preserve := fun S h => more S (keep S h)
  refine ⟨H,r,card_lt_card ⟨?_,?_⟩,preserve⟩
  · intro D hd
    obtain ⟨size,ok⟩ := success.mp hd
    exact success.mpr ⟨size,preserve _ ok⟩
  · intro rev
    have ei : e ≠ i := fun eq => mem_compl.mp hi (eq ▸ eT)
    have ef : e ≠ f := fun eq => mem_compl.mp hf (eq ▸ eT)
    have new : ConnectedWith (move G e f) ({e,i}ᶜ : Finset (Fin m)) := by
      rw [when_bridge_down (Bridge.nonloop cut conn) ef (by simp)]
      refine ⟨by simp [ef.symm,ne],extend_connected ?_ works⟩
      intro j hj
      by_cases je : j = e
      · simp [je]
      have jf : j ≠ f := fun eq => mem_compl.mp hf (eq ▸ hj)
      have ji : j ≠ i := fun eq => mem_compl.mp hi (eq ▸ hj)
      simp [je,jf,ji]
    have old := (success.mp (rev (success.mpr ⟨by simp [ei],more _ new⟩))).2
    have required := Bridge.required (e:=e) cut old
    simp at required

theorem universal_bound (conn : ConnectedWith G univ) (surplus : m = n + 5) (large : 15 ≤ m) :
    ((successful G 2).card : ℤ) ≤ target m ∧
    (((successful G 2).card : ℤ) = target m ↔ Ideal G) := by
  by_cases r : Robust G
  · exact robust_limit r surplus large
  obtain ⟨H,h,less,_⟩ := strict_repair conn surplus r
  have bound := (robust_limit h surplus large).1
  exact ⟨by omega,iff_of_false (by omega) (fun ⟨k,_⟩ => r k)⟩

end OMA.S_arxiv_2407_20217.PairDesign

#print axioms OMA.S_arxiv_2407_20217.PairDesign.universal_bound
