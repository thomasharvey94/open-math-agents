import WeakConnectivity
import ChainReliability

namespace OMA.S_arxiv_2407_20217.WeakChains
open PositiveChains PositiveChains.Operating

private def pad (l : PetersenEdge → ℕ) (e : PetersenEdge) : ℕ := max (l e) 1

private theorem sameInterior (l : PetersenEdge → ℕ) (e) :
    l e-1 = pad l e-1 := by unfold pad; omega

private def liftV (l : PetersenEdge → ℕ) : RawVertex l ≃ RawVertex (pad l) :=
  Equiv.sumCongr (Equiv.refl PetersenVertex)
    (Equiv.sigmaCongrRight fun e => finCongr (sameInterior l e))

private theorem samePosition (l : PetersenEdge → ℕ) (e j) (he : 0 < l e) :
    liftV l (chainVertex l e j) = chainVertex (pad l) e j := by
  have h : pad l e = l e := by unfold pad; omega
  by_cases h0 : j = 0
  · subst j
    rfl
  · by_cases hi : j-1 < l e-1
    · simp [chainVertex,h0,hi,h,liftV]
    · simp [chainVertex,h0,hi,h,liftV]

private theorem endpoint_lift {l} (u v x y : RawVertex l) :
    Endpoints (u,v) x y ↔ Endpoints (liftV l u,liftV l v) (liftV l x) (liftV l y) := by
  simp [Endpoints,Prod.mk.injEq]

private theorem toPaddedStep {l} (T : Finset (NewEdge l)) (x y : RawVertex l) :
    RawStep l Tᶜ x y ↔ Step (pad l) (upAfter T) (liftV l x) (liftV l y) := by
  constructor
  · rintro (⟨j,hj,ends⟩ | ⟨e,hz,ends⟩)
    · have he := j.2.isLt
      have pos : 0 < l j.1 := by omega
      refine ⟨j.1,j.2.val,by unfold pad; omega,fun _ => Finset.mem_compl.mp hj,?_⟩
      rw [← samePosition l _ _ pos,← samePosition l _ _ pos]
      exact (endpoint_lift _ _ x y).mp ends
    · refine ⟨e,0,by simp [pad,hz],fun h => by omega,?_⟩
      have hs : pad l e = 1 := by simp [pad,hz]
      simpa [chainVertex,hs,liftV] using (endpoint_lift _ _ x y).mp ends
  · rintro ⟨e,j,hj,up,ends⟩
    by_cases hz : l e = 0
    · right
      have hs : pad l e = 1 := by simp [pad,hz]
      have hj0 : j = 0 := by omega
      subst j
      refine ⟨e,hz,(endpoint_lift _ _ x y).mpr ?_⟩
      simpa [chainVertex,hs,liftV] using ends
    · left
      have hs : pad l e = l e := by unfold pad; omega
      have hlen : j < l e := by omega
      refine ⟨⟨e,⟨j,hlen⟩⟩,Finset.mem_compl.mpr (up hlen),(endpoint_lift _ _ x y).mpr ?_⟩
      simpa only [segment,samePosition l _ _ (Nat.pos_of_ne_zero hz)] using ends

private theorem padded_all {l} (T : Finset (NewEdge l)) :
    AllReach (RawStep l Tᶜ) ↔ AllReach (Step (pad l) (upAfter T)) := by
  let e := liftV l
  have path (a b : RawVertex l) : Relation.ReflTransGen (RawStep l Tᶜ) a b ↔
      Relation.ReflTransGen (Step (pad l) (upAfter T)) (e a) (e b) := by
    apply quotient_reach e
    · exact fun h => Or.inr ((toPaddedStep T _ _).mp h)
    · intro u v h
      obtain ⟨a,rfl⟩ := e.surjective u
      obtain ⟨b,rfl⟩ := e.surjective v
      exact ⟨a,b,rfl,rfl,(toPaddedStep T a b).mpr h⟩
    · intro a b h
      obtain rfl := e.injective h
      exact .refl
  constructor
  · intro h u v
    obtain ⟨a,rfl⟩ := e.surjective u
    obtain ⟨b,rfl⟩ := e.surjective v
    exact (path a b).mp (h _ _)
  · exact fun h a b => (path a b).mpr (h _ _)

private theorem padded_single {l} (T : Finset (NewEdge l)) :
    SingleBreak (pad l) (upAfter T) ↔ SingleBreak l (upAfter T) := by
  constructor
  · intro h e i j hi hj fi fj
    exact h e i j (by unfold pad; omega) (by unfold pad; omega) fi fj
  · intro h e i j hi hj fi fj
    unfold pad at hi hj
    by_cases z : l e = 0
    · omega
    · exact h e i j (by omega) (by omega) fi fj

private theorem padded_intact {l} (T : Finset (NewEdge l)) (e) :
    Intact (pad l) (upAfter T) e ↔ Intact l (upAfter T) e := by
  constructor
  · exact fun h j bound => h j (by unfold pad; omega)
  · intro h j hj
    by_cases valid : j < l e
    · exact h j valid
    · exact fun hv => False.elim (valid hv)

theorem weak_failure_criterion {l} (T : Finset (NewEdge l)) :
    AllReach (RawStep l Tᶜ) ↔ ChainCount.singleBreaks l T ∧ KernelSurvives (T.image Sigma.fst) := by
  rw [padded_all,connectivity_iff (upAfter T) (fun e => by unfold pad; omega),padded_single,
      singleBreak_iff_injOn]
  change _ ∧ AllReach (fun x y => ∃ e, Intact (pad l) (upAfter T) e ∧ Endpoints _ x y) ↔ _
  simp_rw [padded_intact,intact_iff]
  rfl

end OMA.S_arxiv_2407_20217.WeakChains
