import Construct

namespace OMA.S_arxiv_2407_20217
namespace WeakChains

/-- A quotient with connected fibres preserves reachability if its steps come
from source steps and each source step either projects to a step or collapses. -/
theorem quotient_reach {X Y : Type*} {R : X → X → Prop} {S : Y → Y → Prop}
    (f : X → Y)
    (project : ∀ {a b}, R a b → f a = f b ∨ S (f a) (f b))
    (liftStep : ∀ {u v}, S u v → ∃ a b, f a = u ∧ f b = v ∧ R a b)
    (fibres : ∀ {a b}, f a = f b → Relation.ReflTransGen R a b) (a b : X) :
    Relation.ReflTransGen R a b ↔ Relation.ReflTransGen S (f a) (f b) := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ e ih =>
      rcases project e with h | h
      · simpa only [← h] using ih
      · exact ih.tail h
  · intro h
    suffices ∀ u v, Relation.ReflTransGen S u v → ∀ x y, f x = u → f y = v →
        Relation.ReflTransGen R x y by exact this _ _ h _ _ rfl rfl
    intro u v path
    induction path with
    | refl =>
      intro x y hx hy
      exact fibres (hx.trans hy.symm)
    | tail _ e ih =>
      intro x y hx hy
      obtain ⟨i,j,hi,hj,hr⟩ := liftStep e
      exact ((ih x i hx hi).tail hr).trans (fibres (hj.trans hy.symm))

def segment {l : PetersenEdge → ℕ} (j : NewEdge l) : RawVertex l × RawVertex l :=
  (chainVertex l j.1 j.2.val,chainVertex l j.1 (j.2.val+1))

def RawStep (l : PetersenEdge → ℕ) (A : Finset (NewEdge l)) (x y : RawVertex l) : Prop :=
  (∃ j ∈ A, Endpoints (segment j) x y) ∨
  ∃ e, l e = 0 ∧ Endpoints (Sum.inl (petersenEdge e).1, Sum.inl (petersenEdge e).2) x y

private theorem zero_path {l} (A : Finset (NewEdge l)) {u v}
    (h : ConnectedByZeroEdges l none u v) :
    Relation.ReflTransGen (RawStep l A) (.inl u) (.inl v) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨e,he,_,hdir | hrev⟩ := step
    · exact ih.tail (Or.inr ⟨e,he,Or.inl (by rw [hdir])⟩)
    · exact ih.tail (Or.inr ⟨e,he,Or.inr (by rw [hrev])⟩)

/-- Connectivity of the actual labeled quotient equals connectivity among all
raw vertices when edges of length zero are always allowed as steps. No
positivity, balance or forest hypothesis is needed beyond the quotient witness. -/
theorem connectedWith_iff_raw {n m : ℕ} (G : MultiGraph n m) (l : PetersenEdge → ℕ)
    (v : RawVertex l → Fin n) (edge : NewEdge l ≃ Fin m) (onto : Function.Surjective v)
    (kernel : ∀ x y, v x = v y ↔ x = y ∨ ∃ a b, x = .inl a ∧ y = .inl b ∧
      ConnectedByZeroEdges l none a b)
    (ends : ∀ j, Endpoints (G (edge j)) (v (segment j).1) (v (segment j).2))
    (A : Finset (NewEdge l)) :
    ConnectedWith G (A.map edge.toEmbedding) ↔
      ∀ x y, Relation.ReflTransGen (RawStep l A) x y := by
  let actual := fun a b => ∃ i ∈ A.map edge.toEmbedding, Endpoints (G i) a b
  have project {x y} (r : RawStep l A x y) : v x = v y ∨ actual (v x) (v y) := by
    rcases r with ⟨j,hj,h⟩ | ⟨e,he,h | h⟩
    · right
      refine ⟨edge j,Finset.mem_map.mpr ⟨j,hj,rfl⟩,?_⟩
      have hpair := ends j
      rcases h with h | h
      · simpa only [h] using hpair
      · rw [h] at hpair
        exact hpair.elim Or.inr Or.inl
    · left
      have a := congrArg Prod.fst h
      have b := congrArg Prod.snd h
      change Sum.inl (petersenEdge e).1 = x at a
      change Sum.inl (petersenEdge e).2 = y at b
      exact (kernel x y).mpr (Or.inr ⟨_,_,a.symm,b.symm,
        .single ⟨e,he,by simp,Or.inl (Prod.eta _).symm⟩⟩)
    · left
      have a := congrArg Prod.fst h
      have b := congrArg Prod.snd h
      change Sum.inl (petersenEdge e).1 = y at a
      change Sum.inl (petersenEdge e).2 = x at b
      exact (kernel x y).mpr (Or.inr ⟨_,_,b.symm,a.symm,
        .single ⟨e,he,by simp,Or.inr (Prod.eta _).symm⟩⟩)
  have liftStep {a b} (h : actual a b) : ∃ x y, v x = a ∧ v y = b ∧ RawStep l A x y := by
    obtain ⟨i,hi,hdir⟩ := h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    have hpair := ends j
    rcases hpair with he | he <;> rcases hdir with ha | ha
    · have h := he.symm.trans ha
      exact ⟨_,_,congrArg Prod.fst h,congrArg Prod.snd h,Or.inl ⟨j,hj,Or.inl (Prod.eta _).symm⟩⟩
    · have h := he.symm.trans ha
      exact ⟨_,_,congrArg Prod.snd h,congrArg Prod.fst h,Or.inl ⟨j,hj,Or.inr (Prod.eta _).symm⟩⟩
    · have h := he.symm.trans ha
      exact ⟨_,_,congrArg Prod.fst h,congrArg Prod.snd h,Or.inl ⟨j,hj,Or.inr (Prod.eta _).symm⟩⟩
    · have h := he.symm.trans ha
      exact ⟨_,_,congrArg Prod.snd h,congrArg Prod.fst h,Or.inl ⟨j,hj,Or.inl (Prod.eta _).symm⟩⟩
  have fibres {x y} (eq : v x = v y) : Relation.ReflTransGen (RawStep l A) x y := by
    rcases (kernel x y).mp eq with rfl | ⟨a,b,rfl,rfl,h⟩
    · exact .refl
    · exact zero_path A h
  have path (x y) := quotient_reach v project liftStep fibres x y
  constructor
  · exact fun hg x y => (path x y).mpr (hg _ _)
  · intro hg a b
    obtain ⟨x,rfl⟩ := onto a
    obtain ⟨y,rfl⟩ := onto b
    exact (path x y).mp (hg _ _)

end WeakChains
end OMA.S_arxiv_2407_20217
