import NetworkStatement

namespace OMA.S_arxiv_2407_20217.CutShift
open Finset

variable {n m : ℕ}

/-- A coloring constant along each working link. -/
def Respects (G : MultiGraph n m) (S : Finset (Fin m)) (c : Fin n → Bool) :=
  ∀ i ∈ S, c (G i).1 = c (G i).2

theorem connected_iff (G : MultiGraph n m) (S : Finset (Fin m)) :
    ConnectedWith G S ↔ ∀ c, Respects G S c → ∀ x y, c x = c y := by
  classical
  constructor
  · intro h c edge x y
    have path := h x y
    induction path with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨i,hi,hdir | hrev⟩ := step
      · exact ih.trans (by simpa only [hdir] using edge i hi)
      · exact ih.trans (by simpa only [hrev] using (edge i hi).symm)
  · intro h x y
    let R := fun a b => ∃ i ∈ S, Endpoints (G i) a b
    let c := fun v => decide (Relation.ReflTransGen R x v)
    have edge : Respects G S c := by
      intro i hi
      apply decide_eq_decide.mpr
      constructor
      · exact fun p => p.tail ⟨i,hi,Or.inl (Prod.eta _).symm⟩
      · exact fun p => p.tail ⟨i,hi,Or.inr (Prod.eta _).symm⟩
    have base : c x = true := decide_eq_true (Relation.ReflTransGen.refl)
    exact of_decide_eq_true ((h c edge y x).trans base)

/-- A two-way cut with exactly the two named crossing labels. The vertex
sets need not be individually connected. -/
structure PairCut (G : MultiGraph n m) (e f : Fin m) where
  distinct : e ≠ f
  side : Fin n → Bool
  first : side (G e).1 ≠ side (G e).2
  second : side (G f).1 ≠ side (G f).2
  internal : ∀ i, i ≠ e → i ≠ f → side (G i).1 = side (G i).2

theorem cut_of_bond {G : MultiGraph n m} {e f : Fin m}
    (without_e : ConnectedWith G (univ.erase e)) (without_f : ConnectedWith G (univ.erase f))
    (both : ¬ ConnectedWith G ((univ.erase e).erase f)) : Nonempty (PairCut G e f) := by
  rw [connected_iff] at both
  push Not at both
  obtain ⟨c,edges,x,y,ne⟩ := both
  have diff : e ≠ f := by
    rintro rfl
    exact ne ((connected_iff _ _).mp without_e c (by simpa using edges) x y)
  refine ⟨⟨diff,c,?_,?_,?_⟩⟩
  · intro same
    apply ne
    apply (connected_iff _ _).mp without_f c _ x y
    intro i hi
    by_cases h : i=e
    · exact h.symm ▸ same
    · exact edges i (mem_erase.mpr ⟨(mem_erase.mp hi).1,mem_erase.mpr ⟨h,mem_univ _⟩⟩)
  · intro same
    apply ne
    apply (connected_iff _ _).mp without_e c _ x y
    intro i hi
    by_cases h : i=f
    · exact h.symm ▸ same
    · exact edges i (mem_erase.mpr ⟨h,hi⟩)
  · exact fun i hi hj => edges i (by simp [hi,hj])

def flip (side c : Fin n → Bool) (x : Fin n) := xor (side x) (c x)

theorem flip_pair {side c : Fin n → Bool} {a b : Fin n}
    (across : side a ≠ side b) (different : c a ≠ c b) : flip side c a = flip side c b := by
  unfold flip
  revert across different
  cases side a <;> cases side b <;> cases c a <;> cases c b <;> decide

theorem flip_unequal {side c : Fin n → Bool} {a b : Fin n}
    (across : side a ≠ side b) (same : c a = c b) : flip side c a ≠ flip side c b := by
  unfold flip
  rw [same]
  revert across
  cases side a <;> cases side b <;> cases c b <;> decide

def PairCut.reverse {G : MultiGraph n m} {e f : Fin m} (cut : PairCut G e f) :
    PairCut G f e := ⟨cut.distinct.symm,cut.side,cut.second,cut.first,
      fun i h k => cut.internal i k h⟩

private theorem substitute_crossing {G : MultiGraph n m} {e f : Fin m} (cut : PairCut G e f)
    {S : Finset (Fin m)} (he : e ∉ S) (hf : f ∉ S)
    (connected : ConnectedWith G (insert e S)) : ConnectedWith G (insert f S) := by
  rw [connected_iff] at connected ⊢
  intro c edges
  by_cases equal : c (G e).1 = c (G e).2
  · apply connected c
    intro i hi
    rcases mem_insert.mp hi with rfl | h
    · exact equal
    · exact edges i (mem_insert_of_mem h)
  · have changed : Respects G (insert e S) (flip cut.side c) := by
      intro i hi
      rcases mem_insert.mp hi with rfl | h
      · exact flip_pair cut.first equal
      · have internal := cut.internal i (fun eq => he (eq ▸ h)) (fun eq => hf (eq ▸ h))
        unfold flip
        rw [internal,edges i (mem_insert_of_mem h)]
    have difference := flip_unequal cut.second (edges f (mem_insert_self _ _))
    exact (difference (connected _ changed _ _)).elim

theorem crossing_iff {G : MultiGraph n m} {e f : Fin m} (cut : PairCut G e f)
    {S : Finset (Fin m)} (he : e ∉ S) (hf : f ∉ S) :
    ConnectedWith G (insert e S) ↔ ConnectedWith G (insert f S) :=
  ⟨substitute_crossing cut he hf,substitute_crossing cut.reverse hf he⟩

theorem cannot_drop_both {G : MultiGraph n m} {e f : Fin m} (cut : PairCut G e f)
    {S : Finset (Fin m)} (he : e ∉ S) (hf : f ∉ S) : ¬ConnectedWith G S := by
  intro h
  apply cut.first
  apply (connected_iff _ _).mp h cut.side
  exact fun i hi => cut.internal i (fun eq => he (eq ▸ hi)) (fun eq => hf (eq ▸ hi))

end OMA.S_arxiv_2407_20217.CutShift

#print axioms OMA.S_arxiv_2407_20217.CutShift.crossing_iff
