import NetworkStatement

namespace OMA.S_arxiv_2407_20217
open scoped BigOperators

namespace ForestContractions

private theorem endpoints_flip {e : PetersenVertex × PetersenVertex} {a b : PetersenVertex}
    (h : Endpoints e a b) : Endpoints e b a := h.elim Or.inr Or.inl

theorem invariant {α : Type} (tag : PetersenVertex → α) (l : PetersenEdge → ℕ)
    (skip : Option PetersenEdge)
    (same : ∀ e, l e = 0 → some e ≠ skip → tag (petersenEdge e).1 = tag (petersenEdge e).2)
    {a b} (h : ConnectedByZeroEdges l skip a b) : tag a = tag b := by
  induction h with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨e,he,hs,ha | hb⟩ := step
    · have eq := same e he hs
      rw [ha] at eq
      exact ih.trans eq
    · have eq := same e he hs
      rw [hb] at eq
      exact ih.trans eq.symm

/-- A finite certificate for the rooted trees represented by the contracted edges. -/
structure Trees {n : ℕ} (l : PetersenEdge → ℕ) (label : PetersenVertex → Fin n) where
  parent : PetersenVertex → PetersenVertex
  up : PetersenVertex → PetersenEdge
  depth : PetersenVertex → ℕ
  side : PetersenEdge → PetersenVertex → Bool
  preserves : ∀ e, l e = 0 → label (petersenEdge e).1 = label (petersenEdge e).2
  climbs : ∀ a, 0 < depth a → depth (parent a) < depth a ∧ label (parent a) = label a ∧
    l (up a) = 0 ∧ Endpoints (petersenEdge (up a)) a (parent a)
  roots : ∀ a b, depth a = 0 → depth b = 0 → label a = label b → a = b
  crossing : ∀ e, l e = 0 → side e (petersenEdge e).1 ≠ side e (petersenEdge e).2
  closed : ∀ e f, l e = 0 → l f = 0 → f ≠ e →
    side e (petersenEdge f).1 = side e (petersenEdge f).2

theorem Trees.forest {n l label} (t : @Trees n l label) {e} (he : l e = 0) :
    ¬ ConnectedByZeroEdges l (some e) (petersenEdge e).1 (petersenEdge e).2 := by
  intro path
  apply t.crossing e he
  apply invariant (t.side e) l (some e) _ path
  intro f hf hne
  exact t.closed e f he hf (fun eq => hne (congrArg some eq))

theorem Trees.component {n l label} (t : @Trees n l label) (a b) :
    label a = label b ↔ ConnectedByZeroEdges l none a b := by
  constructor
  · have go : ∀ fuel a b, t.depth a + t.depth b ≤ fuel → label a = label b →
        ConnectedByZeroEdges l none a b := by
      intro fuel
      induction fuel with
      | zero =>
        intro a b bound eq
        have same := t.roots a b (by omega) (by omega) eq
        subst b
        exact .refl
      | succ fuel ih =>
        intro a b bound eq
        by_cases ha : 0 < t.depth a
        · obtain ⟨hd,hl,hzero,hedge⟩ := t.climbs a ha
          exact (Relation.ReflTransGen.single ⟨t.up a,hzero,by simp,hedge⟩).trans
            (ih (t.parent a) b (by omega) (hl.trans eq))
        · by_cases hb : 0 < t.depth b
          · obtain ⟨hd,hl,hzero,hedge⟩ := t.climbs b hb
            exact (ih a (t.parent b) (by omega) (eq.trans hl.symm)).tail
              ⟨t.up b,hzero,by simp,endpoints_flip hedge⟩
          · have same := t.roots a b (by omega) (by omega) eq
            subst b
            exact .refl
    exact go _ a b (le_refl _)
  · exact invariant label l none (fun e he _ => t.preserves e he)

private def original {l : PetersenEdge → ℕ} (h : ∀ e, l e ≤ 1) :
    RawVertex l → PetersenVertex
  | .inl v => v
  | .inr ⟨e,i⟩ => False.elim (by have := i.isLt; have := h e; omega)

private theorem original_cases {l : PetersenEdge → ℕ} (h : ∀ e, l e ≤ 1)
    (x : RawVertex l) : x = Sum.inl (original h x) := by
  cases x with
  | inl v => rfl
  | inr s => obtain ⟨e,i⟩ := s; have := i.isLt; have := h e; omega

noncomputable def forestGraph {n m : ℕ} {l : PetersenEdge → ℕ}
    (label : PetersenVertex → Fin n) (size : Fintype.card (NewEdge l) = m) : MultiGraph n m :=
  fun i =>
    let j := (Fintype.equivFinOfCardEq size).symm i
    (label (petersenEdge j.1).1, label (petersenEdge j.1).2)

/-- Physical labeling and endpoint conditions with the length vector kept explicit. -/
def HasLengths {n m : ℕ} (G : MultiGraph n m) (l : PetersenEdge → ℕ) : Prop :=
  ∃ (v : RawVertex l → Fin n) (edge : NewEdge l ≃ Fin m),
    (∀ e f, l e ≤ l f + 1) ∧
    (∀ e, l e = 0 → ¬ ConnectedByZeroEdges l (some e) (petersenEdge e).1 (petersenEdge e).2) ∧
    Function.Surjective v ∧
    (∀ x y, v x = v y ↔ x = y ∨ ∃ a b, x = .inl a ∧ y = .inl b ∧ ConnectedByZeroEdges l none a b) ∧
    ∀ j, Endpoints (G (edge j)) (v (chainVertex l j.1 j.2.val)) (v (chainVertex l j.1 (j.2.val+1)))

theorem forestGraph_fixed {n m : ℕ} {l : PetersenEdge → ℕ} {label : PetersenVertex → Fin n}
    (h : ∀ e, l e ≤ 1) (t : Trees l label) (onto : Function.Surjective label)
    (size : Fintype.card (NewEdge l) = m) :
    HasLengths (forestGraph label size) l := by
  classical
  let v : RawVertex l → Fin n := label ∘ original h
  let edge : NewEdge l ≃ Fin m := Fintype.equivFinOfCardEq size
  refine ⟨v,edge,?_,fun _ he => t.forest he,?_,?_,?_⟩
  · intro a b
    have := h a
    omega
  · intro i
    obtain ⟨a,ha⟩ := onto i
    exact ⟨.inl a,ha⟩
  · intro x y
    constructor
    · intro eq
      exact Or.inr ⟨original h x,original h y,original_cases h x,original_cases h y,
        (t.component _ _).mp eq⟩
    · rintro (rfl | ⟨a,b,rfl,rfl,hpath⟩)
      · rfl
      · exact (t.component a b).mpr hpath
  · intro j
    have one : l j.1 = 1 := by have := j.2.isLt; have := h j.1; omega
    have zero : j.2.val = 0 := by have := j.2.isLt; omega
    apply Or.inl
    change (label (petersenEdge (edge.symm (edge j)).1).1,
      label (petersenEdge (edge.symm (edge j)).1).2) = _
    rw [edge.symm_apply_apply,zero]
    simp [v,chainVertex,one,original]

/-- The upstream predicate for an explicitly certified forest of zero chains. -/
theorem forestGraph_balanced {n m : ℕ} {l : PetersenEdge → ℕ} {label : PetersenVertex → Fin n}
    (h : ∀ e, l e ≤ 1) (t : Trees l label) (onto : Function.Surjective label)
    (size : Fintype.card (NewEdge l) = m) :
    BalancedWeakSubdivision (forestGraph label size) := ⟨l,forestGraph_fixed h t onto size⟩

end ForestContractions
end OMA.S_arxiv_2407_20217

