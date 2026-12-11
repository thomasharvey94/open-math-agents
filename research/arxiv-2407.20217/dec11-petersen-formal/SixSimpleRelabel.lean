import SixSimpleOrbit

namespace OMA.S_arxiv_2407_20217.SixSimple

open Finset
set_option maxHeartbeats 2000000
/-- Physical links are non-loops and select distinct unordered pairs of sites. -/
def Simple (G : MultiGraph 6 11) : Prop :=
  (∀ i, (G i).1 ≠ (G i).2) ∧ Function.Injective (kind ∘ G)

theorem simple_reps : ∀ s, Simple (rep s) := by
  unfold Simple Function.Injective
  decide +kernel

private theorem decode : ∀ p q : Fin 6 × Fin 6,
    p.1 ≠ p.2 → q.1 ≠ q.2 → kind p = kind q → Endpoints p q.1 q.2 := by
  unfold Endpoints
  decide +kernel

private theorem kind_ends : ∀ p q : Fin 6 × Fin 6,
    Endpoints p q.1 q.2 → kind p = kind q := by
  unfold Endpoints
  decide +kernel

/-- The pair encoding introduces no restriction beyond simplicity. -/
theorem simple_iff (G : MultiGraph 6 11) : Simple G ↔
    (∀ i, (G i).1 ≠ (G i).2) ∧ (∀ i j, Endpoints (G i) (G j).1 (G j).2 → i = j) := by
  constructor
  · rintro ⟨loopless,inj⟩
    exact ⟨loopless,fun i j h => inj (kind_ends (G i) (G j) h)⟩
  · rintro ⟨loopless,unique⟩
    exact ⟨loopless,fun {i j} h => unique i j (decode (G i) (G j) (loopless i) (loopless j) h)⟩

private noncomputable def vertex (i : Index) : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective (perm i) (Finite.injective_iff_bijective.mp
    (show Function.LeftInverse (inverse i) (perm i) from (checked i).2.1).injective)

private theorem match_rep {G : MultiGraph 6 11} (simple : Simple G) (t : Index)
    (h : omitted t = (univ.image (kind ∘ G))ᶜ) :
    Nonempty (MultiGraphRelabel (rep (shape t)) G) := by
  let H := rep (shape t)
  let v := vertex t
  have included (i : Fin 11) : ∃ j, Endpoints (G j) (v (H i).1) (v (H i).2) := by
    have step := (checked t).2.2 i
    rw [h,mem_compl,not_not] at step
    obtain ⟨j,_,eq⟩ := mem_image.mp step
    have nonloop := (simple_reps (shape t)).1 i
    exact ⟨j,decode (G j) (v (H i).1,v (H i).2) (simple.1 j)
      (fun eq => nonloop (v.injective eq)) eq⟩
  choose f hf using included
  have inj : Function.Injective f := by
    intro i j eq
    have same : G (f i) = G (f j) := congrArg G eq
    have hi := hf i
    rw [same] at hi
    have pairEq : Endpoints (H i) (H j).1 (H j).2 := by
      rcases hi with h|h <;> rcases hf j with g|g
      · have z := Prod.mk.inj (h.symm.trans g)
        exact Or.inl (Prod.ext (v.injective z.1) (v.injective z.2))
      · have z := Prod.mk.inj (h.symm.trans g)
        exact Or.inr (Prod.ext (v.injective z.1) (v.injective z.2))
      · have z := Prod.mk.inj (h.symm.trans g)
        exact Or.inr (Prod.ext (v.injective z.2) (v.injective z.1))
      · have z := Prod.mk.inj (h.symm.trans g)
        exact Or.inl (Prod.ext (v.injective z.2) (v.injective z.1))
    exact (simple_reps (shape t)).2 (kind_ends _ _ pairEq)
  exact ⟨MultiGraphRelabel.ofEndpoints v (Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)) hf⟩

theorem classify (G : MultiGraph 6 11) (simple : Simple G) :
    ∃ s : Shape, Nonempty (MultiGraphRelabel (rep s) G) := by
  let S := (univ.image (kind ∘ G))ᶜ
  have size : S.card = 4 := by
    unfold S
    rw [card_compl,card_image_of_injective _ simple.2,card_univ]
    decide
  obtain ⟨t,ht⟩ := covered S size
  exact ⟨shape t,match_rep simple t ht⟩

end OMA.S_arxiv_2407_20217.SixSimple
#print axioms OMA.S_arxiv_2407_20217.SixSimple.classify
