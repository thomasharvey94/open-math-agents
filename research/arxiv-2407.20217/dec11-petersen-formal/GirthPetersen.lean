import GirthLinks

namespace OMA.S_arxiv_2407_20217.Girth
open GeneralChains CutShift

variable {K : Kernel}

/-- The outer pentagon starts at the root. Its two incident edges are the
first two branches, with the spoke as the third branch. -/
private def place (v : PetersenVertex) : Slot :=
  let r : Slot := .inl ()
  let a (i : Fin 3) : Slot := .inr (.inl i)
  let l (i : Fin 3) (t : Bool) : Slot := .inr (.inr (i,t))
  if v.1 then ![a 2,l 0 true,l 2 false,l 2 true,l 1 true] v.2
  else ![r,a 0,l 0 false,l 1 false,a 1] v.2

private theorem place_injective : Function.Injective place := by
  unfold Function.Injective
  decide +kernel

private theorem canonical_simple :
    ∀ i j, Endpoints (petersenEdge i) (petersenEdge j).1 (petersenEdge j).2 → i = j := by
  unfold Endpoints
  decide +kernel

private theorem embedding (h : Cubic K) (tri : TriangleFree K) (sq : SquareFree K) :
    ∃ ρ : Equiv.Perm PetersenVertex,
      ∀ i, Adj K (ρ (petersenEdge i).1) (ρ (petersenEdge i).2) := by
  obtain ⟨F,first,second,third⟩ := canonical h tri sq
  let ρ := Equiv.ofBijective (F.node ∘ place) (Finite.injective_iff_bijective.mp
    ((F.node_bijective h tri sq).1.comp place_injective))
  refine ⟨ρ,?_⟩
  rintro ⟨i,j⟩
  change Fin 5 at j
  fin_cases i <;> fin_cases j
  · exact F.branch 0
  · exact F.tip 0 false
  · exact first false
  · exact (F.tip 1 false).symm
  · exact (F.branch 1).symm
  · exact F.tip 2 false
  · exact second true
  · exact (third true).symm
  · exact (F.tip 2 true).symm
  · exact (first true).symm
  · exact F.branch 2
  · exact F.tip 0 true
  · exact second false
  · exact third false
  · exact F.tip 1 true

/-- A three-edge-connected cubic kernel on ten vertices with no triangles or
squares is the Petersen graph, including an explicit correspondence of link
labels up to orientation. -/
theorem petersen (h : Cubic K) (tri : TriangleFree K) (sq : SquareFree K) :
    ∃ (v : Equiv.Perm PetersenVertex) (e : Equiv.Perm PetersenEdge),
      ∀ i, Endpoints (petersenEdge (e i)) (v (K i).1) (v (K i).2) := by
  obtain ⟨ρ,edges⟩ := embedding h tri sq
  unfold Adj at edges
  choose f hf using edges
  have inj : Function.Injective f := by
    intro i j eq
    have hi := hf i
    rw [eq] at hi
    apply canonical_simple
    rcases hi with a|a <;> rcases hf j with b|b
    · have z := Prod.mk.inj (a.symm.trans b)
      exact Or.inl (Prod.ext (ρ.injective z.1) (ρ.injective z.2))
    · have z := Prod.mk.inj (a.symm.trans b)
      exact Or.inr (Prod.ext (ρ.injective z.1) (ρ.injective z.2))
    · have z := Prod.mk.inj (a.symm.trans b)
      exact Or.inr (Prod.ext (ρ.injective z.2) (ρ.injective z.1))
    · have z := Prod.mk.inj (a.symm.trans b)
      exact Or.inl (Prod.ext (ρ.injective z.2) (ρ.injective z.1))
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨ρ.symm,e.symm,?_⟩
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [e.symm_apply_apply]
  change Endpoints (petersenEdge i) (ρ.symm (K (f i)).1) (ρ.symm (K (f i)).2)
  rcases hf i with dir|rev
  · exact Or.inl (by simp [dir])
  · exact Or.inr (by simp [rev])

end OMA.S_arxiv_2407_20217.Girth

#print axioms OMA.S_arxiv_2407_20217.Girth.petersen
