import Distillation
import PathTrail
import JoinPaths

namespace OMA.S_arxiv_2407_20217.CutShift
open Finset GeneralChains Assemble Network
variable {n m : ℕ} {G : MultiGraph n m} {tag : Fin n → Fin n}

noncomputable def family (r : Robust G) (i : ↥(roots G)) :=
  univ.filter (fun j => leader r j = i.val)

theorem family_size (r : Robust G) (i : ↥(roots G)) :
    (family r i).card = width r i := by
  classical
  let f : ↥(family r i) → {j // route r j = i} :=
    fun j => ⟨j.val,Subtype.ext (mem_filter.mp j.property).2⟩
  have bij : Function.Bijective f := by
    constructor
    · intro j k eq
      have hv := congrArg Subtype.val eq
      exact Subtype.ext hv
    · intro j
      exact ⟨⟨j.val,mem_filter.mpr ⟨mem_univ _,congrArg Subtype.val j.property⟩⟩,rfl⟩
  have size := Fintype.card_congr (Equiv.ofBijective f bij)
  rwa [Fintype.card_coe] at size

def Routed (h : FullCore G tag) :=
  ∃ node : ↥(univ.image tag) → Fin n,
    ∀ i : ↥(roots G), Trail G (family h.robust i)
      (node (point tag (G i).1)) (node (point tag (G i).2))

def Liftable (G : MultiGraph n m) (K : Kernel) (x : PetersenEdge → ℕ) :=
  ∀ (v : Equiv.Perm PetersenVertex) (e : Equiv.Perm PetersenEdge),
    (∀ i, Endpoints (petersenEdge (e i)) (v (K i).1) (v (K i).2)) → (∀ i, 0 < x i) →
    let y := x ∘ e.symm
    ∃ (w : RawVertex y ≃ Fin n) (j : NewEdge y ≃ Fin m),
      ∀ i, Endpoints (G (j i)) (w (chainVertex y i.1 i.2.val)) (w (chainVertex y i.1 (i.2.val+1)))

theorem FullCore.liftable {J : MultiGraph n (n+5)} (h : FullCore J tag) (hn : 10 ≤ n)
    (conn : ConnectedWith J univ) (runs : Routed h) : Liftable J h.graph h.lengths := by
  classical
  intro v e matchEnds pos
  obtain ⟨node,paths⟩ := runs
  let y := h.lengths ∘ e.symm
  let base := fun u => node (h.vertex (v.symm u))
  let S := fun i => family h.robust (h.edge (e.symm i))
  have sum : ∑ i, y i = n+5 := (Equiv.sum_comp e.symm h.lengths).trans h.length_sum
  refine Assemble.join hn J conn y (fun _ => pos _) sum base S
    (fun i => family_size _ _) ?_ ?_
  · intro j
    let z := route h.robust j
    refine ⟨e (h.edge.symm z),?_⟩
    simp [S,family,z,route]
  · intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    have left : base (v (h.graph j).1) = node (point tag (J (h.edge j)).1) := by
      simp only [base,Equiv.symm_apply_apply]
      exact congrArg node (Subtype.ext (congrArg Prod.fst (h.decoded j)))
    have right : base (v (h.graph j).2) = node (point tag (J (h.edge j)).2) := by
      simp only [base,Equiv.symm_apply_apply]
      exact congrArg node (Subtype.ext (congrArg Prod.snd (h.decoded j)))
    unfold S
    rw [e.symm_apply_apply]
    rcases matchEnds j with dir|rev
    · rw [dir]
      simp only [left,right]
      exact paths _
    · rw [rev]
      simp only [left,right]
      exact (paths _).symm

/-- A positive expansion needs no auxiliary edge, hence has a full
quotient. Recovering its routes suffices for the label clause of H1. -/
theorem finish_h1 {J : MultiGraph n (n+5)} (hn : 10 ≤ n) (conn : ConnectedWith J univ)
    (routes : ∀ {f : Fin n → Fin n} (h : FullCore J f), Routed h) :
    (∃ H : MultiGraph n (n+5), ConnectedWith H univ ∧
      ∀ p : ℝ, 0 < p → p < 1 → reliability J p < reliability H p) ∨
    ∃ (K : Kernel) (x : PetersenEdge → ℕ), Cubic K ∧ (∑ i, x i) = n+5 ∧
      (∀ p : ℝ, reliability J p = ∑ k ∈ range 7,
        (deletionCoefficient K x k : ℝ)*p^(n+5-k)*(1-p)^k) ∧ Liftable J K x := by
  rcases all_layouts conn rfl with better|⟨K,x,cubic,size,_,poly,full⟩
  · exact Or.inl better
  refine Or.inr ⟨K,x,cubic,size,poly,?_⟩
  intro v e matched pos
  obtain ⟨f,h,rfl,rfl⟩ := full pos
  exact h.liftable hn conn (routes h) v e matched pos

end OMA.S_arxiv_2407_20217.CutShift
#print axioms OMA.S_arxiv_2407_20217.CutShift.finish_h1
