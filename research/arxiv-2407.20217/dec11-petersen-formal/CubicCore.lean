import RegularCore
import KernelBalance

namespace OMA.S_arxiv_2407_20217.CutShift
open Finset GeneralChains
variable {n m : ℕ} {G : MultiGraph n m} {tag : Fin n → Fin n}

def Cubic (K : Kernel) :=
  (∀ v, (univ.filter (fun i => (K i).1 = v)).card +
    (univ.filter (fun i => (K i).2 = v)).card = 3) ∧ ToleratesTwo K

namespace FullCore
variable (h : FullCore G tag)

noncomputable def vertex (h : FullCore G tag) : PetersenVertex ≃ ↥(univ.image tag) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_coe,h.verts]; decide)

noncomputable def edge (h : FullCore G tag) : PetersenEdge ≃ ↥(roots G) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_coe,h.edges]; decide)

noncomputable def code (h : FullCore G tag) (x : Fin n) : PetersenVertex :=
  if hx : x ∈ univ.image tag then h.vertex.symm ⟨x,hx⟩ else (true,0)

theorem decode {x : Fin n} (hx : x ∈ univ.image tag) : (h.vertex (h.code x)).val = x := by
  simp [code,hx]

theorem encode (a : PetersenVertex) : h.code (h.vertex a).val = a := by
  simp [code,(h.vertex a).property]

noncomputable def graph (h : FullCore G tag) : Kernel := fun i =>
  (h.code (tag (G (h.edge i)).1), h.code (tag (G (h.edge i)).2))

theorem decoded (i) :
    ((h.vertex (h.graph i).1).val,(h.vertex (h.graph i).2).val) =
      (tag (G (h.edge i)).1,tag (G (h.edge i)).2) := by
  unfold graph
  exact Prod.ext (h.decode (mem_image_of_mem _ (mem_univ _))) (h.decode (mem_image_of_mem _ (mem_univ _)))

theorem regular (v : PetersenVertex) :
    (univ.filter (fun i => (h.graph i).1 = v)).card +
      (univ.filter (fun i => (h.graph i).2 = v)).card = 3 := by
  let u := (h.vertex v).val
  have eq (x : Fin n) : h.code (tag x) = v ↔ tag x = u := by
    constructor
    · intro a
      rw [← h.decode (mem_image_of_mem tag (mem_univ x)),a]
    · intro a
      rw [a]
      exact h.encode v
  have deg := (h.degree (h.vertex v).property).2
  unfold ports at deg
  rw [← Equiv.sum_comp h.edge] at deg
  simp only [sum_add_distrib,sum_boole,Nat.cast_id] at deg
  simpa only [graph,eq,u] using deg

noncomputable def lossSet (h : FullCore G tag) (B : Finset PetersenEdge) :=
  (B.map h.edge.toEmbedding).image Subtype.val

theorem in_loss (B : Finset PetersenEdge) (i : PetersenEdge) :
    (h.edge i).val ∈ h.lossSet B ↔ i ∈ B := by
  simp [lossSet]

private theorem project (B : Finset PetersenEdge) :
    CoreConnected G tag (h.lossSet B) → KernelSurvives h.graph B := by
  intro ok a b
  let R (u v : PetersenVertex) := ∃ i ∉ B, Endpoints (h.graph i) u v
  have lift {x y} (path : Relation.ReflTransGen (CoreStep G tag (h.lossSet B)) x y) :
      Relation.ReflTransGen R (h.code x) (h.code y) := by
    induction path with
    | refl => exact .refl
    | tail _ step ih =>
      apply ih.tail
      obtain ⟨e,he,up,ends⟩ := step
      let i := h.edge.symm ⟨e,he⟩
      have eq : h.edge i = ⟨e,he⟩ := h.edge.apply_symm_apply _
      have alive : i ∉ B := fun bad => up (by simpa only [eq] using (h.in_loss B i).mpr bad)
      refine ⟨i,alive,?_⟩
      unfold graph
      rw [eq]
      rcases ends with dir|rev
      · exact Or.inl (congrArg (Prod.map h.code h.code) dir)
      · exact Or.inr (congrArg (Prod.map h.code h.code) rev)
  simpa only [h.encode] using lift (ok _ (h.vertex a).property _ (h.vertex b).property)

theorem survives_iff (B : Finset PetersenEdge) :
    KernelSurvives h.graph B ↔ CoreConnected G tag (h.lossSet B) := by
  refine ⟨?_,h.project B⟩
  intro ok u hu v hv
  let d := fun x => (h.vertex x).val
  have lift {x y} (path : Relation.ReflTransGen
      (fun a b => ∃ i ∉ B, Endpoints (h.graph i) a b) x y) :
      Relation.ReflTransGen (CoreStep G tag (h.lossSet B)) (d x) (d y) := by
    induction path with
    | refl => exact .refl
    | tail _ step ih =>
      obtain ⟨i,up,ends⟩ := step
      apply ih.tail
      refine ⟨_,(h.edge i).property,mt (h.in_loss B i).mp up,?_⟩
      rw [← h.decoded i]
      rcases ends with dir|rev
      · exact Or.inl (congrArg (Prod.map d d) dir)
      · exact Or.inr (congrArg (Prod.map d d) rev)
  simpa only [d,h.decode hu,h.decode hv] using lift (ok (h.code u) (h.code v))

theorem cubic : Cubic h.graph := by
  classical
  refine ⟨h.regular,?_⟩
  intro B size
  apply (h.survives_iff B).mpr
  let P := h.lossSet B
  have small : P.card ≤ 2 := card_image_le.trans (by rw [card_map]; exact size)
  have sub : P ⊆ roots G := by
    intro i hi
    obtain ⟨e,_,rfl⟩ := mem_image.mp hi
    exact e.property
  apply (core_iff h.rel sub).mp
  rcases lt_or_eq_of_le small with less|two
  · by_cases empty : P = ∅
    · rw [empty,compl_empty]
      exact Network.extend_connected (subset_univ _) (h.robust (h.edge (0,0)).val)
    · have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
      obtain ⟨i,eq⟩ := card_eq_one.mp (show P.card = 1 by omega)
      have same : Pᶜ = univ.erase i := by ext; simp [eq]
      rw [same]
      exact h.robust i
  · obtain ⟨i,j,_,eq⟩ := card_eq_two.mp two
    have same : Pᶜ = (univ.erase i).erase j := by ext; simp [eq,and_comm]
    rw [same]
    exact roots_survive_two h.robust (sub (by simp [eq])) (sub (by simp [eq]))

end FullCore
end OMA.S_arxiv_2407_20217.CutShift

#print axioms OMA.S_arxiv_2407_20217.CutShift.FullCore.cubic
