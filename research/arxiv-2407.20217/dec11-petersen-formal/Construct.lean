import NetworkStatement

namespace OMA.S_arxiv_2407_20217
open scoped BigOperators

namespace PositiveChains

theorem card_newEdge (length : PetersenEdge → ℕ) :
    Fintype.card (NewEdge length) = ∑ e, length e := by
  simp [NewEdge, Fintype.card_sigma]

theorem card_rawVertex (length : PetersenEdge → ℕ) (hpos : ∀ e, 0 < length e) :
    Fintype.card (RawVertex length) = (∑ e, length e) - 5 := by
  have total : (∑ e, (length e - 1)) + 15 = ∑ e, length e := by
    calc
      _ = (∑ e, (length e - 1)) + ∑ _ : PetersenEdge, 1 := by
        congr 1
      _ = ∑ e, (length e - 1 + 1) := Finset.sum_add_distrib.symm
      _ = _ := Finset.sum_congr rfl fun e _ => by have := hpos e; omega
  have card : Fintype.card PetersenVertex = 10 := by decide
  simp only [RawVertex, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, card]
  omega

def graphOfLabels (length : PetersenEdge → ℕ) {n m : ℕ}
    (vertex : RawVertex length ≃ Fin n) (edge : NewEdge length ≃ Fin m) :
    MultiGraph n m := fun i =>
  let a := edge.symm i
  (vertex (chainVertex length a.1 a.2.val), vertex (chainVertex length a.1 (a.2.val + 1)))

theorem zero_eq {length : PetersenEdge → ℕ} (hpos : ∀ e, 0 < length e)
    {skip : Option PetersenEdge} {a b : PetersenVertex}
    (h : ConnectedByZeroEdges length skip a b) : a = b := by
  induction h with
  | refl => rfl
  | tail _ h _ =>
    obtain ⟨e, he, -⟩ := h
    exact (Nat.ne_of_gt (hpos e) he).elim

theorem balanced_graphOfLabels (length : PetersenEdge → ℕ) (hpos : ∀ e, 0 < length e)
    (hbal : ∀ e f, length e ≤ length f + 1) {n m : ℕ}
    (vertex : RawVertex length ≃ Fin n) (edge : NewEdge length ≃ Fin m) :
    BalancedWeakSubdivision (graphOfLabels length vertex edge) := by
  refine ⟨length, vertex, edge, hbal, ?_, vertex.surjective, ?_, ?_⟩
  · exact fun e he => (Nat.ne_of_gt (hpos e) he).elim
  · intro x y
    constructor
    · exact fun h => Or.inl (vertex.injective h)
    · rintro (rfl | ⟨a, b, rfl, rfl, h⟩)
      · rfl
      · rw [zero_eq hpos h]
  · intro a
    apply Or.inl
    unfold graphOfLabels
    rw [Equiv.symm_apply_apply]

noncomputable def graph (length : PetersenEdge → ℕ) (hpos : ∀ e, 0 < length e) :
    MultiGraph ((∑ e, length e) - 5) (∑ e, length e) :=
  graphOfLabels length (Fintype.equivFinOfCardEq (card_rawVertex length hpos))
    (Fintype.equivFinOfCardEq (card_newEdge length))

theorem balanced_graph (length : PetersenEdge → ℕ) (hpos : ∀ e, 0 < length e)
    (hbal : ∀ e f, length e ≤ length f + 1) :
    BalancedWeakSubdivision (graph length hpos) :=
  balanced_graphOfLabels length hpos hbal _ _

/-- Paths through every interior relay, including the endpoints of each full corridor. -/
theorem connected_graphOfLabels (length : PetersenEdge → ℕ) (hpos : ∀ e, 0 < length e)
    {n m : ℕ} (vertex : RawVertex length ≃ Fin n) (edge : NewEdge length ≃ Fin m) :
    ConnectedWith (graphOfLabels length vertex edge) Finset.univ := by
  let Step (a b : Fin n) := ∃ i ∈ (Finset.univ : Finset (Fin m)),
    Endpoints (graphOfLabels length vertex edge i) a b
  let Reach := Relation.ReflTransGen Step
  have backward {a b} (hab : Reach a b) : Reach b a := by
    induction hab with
    | refl => exact .refl
    | tail _ step ih =>
      obtain ⟨i, hi, hor⟩ := step
      exact (Relation.ReflTransGen.single (show Step _ _ from ⟨i, hi, hor.symm⟩)).trans ih
  have chain (e : PetersenEdge) (j : ℕ) (hj : j ≤ length e) :
      Reach (vertex (.inl (petersenEdge e).1)) (vertex (chainVertex length e j)) := by
    induction j with
    | zero => simpa [chainVertex] using (Relation.ReflTransGen.refl (r := Step)
                  (a := vertex (.inl (petersenEdge e).1)))
    | succ j ih =>
      let a : NewEdge length := ⟨e, ⟨j, by omega⟩⟩
      apply Relation.ReflTransGen.tail (ih (by omega))
      refine ⟨edge a, Finset.mem_univ _, Or.inl ?_⟩
      unfold graphOfLabels
      rw [Equiv.symm_apply_apply]
  have kernel (e : PetersenEdge) :
      Reach (vertex (.inl (petersenEdge e).1)) (vertex (.inl (petersenEdge e).2)) := by
    simpa [chainVertex, Nat.ne_of_gt (hpos e)] using chain e (length e) le_rfl
  let root := vertex (.inl (false,0))
  have outerStep (i : ZMod 5) :
      Reach (vertex (.inl (false,i))) (vertex (.inl (false,i+1))) := by
    simpa [petersenEdge] using kernel (0,i)
  have outer (i : ZMod 5) : Reach root (vertex (.inl (false,i))) := by
    have h1 := outerStep 0
    have h2 := h1.trans (outerStep 1)
    have h3 := h2.trans (outerStep 2)
    have h4 := h3.trans (outerStep 3)
    fin_cases i <;> first | exact .refl | exact h1 | exact h2 | exact h3 | exact h4
  have original (v : PetersenVertex) : Reach root (vertex (.inl v)) := by
    rcases v with ⟨b,i⟩
    cases b with
    | false => exact outer i
    | true =>
      apply (outer i).trans
      simpa [petersenEdge] using kernel (2,i)
  have all (v : RawVertex length) : Reach root (vertex v) := by
    rcases v with v | ⟨e,i⟩
    · exact original v
    · apply (original (petersenEdge e).1).trans
      have hi := i.isLt
      simpa [chainVertex, hi] using chain e (i.val+1) (by omega)
  intro a b
  obtain ⟨x,rfl⟩ := vertex.surjective a
  obtain ⟨y,rfl⟩ := vertex.surjective b
  exact (backward (all x)).trans (all y)

def plannerLength (q : ℕ) (long : Finset PetersenEdge) (e : PetersenEdge) : ℕ :=
  q + if e ∈ long then 1 else 0

theorem planner_sum (q : ℕ) (long : Finset PetersenEdge) :
    ∑ e, plannerLength q long e = 15*q + long.card := by
  simp [plannerLength, Finset.sum_add_distrib, Fintype.card_prod, ZMod.card]

theorem planner_exists (q : ℕ) (hq : 0 < q) (long : Finset PetersenEdge) :
    ∃ G : MultiGraph (15*q + long.card - 5) (15*q + long.card),
      ConnectedWith G Finset.univ ∧ BalancedWeakSubdivision G := by
  have pos (e) : 0 < plannerLength q long e := by unfold plannerLength; omega
  have bal (e f) : plannerLength q long e ≤ plannerLength q long f + 1 := by
    unfold plannerLength
    split <;> split <;> omega
  rw [← planner_sum]
  exact ⟨graph _ pos, connected_graphOfLabels _ pos _ _, balanced_graph _ pos bal⟩

/-- The planner numbers the edges in lexicographic order of their endpoint pairs.
The upstream indices give the outer edges, the inner edges, and the spokes. -/
def plannerEdge : Fin 15 → PetersenEdge :=
  ![(0,0),(0,4),(2,0),(0,1),(2,1),(0,2),(2,2),(0,3),(2,3),(2,4),
    (1,0),(1,3),(1,1),(1,4),(1,2)]

private def sortedEndpoints : Fin 15 → ℕ × ℕ :=
  ![(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,4),(3,8),(4,9),
    (5,7),(5,8),(6,8),(6,9),(7,9)]

private def vertexNumber (v : PetersenVertex) : ℕ := (if v.1 then 5 else 0) + v.2.val

theorem plannerEdge_matches : ∀ i, let e := petersenEdge (plannerEdge i)
    Endpoints (sortedEndpoints i) (vertexNumber e.1) (vertexNumber e.2) := by
  unfold Endpoints
  decide

theorem plannerEdge_bijective : Function.Bijective plannerEdge := by
  constructor <;> decide

def longEdges (indices : Finset (Fin 15)) : Finset PetersenEdge :=
  indices.map ⟨plannerEdge, plannerEdge_bijective.injective⟩

/-- A planner mask of the required size gives a connected, balanced candidate for
the exact graph type appearing in the project's all-terminal conjecture. -/
theorem planner_for_terminal_budget (n : ℕ) (hn : 10 ≤ n) (indices : Finset (Fin 15))
    (hcard : indices.card = (n+5)%15) :
    ∃ G : MultiGraph n (n+5), ConnectedWith G Finset.univ ∧ BalancedWeakSubdivision G := by
  have hq : 0 < (n+5)/15 := by omega
  have hsize : (longEdges indices).card = indices.card := Finset.card_map _
  have total : 15*((n+5)/15) + (longEdges indices).card = n+5 := by omega
  have candidate := planner_exists ((n+5)/15) hq (longEdges indices)
  rw [total, Nat.add_sub_cancel] at candidate
  exact candidate

end PositiveChains
end OMA.S_arxiv_2407_20217

#print axioms OMA.S_arxiv_2407_20217.PositiveChains.planner_exists
#print axioms OMA.S_arxiv_2407_20217.PositiveChains.plannerEdge_matches
#print axioms OMA.S_arxiv_2407_20217.PositiveChains.planner_for_terminal_budget

