import ChainReliability

namespace OMA.S_arxiv_2407_20217.PositiveChains

open scoped BigOperators
open Operating

/-- Loops and repeated endpoints are allowed among the available labeled edges. -/
theorem card_vertices_le_operating_edges {V E : Type} [Fintype V] [Nonempty V]
    (available : Finset E) (ends : E → V × V)
    (connected : AllReach (fun x y => ∃ e ∈ available, Endpoints (ends e) x y)) :
    Fintype.card V ≤ available.card + 1 := by
  classical
  let unordered (p : V × V) := Sym2.mk p.1 p.2
  let Q := available.image (fun e => unordered (ends e))
  let G := SimpleGraph.fromEdgeSet (↑Q : Set (Sym2 V))
  have lift {x y : V} (h : ∃ e ∈ available, Endpoints (ends e) x y) :
      Sym2.ToRel (↑Q : Set (Sym2 V)) x y := by
    obtain ⟨e, he, eq | eq⟩ := h
    · exact Finset.mem_image.mpr ⟨e,he,congrArg unordered eq⟩
    · exact Finset.mem_image.mpr ⟨e,he,(congrArg unordered eq).trans Sym2.eq_swap⟩
  have hG : G.Connected := by
    constructor
    intro x y
    change (SimpleGraph.fromEdgeSet (↑Q : Set (Sym2 V))).Reachable x y
    rw [SimpleGraph.reachable_fromEdgeSet_eq_reflTransGen_toRel]
    have path := connected x y
    induction path with
    | refl => exact .refl
    | tail _ step ih => exact ih.tail (lift step)
  have subset : G.edgeFinset ⊆ Q := by
    intro q hq
    have hm : q ∈ G.edgeSet := by simpa using hq
    have hd : q ∈ (↑Q : Set (Sym2 V)) \ Sym2.diagSet := by
      simpa only [G,SimpleGraph.edgeSet_fromEdgeSet] using hm
    exact hd.1
  calc
    Fintype.card V ≤ G.edgeFinset.card+1 := by
      simpa only [Nat.card_eq_fintype_card, ← G.edgeFinset_card] using
        hG.card_vert_le_card_edgeSet_add_one
    _ ≤ Q.card+1 := Nat.add_le_add_right (Finset.card_le_card subset) _
    _ ≤ available.card+1 := Nat.add_le_add_right Finset.card_image_le _

theorem kernelSurvives_card_le {broken : Finset PetersenEdge} (h : KernelSurvives broken) :
    broken.card ≤ 6 := by
  have all : AllReach (fun x y => ∃ e ∈ brokenᶜ, Endpoints (petersenEdge e) x y) := by
    simpa [KernelSurvives,Finset.mem_compl] using h
  have count := card_vertices_le_operating_edges brokenᶜ petersenEdge all
  have v : Fintype.card PetersenVertex = 10 := by decide
  have e : Fintype.card PetersenEdge = 15 := by decide
  rw [v,Finset.card_compl,e] at count
  omega

theorem deletionCoefficient_eq_zero {k : ℕ} (hk : 6 < k) (length : PetersenEdge → ℕ) :
    deletionCoefficient length k = 0 := by
  classical
  unfold deletionCoefficient
  apply Finset.sum_eq_zero
  intro S hS
  obtain ⟨card,connected⟩ := Finset.mem_filter.mp hS
  have bound := kernelSurvives_card_le connected
  have size := (Finset.mem_powersetCard.mp card).2
  omega

/-- Exactly seven coefficients suffice, irrespective of the size or labels of the positive subdivision. -/
theorem reliability_seven {length : PetersenEdge → ℕ} (hpos : ∀ e, 0 < length e)
    {n m : ℕ} (vertex : RawVertex length ≃ Fin n) (edge : NewEdge length ≃ Fin m) (p : ℝ) :
    reliability (graphOfLabels length vertex edge) p =
      ∑ k ∈ Finset.range 7, (deletionCoefficient length k : ℝ) * p^(m-k) * (1-p)^k := by
  have total : m = ∑ e, length e := by
    have c : Fintype.card (NewEdge length) = m := by simpa using Fintype.card_congr edge
    exact c.symm.trans (card_newEdge length)
  have lower : (15 : ℕ) ≤ m := by
    rw [total]
    calc
      (15 : ℕ) = ∑ _ : PetersenEdge, 1 := by decide
      _ ≤ _ := Finset.sum_le_sum fun e _ => hpos e
  rw [reliability_graphOfLabels hpos vertex edge]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k _ h
  have hk : 6 < k := by simp only [Finset.mem_range] at h; omega
  simp [deletionCoefficient_eq_zero hk]

/-- Add one physical link to a chosen corridor. -/
def extraUnit (base : PetersenEdge → ℕ) (chosen e : PetersenEdge) : ℕ :=
  base e + if e = chosen then 1 else 0

/-- Increase in the degree-k deletion count from one extra link on this specific corridor. -/
noncomputable def unitGain (base : PetersenEdge → ℕ) (chosen : PetersenEdge) (k : ℕ) : ℕ := by
  classical
  exact ∑ S ∈ ((Finset.univ : Finset PetersenEdge).powersetCard k).filter KernelSurvives,
    if chosen ∈ S then ∏ e ∈ S.erase chosen, base e else 0

theorem deletionCoefficient_add_unit (base : PetersenEdge → ℕ) (chosen : PetersenEdge) (k : ℕ) :
    deletionCoefficient (extraUnit base chosen) k =
      deletionCoefficient base k + unitGain base chosen k := by
  classical
  unfold deletionCoefficient unitGain
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  by_cases present : chosen ∈ S
  · rw [if_pos present, ← Finset.mul_prod_erase S (extraUnit base chosen) present,
      ← Finset.mul_prod_erase S base present]
    have other : (∏ e ∈ S.erase chosen, extraUnit base chosen e) = ∏ e ∈ S.erase chosen, base e := by
      exact Finset.prod_congr rfl fun e he => by simp [extraUnit,(Finset.mem_erase.mp he).1]
    rw [other]
    simp [extraUnit, add_mul]
  · rw [if_neg present, add_zero]
    apply Finset.prod_congr rfl
    intro e he
    have ne : e ≠ chosen := fun h => present (h ▸ he)
    simp [extraUnit,ne]

private theorem extraUnit_pos {base : PetersenEdge → ℕ} (h : ∀ e, 0 < base e) (chosen e) :
    0 < extraUnit base chosen e := by
  have := h e
  unfold extraUnit
  omega

/-- At fixed total length, the difference between the two cable placements is exactly
the seven-term weighted difference of their one-unit gains. -/
theorem reliability_exchange {base : PetersenEdge → ℕ} (hpos : ∀ e, 0 < base e)
    (a b : PetersenEdge) {na nb m : ℕ}
    (va : RawVertex (extraUnit base a) ≃ Fin na) (ea : NewEdge (extraUnit base a) ≃ Fin m)
    (vb : RawVertex (extraUnit base b) ≃ Fin nb) (eb : NewEdge (extraUnit base b) ≃ Fin m) (p : ℝ) :
    reliability (graphOfLabels (extraUnit base b) vb eb) p -
        reliability (graphOfLabels (extraUnit base a) va ea) p =
      ∑ k ∈ Finset.range 7, ((unitGain base b k : ℝ) - (unitGain base a k : ℝ)) *
        p^(m-k) * (1-p)^k := by
  rw [reliability_seven (extraUnit_pos hpos b) vb eb, reliability_seven (extraUnit_pos hpos a) va ea,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [deletionCoefficient_add_unit, deletionCoefficient_add_unit]
  push_cast
  ring

theorem reliability_exchange_le {base : PetersenEdge → ℕ} (hpos : ∀ e, 0 < base e)
    (a b : PetersenEdge) {na nb m : ℕ}
    (va : RawVertex (extraUnit base a) ≃ Fin na) (ea : NewEdge (extraUnit base a) ≃ Fin m)
    (vb : RawVertex (extraUnit base b) ≃ Fin nb) (eb : NewEdge (extraUnit base b) ≃ Fin m)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : ∀ k < 7, unitGain base a k ≤ unitGain base b k) :
    reliability (graphOfLabels (extraUnit base a) va ea) p ≤
        reliability (graphOfLabels (extraUnit base b) vb eb) p := by
  rw [← sub_nonneg, reliability_exchange hpos a b va ea vb eb]
  apply Finset.sum_nonneg
  intro k hk
  have gain : (unitGain base a k : ℝ) ≤ (unitGain base b k : ℝ) := by
    exact_mod_cast hg k (Finset.mem_range.mp hk)
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr gain) (pow_nonneg hp _))
    (pow_nonneg (sub_nonneg.mpr hp') _)

end OMA.S_arxiv_2407_20217.PositiveChains

#print axioms OMA.S_arxiv_2407_20217.PositiveChains.card_vertices_le_operating_edges
#print axioms OMA.S_arxiv_2407_20217.PositiveChains.reliability_seven
#print axioms OMA.S_arxiv_2407_20217.PositiveChains.reliability_exchange
#print axioms OMA.S_arxiv_2407_20217.PositiveChains.reliability_exchange_le
