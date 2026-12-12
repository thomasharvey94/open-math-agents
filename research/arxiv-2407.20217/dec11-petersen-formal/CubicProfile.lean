import CubicCore
import RareDesign

namespace OMA.S_arxiv_2407_20217.CutShift
open GeneralChains Finset PairDesign Network
open scoped Topology
variable {n m : ℕ} {G : MultiGraph n m} {tag : Fin n → Fin n}

namespace FullCore
variable (h : FullCore G tag)

noncomputable def lengths (h : FullCore G tag) (e : PetersenEdge) := width h.robust (h.edge e)

theorem length_sum : ∑ e, h.lengths e = m := by
  unfold lengths
  rw [Equiv.sum_comp h.edge,width_sum]

theorem label_test (D : Finset (Fin m)) :
    ConnectedWith G Dᶜ ↔ Set.InjOn (leader h.robust) ↑D ∧
      CoreConnected G tag (D.image (leader h.robust)) := by
  rw [project_failures h.robust D,core_iff h.rel (retained_labels h.robust D)]

theorem reindex (k : ℕ) :
    deletionCoefficient h.graph h.lengths k = coreCoeff h.robust tag k := by
  classical
  unfold deletionCoefficient coreCoeff
  apply sum_bij (fun B _ => B.map h.edge.toEmbedding)
  · intro B hb
    obtain ⟨size,ok⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map,(mem_powersetCard.mp size).2]⟩,
      (h.survives_iff _).mp ok⟩
  · exact fun _ _ _ _ eq => map_injective _ eq
  · intro A ha
    obtain ⟨size,ok⟩ := mem_filter.mp ha
    have back : (A.map h.edge.symm.toEmbedding).map h.edge.toEmbedding = A := by ext; simp
    refine ⟨A.map h.edge.symm.toEmbedding,mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _,by rw [card_map,(mem_powersetCard.mp size).2]⟩,?_⟩,back⟩
    apply (h.survives_iff _).mpr
    unfold lossSet
    rw [back]
    exact ok
  · intro B _
    rw [prod_map]
    rfl

theorem exact_count (k : ℕ) :
    (successful G k).card = deletionCoefficient h.graph h.lengths k := by
  rw [label_count G (physical h.robust),core_count h.robust tag h.label_test,h.reindex]

theorem polynomial (surplus : m = n + 5) (p : ℝ) :
    reliability G p = ∑ k ∈ range 7,
      (deletionCoefficient h.graph h.lengths k : ℝ)*p^(m-k)*(1-p)^k := by
  simp only [h.reindex]
  exact core_formula h.robust tag h.label_test surplus p

end FullCore

/-- When the pair optimum is attained the original network's exact polynomial
already has a balanced positive, three-edge-connected cubic representative. -/
theorem balanced_cubic_profile (ideal : Ideal G) (surplus : m = n+5) :
    ∃ (K : Kernel) (x : PetersenEdge → ℕ), Cubic K ∧ (∑ i,x i) = m ∧
      (∀ i, 0 < x i) ∧ (∀ i j, x i ≤ x j+1) ∧
      (∀ k, (successful G k).card = deletionCoefficient K x k) ∧
      (∀ p : ℝ, reliability G p = ∑ k ∈ range 7, (deletionCoefficient K x k : ℝ)*p^(m-k)*(1-p)^k) := by
  obtain ⟨r,hf,bal⟩ := ideal
  obtain ⟨tag,h⟩ := full_of_fifteen r surplus hf
  refine ⟨h.graph,h.lengths,h.cubic,h.length_sum,fun i => width_pos h.robust _,?_,
    h.exact_count,h.polynomial surplus⟩
  intro i j
  have one := bal (h.edge i) (mem_univ _)
  have two := bal (h.edge j) (mem_univ _)
  dsimp only at one two
  change width r (h.edge i) ≤ width r (h.edge j) + 1
  omega

/-- For a fixed number of sites, the same high-survival interval works for
every optimizer, including networks with parallel links or loops. -/
theorem near_one_reduction (n : ℕ) (large : 10 ≤ n) :
    ∀ᶠ p in 𝓝 (1 : ℝ), 0 < p → p < 1 →
      ∀ G : MultiGraph n (n+5), ConnectedWith G univ →
      (∀ H : MultiGraph n (n+5), ConnectedWith H univ → reliability H p ≤ reliability G p) →
      ∃ (K : Kernel) (x : PetersenEdge → ℕ), Cubic K ∧ (∑ i,x i) = n+5 ∧
        (∀ i, 0 < x i) ∧ (∀ i j, x i ≤ x j+1) ∧
        (∀ k, (successful G k).card = deletionCoefficient K x k) ∧
        (∀ t : ℝ, reliability G t =
          ∑ k ∈ range 7, (deletionCoefficient K x k : ℝ)*t^(n+5-k)*(1-t)^k) := by
  obtain ⟨H,ok,_,_,_,near⟩ := universal_rare n large
  filter_upwards [near] with p test
  intro hp hp' G conn opt
  have ideal : Ideal G := by
    by_contra bad
    exact not_lt.mpr (opt H ok) (test hp hp' G conn bad)
  exact balanced_cubic_profile ideal rfl

end OMA.S_arxiv_2407_20217.CutShift

#print axioms OMA.S_arxiv_2407_20217.CutShift.near_one_reduction
