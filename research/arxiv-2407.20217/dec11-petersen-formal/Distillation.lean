import SplitInduction
import QuotientNet
import CubicProfile

namespace OMA.S_arxiv_2407_20217.CutShift
open Finset Network GeneralChains PairDesign

variable {n m : ℕ} {G : MultiGraph n m}

theorem split_coeff (r : Robust G) (tag : Fin n → Fin n) (k : ℕ) :
    Split.coeff (reduced G tag) (width r) k = coreCoeff r tag k := by
  classical
  unfold Split.coeff coreCoeff
  congr 1
  ext D
  simp only [mem_filter,quotient_test]

/-- Compress first, then expand vertices. Every coefficient agrees with
the physical failure count, even when some auxiliary lengths are zero.
If all lengths are positive the quotient already had fifteen edges, so
the more specific FullCore labeling can be used in the equality case. -/
theorem distill (r : Robust G) (surplus : m = n+5) :
    ∃ (K : Kernel) (x : PetersenEdge → ℕ), Cubic K ∧ (∑ i,x i) = m ∧
      (∀ k, (successful G k).card = deletionCoefficient K x k) ∧
      (∀ p : ℝ, reliability G p = ∑ k ∈ range 7, (deletionCoefficient K x k : ℝ)*p^(m-k)*(1-p)^k) ∧
      ((∀ i, 0 < x i) → ∃ (tag : Fin n → Fin n) (h : FullCore G tag),
        K = h.graph ∧ x = h.lengths) := by
  classical
  obtain ⟨tag,rel,size,v,_⟩ := core_bound r surplus
  by_cases full : (roots G).card = 15
  · let h : FullCore G tag := ⟨r,rel,by omega,full⟩
    exact ⟨h.graph,h.lengths,h.cubic,h.length_sum,h.exact_count,h.polynomial surplus,
      fun _ => ⟨tag,h,rfl,rfl⟩⟩
  have strong := reduced_strong r (by omega) rel
  obtain ⟨K,x,cubic,total,counts,pos⟩ :=
    Split.expansion (reduced G tag) (width r) strong
      (by simpa only [Fintype.card_coe] using size) (by simpa only [Fintype.card_coe] using v)
  have test (D : Finset (Fin m)) :
      ConnectedWith G Dᶜ ↔ Set.InjOn (leader r) ↑D ∧ CoreConnected G tag (D.image (leader r)) := by
    rw [project_failures r D,core_iff rel (retained_labels r D)]
  have same (k : ℕ) : deletionCoefficient K x k = coreCoeff r tag k :=
    (counts k).trans (split_coeff r tag k)
  refine ⟨K,x,cubic,total.trans (width_sum r),?_,?_,?_⟩
  · intro k
    rw [same,label_count G (physical r),core_count r tag test]
  · intro p
    simp only [same]
    exact core_formula r tag test surplus p
  · intro good
    have ten := (pos good).2
    rw [Fintype.card_coe] at ten
    omega

/-- All connected networks, with the strict bridge improvement as the
other branch of the reduction. -/
theorem all_layouts (conn : ConnectedWith G univ) (surplus : m = n+5) :
    (∃ J : MultiGraph n m, ConnectedWith J univ ∧
      ∀ p : ℝ, 0 < p → p < 1 → reliability G p < reliability J p) ∨
    ∃ (K : Kernel) (x : PetersenEdge → ℕ), Cubic K ∧ (∑ i,x i) = m ∧
      (∀ k, (successful G k).card = deletionCoefficient K x k) ∧
      (∀ p : ℝ, reliability G p = ∑ k ∈ range 7, (deletionCoefficient K x k : ℝ)*p^(m-k)*(1-p)^k) ∧
      ((∀ i, 0 < x i) → ∃ (tag : Fin n → Fin n) (h : FullCore G tag),
        K = h.graph ∧ x = h.lengths) := by
  by_cases r : Robust G
  · exact Or.inr (distill r surplus)
  unfold Robust at r
  push Not at r
  obtain ⟨i,cut⟩ := r
  obtain ⟨J,hJ,_,better⟩ := bridge_improvement (e:=i) (by omega) conn cut
  exact Or.inl ⟨J,hJ,better⟩

end OMA.S_arxiv_2407_20217.CutShift
#print axioms OMA.S_arxiv_2407_20217.CutShift.all_layouts
