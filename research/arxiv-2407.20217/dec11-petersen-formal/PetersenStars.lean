import Construct
import TripleCost

namespace OMA.S_arxiv_2407_20217.Triples
open Finset PositiveChains

def spokes (k : ℕ) : Finset PetersenEdge :=
  univ.filter (fun e : PetersenEdge => e.1 = 2 ∧ e.2.val < k)

/-- Long corridors are spread evenly over the ten junctions. -/
def chooseLong (r : Fin 15) : Finset PetersenEdge :=
  if r.val < 5 then spokes r.val else
  if r.val < 10 then spokes 5 ∪
    (([(0,0),(0,2),(1,0),(1,1)] : List PetersenEdge).take (r.val-5)).toFinset
  else (univ.filter (fun e : PetersenEdge => e.1 ≠ 2)) ∪ spokes (r.val-10)

def pStar (v : PetersenVertex) : Finset PetersenEdge :=
  univ.filter fun e => (petersenEdge e).1 = v ∨ (petersenEdge e).2 = v

set_option maxHeartbeats 2000000 in
theorem pFacts :
    (∀ v, (pStar v).card = 3) ∧
    (∀ v w, pStar v = pStar w → v=w) ∧
    (∀ e : PetersenEdge, (univ.filter fun v => e ∈ pStar v).card = 2) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem chooseFacts : ∀ r : Fin 15, (chooseLong r).card = r.val ∧
    ∀ v, let d := ((pStar v).filter fun i => i ∈ chooseLong r).card
         d = band r.val ∨ d = band r.val + 1 := by
  decide +kernel

theorem spread (q : ℕ) (r : Fin 15) (v : PetersenVertex) :
    tight (band r.val) q (pStar v) (fun e => (plannerLength q (chooseLong r) e : ℤ)) := by
  have h := (chooseFacts r).2 v
  dsimp only at h
  unfold tight
  have eq : (∑ i ∈ pStar v, (plannerLength q (chooseLong r) i : ℤ)) =
      3*(q:ℤ) + ((pStar v).filter fun i => i ∈ chooseLong r).card := by
    simp [plannerLength,sum_add_distrib,pFacts.1]
    congr 1
  rw [eq]
  omega

end OMA.S_arxiv_2407_20217.Triples

#print axioms OMA.S_arxiv_2407_20217.Triples.spread
