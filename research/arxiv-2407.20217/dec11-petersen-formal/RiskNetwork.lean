import RiskCover

namespace OMA.S_arxiv_2407_20217.Risk
open Finset Network

variable {n m r : ℕ}

/-- Outages from planned work and the union of every triggered shared risk.
A link can belong to any number of groups, including zero. -/
def up (work : Finset (Fin m)) (hit : Fin r → Finset (Fin m)) (S : Scenario r) :=
  (work ∪ S.biUnion hit)ᶜ

def outage (G : MultiGraph n m) (work : Finset (Fin m))
    (hit : Fin r → Finset (Fin m)) (S : Scenario r) : Prop :=
  ¬ConnectedWith G (up work hit S)

variable {G : MultiGraph n m} {A B : Finset (Fin m)} {hit : Fin r → Finset (Fin m)}
  {q c : Fin r → ℝ} {b : ℝ} {w : Weights r}

theorem persists {S T : Scenario r} (more : A ⊆ B) (extra : S ⊆ T)
    (cut : outage G A hit S) : outage G B hit T := by
  intro ok
  apply cut
  apply extend_connected _ ok
  exact compl_subset_compl.mpr (union_subset_union more (biUnion_subset_biUnion_of_subset_left hit extra))

/-- A branch of the verifier can stop if the worst remaining scenario in
it stays connected. Supersets need not themselves be cheap. -/
theorem certify {safe : Finset (Scenario r)}
    (price : ∀ i, 0 ≤ c i) (base : 0 ≤ b)
    (checked : ∀ T ∈ safe, ConnectedWith G (up A hit T))
    (complete : ∀ S : Scenario r, b + ∑ i ∈ S, c i < 1 → ∃ T ∈ safe, S ⊆ T) :
    Cover (outage G A hit) c b := by
  refine ⟨price,base,?_⟩
  intro S bad
  by_contra! cheap
  obtain ⟨T,mem,sub⟩ := complete S cheap
  exact persists (Subset.refl A) sub bad (checked T mem)

/-- A matching scenario table and cover give the exact worst possible
probability of disconnection. No independence assumption occurs. -/
theorem worst (hc : Cover (outage G A hit) c b) (hw : Packing (outage G A hit) w q)
    (matchCost : (∑ S, w S) = cost q c b) :
    IsGreatest {x : ℝ | ∃ p, Law p q ∧ loss (outage G A hit) p = x} (cost q c b) := by
  refine ⟨tight hc hw matchCost,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  exact upper hp hc

/-- With the same joint law, additional planned removals can only
increase the chance that some sites cannot communicate. -/
theorem work_mono {p : Weights r} (hp : Law p q) (more : A ⊆ B) :
    loss (outage G A hit) p ≤ loss (outage G B hit) p := by
  classical
  apply sum_le_sum
  intro S _
  by_cases h : outage G A hit S
  · simp only [if_pos h, if_pos (persists more (Subset.refl S) h)]
    exact le_rfl
  · rw [if_neg h]
    split_ifs
    · exact hp.nonneg S
    · exact le_rfl

end OMA.S_arxiv_2407_20217.Risk
#print axioms OMA.S_arxiv_2407_20217.Risk.worst
#print axioms OMA.S_arxiv_2407_20217.Risk.certify
#print axioms OMA.S_arxiv_2407_20217.Risk.work_mono
