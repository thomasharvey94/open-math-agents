import RiskNetwork

namespace OMA.S_arxiv_2407_20217.Risk
open Finset

variable {n m r : ℕ}

/-- Scenarios in which plan A disconnects the network but plan B keeps
all the sites connected. -/
def excess (G : MultiGraph n m) (A B : Finset (Fin m))
    (hit : Fin r → Finset (Fin m)) (S : Scenario r) : Prop :=
  outage G A hit S ∧ ConnectedWith G (up B hit S)

variable {G : MultiGraph n m} {A B : Finset (Fin m)} {hit : Fin r → Finset (Fin m)}
  {q c : Fin r → ℝ} {b : ℝ} {p w : Weights r}

/-- Use the same scenario law on both sides. Outages common to both plans
cancel when subtracting the two risks. -/
theorem difference (G : MultiGraph n m) (A B : Finset (Fin m))
    (hit : Fin r → Finset (Fin m)) (p : Weights r) :
    loss (outage G A hit) p - loss (outage G B hit) p =
      loss (excess G A B hit) p - loss (excess G B A hit) p := by
  classical
  unfold loss
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro S _
  by_cases a : ConnectedWith G (up A hit S) <;>
    by_cases b : ConnectedWith G (up B hit S) <;> simp [excess,outage,a,b]

theorem pair_upper (hp : Law p q) (hc : Cover (excess G A B hit) c b) :
    loss (outage G A hit) p - loss (outage G B hit) p ≤ cost q c b := by
  classical
  rw [difference]
  refine (sub_le_self _ ?_).trans (upper hp hc)
  unfold loss
  apply sum_nonneg
  intro S _
  split
  · exact hp.nonneg S
  · exact le_rfl

/-- Witness weights only charge scenarios where B is connected. Filling the
remaining mass at the empty scenario preserves this property whenever plan
B is feasible in the absence of unplanned events. -/
theorem reverse_zero (safeB : ConnectedWith G (up B hit ∅))
    (hw : Packing (excess G A B hit) w q) :
    loss (excess G B A hit) (fill w) = 0 := by
  classical
  unfold loss
  apply sum_eq_zero
  intro S _
  by_cases rev : excess G B A hit S
  · have ne : S ≠ ∅ := by
      rintro rfl
      exact rev.1 safeB
    have zero := hw.support S (fun h => rev.1 h.2)
    simp [rev,fill,ne,zero]
  · exact if_neg rev

theorem worst_excess (hc : Cover (excess G A B hit) c b)
    (hw : Packing (excess G A B hit) w q) (matchCost : (∑ S, w S) = cost q c b) :
    IsGreatest {x : ℝ | ∃ p, Law p q ∧ loss (excess G A B hit) p = x} (cost q c b) := by
  refine ⟨tight hc hw matchCost,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  exact upper hp hc

/-- The greatest gap in outage probabilities under a common law is exactly
the greatest probability of an outage unique to A. Only the comparator
must be connected with no unplanned events. -/
theorem worst_pair (safeB : ConnectedWith G (up B hit ∅))
    (hc : Cover (excess G A B hit) c b) (hw : Packing (excess G A B hit) w q)
    (matchCost : (∑ S, w S) = cost q c b) :
    IsGreatest {x : ℝ | ∃ p, Law p q ∧
      loss (outage G A hit) p - loss (outage G B hit) p = x} (cost q c b) := by
  refine ⟨⟨fill w,fill_law hw,?_⟩,?_⟩
  · rw [difference,reverse_zero safeB hw,sub_zero]
    exact le_antisymm (upper (fill_law hw) hc) (matchCost ▸ lower hw)
  · rintro _ ⟨p,hp,rfl⟩
    exact pair_upper hp hc

/-- Compare plan A with the best alternative for this same distribution.
The best alternative can change with the distribution. -/
noncomputable def regret (G : MultiGraph n m) (A : Finset (Fin m))
    (menu : Finset (Finset (Fin m))) (hmenu : menu.Nonempty)
    (hit : Fin r → Finset (Fin m)) (p : Weights r) : ℝ :=
  loss (outage G A hit) p - menu.inf' hmenu (fun B => loss (outage G B hit) p)

variable {menu : Finset (Finset (Fin m))}

/-- A maximizing law for a worst pair already realizes the menu optimum.
Different pairs need not have the same maximizing law. -/
theorem regret_of_pairs (hmenu : menu.Nonempty) {value : Finset (Fin m) → ℝ}
    (pairs : ∀ B ∈ menu, IsGreatest {x : ℝ | ∃ p, Law p q ∧
      loss (outage G A hit) p - loss (outage G B hit) p = x} (value B)) :
    IsGreatest {x : ℝ | ∃ p, Law p q ∧ regret G A menu hmenu hit p = x}
      (menu.sup' hmenu value) := by
  have bound (p : Weights r) (hp : Law p q) :
      regret G A menu hmenu hit p ≤ menu.sup' hmenu value := by
    obtain ⟨B,hB,best⟩ := exists_mem_eq_inf' hmenu (fun B => loss (outage G B hit) p)
    unfold regret
    rw [best]
    exact ((pairs B hB).2 ⟨p,hp,rfl⟩).trans (le_sup' value hB)
  refine ⟨?_,?_⟩
  · obtain ⟨B,hB,worstB⟩ := exists_mem_eq_sup' hmenu value
    obtain ⟨p,hp,attains⟩ := (pairs B hB).1
    refine ⟨p,hp,le_antisymm (bound p hp) ?_⟩
    rw [worstB,← attains]
    exact sub_le_sub_left (inf'_le (fun T => loss (outage G T hit) p) hB) _
  · rintro _ ⟨p,hp,rfl⟩
    exact bound p hp

/-- A pair of matching certificates per menu entry suffices to certify the
exact worst regret of A over the whole finite menu. -/
theorem worst_regret (hmenu : menu.Nonempty)
    {prices : Finset (Fin m) → Fin r → ℝ} {base : Finset (Fin m) → ℝ}
    {weights : Finset (Fin m) → Weights r}
    (safe : ∀ B ∈ menu, ConnectedWith G (up B hit ∅))
    (hc : ∀ B ∈ menu, Cover (excess G A B hit) (prices B) (base B))
    (hw : ∀ B ∈ menu, Packing (excess G A B hit) (weights B) q)
    (matchCost : ∀ B ∈ menu, (∑ S, weights B S) = cost q (prices B) (base B)) :
    IsGreatest {x : ℝ | ∃ p, Law p q ∧ regret G A menu hmenu hit p = x}
      (menu.sup' hmenu (fun B => cost q (prices B) (base B))) :=
  regret_of_pairs hmenu fun B hB =>
    worst_pair (safe B hB) (hc B hB) (hw B hB) (matchCost B hB)

end OMA.S_arxiv_2407_20217.Risk

#print axioms OMA.S_arxiv_2407_20217.Risk.worst_excess
#print axioms OMA.S_arxiv_2407_20217.Risk.worst_pair
#print axioms OMA.S_arxiv_2407_20217.Risk.worst_regret
