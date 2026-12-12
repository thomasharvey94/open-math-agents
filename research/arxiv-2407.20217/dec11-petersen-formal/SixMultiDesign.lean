import SixMulti

namespace OMA.S_arxiv_2407_20217.SixMulti
open SixSimple Finset ForestContractions.Small

/-- Convert loops into a fixed non-loop route to bound an arbitrary physical design. -/
private def noLoops (G : Network) : Network := fun i =>
  if (G i).1 = (G i).2 then (0,1) else G i

private theorem proper (G : Network) : Loopless (noLoops G) := by
  intro i
  unfold noLoops
  split
  · decide
  · assumption

private theorem preserved (G : Network) (S : State) (conn : ConnectedWith G S) :
    ConnectedWith (noLoops G) S := by
  intro a b
  have path := conn a b
  induction path with
  | refl => exact .refl
  | @tail x y _ step ih =>
    obtain ⟨i,hi,ends⟩ := step
    by_cases loop : (G i).1 = (G i).2
    · have eq : x = y := by
        rcases ends with e|e <;> rw [e] at loop
        · exact loop
        · exact loop.symm
      exact eq ▸ ih
    · exact ih.tail ⟨i,hi,by simpa [noLoops,loop] using ends⟩

private theorem service_le (G : Network) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    reliability G p ≤ reliability (noLoops G) p := by
  classical
  unfold reliability
  apply sum_le_sum
  intro S _
  by_cases good : ConnectedWith G S
  · rw [if_pos good,if_pos (preserved G S good)]
  · rw [if_neg good]
    split
    · positivity
    · exact le_rfl

private theorem parallel_strict {G : Network} (bounds : Bounds G) {p : ℝ}
    (hp : 0 < p) (hp' : p < 1) (s : Shape) (hs : s=6 ∨ s=8) :
    reliability G p < reliability (rep s) p := by
  obtain ⟨weak,strict⟩ := dominates bounds s hs
  exact better_strict ⟨weak,5,by decide,strict⟩ hp hp'

/-- Best designs among all physical eleven-link networks on six sites.
This bound includes disconnected, looped and parallel competitors. -/
theorem optimal_design (G : Network) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (p ≤ SixTerminal.crossing → reliability G p ≤ reliability (rep 6) p) ∧
    (SixTerminal.crossing ≤ p → reliability G p ≤ reliability (rep 8) p) := by
  have bound := service_le G hp hp'
  have hi := support_le (noLoops G)
  by_cases full : (support (noLoops G)).card = 11
  · obtain ⟨a,b⟩ := SixSimple.optimal_design _ (simple_of_full (proper G) full) hp hp'
    exact ⟨fun h => bound.trans (a h),fun h => bound.trans (b h)⟩
  · have parallel := parallel_bounds (proper G) (by omega)
    exact ⟨fun _ => bound.trans (parallel_strict parallel hp hp' 6 (Or.inl rfl)).le,
      fun _ => bound.trans (parallel_strict parallel hp hp' 8 (Or.inr rfl)).le⟩

/-- Classify every optimum, including both possibilities at the exact crossing. -/
theorem optimal_iff (G : Network) (conn : ConnectedWith G univ) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (∀ H : Network, ConnectedWith H univ → reliability H p ≤ reliability G p) ↔
      (p ≤ SixTerminal.crossing ∧ Nonempty (MultiGraphRelabel (rep 6) G)) ∨
      (SixTerminal.crossing ≤ p ∧ Nonempty (MultiGraphRelabel (rep 8) G)) := by
  constructor
  · intro best
    have loopless : Loopless G := by
      intro i eq
      obtain ⟨H,ok,strict⟩ := SmallDominance.strictly_better_of_loop (by decide) G conn i eq
      exact (best H ok).not_gt (better_strict strict hp hp')
    have full : (support G).card = 11 := by
      by_contra ne
      have le := support_le G
      have bounds := parallel_bounds loopless (by omega)
      exact (best _ (rep_connected 8)).not_gt (better_strict (improvement bounds) hp hp')
    obtain ⟨a⟩ := low_relabel
    obtain ⟨b⟩ := high_relabel
    obtain ⟨lo,_,hi⟩ := six_site_switch hp hp'
    rcases two_or_improve G (simple_of_full loopless full) with low|high|⟨weak,strict⟩
    · refine Or.inl ⟨?_,low⟩
      obtain ⟨r⟩ := low
      have h := best _ (rep_connected 8)
      rw [← r.reliability_eq,a.reliability_eq,b.reliability_eq] at h
      exact le_of_not_gt (fun t => h.not_gt (hi.mpr t))
    · refine Or.inr ⟨?_,high⟩
      obtain ⟨r⟩ := high
      have h := best _ (rep_connected 6)
      rw [← r.reliability_eq,a.reliability_eq,b.reliability_eq] at h
      exact le_of_not_gt (fun t => h.not_gt (lo.mpr t))
    · exact ((best _ (rep_connected 8)).not_gt (better_strict ⟨weak,5,by decide,strict⟩ hp hp')).elim
  · intro which H _
    rcases which with ⟨h,⟨r⟩⟩|⟨h,⟨r⟩⟩
    · rw [← r.reliability_eq]
      exact (optimal_design H hp hp').1 h
    · rw [← r.reliability_eq]
      exact (optimal_design H hp hp').2 h

end OMA.S_arxiv_2407_20217.SixMulti

#print axioms OMA.S_arxiv_2407_20217.SixMulti.optimal_design
#print axioms OMA.S_arxiv_2407_20217.SixMulti.optimal_iff

