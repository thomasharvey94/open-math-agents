import FiveOptimal
import SurvivorLaw

namespace OMA.S_arxiv_2407_20217.FiveSites

/-- The complete five-site network is optimal for every exchangeable law on its
ten link states. Positive mass on exactly four survivors suffices for uniqueness
up to physical relabeling. -/
theorem five_outage_optimum (G : MultiGraph 5 10) (u : ℕ → ℝ) (mass : ∀ k ≤ 10, 0 ≤ u k) :
    survivorAvailability G u ≤ survivorAvailability target u ∧
      (0 < u 4 → (survivorAvailability G u = survivorAvailability target u ↔ completePattern G)) := by
  by_cases complete : completePattern G
  · have model : completePattern target := complete_of_all_ones (by decide) (by decide)
    obtain ⟨r⟩ := MultiGraphRelabel.of_endpointCounts G target (Equiv.refl (Fin 5))
      (fun a b => (complete a b).trans (model a b).symm)
    have eq : survivorAvailability G u = survivorAvailability target u := by
      rw [survivor_mass_by_size,survivor_mass_by_size]
      simp_rw [r.survivorCount_eq]
    exact ⟨eq.le,fun _ => ⟨fun _ => complete,fun _ => eq⟩⟩
  · obtain ⟨weak,strict⟩ := five_bounds G complete
    refine ⟨survivor_mass_dominance G target u mass weak,?_⟩
    intro pos
    have worse := survivor_mass_strict G target u mass weak 4 (by decide) pos strict
    exact ⟨fun h => (worse.ne h).elim,fun h => (complete h).elim⟩

end OMA.S_arxiv_2407_20217.FiveSites

#print axioms OMA.S_arxiv_2407_20217.FiveSites.five_outage_optimum
