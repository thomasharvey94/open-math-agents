import TwoSites
import ThreeTerminal
import FourTerminal

namespace OMA.S_arxiv_2407_20217.SmallDominance

open ThreeSites

def better {n m : ℕ} (G H : MultiGraph n m) : Prop :=
  (∀ k ≤ m, count G k ≤ count H k) ∧ ∃ k ≤ m, count G k < count H k

/-- Keeping every connected physical state and gaining one additional state is sufficient
for strict coefficientwise domination, with no probabilistic parameters. -/
theorem better_of_state_inclusion {n m : ℕ} (G H : MultiGraph n m)
    (mono : ∀ S, ConnectedWith G S → ConnectedWith H S)
    (witness : ∃ S, ConnectedWith H S ∧ ¬ ConnectedWith G S) : better G H := by
  classical
  let states (J : MultiGraph n m) (k : ℕ) :=
    ((Finset.univ : Finset (Fin m)).powersetCard k).filter (ConnectedWith J)
  have sub (k) : states G k ⊆ states H k := by
    intro S hs
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1,mono S (Finset.mem_filter.mp hs).2⟩
  refine ⟨fun k _ => Finset.card_le_card (sub k),?_⟩
  obtain ⟨S,hH,hG⟩ := witness
  have inH : S ∈ states H S.card := Finset.mem_filter.mpr ⟨by simp,hH⟩
  have outG : S ∉ states G S.card := fun h => hG (Finset.mem_filter.mp h).2
  have proper : states G S.card ⊂ states H S.card :=
    lt_of_le_of_ne (sub _) (fun eq => outG (by rwa [eq]))
  exact ⟨S.card,by simpa using Finset.card_le_univ S,Finset.card_lt_card proper⟩

private theorem two (G : MultiGraph 2 7) :
    BalancedWeakSubdivision G ∨ ∃ H, ConnectedWith H Finset.univ ∧ better G H := by
  classical
  obtain ⟨H,witness,all⟩ := ForestContractions.Small.two_terminal_candidate
  by_cases cross : ∀ i, (G i).1 ≠ (G i).2
  · exact Or.inl (TwoSites.balanced_of_all_crossing witness all cross)
  · push Not at cross
    obtain ⟨j,loop⟩ := cross
    have works : ConnectedWith H {j} :=
      (TwoSites.connected_iff_crossing H _).2 ⟨j,Finset.mem_singleton_self _,all j⟩
    have fails : ¬ ConnectedWith G {j} := by
      rw [TwoSites.connected_iff_crossing]
      rintro ⟨i,hi,h⟩
      exact h ((Finset.mem_singleton.mp hi) ▸ loop)
    have connected := (TwoSites.connected_iff_crossing H Finset.univ).2 ⟨j,Finset.mem_univ _,all j⟩
    refine Or.inr ⟨H,connected,better_of_state_inclusion G H ?_ ⟨{j},works,fails⟩⟩
    intro S hS
    obtain ⟨i,hi,_⟩ := (TwoSites.connected_iff_crossing G S).1 hS
    exact (TwoSites.connected_iff_crossing H S).2 ⟨i,hi,all i⟩

private theorem three (G : MultiGraph 3 8) :
    BalancedWeakSubdivision G ∨ ∃ H, ConnectedWith H Finset.univ ∧ better G H := by
  classical
  by_cases good : ThreeSites.BundleSizes G
  · obtain ⟨H,cert,hH⟩ := ForestContractions.Small.three_terminal_candidate
    exact Or.inl (ThreeSites.balanced_of_bundleSizes good hH cert)
  · obtain ⟨H,conn,weak,strict⟩ := ThreeSites.three_witness G good
    exact Or.inr ⟨H,conn,weak,2,by decide,strict⟩

private theorem four (G : MultiGraph 4 9) :
    BalancedWeakSubdivision G ∨ ∃ H, ConnectedWith H Finset.univ ∧ better G H := by
  classical
  by_cases good : FourSites.pathPattern (FourSites.mult G)
  · obtain ⟨H,cert,hH⟩ := ForestContractions.Small.four_terminal_candidate
    exact Or.inl (FourSites.balanced_of_pattern good hH cert)
  · obtain ⟨H,conn,weak,strict⟩ := FourSites.four_witness G good
    exact Or.inr ⟨H,conn,weak,3,by decide,strict⟩

open Classical in
/-- The first four terminal budgets in the actual coefficientwise H4 reduction.
The same competitor is weakly better at every survivor count and strictly better at one. -/
theorem h4_through_four :
    ∀ n, 1 ≤ n → n ≤ 4 → ∀ G : MultiGraph n (n+5), ConnectedWith G Finset.univ →
      let c (J : MultiGraph n (n+5)) (k : ℕ) :=
        ((Finset.univ : Finset (Fin (n+5))).powerset.filter (fun S => S.card = k ∧ ConnectedWith J S)).card
      BalancedWeakSubdivision G ∨ ∃ J : MultiGraph n (n+5), ConnectedWith J Finset.univ ∧
        (∀ k ≤ n+5, c G k ≤ c J k) ∧ ∃ k ≤ n+5, c G k < c J k := by
  classical
  intro n hn small G _
  have eq (J : MultiGraph n (n+5)) (k : ℕ) :
      ((Finset.univ : Finset (Fin (n+5))).powerset.filter (fun S => S.card = k ∧ ConnectedWith J S)).card =
        count J k := by
    unfold count
    congr 1
    ext S
    simp
  simp only [eq]
  change BalancedWeakSubdivision G ∨ ∃ H, ConnectedWith H Finset.univ ∧ better G H
  interval_cases n
  · exact Or.inl (ForestContractions.Small.one_terminal G)
  · exact two G
  · exact three G
  · exact four G

end OMA.S_arxiv_2407_20217.SmallDominance

#print axioms OMA.S_arxiv_2407_20217.SmallDominance.h4_through_four
