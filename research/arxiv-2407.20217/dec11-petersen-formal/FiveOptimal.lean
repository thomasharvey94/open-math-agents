import FivePacked
import FiveBenchmark

namespace OMA.S_arxiv_2407_20217.FiveSites

open ThreeSites

/-- Strong countwise exclusion, with strictness at four survivors, independently of p. -/
theorem five_bounds (G : MultiGraph 5 10) (bad : ¬ completePattern G) :
    (∀ k ≤ 10, count G k ≤ count target k) ∧ count G 4 < count target 4 := by
  obtain ⟨H,⟨r⟩,hab,hbc,hcd,degree⟩ := sorted_mult G
  have sum := sum_mult H
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.add_zero] at sum
  change mult H 0 + (mult H 1 + (mult H 2 + (mult H 3 + (mult H 4 + (mult H 5 + (mult H 6 + (mult H 7 + (mult H 8 + (mult H 9 + (mult H 10)))))))))) = 10 at sum
  have data := Arithmetic.comparison (mult H 0) (mult H 1) (mult H 2) (mult H 3) (mult H 4) (mult H 5) (mult H 6) (mult H 7) (mult H 8) (mult H 9) (mult H 10) (by omega) hab hbc hcd degree
  unfold Arithmetic.outcome at data
  rw [count_packed] at data
  obtain ⟨a,b,c,uniq⟩ := data
  have a4 := (universal_upper H 4).trans_lt (show (10 : ℕ).choose 4 < 256 by decide)
  have a5 := (universal_upper H 5).trans_lt (show (10 : ℕ).choose 5 < 256 by decide)
  have a6 := (universal_upper H 6).trans_lt (show (10 : ℕ).choose 6 < 256 by decide)
  have strictly : count H 4 < 125 := by
    by_contra! h
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,hl⟩ := uniq (by omega)
    apply bad (completePattern_of_relabel r (complete_of_all_ones (fun e => by fin_cases e <;> assumption) hl))
  have mid : count H 5 ≤ 222 ∧ count H 6 ≤ 205 := by omega
  constructor
  · intro k hk
    let j : Fin 11 := ⟨k,by omega⟩
    change count G j.val ≤ count target j.val
    rw [r.survivorCount_eq,benchmark]
    by_cases small : j.val ≤ 3
    · rw [low_zero H j.val small]; omega
    by_cases large : 7 ≤ j.val
    · have eq : (10 : ℕ).choose j = profile j := (show ∀ t : Fin 11, 7≤t.val → (10 : ℕ).choose t = profile t from by decide) j large
      exact (universal_upper H j).trans_eq eq
    have cases : j=4 ∨ j=5 ∨ j=6 := by
      have v : j.val=4 ∨ j.val=5 ∨ j.val=6 := by omega
      rcases v with h|h|h
      · exact .inl (Fin.ext h)
      · exact .inr (.inl (Fin.ext h))
      · exact .inr (.inr (Fin.ext h))
    rcases cases with hj|hj|hj
    · rw [hj]; exact strictly.le
    · rw [hj]; exact mid.1
    · rw [hj]; exact mid.2
  · rw [r.survivorCount_eq]
    exact strictly.trans_eq (benchmark 4).symm

theorem five_witness (G : MultiGraph 5 10) (bad : ¬ completePattern G) :
    ∃ H : MultiGraph 5 10, ConnectedWith H Finset.univ ∧
      (∀ k ≤ 10, count G k ≤ count H k) ∧ count G 4 < count H 4 :=
  ⟨target,target_connected,five_bounds G bad⟩

end OMA.S_arxiv_2407_20217.FiveSites

#print axioms OMA.S_arxiv_2407_20217.FiveSites.five_witness
