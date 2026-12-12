import SplitContract
import SplitTarget

namespace OMA.S_arxiv_2407_20217.Split
open Finset GeneralChains CutShift

def extend {E : Type} (x : E → ℕ) : Option E → ℕ
  | none => 0
  | some i => x i

private theorem growAux (fuel : ℕ) :
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : Net V E) (x : E → ℕ), Strong G → Fintype.card E = Fintype.card V + 5 →
      Fintype.card V + fuel = 10 → ∃ K y, Model G x K y := by
  induction fuel with
  | zero =>
    intro V E _ _ _ _ G x strong size count
    exact ten G x strong (by omega) (by omega)
  | succ fuel ih =>
    intro V E _ _ _ _ G x strong size count
    obtain ⟨v,busy⟩ := crowded G size (by omega)
    obtain ⟨a,b,safe⟩ := safe_pair strong busy
    have total : ∑ i, extend x i = ∑ i, x i := by
      rw [Fintype.sum_option]
      simp [extend]
    obtain ⟨K,y,cubic,ysum,counts,positive⟩ :=
      ih (Option V) (Option E) (splitNet G v a b) (extend x) (split_strong strong safe)
        (by simp only [Fintype.card_option]; omega) (by simp only [Fintype.card_option]; omega)
    refine ⟨K,y,cubic,ysum.trans total,?_,?_⟩
    · intro k
      rw [counts]
      symm
      apply weight_transfer G _ x _ (inc E) (fun _ => rfl) _ (contract safe)
      rintro (_|i) out
      · rfl
      · exact (out i rfl).elim
    · intro all
      exact ((Nat.lt_irrefl 0) ((positive all).1 none)).elim

/-- A three-edge-connected multigraph of excess five admits a cubic
expansion with exactly the same weighted deletion counts. A proper
expansion has at least one zero-length edge. -/
theorem expansion {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Net V E) (x : E → ℕ) (strong : Strong G) (size : Fintype.card E = Fintype.card V + 5)
    (small : Fintype.card V ≤ 10) : ∃ K y, Model G x K y :=
  growAux (10-Fintype.card V) V E G x strong size (by omega)

end OMA.S_arxiv_2407_20217.Split
#print axioms OMA.S_arxiv_2407_20217.Split.expansion
