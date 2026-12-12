import SixMultiData
import SixMultiPop
namespace OMA.S_arxiv_2407_20217.SixMulti
open SixSimple

def Tested (w : ℕ) : Prop :=
  fast 5 w ≤ 210 ∧ fast 6 w ≤ 363 ∧ fast 7 w ≤ 309 ∧ fast 8 w ≤ 163
instance (w : ℕ) : Decidable (Tested w) := by unfold Tested; infer_instance

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem checked (s : Shape) : ∀ e f : Link, e ≠ f → Tested (changeWord (table s) e f) := by
  fin_cases s <;> decide +kernel

end OMA.S_arxiv_2407_20217.SixMulti
#print axioms OMA.S_arxiv_2407_20217.SixMulti.checked

