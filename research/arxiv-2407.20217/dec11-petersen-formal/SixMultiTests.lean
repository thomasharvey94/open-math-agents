import SixMultiTable
import SixMultiFamily

namespace OMA.S_arxiv_2407_20217.SixMulti

/-- At each step the next placeholder link is directed to an existing pair.
The choices are nondecreasing because physical labels can be reordered. -/
def allExtras (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, w => decide (Tested w)
  | n+1, lo, w =>
    (List.range (q-lo)).all fun d =>
      allExtras q n (lo+d) (changeWord w (Fin.ofNat 11 (11-(n+1))) (Fin.ofNat 11 (lo+d)))

def Enumerated (q : ℕ) := ∀ s : Fin (size q), allExtras q (11-q) 0 (baseWord q s.val) = true

end OMA.S_arxiv_2407_20217.SixMulti

