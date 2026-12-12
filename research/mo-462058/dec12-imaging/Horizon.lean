import TwoRead
import NextShells
import MoreShells
import Pair33

namespace OMA.S_mo_462058.Fold

/-- For every pair of binary images on the whole quadrant, the 35 even
return totals from length zero through length 68 determine all folded
pixel counts through radius 34. Values outside this triangle are arbitrary. -/
theorem folded34 {f g : Image} (obs : ∀ k ≤ 34, first f (2*k) (0,0) = first g (2*k) (0,0)) :
    ∀ v, depth v ≤ 34 → profile f v = profile g v := by
  suffices ∀ n ≤ 34, ∀ v, depth v = n → profile f v = profile g v from
    fun v hv => this (depth v) hv v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro le
    have prior : ∀ v, depth v < n → profile f v = profile g v :=
      fun v hv => ih _ hv (by omega) v rfl
    by_cases small : n ≤ 14
    · exact fun v hv => through14 (fun i hi => obs i (by omega)) v (by omega)
    by_cases special : n = 33
    · subst n
      exact shell_by_pair thirty_three prior (obs 33 (by decide)) (obs 34 (by decide))
    apply shell_by_check n _ prior (obs n le)
    by_cases left : n ≤ 24
    · have eq := next_cases (n-15) (List.mem_range.mpr (by omega))
      rwa [show 15+(n-15)=n by omega] at eq
    by_cases right : n ≤ 32
    · have eq := more_cases (n-25) (List.mem_range.mpr (by omega))
      rwa [show 25+(n-25)=n by omega] at eq
    rw [show n=34 by omega]
    exact thirty_four

end OMA.S_mo_462058.Fold
#print axioms OMA.S_mo_462058.Fold.folded34
