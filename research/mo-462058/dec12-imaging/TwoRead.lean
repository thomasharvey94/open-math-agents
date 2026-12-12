import PairFormula
import TwinCheck
import Fourteen

namespace OMA.S_mo_462058.Fold

variable {f g : Image} {n : ℕ}

theorem shell_by_pair (success : canDecodePair n = true)
    (prior : ∀ v, depth v < n → profile f v = profile g v)
    (head : first f (2*n) (0,0) = first g (2*n) (0,0))
    (tail : first f (2*(n+1)) (0,0) = first g (2*(n+1)) (0,0)) :
    ∀ v, depth v = n → profile f v = profile g v := by
  have eq := onset_equation prior
  rw [head,sub_self] at eq
  have nextEq := lag_equation prior
  rw [tail,sub_self] at nextEq
  have dec := (pair_sound n (n/2+1) (digit f g n) (digit f g (n+1))
    (digit_bound f g n) (digit_bound f g (n+1)) 0 0 true success eq.symm nextEq.symm).2
  have left (i : ℕ) (le : i ≤ n/2) : delta f g n i = 0 := by
    have d := dec i (by omega)
    unfold digit orbitDigit at d
    split at d
    · have := delta_mid f g n i (by omega)
      omega
    · exact d
  intro v hv
  obtain ⟨x,y⟩ := v
  change x+y=n at hv
  have eq : delta f g n x = 0 := by
    by_cases l : x ≤ n/2
    · exact left x l
    rw [← delta_symm f g n x (by omega)]
    exact left _ (by omega)
  unfold delta at eq
  rw [show n-x=y by omega] at eq
  exact (sub_eq_zero.mp eq).symm

/-- Length 30 is sufficient to recover the reflection-orbit counts up to
radius 14. The obstruction in collision14 shows it is also necessary. -/
theorem through14 (obs : ∀ k ≤ 15, first f (2*k) (0,0) = first g (2*k) (0,0)) :
    ∀ v, depth v ≤ 14 → profile f v = profile g v := by
  have early := first_thirteen (f:=f) (g:=g) (fun i hi => obs i (by omega))
  intro v hv
  rcases lt_or_eq_of_le hv with small|mid
  · exact early v (by omega)
  exact shell_by_pair fourteen_pair (fun w hw => early w (by omega))
    (obs 14 (by decide)) (obs 15 (by decide)) v mid

theorem split14 : first single14 30 (0,0) ≠ first triple14 30 (0,0) := by
  intro eq
  apply collision14.2
  refine through14 ?_ (6,8) (by decide)
  intro k hk
  rcases lt_or_eq_of_le hk with lt|rfl
  · exact collision14.1 k (by omega)
  · exact eq

end OMA.S_mo_462058.Fold
#print axioms OMA.S_mo_462058.Fold.through14
#print axioms OMA.S_mo_462058.Fold.split14
