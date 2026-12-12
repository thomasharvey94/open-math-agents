import AssignNormalize

namespace Assignment.Flux
open Finset
noncomputable section
variable {k m n i j : ℕ} {z : ℂ} {L T : ℕ → ℕ → ℂ}

theorem enter (tab : Table k m n z L) (km : k ≤ m) (ji : j ≤ i) (ik : i ≤ k) :
    mid k m n z L T i j =
    (if j < i then V k m z L T (i-1) j else 0) +
    (if 0 < j then H k n z L T i (j-1) + D k z L T (i-1) (j-1) else 0) +
    (if i = 0 then T k k else 0) := by
  unfold mid
  rw [tab.balance km ji ik,mul_add,add_mul,mul_add,add_mul]
  congr 1
  · congr 1
    · split_ifs with h
      · unfold V
        rw [show i-1-j+1 = i-j by omega,show i-1+1=i by omega]
        ring
      · ring
    · split_ifs with h
      · unfold H D
        rw [show j-1+1 = j by omega,show i-1+1 = i by omega,show i-(j-1) = i-j+1 by omega,
          show i-1-(j-1) = i-j by omega, succ]
        ring
      · ring
  · split_ifs with h
    · subst i
      have : j = 0 := by omega
      simp [this,weight]
    · ring

theorem leave (tab : Table k n m z T) (km : k ≤ m) (kn : k ≤ n)
    (ji : j ≤ i) (ik : i ≤ k) :
    mid k m n z L T i j =
    (if j < i then H k n z L T i j else 0) +
    (if i < k then V k m z L T i j + D k z L T i j else 0) +
    (if j = k then L k k else 0) := by
  have diag : diagFactor (m-j) (n-k+i) (i-j) z =
      diagFactor (n-(k-i)) (m-k+(k-j)) (k-j-(k-i)) z := by
    rw [show n-(k-i)=n-k+i by omega, show m-k+(k-j)=m-j by omega,show k-j-(k-i)=i-j by omega]
    unfold diagFactor
    rw [mul_comm (↑(n-k+i:ℕ):ℂ)]
  unfold mid
  rw [diag,show ∀ a b c d : ℂ, a*(b*c)*d = a*c*(b*d) from fun _ _ _ _ => by ring,
    tab.balance kn (by omega) (by omega),mul_add,mul_add]
  congr 1
  · congr 1
    · simp only [show k-i < k-j ↔ j < i by omega]
      split_ifs
      · unfold H
        rw [show k-j-1=k-(j+1) by omega, show n-(k-i)=n-k+i by omega]
        ring
      · ring
    · simp only [show 0 < k-i ↔ i < k by omega]
      split_ifs
      · unfold V D
        rw [show k-j-(k-i)+1=i-j+1 by omega,show m-k+(k-j)=m-j by omega,
          show k-i-1=k-(i+1) by omega,show k-j-1=k-(j+1) by omega,succ]
        ring
      · ring
  · simp only [show k-j=0 ↔ j=k by omega]
    split_ifs with h
    · have : i = k := by omega
      simp [h,this,weight]
    · ring

end
end Assignment.Flux
