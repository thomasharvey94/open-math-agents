import AssignmentTable
namespace Assignment
noncomputable section

def diagFactor (a b h : ℕ) (z : ℂ) := 1 - (h:ℂ)*z / ((a:ℂ)*b)

theorem Table.balance {k m n i j : ℕ} {z : ℂ} {L : ℕ → ℕ → ℂ}
    (t : Table k m n z L) (km : k ≤ m) (ji : j ≤ i) (ik : i ≤ k) :
    diagFactor (m-j) (n-k+i) (i-j) z * L i j =
      (if j < i then L (i-1) j / ((m-j:ℕ):ℂ) else 0) +
      (if 0 < j then ((i-j+1:ℕ):ℂ) * z * L i (j-1) / ((n-k+i:ℕ):ℂ) +
        L (i-1) (j-1) else 0) + (if i = 0 then 1 else 0) := by
  unfold diagFactor
  by_cases zero : i = 0
  · subst i
    have : j = 0 := by omega
    simp [this, t.start]
  have hi : 1 ≤ i := by omega
  have b : ((n-k+i:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show n-k+i ≠ 0 by omega)
  rw [if_neg zero,add_zero]
  rcases ji.eq_or_lt with rfl | lt
  · have H := t.diag j hi ik
    simp only [tsub_self,Nat.cast_zero,zero_mul,zero_div,sub_zero,one_mul,
      lt_self_iff_false,ite_false,if_pos (show 0 < j by omega),zero_add,Nat.cast_one]
    field_simp
    linear_combination H
  · have a : ((m-j:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show m-j ≠ 0 by omega)
    have H := t.off i hi ik j lt
    rw [if_pos lt]
    by_cases hz : j = 0
    · rw [if_neg (by omega : ¬ 0 < j)]
      rw [if_pos hz] at H
      field_simp
      linear_combination H
    · rw [if_pos (by omega : 0 < j)]
      rw [if_neg hz] at H
      field_simp
      linear_combination H

namespace Flux

def weight (z : ℂ) (h : ℕ) := (Nat.factorial h:ℂ) * z^h

theorem succ (z : ℂ) (h : ℕ) : weight z (h+1) = weight z h * (↑(h+1:ℕ):ℂ) * z := by
  simp only [weight,Nat.factorial_succ,Nat.cast_mul,pow_succ]
  ring

def V (k m : ℕ) (z : ℂ) (L T : ℕ → ℕ → ℂ) (i j : ℕ) :=
  weight z (i-j+1) * L i j * T (k-j) (k-(i+1)) / ((m-j:ℕ):ℂ)

def H (k n : ℕ) (z : ℂ) (L T : ℕ → ℕ → ℂ) (i j : ℕ) :=
  weight z (i-j) * L i j * T (k-(j+1)) (k-i) / ((n-k+i:ℕ):ℂ)

def D (k : ℕ) (z : ℂ) (L T : ℕ → ℕ → ℂ) (i j : ℕ) :=
  weight z (i-j) * L i j * T (k-(j+1)) (k-(i+1))

def mid (k m n : ℕ) (z : ℂ) (L T : ℕ → ℕ → ℂ) (i j : ℕ) :=
  weight z (i-j) * (diagFactor (m-j) (n-k+i) (i-j) z * L i j) * T (k-j) (k-i)

end Flux
end
end Assignment
