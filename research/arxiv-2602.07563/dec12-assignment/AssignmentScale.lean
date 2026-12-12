import AssignmentExpand
import AssignmentTable

namespace Assignment
noncomputable section

def rate (k m n : ℕ) (z : ℂ) (i : ℕ) := z / ((m:ℂ) * ((n-k+i:ℕ):ℂ))

def scale (t : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | i+1 => (1 - (↑(i+1:ℕ):ℂ)*t (i+1)) * scale t i

def scaled (m : ℕ) (t : ℕ → ℂ) (L : ℕ → ℕ → ℂ) (i j : ℕ) :=
  (m:ℂ)^(i-j) * scale t i * L i j

theorem scale_step (t : ℕ → ℂ) {i : ℕ} (hi : 1 ≤ i) :
    scale t i = (1 - i*t i) * scale t (i-1) := by
  cases i with
  | zero => omega
  | succ i => rfl

theorem rate_eq {k m n i : ℕ} (z : ℂ) (hm : 1 ≤ m) (hi : 1 ≤ i) :
    z = rate k m n z i * m * ((n-k+i:ℕ):ℂ) := by
  have m0 : (m:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hm)
  have d0 : ((n-k+i:ℕ):ℂ) ≠ 0 := by exact_mod_cast (by omega : n-k+i ≠ 0)
  unfold rate
  field_simp

theorem shifted_scaled (m : ℕ) (t : ℕ → ℂ) (L : ℕ → ℕ → ℂ) {i j : ℕ} (le : j ≤ i) :
    shift (scaled m t L i) j = (m:ℂ)^(i-j+1) * scale t i * shift (L i) j := by
  by_cases eq : j=0
  · simp [shift,eq]
  · simp [shift,scaled,eq,show i-(j-1) = i-j+1 by omega]

theorem up_scaled (m : ℕ) (t : ℕ → ℂ) (L : ℕ → ℕ → ℂ) {i j : ℕ} (le : j ≤ i) :
    up i (scaled m t L i) j =
      ((i:ℂ)-j+1) * ((m:ℂ)^(i-j+1) * scale t i * shift (L i) j) := by
  rw [← shifted_scaled _ _ _ le]
  by_cases eq : j=0
  · simp [up,shift,eq]
  · simp only [up,shift,if_neg eq,Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one]
    ring

variable {k m n i j : ℕ} {z : ℂ} {L : ℕ → ℕ → ℂ}

theorem Table.raw (tab : Table k m n z L) (km : k ≤ m)
    (hi : 1 ≤ i) (ik : i ≤ k) (ji : j < i) :
    (((m:ℂ)-j) * ((n-k+i:ℕ):ℂ) - ((i:ℂ)-j)*z) * L i j =
      ((n-k+i:ℕ):ℂ) * L (i-1) j +
        (((i:ℂ)-j+1) * ((m:ℂ)-j) * z * shift (L i) j +
        ((m:ℂ)-j) * ((n-k+i:ℕ):ℂ) * shift (L (i-1)) j) := by
  have e := tab.off i hi ik j ji
  simp only [Nat.cast_sub (by omega : j ≤ m),Nat.cast_sub ji.le,Nat.cast_add,Nat.cast_one] at e ⊢
  by_cases eq : j=0 <;> simpa [shift,eq] using e

private theorem algebra {m i j t d s p a b c f : ℂ} (hd : d ≠ 0)
    (e : ((m-j) * d - (i-j)*(t*m*d)) * a = d*b +
        ((i-j+1)*(m-j)*(t*m*d)*c + (m-j)*d*f)) :
    (m-j)*((p*m)*((1-i*t)*s)*a -
      (t*((i-j+1)*(p*m*m*((1-i*t)*s)*c))+(1-i*t)*(p*m*s*f))) =
      m * (t*((i-j)*((p*m)*((1-i*t)*s)*a)) + (1-i*t)*(p*s*b)) := by
  apply mul_left_cancel₀ hd
  linear_combination p*m*(1-i*t)*s*e

theorem Table.row (tab : Table k m n z L) (km : k ≤ m) (hi : 1 ≤ i) (ik : i ≤ k) :
    rowEq m i (rate k m n z i) (scaled m (rate k m n z) L i)
      (scaled m (rate k m n z) L (i-1)) := by
  have hz := rate_eq (k:=k) (n:=n) z (by omega : 1 ≤ m) hi
  have hd : ((n-k+i:ℕ):ℂ) ≠ 0 := by exact_mod_cast (by omega : n-k+i ≠ 0)
  intro j le
  rcases le.eq_or_lt with eq|lt
  · subst j
    have diag := tab.diag i hi ik
    rw [hz] at diag
    have a : L i i = rate k m n z i * m * L i (i-1) + L (i-1) (i-1) := by
      apply mul_left_cancel₀ hd
      linear_combination diag
    simp only [rowForce,up,shift,keep,if_true,if_neg (by omega : i ≠ 0),scaled,
      Nat.cast_sub hi,Nat.cast_one,scale_step _ hi,a,tsub_self,pow_zero,
      show i-(i-1) = 1 by omega,pow_one]
    ring
  · have raw := tab.raw km hi ik lt
    rw [hz] at raw
    rw [rowForce,up_scaled _ _ _ le,shifted_scaled _ _ _ (by omega : j ≤ i-1),
      keep,if_neg lt.ne]
    unfold scaled
    rw [scale_step _ hi,show i-j = i-1-j+1 by omega,pow_succ,pow_succ]
    exact algebra hd raw

end
end Assignment
