import Balance

namespace OMA.S_arxiv_2407_20217.PairDesign
open Finset Balance

def target (m : ℕ) : ℤ :=
  let q : ℤ := (m / 15 : ℕ)
  let r : ℤ := (m % 15 : ℕ)
  105*q^2 + 14*q*r + r*(r-1)/2

/-- The deficit in twice the number of good pairs is a sum of nonnegative
integer penalties, including one penalty for every missing series class. -/
theorem deficit {ι : Type} [Fintype ι] (x : ι → ℕ) (m : ℕ) (sumx : ∑ i, x i = m) :
    let q : ℤ := (m / 15 : ℕ)
    2 * (target m - pairCount univ (fun i => (x i : ℤ))) =
      (15 - (Fintype.card ι : ℤ))*q*(q+1) + ∑ i, ((x i : ℤ)-q)*((x i : ℤ)-q-1) := by
  let q : ℤ := (m / 15 : ℕ)
  let r : ℤ := (m % 15 : ℕ)
  have sum : ∑ i, (x i : ℤ) = 15*q+r := by
    rw [← Nat.cast_sum,sumx]
    unfold q r
    omega
  have eq := double_pairCount univ (fun i => (x i : ℤ))
  rw [sum] at eq
  have expand : (∑ i, ((x i : ℤ)-q)*((x i : ℤ)-q-1)) =
      (∑ i, (x i : ℤ)^2) - (2*q+1)*(15*q+r) + (Fintype.card ι : ℤ)*(q*(q+1)) := by
    rw [← sum,mul_sum,← sum_sub_distrib]
    have cnst : (Fintype.card ι : ℤ)*(q*(q+1)) = ∑ _ : ι, q*(q+1) := by simp
    rw [cnst,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have exactHalf : 2*(r*(r-1)/2) = r*(r-1) := by
    rcases Int.even_or_odd r with ⟨k,h⟩|⟨k,h⟩
    · rw [h,show (k+k)*(k+k-1) = 2*(k*(k+k-1)) by ring]
      omega
    · rw [h,show (2*k+1)*(2*k+1-1) = 2*((2*k+1)*k) by ring]
      omega
  change 2*((105*q^2+14*q*r+r*(r-1)/2) - _) = _ + ∑ i, ((x i : ℤ)-q)*((x i : ℤ)-q-1)
  rw [expand]
  dsimp only [q,r] at *
  linarith only [eq,exactHalf]

theorem cap {ι : Type} [Fintype ι] (x : ι → ℕ) (m : ℕ) (large : 15 ≤ m)
    (slots : Fintype.card ι ≤ 15) (sumx : ∑ i, x i = m) :
    pairCount univ (fun i => (x i : ℤ)) ≤ target m ∧
    (pairCount univ (fun i => (x i : ℤ)) = target m ↔
      Fintype.card ι = 15 ∧ BalancedAt univ (m / 15 : ℕ) (fun i => (x i : ℤ))) := by
  let q : ℤ := (m / 15 : ℕ)
  let loss (i : ι) := ((x i : ℤ)-q)*((x i : ℤ)-q-1)
  have hq : 0 < q := by unfold q; omega
  have nn : ∀ i ∈ univ, 0 ≤ loss i := by
    intro i _
    unfold loss
    by_cases h : (x i : ℤ) ≤ q
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have total := sum_nonneg nn
  have room : 0 ≤ (15 - (Fintype.card ι : ℤ))*q*(q+1) :=
    mul_nonneg (mul_nonneg (by omega) hq.le) (by omega)
  have id : 2 * (target m - pairCount univ (fun i => (x i : ℤ))) =
      (15 - (Fintype.card ι : ℤ))*q*(q+1) + ∑ i, loss i := deficit x m sumx
  refine ⟨by omega,?_⟩
  constructor
  · intro eq
    have zero : ∑ i, loss i = 0 := by omega
    constructor
    · by_contra bad
      have pos : 0 < (15 - (Fintype.card ι : ℤ))*q*(q+1) :=
        mul_pos (mul_pos (by omega) hq) (by omega)
      omega
    · intro i hi
      have h := (sum_eq_zero_iff_of_nonneg nn).mp zero i hi
      change (x i : ℤ) = q ∨ (x i : ℤ) = q+1
      unfold loss at h
      rw [mul_eq_zero] at h
      omega
  · rintro ⟨full,bal⟩
    have zero : ∑ i, loss i = 0 := by
      apply sum_eq_zero
      intro i hi
      rcases bal i hi with h|h <;> simp [loss,q,h]
    rw [full,zero] at id
    norm_num at id
    omega

end OMA.S_arxiv_2407_20217.PairDesign

#print axioms OMA.S_arxiv_2407_20217.PairDesign.cap
