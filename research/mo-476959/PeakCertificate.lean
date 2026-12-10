import Mathlib

open Finset

namespace LagFilterCertificate

/-- A centered single-residual bound from two block moments. -/
theorem centered_peak {n : ℕ} (r : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    let s := ∑ j, r j
    let e := ∑ j, (r j)^2
    (((n : ℝ)+1) * r i - s)^2 ≤ n * (((n : ℝ)+1) * e - s^2) := by
  dsimp only
  let others := (univ : Finset (Fin (n+1))).erase i
  have hcard : others.card = n := by simp [others]
  have hc := sq_sum_le_card_mul_sum_sq (s := others) (f := r)
  rw [hcard] at hc
  have hsum : ∑ j ∈ others, r j = (∑ j, r j) - r i :=
    eq_sub_of_add_eq (sum_erase_add univ r (mem_univ i))
  have hsq : ∑ j ∈ others, r j ^ 2 = (∑ j, r j ^ 2) - r i ^ 2 :=
    eq_sub_of_add_eq (sum_erase_add univ (fun j => r j ^ 2) (mem_univ i))
  rw [hsum,hsq] at hc
  have hpos : 0 ≤ (n : ℝ) + 1 := by positivity
  nlinarith only [mul_nonneg hpos (sub_nonneg.mpr hc)]

end LagFilterCertificate
