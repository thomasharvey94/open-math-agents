import Mathlib

open scoped BigOperators
open Finset

namespace OMA.S_mo_206512

theorem square_sub_le_of_two_bounds {x y a b E F : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hx : x^2 ≤ a*E) (hy : y^2 ≤ b*F) : (x-y)^2 ≤ (a+b)*(E+F) := by
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (Fin 2))
    (r := ![x,-y]) (f := ![a,b]) (g := ![E,F])
    (fun i _ => by fin_cases i; exacts [ha,hb])
    (fun i _ => by fin_cases i; exacts [hE,hF])
    (fun i _ => by fin_cases i; exacts [hx, by simpa using hy])
  simpa [Fin.sum_univ_two, sub_eq_add_neg] using h

/-- Combine the two centered-overlap estimates with their exact variance factors. -/
theorem overlap_edge_bound {mi mj me vi vj w Ei Ej : ℝ}
    (hw : 0 < w) (hi : w ≤ vi) (hj : w ≤ vj) (hEi : 0 ≤ Ei) (hEj : 0 ≤ Ej)
    (hmei : (mi-me)^2 ≤ (1/w-1/vi)*Ei)
    (hmej : (mj-me)^2 ≤ (1/w-1/vj)*Ej) :
    (mi-mj)^2 ≤ (2/w-1/vi-1/vj)*(Ei+Ej) := by
  have hi' := sub_nonneg.mpr (one_div_le_one_div_of_le hw hi)
  have hj' := sub_nonneg.mpr (one_div_le_one_div_of_le hw hj)
  have h := square_sub_le_of_two_bounds hi' hj' hEi hEj hmei hmej
  convert h using 1 <;> ring

/-- Telescoping the means along a path and summing the edge bounds. -/
theorem overlap_path_bound (m r E : ℕ → ℝ) (n : ℕ)
    (hr : ∀ j < n, 0 ≤ r j) (hE : ∀ j < n, 0 ≤ E j)
    (hedge : ∀ j < n, (m j-m (j+1))^2 ≤ r j*E j) :
    (m 0-m n)^2 ≤ (∑ j ∈ range n, r j)*(∑ j ∈ range n, E j) := by
  have htel : ∀ k : ℕ, (∑ j ∈ range k, (m j-m (j+1))) = m 0-m k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; ring
  rw [← htel n]
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul (range n)
    (fun j hj => hr j (mem_range.mp hj)) (fun j hj => hE j (mem_range.mp hj))
    (fun j hj => hedge j (mem_range.mp hj))

theorem weighted_centered_identity {ι : Type*} [Fintype ι] (v m : ι → ℝ)
    (hV : (∑ i, v i) ≠ 0) :
    let V := ∑ i, v i
    let center := (∑ i, v i*m i)/V
    V * (∑ i, v i*(m i-center)^2) =
      (∑ i, ∑ j, v i*v j*(m i-m j)^2)/2 := by
  dsimp only
  let V := ∑ i, v i
  let B := ∑ i, v i*m i
  let C := ∑ i, v i*m i^2
  change V * (∑ i, v i*(m i-B/V)^2) = _
  have hL : (∑ i, v i*(m i-B/V)^2) = C-2*(B/V)*B+(B/V)^2*V := by
    calc
      _ = ∑ i, (v i*m i^2 - (2*(B/V))*(v i*m i) + (B/V)^2*v i) := by
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, B, C, V]
  have hinner (i : ι) : (∑ j, v i*v j*(m i-m j)^2) =
      V*(v i*m i^2) - (2*B)*(v i*m i) + C*v i := by
    calc
      _ = ∑ j, ((v i*m i^2)*v j - (2*(v i*m i))*(v j*m j) + v i*(v j*m j^2)) := by
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, B, C, V]
        ring
  simp_rw [hinner, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  change V * (∑ i, v i*(m i-B/V)^2) = (V*C - (2*B)*B + C*V)/2
  rw [hL]
  have hV' : V ≠ 0 := hV
  field_simp [hV']
  ring

theorem iterate_first_order_bound (a : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (m j : ℕ) (hjm : j ≤ m)
    (step : ∀ k < m, a k ≤ K * a (k+1)) : a j ≤ K^(m-j) * a m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hjm
  rw [Nat.add_sub_cancel_left]
  induction r generalizing j with
  | zero => simp
  | succ r ih =>
    have hadd : j + (r+1) = j+1+r := by omega
    have hstep : a (j+1) ≤ K^r*a (j+1+r) :=
      ih (j+1) (by omega) (fun k hk => step k (by omega))
    calc
      a j ≤ K * a (j+1) := step j (by omega)
      _ ≤ K*(K^r*a (j+1+r)) := mul_le_mul_of_nonneg_left hstep hK
      _ = K^(r+1)*a (j+(r+1)) := by rw [hadd, pow_succ]; ring

#print axioms overlap_edge_bound
#print axioms overlap_path_bound
#print axioms weighted_centered_identity
#print axioms iterate_first_order_bound

end OMA.S_mo_206512
