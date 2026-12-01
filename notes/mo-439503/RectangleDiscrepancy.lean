import Mathlib

/-!
# Orthant lattice exponential discrepancy for rectangular cutoffs

A supplement to Hugo Chapdelaine's MathOverflow question 439503
(https://mathoverflow.net/questions/439503, CC BY-SA 4.0).
The bounds are independent of every side length. In the first quadrant, this
gives a bounded discrepancy for sup-norm balls, whereas Euclidean balls at the
same half-integral frequency give unbounded discrepancy.
-/

namespace RectangularDiscrepancy
open MeasureTheory Set Complex
open scoped BigOperators

noncomputable def rate (a : ℝ) : ℂ := (a : ℂ)*(2*(Real.pi:ℂ)*I)
noncomputable def wave (a x : ℝ) : ℂ := exp (rate a*x)

theorem rate_ne {a : ℝ} (ha : ∀ m : ℤ, a ≠ m) : rate a ≠ 0 := by
  have h : a ≠ 0 := by simpa using ha 0
  unfold rate
  exact mul_ne_zero (by exact_mod_cast h) (by simp [Real.pi_ne_zero])

theorem ratio_ne {a : ℝ} (ha : ∀ m : ℤ, a ≠ m) : exp (rate a) ≠ 1 := by
  intro he
  obtain ⟨m,hm⟩ := Complex.exp_eq_one_iff.mp he
  have hn : 2*(Real.pi:ℂ)*I ≠ 0 := by simp [Real.pi_ne_zero]
  have heq := mul_right_cancel₀ hn hm
  exact ha m (by exact_mod_cast heq)

theorem norm_wave (a x : ℝ) : ‖wave a x‖=1 := by
  rw [wave, Complex.norm_exp]
  simp [rate,mul_assoc]

theorem geometric_bound {a : ℝ} (ha : ∀ m : ℤ, a ≠ m) (N : ℕ) :
    ‖∑ j ∈ Finset.range N, wave a j‖ ≤ 2/‖exp (rate a)-1‖ := by
  let q := exp (rate a)
  have hq : q ≠ 1 := ratio_ne ha
  have hn : ‖q‖=1 := by simpa [q,wave] using norm_wave a 1
  have h (j : ℕ) : wave a j = q^j := by
    change exp (rate a*(j:ℂ))=_
    rw [mul_comm,Complex.exp_nat_mul]
  simp only [h,geom_sum_eq hq,norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  have hbound := norm_sub_le (q^N) 1
  rw [norm_pow,hn,one_pow,norm_one] at hbound
  linarith

theorem integral_bound {a : ℝ} (ha : ∀ m : ℤ, a ≠ m) (r : ℝ) (hr : 0≤r) :
    ‖∫ x in Icc (0:ℝ) r, wave a x‖ ≤ 2/‖rate a‖ := by
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hr]
  unfold wave
  rw [integral_exp_mul_complex (rate_ne ha)]
  simp only [Complex.ofReal_zero,mul_zero,exp_zero,norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  have H := norm_sub_le (exp (rate a*(r:ℂ))) 1
  rw [show ‖exp (rate a*(r:ℂ))‖=1 from norm_wave a r, norm_one] at H
  linarith

noncomputable def boxSum {d : ℕ} (a r : Fin d → ℝ) : ℂ :=
  ∑ z ∈ Fintype.piFinset (fun i => Finset.range (⌊r i⌋₊+1)), ∏ i, wave (a i) (z i)

noncomputable def boxIntegral {d : ℕ} (a r : Fin d → ℝ) : ℂ :=
  ∫ x in Set.pi univ (fun i => Icc (0:ℝ) (r i)), ∏ i, wave (a i) (x i)

/-- This gives an explicit constant for every frequency and dimension. The
real and integer regions are exactly the coordinate box inside the orthant. -/
theorem box_discrepancy_bound {d : ℕ} (a : Fin d → ℝ) (ha : ∀ i (m : ℤ), a i ≠ m)
    (r : Fin d → ℝ) (hr : ∀ i, 0≤r i) :
    ‖boxSum a r - boxIntegral a r‖ ≤
      (∏ i, (2/‖exp (rate (a i))-1‖)) + ∏ i, (2/‖rate (a i)‖) := by
  have hsum : boxSum a r = ∏ i, ∑ j ∈ Finset.range (⌊r i⌋₊+1), wave (a i) j := by
    exact (Finset.prod_univ_sum _ (fun i (j:ℕ) => wave (a i) j)).symm
  have hint : boxIntegral a r = ∏ i, ∫ x in Icc (0:ℝ) (r i), wave (a i) x := by
    unfold boxIntegral
    rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]
  apply (norm_sub_le _ _).trans
  rw [hsum,hint,Complex.norm_prod,Complex.norm_prod]
  apply add_le_add
  · exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => geometric_bound (ha i) _)
  · exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => integral_bound (ha i) _ (hr i))

theorem product_phase {d : ℕ} (a x : Fin d → ℝ) :
    (∏ i, wave (a i) (x i)) = exp (2*(Real.pi:ℂ)*I * ((∑ i, a i*x i : ℝ):ℂ)) := by
  simp only [wave,←Complex.exp_sum,Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum,rate]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms box_discrepancy_bound
#print axioms product_phase
end RectangularDiscrepancy
