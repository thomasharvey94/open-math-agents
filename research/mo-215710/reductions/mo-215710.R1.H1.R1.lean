import OMAReductions.R_mo_215710_R1

/-! The standardized determinant of a centered two-channel sample is one
minus its squared eccentricity. Its beta law supplies the exact sampling
tail; the second step compares general two-factor observations to it. -/

open OMA.S_mo_215710 MeasureTheory ProbabilityTheory Set

namespace OMA.R_mo_215710_R1_H1_R1

theorem beta_one_cdf {a z : ℝ} (ha : 0 < a) (hz : 0 ≤ z) (hz' : z < 1) :
    (betaMeasure a 1).real (Iic z) = z ^ a := by
  have c : 1 / beta a 1 = a := by
    rw [beta,Real.Gamma_add_one ha.ne',Real.Gamma_one]
    field_simp [(Real.Gamma_pos_of_pos ha).ne']
  rw [Measure.real,betaMeasure,withDensity_apply _ measurableSet_Iic,
    ← lintegral_add_compl _ measurableSet_Iic,
    setLIntegral_eq_zero measurableSet_Iic (fun x (hx : x ≤ 0) => betaPDF_eq_zero_of_nonpos hx),
    zero_add,compl_Iic,Measure.restrict_restrict measurableSet_Ioi,Ioi_inter_Iic]
  rw [setLIntegral_congr_fun measurableSet_Ioc (fun x hx =>
    betaPDF_of_pos_lt_one (α := a) (β := 1) hx.1 (hx.2.trans_lt hz'))]
  simp only [c,sub_self,Real.rpow_zero,mul_one]
  rw [← integral_eq_lintegral_of_nonneg_ae]
  · rw [integral_const_mul, ← intervalIntegral.integral_of_le hz,integral_rpow (Or.inl (by linarith))]
    simp [Real.zero_rpow (ne_of_gt ha)]
    field_simp
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
      mul_nonneg ha.le (Real.rpow_nonneg hx.1.le _)
  · exact Measurable.aestronglyMeasurable (by fun_prop)

def H1 : Prop :=
  ∀ T : ℕ, 3 ≤ T →
    let W (x : Table 2 T) := 4 * (crossSum x 0 0 * crossSum x 1 1 - (crossSum x 0 1)^2) /
      (crossSum x 0 0 + crossSum x 1 1)^2
    (Measure.pi (fun _ : Fin T => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))).map W =
      betaMeasure (((T - 2 : ℕ) : ℝ) / 2) 1

def H2 : Prop :=
  ∀ (n T : ℕ), 3 ≤ T → ∀ (R : Matrix (Fin n) (Fin n) ℝ), R.PosSemidef →
    (∀ i, R i i = 1) → R.rank ≤ 2 → ∀ t : ℝ, 0 < t → t < 2 →
    let W (x : Table 2 T) := 4 * (crossSum x 0 0 * crossSum x 1 1 - (crossSum x 0 1)^2) /
      (crossSum x 0 0 + crossSum x 1 1)^2
    (Measure.pi (fun _ : Fin T => multivariateGaussian 0 R)).real (bad R t) ≤
      (Measure.pi (fun _ : Fin T => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))).real
        {x | W x ≤ ((1 - t^2 / 4) / (1 + t^2 / 4))^2}

theorem main : H1 → H2 → OMA.R_mo_215710_R1.H1 := by
  intro law dominate n T hT R hR diag hrank t ht ht'
  let W (x : Table 2 T) := 4 * (crossSum x 0 0 * crossSum x 1 1 - (crossSum x 0 1)^2) /
    (crossSum x 0 0 + crossSum x 1 1)^2
  let u := (1 - t^2/4)/(1+t^2/4)
  let P := Measure.pi (fun _ : Fin T => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
  have hw : Measurable W := by dsimp [W,crossSum,empiricalMean]; fun_prop
  have hu : 0 < u := by
    apply div_pos _ (by positivity)
    nlinarith [mul_pos (sub_pos.mpr ht') (show 0 < 2+t by positivity)]
  have hu' : u < 1 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [sq_pos_of_pos ht]
  have hz : u^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hu') (show 0 < 1+u by positivity)]
  have htNat : 0 < T-2 := by omega
  have ha : 0 < (((T-2 : ℕ) : ℝ)/2) := by positivity
  apply (dominate n T hT R hR diag hrank t ht ht').trans
  change P.real (W ⁻¹' Iic (u^2)) ≤ _
  have hh := beta_one_cdf ha (sq_nonneg u) hz
  rw [← law T hT,Measure.real,Measure.map_apply hw measurableSet_Iic] at hh
  change P.real (W ⁻¹' Iic (u^2)) = _ at hh
  rw [hh]
  change (u^2 : ℝ) ^ (((T-2 : ℕ) : ℝ)/2) ≤ u^(T-2)
  rw [← Real.rpow_natCast_mul hu.le]
  norm_num
  rw [show (2 : ℝ)*(((T-2 : ℕ) : ℝ)/2) = ((T-2 : ℕ) : ℝ) by ring, Real.rpow_natCast]

end OMA.R_mo_215710_R1_H1_R1
