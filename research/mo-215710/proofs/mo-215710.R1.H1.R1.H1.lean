import OMAReductions.R_mo_215710_R1_H1_R1

/-! Exact determinant law for a centered standard two-channel Gaussian sample. -/

section
open MeasureTheory ProbabilityTheory

namespace PearsonPlane

private theorem char_series {E : Type*} [MeasurableSpace E] (M : Measure E) [IsFiniteMeasure M]
    (Z : E → ℝ) (hZ : Measurable Z) (hz : ∀ᵐ x ∂M, |Z x| ≤ 1) (t : ℝ) :
    HasSum (fun n : ℕ => ((t : ℂ)*Complex.I)^n / n.factorial * (∫ x, (Z x)^n ∂M : ℝ))
      (charFun (M.map Z) t) := by
  let w : ℂ := (t : ℂ)*Complex.I
  let F (n : ℕ) (x : E) : ℂ := (w*(Z x : ℂ))^n / n.factorial
  have sum := hasSum_integral_of_dominated_convergence (F := F) (μ := M)
    (f := fun x => Complex.exp (w*(Z x : ℂ))) (fun n _ => ‖w‖^n / n.factorial)
    (fun n => by dsimp [F]; fun_prop) (fun n => ?_) (ae_of_all _ fun _ => Real.summable_pow_div_factorial _)
    (integrable_const _) (ae_of_all _ fun x => ?_)
  · rw [charFun_apply_real,integral_map hZ.aemeasurable (by fun_prop)]
    convert! sum using 1
    · funext n
      change w^n/n.factorial * ((∫ x, (Z x)^n ∂M : ℝ) : ℂ) = _
      rw [← integral_complex_ofReal (f := fun x => (Z x)^n),← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp only [F,Complex.ofReal_pow,mul_pow]
      ring
    · apply integral_congr_ae
      filter_upwards with x
      dsimp [w]
      congr 1
      ring
  · filter_upwards [hz] with x hx
    simp only [F,norm_div,norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_right (norm_nonneg w) hx) _) (by positivity)
  · rw [Complex.exp_eq_exp_ℂ,NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable _).hasSum

/-- Moments on a bounded interval determine a finite real measure. The
exponential series is dominated uniformly on the interval. -/
theorem bounded_law_of_moments {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (X : Ω → ℝ) (Y : Ω' → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hx : ∀ᵐ x ∂P, |X x| ≤ 1) (hy : ∀ᵐ x ∂Q, |Y x| ≤ 1)
    (mom : ∀ n : ℕ, (∫ x, (X x)^n ∂P) = ∫ x, (Y x)^n ∂Q) :
    P.map X = Q.map Y := by
  apply Measure.ext_of_charFun
  funext t
  apply (char_series P X hX hx t).unique
  simpa only [← mom] using char_series Q Y hY hy t

/-- Nonnegative real variables are determined by their Laplace transforms
already at the nonnegative integers, via the bounded variable exp(-X). -/
theorem nonnegative_law_of_laplace {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (X : Ω → ℝ) (Y : Ω' → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (hx : ∀ᵐ x ∂P, 0 ≤ X x) (hy : ∀ᵐ x ∂Q, 0 ≤ Y x)
    (mom : ∀ n : ℕ, (∫ x, Real.exp (n * -X x) ∂P) = ∫ x, Real.exp (n * -Y x) ∂Q) :
    P.map X = Q.map Y := by
  let f (x : ℝ) := Real.exp (-x)
  let g (x : ℝ) := -Real.log x
  have mf : Measurable f := by unfold f; fun_prop
  have mg : Measurable g := by unfold g; fun_prop
  have hb (x : ℝ) (hx : 0 ≤ x) : |f x| ≤ 1 := by
    simp [f,abs_of_pos (Real.exp_pos _),hx]
  have eq : P.map (f ∘ X) = Q.map (f ∘ Y) := by
    apply bounded_law_of_moments P Q _ _ (mf.comp hX) (mf.comp hY)
      (hx.mono fun _ h => hb _ h) (hy.mono fun _ h => hb _ h)
    intro n
    simpa only [Function.comp_apply,f,← Real.exp_nat_mul] using mom n
  have a := congrArg (Measure.map g) eq
  rw [Measure.map_map mg (mf.comp hX),Measure.map_map mg (mf.comp hY)] at a
  simpa [f,g,Function.comp_def] using a

end PearsonPlane
end

section
open MeasureTheory ProbabilityTheory OMA.S_mo_215710
open scoped BigOperators RealInnerProductSpace

namespace PearsonPlane

noncomputable def energy {n : ℕ} (x : Row n) : ℝ := ∑ i, (x i)^2

noncomputable def centeredEnergy {n : ℕ} (x : Row n) : ℝ :=
  ∑ i, (x i-(∑ j, x j)/n)^2

theorem rotate_mean_dimension (n : ℕ) :
    ∃ U : Row (n+1) ≃ₗᵢ[ℝ] Row (n+1), ∀ x : Row (n+1),
      centeredEnergy x = ∑ i : Fin n, ((U x) i.succ)^2 := by
  let v : Row (n+1) := WithLp.toLp 2 (fun _ => (1 : ℝ))
  let e := EuclideanSpace.basisFun (Fin (n+1)) ℝ 0
  let s := Real.sqrt ((n+1 : ℕ) : ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  have hs2 : s^2 = ((n+1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin (n+1)) ℝ).orthonormal.norm_eq_one 0
  have hvn : ‖v‖ = ‖s • e‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs,he,mul_one,← sq_eq_sq₀ (norm_nonneg _) hs.le,
      EuclideanSpace.real_norm_sq_eq,hs2]
    simp [v]
  let U := Submodule.reflection (ℝ ∙ (v-s • e))ᗮ
  have huv : U v = s • e := Submodule.reflection_sub hvn
  refine ⟨U,fun x => ?_⟩
  have hsum : (∑ i, x i) = s*(U x) 0 := by
    have eq := U.inner_map_map v x
    rw [huv,real_inner_smul_left,EuclideanSpace.basisFun_inner] at eq
    simpa [PiLp.inner_apply,v] using eq.symm
  have total : (∑ i, (x i)^2) = ((U x) 0)^2 + ∑ i : Fin n, ((U x) i.succ)^2 := by
    rw [← EuclideanSpace.real_norm_sq_eq,← U.norm_map x, EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
  unfold centeredEnergy
  simp_rw [sub_sq,Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul,← Finset.mul_sum,total,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    hsum,← hs2]
  field_simp
  ring

/-- Centering n+1 independent Gaussian observations removes precisely one
Gaussian degree of freedom. The remaining energy has the same distribution
as the sum of squares of n uncentered standard normal observations. -/
theorem centered_energy_law (n : ℕ) :
    (stdGaussian (Row (n+1))).map centeredEnergy = (stdGaussian (Row n)).map energy := by
  obtain ⟨U,hU⟩ := rotate_mean_dimension n
  let tail (x : Row (n+1)) : Row n := WithLp.toLp 2 fun i => x i.succ
  have cov : (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ).submatrix Fin.succ Fin.succ = 1 := by
    ext i j
    simp [Matrix.submatrix,Matrix.one_apply]
  have mt : MeasurePreserving tail (stdGaussian (Row (n+1))) (stdGaussian (Row n)) := by
    simpa only [cov,multivariateGaussian_zero_one] using
      OMA.R_mo_215710_R1.select_normal Fin.succ (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) Matrix.PosSemidef.one
  have mu : MeasurePreserving U (stdGaussian _) (stdGaussian _) := ⟨U.continuous.measurable,stdGaussian_map U⟩
  have meas : Measurable (energy (n := n)) := by unfold energy; fun_prop
  have eq : centeredEnergy = energy ∘ (tail ∘ U) := funext hU
  rw [eq, ← Measure.map_map meas (mt.comp mu).measurable, (mt.comp mu).map_eq]

/-- Columns of the standard two-channel data array are independent standard
Gaussian vectors in the full recording space before any centering. -/
theorem columns_preserving (T : ℕ) :
    MeasurePreserving (fun x : Table 2 T => (WithLp.toLp 2 (fun k => x k 0), WithLp.toLp 2 (fun k => x k 1)))
      (Measure.pi fun _ : Fin T => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
      ((stdGaussian (Row T)).prod (stdGaussian (Row T))) := by
  let G := gaussianReal 0 1
  have norm (n : ℕ) : MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → Row n)
      (Measure.pi fun _ : Fin n => G) (stdGaussian (Row n)) := ⟨by fun_prop,map_pi_eq_stdGaussian⟩
  have coords : MeasurePreserving (WithLp.ofLp : Row 2 → Fin 2 → ℝ)
      (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) (Measure.pi fun _ : Fin 2 => G) := by
    refine ⟨by fun_prop,?_⟩
    rw [multivariateGaussian_zero_one,← (norm 2).map_eq,Measure.map_map (by fun_prop) (norm 2).measurable]
    exact Measure.map_id
  have row := (measurePreserving_finTwoArrow G).comp coords
  have rows := measurePreserving_pi (fun _ : Fin T => _) (fun _ => _) (fun _ => row)
  have sep := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin T) (fun _ => G) (fun _ => G)
  have pack : MeasurePreserving (Prod.map (WithLp.toLp 2) (WithLp.toLp 2))
      ((Measure.pi (fun _ : Fin T => G)).prod (Measure.pi (fun _ : Fin T => G)))
      ((stdGaussian (Row T)).prod (stdGaussian (Row T))) := by
    refine ⟨(norm T).measurable.prodMap (norm T).measurable,?_⟩
    rw [← Measure.map_prod_map _ _ (norm T).measurable (norm T).measurable,(norm T).map_eq]
  exact pack.comp (sep.comp rows)

theorem centered_contrast_law (n : ℕ) :
    (Measure.pi (fun _ : Fin (n+1) => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
      (fun x => (crossSum x 0 0 - crossSum x 1 1)/(crossSum x 0 0 + crossSum x 1 1)) =
    let E := (stdGaussian (Row n)).map energy
    (E.prod E).map (fun p => (p.1-p.2)/(p.1+p.2)) := by
  dsimp only
  let C (x : Table 2 (n+1)) := (WithLp.toLp 2 (fun k => x k 0),WithLp.toLp 2 (fun k => x k 1))
  let g (p : ℝ × ℝ) := (p.1-p.2)/(p.1+p.2)
  have hcoord := columns_preserving (n+1)
  have hm : Measurable (centeredEnergy (n := n+1)) := by unfold centeredEnergy; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hc (x : Table 2 (n+1)) (i : Fin 2) :
      crossSum x i i = centeredEnergy (WithLp.toLp 2 (fun k => x k i)) := by
    simp [crossSum,centeredEnergy,empiricalMean,sq]
  have eq : (fun x : Table 2 (n+1) => (crossSum x 0 0 - crossSum x 1 1)/(crossSum x 0 0 + crossSum x 1 1)) =
      (g ∘ (Prod.map centeredEnergy centeredEnergy)) ∘ C := by funext x; simp [hc,g,C]
  rw [eq,← Measure.map_map (hg.comp (hm.prodMap hm)) hcoord.measurable,hcoord.map_eq,
    ← Measure.map_map hg (hm.prodMap hm),← Measure.map_prod_map _ _ hm hm,centered_energy_law]

end PearsonPlane
end

section
open MeasureTheory ProbabilityTheory OMA.S_mo_215710
open scoped BigOperators ENNReal

namespace PearsonPlane

theorem gamma_laplace {a r s : ℝ} (ha : 0 < a) (hr : 0 < r) (hs : 0 ≤ s) :
    (∫ x : ℝ, Real.exp (-s*x) ∂gammaMeasure a r) = (r/(r+s))^a := by
  have hp : 0 < r+s := by linarith
  let c := (r/(r+s))^a
  have hc : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  have tilt (x : ℝ) :
      gammaPDF a r x * ENNReal.ofReal (Real.exp (-s*x)) =
      ENNReal.ofReal c * gammaPDF a (r+s) x := by
    rw [gammaPDF,gammaPDF,← ENNReal.ofReal_mul (gammaPDFReal_nonneg ha hr x),← ENNReal.ofReal_mul hc]
    congr 1
    by_cases hx : 0 ≤ x
    · simp only [gammaPDFReal,if_pos hx]
      rw [mul_assoc,← Real.exp_add]
      change _ = ((r/(r+s))^a) * _
      rw [Real.div_rpow hr.le hp.le,show -(r*x)+ -s*x = -((r+s)*x) by ring]
      field_simp [(Real.rpow_pos_of_pos hp a).ne']
    · simp [gammaPDFReal,hx]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (Real.exp_pos _).le) (by fun_prop)]
  rw [gammaMeasure,lintegral_withDensity_eq_lintegral_mul₀ (by unfold gammaPDF; fun_prop) (by fun_prop)]
  simp only [Pi.mul_apply,tilt]
  rw [lintegral_const_mul'' _ (by unfold gammaPDF; fun_prop),lintegral_gammaPDF_eq_one ha hp,
    mul_one,ENNReal.toReal_ofReal hc]

theorem gaussian_square_laplace {s : ℝ} (hs : 0 ≤ s) :
    (∫ x : ℝ, Real.exp (-s*x^2/2) ∂gaussianReal 0 1) = 1/Real.sqrt (1+s) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,smul_eq_mul]
  have ex (x : ℝ) : (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(x^2)/2) *
      Real.exp (-s*x^2/2) = (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-((1+s)/2)*x^2) := by
    rw [mul_assoc,← Real.exp_add]
    congr 2
    ring
  simp_rw [ex]
  rw [integral_const_mul,integral_gaussian]
  have he : Real.pi/((1+s)/2) = 2*Real.pi/(1+s) := by field_simp
  rw [he,Real.sqrt_div (by positivity)]
  field_simp

theorem energy_laplace (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (∫ z : Row n, Real.exp (-s*(energy z/2)) ∂stdGaussian (Row n)) = (1/(1+s)) ^ ((n : ℝ)/2) := by
  rw [← map_pi_eq_stdGaussian,integral_map (by fun_prop) (by unfold energy; fun_prop)]
  have f (x : Fin n → ℝ) : Real.exp (-s*(energy (WithLp.toLp 2 x)/2)) =
      ∏ i, Real.exp (-s*(x i)^2/2) := by
    rw [← Real.exp_sum]
    congr 1
    unfold energy
    simp only [← Finset.sum_div,← Finset.mul_sum]
    ring
  simp_rw [f]
  rw [integral_fintype_prod_eq_pow (fun x : ℝ => Real.exp (-s*x^2/2)),gaussian_square_laplace hs,
    Fintype.card_fin,show 1/Real.sqrt (1+s) = Real.sqrt (1/(1+s)) by rw [Real.sqrt_div zero_le_one,Real.sqrt_one],Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast (by positivity)]
  congr 1
  ring

theorem gamma_pos_ae (a r : ℝ) : ∀ᵐ x ∂gammaMeasure a r, 0 < x := by
  have hc : ∀ᵐ x ∂gammaMeasure a r, x ≠ 0 :=
    (withDensity_absolutelyContinuous volume (gammaPDF a r)).ae_le (Measure.ae_ne volume 0)
  have hnon : ∀ᵐ x ∂gammaMeasure a r, 0 ≤ x := by
    rw [ae_iff]
    have hset : MeasurableSet {x : ℝ | ¬ 0 ≤ x} := measurableSet_Ici.compl
    change (volume.withDensity (gammaPDF a r)) {x : ℝ | ¬ 0 ≤ x} = 0
    rw [withDensity_apply _ hset]
    exact setLIntegral_eq_zero hset fun x hx => gammaPDF_of_neg (lt_of_not_ge hx)
  filter_upwards [hc,hnon] with x hn hpos
  exact lt_of_le_of_ne hpos (Ne.symm hn)

/-- The sum of squared standard Gaussian coordinates, divided by two,
has a unit-rate gamma law in every positive dimension. -/
theorem half_energy_gamma (n : ℕ) (hn : 0 < n) :
    (stdGaussian (Row n)).map (fun x => energy x/2) = gammaMeasure ((n:ℝ)/2) 1 := by
  have ha : 0 < (n:ℝ)/2 := by positivity
  have : IsProbabilityMeasure (gammaMeasure ((n:ℝ)/2) 1) := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  rw [← Measure.map_id (μ := gammaMeasure ((n:ℝ)/2) 1)]
  have hm : Measurable (fun x : Row n => energy x/2) := by unfold energy; fun_prop
  apply nonnegative_law_of_laplace _ _ _ _ hm measurable_id
    (ae_of_all _ fun x => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_two)
    ((gamma_pos_ae _ _).mono fun _ h => h.le)
  intro k
  simp only [id_eq,← neg_mul_eq_mul_neg]
  simpa only [neg_mul] using (energy_laplace n (Nat.cast_nonneg k)).trans
    (gamma_laplace ha zero_lt_one (Nat.cast_nonneg k)).symm

end PearsonPlane
end

section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace PearsonPlane
namespace GammaRatio

private noncomputable def density (a r x : ℝ) : ℝ≥0∞ :=
  if 0 < x then gammaPDF a r x else 0

private theorem measurable_density (a r : ℝ) : Measurable (density a r) := by
  unfold density gammaPDF
  exact Measurable.ite measurableSet_Ioi (by fun_prop) (by fun_prop)

private theorem density_ae (a r : ℝ) : density a r =ᵐ[volume] gammaPDF a r := by
  have h₀ : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
  filter_upwards [h₀] with x hx
  rcases lt_or_gt_of_ne hx with h | h
  · simp [density, h.not_gt, gammaPDF_of_neg h]
  · simp [density, h]

private theorem integrate_gamma {a r : ℝ} (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂gammaMeasure a r) = ∫⁻ x, density a r x * f x := by
  rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ (by unfold gammaPDF; fun_prop) hf]
  apply lintegral_congr_ae
  filter_upwards [density_ae a r] with x hx
  simp [hx]

private theorem scale (s : ℝ) (hs : 0 < s) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x) = ∫⁻ u, ENNReal.ofReal s * f (s*u) := by
  calc
    _ = ∫⁻ x, f x ∂(ENNReal.ofReal |s| • Measure.map (fun u : ℝ => s*u) volume) := by
      rw [Real.smul_map_volume_mul_left hs.ne']
    _ = _ := by
      rw [lintegral_smul_measure, lintegral_map hf (by fun_prop), abs_of_pos hs]
      exact (lintegral_const_mul (ENNReal.ofReal s)
        (show Measurable (fun u : ℝ => f (s*u)) from hf.comp (by fun_prop))).symm

private theorem density_factor (a b r s u : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hs : 0 < s) :
    ENNReal.ofReal s * (density a r (s*u) * density b r (s-s*u)) =
      density (a+b) r s * betaPDF a b u := by
  by_cases hu : 0 < u
  · by_cases hu' : u < 1
    · have hsu := mul_pos hs hu
      have hv : 0 < 1-u := by linarith
      have hsv : 0 < s-s*u := by nlinarith [mul_pos hs hv]
      simp only [density, if_pos hsu, if_pos hsv, if_pos hs]
      simp only [gammaPDF, betaPDF]
      rw [← ENNReal.ofReal_mul (gammaPDFReal_nonneg ha hr _), ← ENNReal.ofReal_mul hs.le,
        ← ENNReal.ofReal_mul (gammaPDFReal_nonneg (add_pos ha hb) hr s)]
      congr 1
      simp only [gammaPDFReal, if_pos hsu.le, if_pos hsv.le, if_pos hs.le, betaPDFReal,
        if_pos (And.intro hu hu'), beta]
      rw [show s-s*u=s*(1-u) by ring, Real.mul_rpow hs.le hu.le, Real.mul_rpow hs.le hv.le,
        Real.rpow_add hr a b]
      have he : exp (-(r*(s*u))) * exp (-(r*(s*(1-u)))) = exp (-(r*s)) := by
        rw [← exp_add]; congr 1; ring
      have hp : s * (s^(a-1) * s^(b-1)) = s^(a+b-1) := by
        calc
          _ = s^(1:ℝ) * (s^(a-1) * s^(b-1)) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hs, ← Real.rpow_add hs]; congr 1; ring
      have hga := (Real.Gamma_pos_of_pos ha).ne'
      have hgb := (Real.Gamma_pos_of_pos hb).ne'
      have hgab := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
      calc
        _ = ((r^a*r^b) / (Real.Gamma a * Real.Gamma b)) *
            (s * (s^(a-1)*s^(b-1))) * (exp (-(r*(s*u))) * exp (-(r*(s*(1-u))))) *
            (u^(a-1)*(1-u)^(b-1)) := by field_simp
        _ = _ := by rw [he, hp]; field_simp
    · have hn : ¬ 0 < s-s*u := by
        nlinarith [mul_nonneg hs.le (sub_nonneg.mpr (le_of_not_gt hu'))]
      simp [density, hn, betaPDF_eq_zero_of_one_le (le_of_not_gt hu')]
  · have hn : ¬ 0 < s*u := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hs.le (le_of_not_gt hu))
    simp [density, hn, betaPDF_eq_zero_of_nonpos (le_of_not_gt hu)]

private theorem fiber (a b r s : ℝ) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, (density a r x * density b r (s-x)) * f (x/s)) =
      density (a+b) r s * ∫⁻ u, betaPDF a b u * f u := by
  by_cases hs : 0 < s
  · rw [scale s hs _ (by
      exact ((measurable_density ..).mul ((measurable_density ..).comp (by fun_prop))).mul
        (hf.comp (by fun_prop)))]
    calc
      _ = ∫⁻ u, density (a+b) r s * (betaPDF a b u * f u) := by
        apply lintegral_congr
        intro u
        rw [← mul_assoc, density_factor _ _ _ _ _ ha hb hr hs, mul_div_cancel_left₀ _ hs.ne',
          mul_assoc]
      _ = _ := lintegral_const_mul _ ((by unfold betaPDF; fun_prop : Measurable (betaPDF a b)).mul hf)
  · have hzero (x : ℝ) : density a r x * density b r (s-x) = 0 := by
      by_cases hx : 0 < x
      · have hx' : ¬ 0 < s-x := by linarith
        simp [density, hx']
      · simp [density, hx]
    simp_rw [hzero, zero_mul, lintegral_zero]
    simp [density, hs]

theorem common_rate {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    ((gammaMeasure a r).prod (gammaMeasure b r)).map (fun p : ℝ × ℝ => p.1/(p.1+p.2)) =
      betaMeasure a b := by
  let := isProbabilityMeasure_gammaMeasure ha hr
  let := isProbabilityMeasure_gammaMeasure hb hr
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (by fun_prop), lintegral_prod (fun p : ℝ × ℝ => f (p.1/(p.1+p.2)))
    (by fun_prop)]
  change (∫⁻ x, ∫⁻ y, f (x/(x+y)) ∂gammaMeasure b r ∂gammaMeasure a r) = _
  rw [integrate_gamma _ (by fun_prop)]
  have innerGamma (x : ℝ) : (∫⁻ y, f (x/(x+y)) ∂gammaMeasure b r) =
      ∫⁻ y, density b r y * f (x/(x+y)) :=
    integrate_gamma _ (hf.comp (by fun_prop))
  simp_rw [innerGamma]
  calc
    _ = ∫⁻ x, ∫⁻ y, (density a r x * density b r y) * f (x/(x+y)) := by
      apply lintegral_congr
      intro x
      simp_rw [mul_assoc]
      exact (lintegral_const_mul (density a r x)
        (show Measurable (fun y : ℝ => density b r y * f (x/(x+y))) from
          (measurable_density ..).mul (hf.comp (by fun_prop)))).symm
    _ = ∫⁻ x, ∫⁻ s, (density a r x * density b r (s-x)) * f (x/s) := by
      apply lintegral_congr
      intro x
      rw [← lintegral_add_left_eq_self (fun s : ℝ => (density a r x * density b r (s-x)) * f (x/s)) x]
      simp
    _ = ∫⁻ s, ∫⁻ x, (density a r x * density b r (s-x)) * f (x/s) := by
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      exact (((measurable_density ..).comp measurable_fst).mul
        ((measurable_density ..).comp (by fun_prop))).mul (hf.comp (by fun_prop))
    _ = _ := by
      simp_rw [fiber _ _ _ _ ha hb hr f hf]
      rw [lintegral_mul_const _ (measurable_density ..), lintegral_congr_ae (density_ae (a+b) r),
        lintegral_gammaPDF_eq_one (add_pos ha hb) hr, one_mul, betaMeasure,
        lintegral_withDensity_eq_lintegral_mul _ (by unfold betaPDF; fun_prop) hf]
      rfl

end GammaRatio

theorem gamma_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((gammaMeasure a 1).prod (gammaMeasure b 1)).map (fun p : ℝ × ℝ => p.1/(p.1+p.2)) =
      betaMeasure a b := GammaRatio.common_rate ha hb zero_lt_one

end PearsonPlane
end

section
/-! The normalized complex sample scatter has twice the phase of the
observations. Its modulus is the eccentricity of the two-channel sample. -/

open MeasureTheory ProbabilityTheory OMA.S_mo_215710
open scoped BigOperators RealInnerProductSpace

namespace PearsonPlane

noncomputable def mean {T : ℕ} (z : Fin T → ℂ) : ℂ := (∑ i, z i) / T

noncomputable def scatter {T : ℕ} (z : Fin T → ℂ) : ℂ :=
  (∑ i, (z i - mean z)^2) / ((∑ i, Complex.normSq (z i - mean z) : ℝ) : ℂ)

theorem measurable_scatter (T : ℕ) : Measurable (scatter (T := T)) := by
  unfold scatter mean
  fun_prop

theorem scatter_rotated {T : ℕ} (u : Circle) (z : Fin T → ℂ) :
    scatter (fun i => (u : ℂ) * z i) = (u : ℂ)^2 * scatter z := by
  have hm : mean (fun i => (u : ℂ) * z i) = u * mean z := by
    unfold mean
    rw [← Finset.mul_sum,mul_div_assoc]
  simp_rw [scatter,hm,← mul_sub, mul_pow,Complex.normSq_mul, Circle.normSq_coe,one_mul]
  rw [← Finset.mul_sum,mul_div_assoc]

theorem iid_rotation (T : ℕ) (u : Circle) :
    MeasurePreserving (fun z : Fin T → ℂ => fun i => (u : ℂ) * z i)
      (Measure.pi (fun _ : Fin T => stdGaussian ℂ)) (Measure.pi (fun _ : Fin T => stdGaussian ℂ)) := by
  have mp : MeasurePreserving (fun z : ℂ => (u : ℂ)*z) (stdGaussian ℂ) (stdGaussian ℂ) :=
    ⟨by fun_prop,stdGaussian_map (_root_.rotation u)⟩
  refine ⟨by fun_prop, ?_⟩
  rw [Measure.pi_map_pi (fun _ => mp.measurable.aemeasurable)]
  simp [mp.map_eq]

theorem scatter_circular (T : ℕ) (u : Circle) :
    let P := Measure.pi (fun _ : Fin T => stdGaussian ℂ)
    (P.map scatter).map (fun z : ℂ => (u : ℂ)*z) = P.map scatter := by
  dsimp only
  obtain ⟨a,rfl⟩ := Circle.exp_surjective u
  let v := Circle.exp (a/2)
  have hv : v^2 = Circle.exp a := by
    rw [sq,← Circle.exp_add]
    congr 1
    ring
  have heq : (fun w : ℂ => ((Circle.exp a : Circle) : ℂ) * w) ∘ scatter =
      (scatter (T := T)) ∘ (fun z : Fin T → ℂ => fun i => (v : ℂ)* z i) := by
    funext z
    simp only [Function.comp_apply,scatter_rotated,← hv,Circle.coe_pow]
  rw [Measure.map_map (by fun_prop) (measurable_scatter T),heq,
    ← Measure.map_map (measurable_scatter T) (iid_rotation T v).measurable,
    (iid_rotation T v).map_eq]

theorem eq_of_circular_real_marginal (P Q : Measure ℂ) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hp : ∀ u : Circle, P.map (fun z => (u : ℂ)*z) = P)
    (hq : ∀ u : Circle, Q.map (fun z => (u : ℂ)*z) = Q)
    (hre : P.map Complex.re = Q.map Complex.re) : P = Q := by
  have project (M : Measure ℂ) (hm : ∀ u : Circle, M.map (fun z => (u : ℂ)*z) = M)
      (u : Circle) (r : ℝ) :
      charFun M (_root_.rotation u (r : ℂ)) = charFun (M.map Complex.re) r := by
    rw [charFun_apply,charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
    conv_lhs => rw [← hm u]
    rw [integral_map (by fun_prop) (by fun_prop)]
    apply integral_congr_ae
    filter_upwards with x
    change Complex.exp (↑(inner ℝ (_root_.rotation u x) (_root_.rotation u (r : ℂ))) * Complex.I) = _
    rw [(_root_.rotation u).inner_map_map]
    simp [real_inner_eq_re_inner ℂ, RCLike.inner_apply, mul_comm]
  apply Measure.ext_of_charFun
  funext t
  have ht : _root_.rotation (Circle.exp t.arg) (‖t‖ : ℂ) = t := by
    change Complex.exp (t.arg*Complex.I) * ‖t‖ = t
    rw [mul_comm, Complex.norm_mul_exp_arg_mul_I]
  rw [← ht, project P hp,project Q hq,hre]

noncomputable def complexTable {T : ℕ} (x : Table 2 T) : Fin T → ℂ :=
  fun k => Complex.orthonormalBasisOneI.repr.symm (x k)

theorem complexTable_preserving (T : ℕ) : MeasurePreserving (complexTable (T := T))
    (Measure.pi fun _ : Fin T => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (Measure.pi fun _ : Fin T => stdGaussian ℂ) := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  have mp : MeasurePreserving e (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) (stdGaussian ℂ) :=
    ⟨e.continuous.measurable,by rw [multivariateGaussian_zero_one]; exact stdGaussian_map e⟩
  refine ⟨measurable_pi_lambda _ (fun k => mp.measurable.comp (measurable_pi_apply k)), ?_⟩
  change (Measure.pi _).map (fun x k => e (x k)) = _
  rw [Measure.pi_map_pi (fun _ => mp.measurable.aemeasurable)]
  simp only [mp.map_eq]

theorem scatter_components {T : ℕ} (x : Table 2 T) :
    (scatter (complexTable x)).re =
      (crossSum x 0 0 - crossSum x 1 1)/(crossSum x 0 0 + crossSum x 1 1) ∧
    (scatter (complexTable x)).im =
      (2*crossSum x 0 1)/(crossSum x 0 0 + crossSum x 1 1) := by
  let z := complexTable x
  have re (k : Fin T) : (z k).re = x k 0 := by simp [z,complexTable]
  have im (k : Fin T) : (z k).im = x k 1 := by simp [z,complexTable]
  have mr : (mean z).re = empiricalMean x 0 := by simp [mean,empiricalMean, Complex.re_sum, re]
  have mi : (mean z).im = empiricalMean x 1 := by simp [mean,empiricalMean, Complex.im_sum, im]
  have den : (∑ k, Complex.normSq (z k - mean z)) = crossSum x 0 0 + crossSum x 1 1 := by
    simp [Complex.normSq_apply, Complex.sub_re,Complex.sub_im,re,im,mr,mi,crossSum,Finset.sum_add_distrib]
  have rr : (∑ k, (z k-mean z)^2).re = crossSum x 0 0-crossSum x 1 1 := by
    simp [sq,Complex.re_sum,Complex.mul_re,re,im,mr,mi,crossSum,Finset.sum_sub_distrib]
  have ii : (∑ k, (z k-mean z)^2).im = 2*crossSum x 0 1 := by
    simp [sq,Complex.im_sum,Complex.mul_im,re,im,mr,mi,crossSum,Finset.sum_add_distrib,mul_comm]
    ring
  change (scatter z).re = _ ∧ (scatter z).im = _
  simp only [scatter,Complex.div_ofReal_re,Complex.div_ofReal_im,den,rr,ii,and_self]

theorem determinant_from_scatter {T : ℕ} (x : Table 2 T) (ht : crossSum x 0 0+crossSum x 1 1 ≠ 0) :
    4*(crossSum x 0 0*crossSum x 1 1-(crossSum x 0 1)^2)/(crossSum x 0 0 + crossSum x 1 1)^2 =
      1-Complex.normSq (scatter (complexTable x)) := by
  rw [Complex.normSq_apply,(scatter_components x).1,(scatter_components x).2]
  field_simp
  ring

theorem trace_ne_zero {T : ℕ} (hT : 2 ≤ T) :
    ∀ᵐ x : Table 2 T ∂Measure.pi (fun _ : Fin T => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)),
      crossSum x 0 0+crossSum x 1 1 ≠ 0 := by
  let P := multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let Q := Measure.pi (fun _ : Fin T => P)
  let G := gaussianReal 0 1
  let i : Fin T := ⟨0,by omega⟩
  let j : Fin T := ⟨1,by omega⟩
  let F (k : Fin T) (x : Table 2 T) := x k 0
  have ev : MeasurePreserving (fun z : Row 2 => z 0) P G := by
    simpa [P,G] using (measurePreserving_eval_multivariateGaussian
      (μ := (0 : Row 2)) (i := (0 : Fin 2)) (Matrix.PosSemidef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef))
  have mp (k : Fin T) : MeasurePreserving (F k) Q G :=
    ev.comp (measurePreserving_eval (fun _ : Fin T => P) k)
  have ind : iIndepFun F Q := iIndepFun_pi (fun _ => ev.measurable.aemeasurable)
  have hj : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  have pair := (ind.indepFun hj).map_prod_eq_prod_map_map (mp i).measurable.aemeasurable (mp j).measurable.aemeasurable
  rw [(mp i).map_eq,(mp j).map_eq] at pair
  let diag : Set (ℝ × ℝ) := {p | p.1 = p.2}
  have hdiag : MeasurableSet diag := (isClosed_eq continuous_fst continuous_snd).measurableSet
  have : NullSingletonClass G := nullSingletonClass_gaussianReal one_ne_zero
  have zero : (G.prod G) diag = 0 := by
    rw [Measure.prod_apply hdiag]
    have hd (v : ℝ) : (Prod.mk v ⁻¹' diag) = {v} := by ext y; simp [diag,eq_comm]
    simp [hd]
  have diff : ∀ᵐ x ∂Q, F i x ≠ F j x := by
    rw [ae_iff]
    rw [← pair,Measure.map_apply ((mp i).measurable.prodMk (mp j).measurable) hdiag] at zero
    simpa [diag] using zero
  filter_upwards [diff] with x hx
  intro hzero
  have nonneg (k : Fin 2) : 0 ≤ crossSum x k k := Finset.sum_nonneg fun a _ => mul_self_nonneg _
  have h0 : crossSum x 0 0 = 0 := by linarith [nonneg 0,nonneg 1]
  have term := (Finset.sum_eq_zero_iff_of_nonneg fun (k : Fin T) _ =>
      mul_self_nonneg (x k 0 - empiricalMean x 0)).mp h0
  have h (k : Fin T) : x k 0 = empiricalMean x 0 := by
    simpa [sub_eq_zero] using (mul_self_eq_zero.mp (term k (Finset.mem_univ _)))
  exact hx ((h i).trans (h j).symm)

/-- Equality of one scalar contrast identifies the entire circular scatter
law. Pushing along its squared radius then gives the centered determinant
law, with zero sample trace removed on a proved null set. -/
theorem determinant_law_of_contrast {T : ℕ} (hT : 2 ≤ T) (M : Measure ℂ) [IsFiniteMeasure M]
    (circular : ∀ u : Circle, M.map (fun z => (u : ℂ)*z) = M)
    (first : (Measure.pi (fun _ : Fin T => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
      (fun x => (crossSum x 0 0-crossSum x 1 1)/(crossSum x 0 0+crossSum x 1 1)) = M.map Complex.re) :
    (Measure.pi (fun _ : Fin T => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
      (fun x => 4*(crossSum x 0 0 * crossSum x 1 1 - (crossSum x 0 1)^2) /
        (crossSum x 0 0 + crossSum x 1 1)^2) = M.map (fun z => 1-Complex.normSq z) := by
  let Q := Measure.pi (fun _ : Fin T => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
  let P := Measure.pi (fun _ : Fin T => stdGaussian ℂ)
  have mp := complexTable_preserving T
  have hs : Q.map (scatter ∘ complexTable) = P.map scatter := by
    rw [← Measure.map_map (measurable_scatter T) mp.measurable,mp.map_eq]
  have eqM : P.map scatter = M := by
    apply eq_of_circular_real_marginal _ _ (scatter_circular T) circular
    rw [← hs,Measure.map_map Complex.measurable_re ((measurable_scatter T).comp mp.measurable)]
    have hre : Complex.re ∘ (scatter ∘ complexTable) = (fun x : Table 2 T =>
        (crossSum x 0 0-crossSum x 1 1)/(crossSum x 0 0+crossSum x 1 1)) := by
      funext x
      exact (scatter_components x).1
    rw [hre]
    exact first
  rw [← eqM, ← hs,Measure.map_map (by fun_prop) ((measurable_scatter T).comp mp.measurable)]
  apply Measure.map_congr
  filter_upwards [trace_ne_zero hT] with x hx
  exact determinant_from_scatter x hx

end PearsonPlane
end

section
open MeasureTheory ProbabilityTheory Set OMA.S_mo_215710

namespace PearsonPlane

noncomputable local instance circleMeasureDiskReference : MeasurableSpace Circle := borel Circle
local instance circleBorelDiskReference : BorelSpace Circle := ⟨rfl⟩

noncomputable def phase : Measure Circle := Measure.haarMeasure ⊤
  deriving Measure.IsHaarMeasure

instance : IsProbabilityMeasure phase := ⟨Measure.haarMeasure_self⟩

noncomputable def fromPolar (p : ℝ × Circle) : ℂ := (Real.sqrt (1-p.1) : ℂ) * (p.2 : ℂ)

noncomputable def disk (a : ℝ) : Measure ℂ := ((betaMeasure a 1).prod phase).map fromPolar

theorem disk_circular {a : ℝ} (ha : 0 < a) (u : Circle) :
    (disk a).map (fun z => (u : ℂ)*z) = disk a := by
  have : IsProbabilityMeasure (betaMeasure a 1) := isProbabilityMeasureBeta ha zero_lt_one
  have m : Measurable fromPolar := by unfold fromPolar; fun_prop
  have rot := measurePreserving_mul_left phase u
  have hpos : (fun z : ℂ => (u : ℂ)*z) ∘ fromPolar = fromPolar ∘ Prod.map id (fun v : Circle => u*v) := by
    funext p
    simp [fromPolar,mul_left_comm]
  rw [disk,Measure.map_map (by fun_prop) m,hpos,← Measure.map_map m (measurable_id.prodMap rot.measurable),
    ← Measure.map_prod_map _ _ measurable_id rot.measurable,Measure.map_id,rot.map_eq]

theorem disk_radius {a : ℝ} (ha : 0 < a) : (disk a).map (fun z => 1-Complex.normSq z) = betaMeasure a 1 := by
  have : IsProbabilityMeasure (betaMeasure a 1) := isProbabilityMeasureBeta ha zero_lt_one
  have m : Measurable fromPolar := by unfold fromPolar; fun_prop
  have bound : ∀ᵐ w ∂betaMeasure a 1, w ≤ 1 := by
    rw [ae_iff]
    change (volume.withDensity (betaPDF a 1)) {w : ℝ | ¬ w ≤ 1} = 0
    have hs : MeasurableSet {w : ℝ | ¬ w ≤ 1} := measurableSet_Iic.compl
    rw [withDensity_apply _ hs]
    exact setLIntegral_eq_zero hs (fun x hx => betaPDF_eq_zero_of_one_le (lt_of_not_ge hx).le)
  rw [disk,Measure.map_map (by fun_prop) m]
  calc
    _ = ((betaMeasure a 1).prod phase).map Prod.fst := by
      apply Measure.map_congr
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := betaMeasure a 1) (ν := phase)).ae bound] with p hp
      change 1-Complex.normSq (fromPolar p) = p.1
      have h : p.1 ≤ 1 := hp
      simp [fromPolar,Complex.normSq_ofReal,← sq,Real.sq_sqrt (sub_nonneg.mpr h)]
    _ = _ := by simp

/-- For iid centered Gaussian recordings the full eccentricity law follows
from the distribution of the signed difference of the two column energies.
The reference phase has normalized Haar measure and is independent of the
beta variable. -/
theorem determinant_beta_of_scalar {T : ℕ} (hT : 3 ≤ T) {a : ℝ} (ha : 0 < a)
    (first : (Measure.pi (fun _ : Fin T => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
      (fun x => (crossSum x 0 0-crossSum x 1 1)/(crossSum x 0 0+crossSum x 1 1)) =
      ((betaMeasure a 1).prod phase).map (fun p => Real.sqrt (1-p.1)*(p.2 : ℂ).re)) :
    (Measure.pi (fun _ : Fin T => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
      (fun x => 4*(crossSum x 0 0 * crossSum x 1 1 - (crossSum x 0 1)^2) /
        (crossSum x 0 0 + crossSum x 1 1)^2) = betaMeasure a 1 := by
  have : IsProbabilityMeasure (betaMeasure a 1) := isProbabilityMeasureBeta ha zero_lt_one
  have m : Measurable fromPolar := by unfold fromPolar; fun_prop
  have : IsProbabilityMeasure (disk a) := Measure.isProbabilityMeasure_map m.aemeasurable
  apply (determinant_law_of_contrast (by omega) (disk a) (disk_circular ha) _).trans (disk_radius ha)
  rw [first,disk,Measure.map_map Complex.measurable_re m]
  congr 1
  funext p
  simp [fromPolar,Complex.mul_re]

end PearsonPlane
end

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PearsonPlane

theorem beta_in_unit {a b : ℝ} : ∀ᵐ x ∂betaMeasure a b, x ∈ Ioo 0 1 := by
  rw [ae_iff]
  have m : MeasurableSet {x : ℝ | x ∉ Ioo 0 1} := measurableSet_Ioo.compl
  change (volume.withDensity (betaPDF a b)) {x : ℝ | x ∉ Ioo 0 1} = 0
  rw [withDensity_apply _ m]
  apply setLIntegral_eq_zero m
  intro x hx
  change ¬(0 < x ∧ x < 1) at hx
  rw [betaPDF_eq,if_neg hx,ENNReal.ofReal_zero]
  rfl

private theorem beta_integral {b : ℝ} (hb : 0 < b) (f : ℝ → ℝ) :
    (∫ x, f x ∂betaMeasure b b) =
      (1/beta b b) * ∫ x in (0 : ℝ)..1, (x^(b-1)*(1-x)^(b-1))*f x := by
  have hb' := beta_pos hb hb
  rw [betaMeasure,integral_withDensity_eq_integral_toReal_smul₀ (f := betaPDF b b)
    (by unfold betaPDF; fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f]
  have eq (x : ℝ) : (betaPDF b b x).toReal • f x =
      (Ioo (0 : ℝ) 1).indicator (fun x => (1/beta b b)*((x^(b-1)*(1-x)^(b-1))*f x)) x := by
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · have nn := mul_nonneg (mul_nonneg (div_nonneg zero_le_one hb'.le) (Real.rpow_nonneg hx.1.le (b-1)))
        (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) (b-1))
      rw [indicator_of_mem hx,betaPDF_of_pos_lt_one hx.1 hx.2,ENNReal.toReal_ofReal nn]
      simp only [smul_eq_mul]
      ring
    · rw [indicator_of_notMem hx,betaPDF_eq,if_neg (show ¬(0 < x ∧ x < 1) from hx),
        ENNReal.ofReal_zero,ENNReal.toReal_zero,zero_smul]
  simp_rw [eq]
  rw [integral_indicator measurableSet_Ioo,integral_const_mul,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

theorem beta_stein {b : ℝ} (hb : 1 ≤ b) (f f' : ℝ → ℝ) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hc' : Continuous f') :
    (∫ x, b*(1-2*x)*f x + x*(1-x)*f' x ∂betaMeasure b b) = 0 := by
  have bp : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hn : 0 ≤ b-1 := sub_nonneg.mpr hb
  have cf : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  let w (x : ℝ) := x^(b-1)*(1-x)^(b-1)
  let F (x : ℝ) := x^b*(1-x)^b*f x
  let D (x : ℝ) := w x*(b*(1-2*x)*f x + x*(1-x)*f' x)
  have shift {x : ℝ} (hx : 0 < x) : x^b = x^(b-1)*x := by
    rw [← Real.rpow_add_one hx.ne']
    congr 1
    ring
  have der (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt F (D x) x := by
    have hl := (hasDerivAt_id x).rpow_const (p := b) (Or.inr hb)
    have hr := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).rpow_const (p := b) (Or.inr hb)
    convert! (hl.mul hr).mul (hd x) using 1
    dsimp [D,w]
    rw [shift hx.1,shift (sub_pos.mpr hx.2)]
    ring
  have co : Continuous F := by dsimp [F]; fun_prop (disch := positivity)
  have cd : Continuous D := by dsimp [D,w]; fun_prop (disch := positivity)
  have ii := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one co.continuousOn der
    (cd.intervalIntegrable 0 1)
  have hi : (∫ x in (0 : ℝ)..1, D x) = 0 := by simpa [F,Real.zero_rpow bp.ne'] using ii
  rw [beta_integral bp]
  change (1/beta b b)*(∫ x in (0 : ℝ)..1, D x) = 0
  rw [hi,mul_zero]

theorem symmetric_beta_mean {b : ℝ} (hb : 1 ≤ b) :
    (∫ x, 2*x-1 ∂betaMeasure b b) = 0 := by
  have h := beta_stein hb (fun _ => 1) (fun _ => 0) (fun x => hasDerivAt_const x 1) continuous_const
  simp only [mul_one,mul_zero,add_zero] at h
  have eq (x : ℝ) : b*(1-2*x) = (-b)*(2*x-1) := by ring
  simp_rw [eq,integral_const_mul] at h
  rcases mul_eq_zero.mp h with h|h
  · linarith
  · exact h

theorem symmetric_beta_moment {b : ℝ} (hb : 1 ≤ b) (k : ℕ) :
    (2*b+k+1) * (∫ x, (2*x-1)^(k+2) ∂betaMeasure b b) =
      (k+1) * (∫ x, (2*x-1)^k ∂betaMeasure b b) := by
  have bp : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have : IsProbabilityMeasure (betaMeasure b b) := isProbabilityMeasureBeta bp bp
  have hi (n : ℕ) : Integrable (fun x : ℝ => (2*x-1)^n) (betaMeasure b b) := by
    apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
    filter_upwards [beta_in_unit (a := b) (b := b)] with x hx
    simp only [Real.norm_eq_abs,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => (2*t-1)^(k+1)) ((k+1)*2*(2*x-1)^k) x := by
    convert! (((hasDerivAt_id x).const_mul 2).sub_const 1).pow (k+1) using 1 <;> simp [id_eq] <;> ring
  have h := beta_stein hb _ _ hd (by fun_prop)
  have eq (x : ℝ) :
      b*(1-2*x)*(2*x-1)^(k+1) + x*(1-x)*((k+1)*2*(2*x-1)^k) =
      (1/2:ℝ)*((k+1)*(2*x-1)^k-(2*b+k+1)*(2*x-1)^(k+2)) := by
    rw [pow_succ (2*x-1) (k+1),pow_succ (2*x-1) k]
    ring
  simp_rw [eq,integral_const_mul,integral_sub ((hi k).const_mul _) ((hi (k+2)).const_mul _),
    integral_const_mul] at h
  linarith

end PearsonPlane
end

section
open MeasureTheory ProbabilityTheory Set
open scoped Real

namespace PearsonPlane

noncomputable local instance circleMeasurePhaseMoments : MeasurableSpace Circle := borel Circle
local instance circleBorelPhaseMoments : BorelSpace Circle := ⟨rfl⟩

noncomputable def phaseMoment (n : ℕ) : ℝ := ∫ u, (u : ℂ).re^n ∂phase

private theorem phase_average (n : ℕ) :
    2*Real.pi * phaseMoment n = ∫ x in (0 : ℝ)..2*Real.pi, Real.cos x ^ n := by
  let f (x : ℝ) (u : Circle) : ℝ := (((Circle.exp x * u : Circle) : ℂ).re)^n
  have hf (x : ℝ) : (∫ u, f x u ∂phase) = phaseMoment n :=
    integral_mul_left_eq_self (μ := phase) (fun u : Circle => (u : ℂ).re^n) (Circle.exp x)
  have hh : Function.Periodic (fun x : ℝ => Real.cos x^n) (2*Real.pi) :=
    fun x => congrArg (fun y : ℝ => y^n) (Real.cos_periodic x)
  have hg (u : Circle) : (∫ x in (0:ℝ)..2*Real.pi, f x u) =
      ∫ x in (0:ℝ)..2*Real.pi, Real.cos x ^ n := by
    obtain ⟨θ,rfl⟩ := Circle.exp_surjective u
    have hv (x : ℝ) : f x (Circle.exp θ) = Real.cos (x+θ) ^ n := by
      change ((↑(Circle.exp x * Circle.exp θ) : ℂ).re)^n = _
      rw [← Circle.exp_add]
      simp [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_add]
    simp_rw [hv]
    rw [intervalIntegral.integral_comp_add_right (f := fun x : ℝ => Real.cos x ^ n) θ]
    simpa [add_comm] using hh.intervalIntegral_add_eq θ 0
  have bound (p : ℝ × Circle) : ‖f p.1 p.2‖ ≤ 1 := by
    dsimp only [f]
    rw [Real.norm_eq_abs,abs_pow]
    apply pow_le_one₀ (abs_nonneg _)
    exact (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)
  have hI : Integrable (Function.uncurry f)
      ((volume.restrict (uIoc (0:ℝ) (2*Real.pi))).prod phase) := by
    rw [uIoc_of_le (by positivity)]
    apply Integrable.of_bound (by unfold f Function.uncurry; fun_prop) 1
    exact ae_of_all _ bound
  have h := intervalIntegral_integral_swap hI
  simpa only [hf, hg, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    integral_const, probReal_univ, one_smul, one_mul] using h

theorem phaseMoment_base : phaseMoment 0 = 1 ∧ phaseMoment 1 = 0 := by
  constructor
  · simp [phaseMoment]
  · have h := phase_average 1
    simp at h
    nlinarith [Real.pi_pos]

theorem phaseMoment_step (n : ℕ) :
    ((n:ℝ)+2)*phaseMoment (n+2) = ((n:ℝ)+1)*phaseMoment n := by
  have h := integral_cos_pow (a := (0:ℝ)) (b := 2*Real.pi) n
  simp only [Real.sin_two_pi, Real.sin_zero, mul_zero, sub_self, zero_div,zero_add,
    ←phase_average] at h
  have hn : (n:ℝ)+2 ≠ 0 := by positivity
  field_simp [hn] at h
  linarith

end PearsonPlane
end

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PearsonPlane

theorem beta_ae_openUnit (a b : ℝ) : ∀ᵐ w ∂betaMeasure a b, w ∈ Ioo (0:ℝ) 1 := by
  rw [ae_iff]
  change (volume.withDensity (betaPDF a b)) (Ioo (0:ℝ) 1)ᶜ = 0
  rw [withDensity_apply _ measurableSet_Ioo.compl]
  apply setLIntegral_eq_zero measurableSet_Ioo.compl
  intro w hw
  have h : ¬(0<w ∧ w<1) := hw
  simp [betaPDF_eq, h]

noncomputable def radiusMoment (a : ℝ) (n : ℕ) : ℝ :=
  ∫ x, Real.sqrt (1-x)^n ∂betaMeasure a 1

private theorem betaBochner (a b : ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂betaMeasure a b) = ∫ x, (betaPDF a b x).toReal * f x := by
  unfold betaMeasure
  apply integral_withDensity_eq_integral_toReal_smul
  · exact ENNReal.measurable_ofReal.comp (measurable_betaPDFReal _ _)
  · exact ae_of_all _ fun x => ENNReal.ofReal_lt_top

private theorem radius_even {a : ℝ} (ha : 0<a) (k : ℕ) :
    radiusMoment a (2*k) = beta a ((k:ℝ)+1)/beta a 1 := by
  let B := beta a ((k:ℝ)+1) / beta a 1
  have hb1 := beta_pos ha zero_lt_one
  have hbk := beta_pos ha (show 0 < (k:ℝ)+1 by positivity)
  have key (w : ℝ) : (betaPDF a 1 w).toReal * (1-w)^k =
      B * (betaPDF a ((k:ℝ)+1) w).toReal := by
    by_cases h : 0 < w ∧ w < 1
    · simp only [betaPDF_of_pos_lt_one h.1 h.2, sub_self,Real.rpow_zero,
        mul_one,add_sub_cancel_right,Real.rpow_natCast]
      have hw := (Real.rpow_pos_of_pos h.1 (a-1)).le
      rw [ENNReal.toReal_ofReal (mul_nonneg (one_div_nonneg.mpr hb1.le) hw),
        ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (one_div_nonneg.mpr hbk.le) hw)
          (pow_nonneg (sub_nonneg.mpr h.2.le) k))]
      dsimp [B]
      field_simp
    · simp [betaPDF_eq,h]
  let := isProbabilityMeasureBeta ha (show 0<(k:ℝ)+1 by positivity)
  calc
    _ = ∫ w, (1-w)^k ∂betaMeasure a 1 := by
      apply integral_congr_ae
      filter_upwards [beta_ae_openUnit a 1] with w hw
      rw [pow_mul,Real.sq_sqrt (sub_nonneg.mpr hw.2.le)]
    _ = ∫ w, B * (betaPDF a ((k:ℝ)+1) w).toReal := by
      rw [betaBochner]
      exact integral_congr_ae (ae_of_all _ key)
    _ = B * ∫ w, (1:ℝ) ∂betaMeasure a ((k:ℝ)+1) := by
      rw [integral_const_mul, betaBochner]
      simp
    _ = _ := by simp [B]

theorem radiusMoment_zero {a : ℝ} (ha : 0<a) : radiusMoment a 0 = 1 := by
  let := isProbabilityMeasureBeta ha zero_lt_one
  simp [radiusMoment]

theorem radiusMoment_step {a : ℝ} (ha : 0<a) (k : ℕ) :
    (a+k+1)*radiusMoment a (2*(k+1)) = (k+1)*radiusMoment a (2*k) := by
  rw [radius_even ha, radius_even ha]
  push_cast
  simp only [beta]
  rw [Real.Gamma_add_one (by positivity : (k:ℝ)+1 ≠ 0),
      show a + ((k:ℝ)+1+1) = (a+((k:ℝ)+1))+1 by ring,
      Real.Gamma_add_one (by positivity : a + ((k:ℝ)+1) ≠ 0)]
  have hg := Real.Gamma_pos_of_pos (show 0 < a+((k:ℝ)+1) by positivity)
  have h := Real.Gamma_pos_of_pos ha
  have h' := Real.Gamma_pos_of_pos (show 0<a+1 by positivity)
  field_simp
  ring

end PearsonPlane
end

section
open MeasureTheory ProbabilityTheory Set

namespace PearsonPlane

noncomputable local instance circleMeasureDiskScalar : MeasurableSpace Circle := borel Circle
local instance circleBorelDiskScalar : BorelSpace Circle := ⟨rfl⟩

private theorem phase_odd (k : ℕ) : phaseMoment (2*k+1) = 0 := by
  induction k with
  | zero => simpa using phaseMoment_base.2
  | succ k ih =>
    have h := phaseMoment_step (2*k+1)
    rw [ih, mul_zero] at h
    have hp : ((2*k+1 : ℕ):ℝ)+2 ≠ 0 := by positivity
    have h' := (mul_eq_zero.mp h).resolve_left hp
    convert h' using 1
    congr 1

private theorem disk_moment_step {b : ℝ} (hb : 1≤b) (n : ℕ) :
    (2*b+n+1)*(radiusMoment (b-1/2) (n+2)*phaseMoment (n+2)) =
    (n+1)*(radiusMoment (b-1/2) n*phaseMoment n) := by
  have ha : 0<b-1/2 := by linarith
  obtain ⟨k,h|h⟩ := Nat.even_or_odd' n
  · subst n
    have hr := radiusMoment_step ha k
    rw [show 2*(k+1)=2*k+2 by omega] at hr
    have hp := phaseMoment_step (2*k)
    push_cast at hp ⊢
    linear_combination 2*phaseMoment (2*k+2)*hr + radiusMoment (b-1/2) (2*k)*hp
  · subst n
    rw [phase_odd,show 2*k+1+2=2*(k+1)+1 by omega,phase_odd]
    ring

theorem disk_scalar_of_recurrence {b : ℝ} (hb : 1≤b)
    (mean : (∫ x, 2*x-1 ∂betaMeasure b b) = 0)
    (step : ∀ k : ℕ, (2*b+k+1) * (∫ x, (2*x-1)^(k+2) ∂betaMeasure b b) =
      (k+1)*(∫ x, (2*x-1)^k ∂betaMeasure b b)) :
    (betaMeasure b b).map (fun x : ℝ => 2*x-1) =
     ((betaMeasure (b-1/2) 1).prod phase).map (fun p => Real.sqrt (1-p.1)*(p.2 : ℂ).re) := by
  have hb0 : 0<b := by linarith
  let a := b-1/2
  have ha : 0<a := by dsimp [a]; linarith
  let := isProbabilityMeasureBeta hb0 hb0
  let := isProbabilityMeasureBeta ha zero_lt_one
  change _ = ((betaMeasure a 1).prod phase).map _
  apply bounded_law_of_moments _ _ _ _ (by fun_prop) (by fun_prop)
  · filter_upwards [beta_ae_openUnit b b] with x hx
    exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  · filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := betaMeasure a 1) (ν := phase)).ae
        (beta_ae_openUnit a 1)] with p hp
    have hp' : p.1 ∈ Ioo (0:ℝ) 1 := hp
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_one₀
    · apply (Real.sqrt_le_iff).mpr
      exact ⟨by norm_num, by nlinarith [hp'.1]⟩
    · exact abs_nonneg _
    · exact (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)
  · intro n
    simp_rw [mul_pow]
    rw [integral_prod_mul (μ := betaMeasure a 1) (ν := phase)
      (fun w : ℝ => Real.sqrt (1-w)^n) (fun u : Circle => (u : ℂ).re^n)]
    change (∫ x, (2*x-1)^n ∂betaMeasure b b) = radiusMoment a n * phaseMoment n
    induction n using Nat.twoStepInduction with
    | zero => simp [radiusMoment_zero ha,phaseMoment_base.1]
    | one => simp [mean,phaseMoment_base.2]
    | more k ih _ =>
      have h := step k
      rw [ih] at h
      have hr := disk_moment_step hb k
      have ne : 2*b+k+1 ≠ 0 := by positivity
      exact mul_left_cancel₀ ne (h.trans hr.symm)

/-- The real projection of the circular disk reference is affine symmetric beta. -/
theorem disk_scalar {b : ℝ} (hb : 1≤b) :
    (betaMeasure b b).map (fun x : ℝ => 2*x-1) =
     ((betaMeasure (b-1/2) 1).prod phase).map (fun p => Real.sqrt (1-p.1)*(p.2 : ℂ).re) :=
  disk_scalar_of_recurrence hb (symmetric_beta_mean hb) (symmetric_beta_moment hb)

end PearsonPlane
end

section
open MeasureTheory ProbabilityTheory OMA.S_mo_215710

namespace PearsonPlane

noncomputable local instance circleMeasureSampleEccentricity : MeasurableSpace Circle := borel Circle
local instance circleBorelSampleEccentricity : BorelSpace Circle := ⟨rfl⟩

theorem contrast_beta (n : ℕ) (hn : 0 < n) (ratio :
    let b := (n : ℝ)/2
    ((gammaMeasure b 1).prod (gammaMeasure b 1)).map (fun p : ℝ × ℝ => p.1/(p.1+p.2)) = betaMeasure b b) :
    (Measure.pi (fun _ : Fin (n+1) => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
      (fun x => (crossSum x 0 0 - crossSum x 1 1)/(crossSum x 0 0 + crossSum x 1 1)) =
      (betaMeasure ((n:ℝ)/2) ((n:ℝ)/2)).map (fun x : ℝ => 2*x-1) := by
  let b := (n:ℝ)/2
  let G := gammaMeasure b 1
  have hb : 0 < b := by dsimp [b]; positivity
  have : IsProbabilityMeasure G := isProbabilityMeasure_gammaMeasure hb zero_lt_one
  let E := (stdGaussian (Row n)).map energy
  let half (x : ℝ) := x/2
  let C (p : ℝ × ℝ) := (p.1-p.2)/(p.1+p.2)
  have hhalf : Measurable half := by unfold half; fun_prop
  have he : Measurable (energy (n := n)) := by unfold energy; fun_prop
  have : IsProbabilityMeasure E := Measure.isProbabilityMeasure_map he.aemeasurable
  have hC : Measurable C := by unfold C; fun_prop
  have mp : E.map half = G := by
    rw [show E = _ from rfl,Measure.map_map hhalf he]
    exact half_energy_gamma n hn
  have hp : (E.prod E).map (Prod.map half half) = G.prod G := by
    rw [← Measure.map_prod_map _ _ hhalf hhalf,mp]
  have eq : C = C ∘ Prod.map half half := by
    funext p
    change (p.1-p.2)/(p.1+p.2) = (p.1/2-p.2/2)/(p.1/2+p.2/2)
    rw [← sub_div,← add_div]
    by_cases h : p.1+p.2=0
    · simp [h]
    · field_simp [h]
  rw [centered_contrast_law]
  change (E.prod E).map C = _
  rw [eq,← Measure.map_map hC (hhalf.prodMap hhalf),hp, ← ratio,
    Measure.map_map (by fun_prop) (by fun_prop)]
  apply Measure.map_congr
  have pos := gamma_pos_ae b 1
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := G) (ν := G)).ae pos,
    (Measure.quasiMeasurePreserving_snd (μ := G) (ν := G)).ae pos] with p h1 h2
  change (p.1-p.2)/(p.1+p.2) = 2*(p.1/(p.1+p.2))-1
  have h : p.1 + p.2 ≠ 0 := (add_pos h1 h2).ne'
  field_simp
  ring

theorem sampling_determinant (T : ℕ) (hT : 3 ≤ T)
    (diskScalar : ∀ {b : ℝ}, 1 ≤ b →
      (betaMeasure b b).map (fun x : ℝ => 2*x-1) =
        ((betaMeasure (b-1/2) 1).prod phase).map (fun p => Real.sqrt (1-p.1)*(p.2 : ℂ).re)) :
    (Measure.pi (fun _ : Fin T => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
      (fun x => 4*(crossSum x 0 0*crossSum x 1 1-(crossSum x 0 1)^2)/(crossSum x 0 0+crossSum x 1 1)^2) =
      betaMeasure (((T-2 : ℕ) : ℝ)/2) 1 := by
  cases T with
  | zero => omega
  | succ n =>
    have hn : 2 ≤ n := by omega
    have hp : 0 < n := by omega
    have b : 1 ≤ (n:ℝ)/2 := by
      have : (2:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h : (((n+1-2 : ℕ) : ℝ)/2) = (n:ℝ)/2-1/2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ n+1)]
      push_cast
      ring
    have hpos : 0 < (n:ℝ)/2-1/2 := by linarith
    rw [h]
    apply determinant_beta_of_scalar hT hpos
    exact (contrast_beta n hp (gamma_ratio (by positivity) (by positivity))).trans (diskScalar b)

end PearsonPlane
end

theorem OMA.solution : OMA.R_mo_215710_R1_H1_R1.H1 := by
  intro T hT
  exact PearsonPlane.sampling_determinant T hT PearsonPlane.disk_scalar
