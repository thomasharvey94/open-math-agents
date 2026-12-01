import Mathlib

/-!
# Optimal weighted Poincaré inequality

Source: Alekk, https://mathoverflow.net/questions/54557 (CC BY-SA 4.0).
Formalization: @thomasharvey94. This formalizes the inverse Stein weight in
Germain and Swan (Theorem 2.4, https://arxiv.org/abs/2112.02638) and the
one-dimensional bound of Ernst, Reinert and Swan (Theorem 3.5 and
Corollary 3.7, https://arxiv.org/abs/1906.08372). The final minimization uses
the primitive itself as a test function.
-/

section
/-! The weighted Cauchy–Schwarz estimate along an interval used in the
one-dimensional inverse Stein kernel inequality. -/
namespace OptimalPoincare
open MeasureTheory Set
open scoped Interval ENNReal

theorem path_estimate {G h f u : ℝ → ℝ} (hh : Continuous h) (hpos : ∀ t, 0 < h t)
    (hG : ∀ t, HasDerivAt G (h t) t) (hu : Continuous u) (hf : ∀ t, HasDerivAt f (u t) t)
    {x y : ℝ} (hxy : x ≤ y) :
    (f y-f x)^2 ≤ (G y-G x) * ∫ t in x..y, (u t)^2/h t := by
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  let B := G y - G x
  let D := f y - f x
  have Bpos : 0 < B := sub_pos.mpr ((strictMono_of_deriv_pos (fun t => (hG t).deriv ▸ hpos t)) hxy)
  have Hh : (∫ t in x..y, h t)=B :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t) (hh.intervalIntegrable _ _)
  have Hu : (∫ t in x..y, u t)=D :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t) (hu.intervalIntegrable _ _)
  have ha : Continuous (fun t => u t ^ 2 / h t) := (hu.pow 2).div hh (fun t => (hpos t).ne')
  have H : 0 ≤ ∫ t in x..y, B^2 * (u t^2/h t) - (2*B*D) * u t + D^2 * h t := by
    apply intervalIntegral.integral_nonneg hxy.le
    intro t _
    have hid : B^2 * (u t^2/h t) - (2*B*D) * u t + D^2 * h t = (B*u t-D*h t)^2 / h t := by
      field_simp [(hpos t).ne']
      ring
    rw [hid]
    exact div_nonneg (sq_nonneg _) (hpos t).le
  have iA : IntervalIntegrable (fun t => B^2*(u t^2/h t)) volume x y := (ha.const_mul _).intervalIntegrable _ _
  have iU : IntervalIntegrable (fun t => (2*B*D)*u t) volume x y := (hu.const_mul _).intervalIntegrable _ _
  have iH : IntervalIntegrable (fun t => D^2*h t) volume x y := (hh.const_mul _).intervalIntegrable _ _
  have iD : IntervalIntegrable (fun t => B^2*(u t^2/h t)-(2*B*D)*u t) volume x y := iA.sub iU
  rw [intervalIntegral.integral_add iD iH, intervalIntegral.integral_sub iA iU,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    Hu,Hh] at H
  change D^2 ≤ B * _
  apply le_of_sub_nonneg
  apply nonneg_of_mul_nonneg_right _ Bpos
  nlinarith only [H]

end OptimalPoincare
end

section
namespace OptimalPoincare
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

/-- Half the squared difference of two independent copies. For square
integrable observables it is the ordinary variance. -/
noncomputable def pairVariance (μ : Measure ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  (2:ℝ≥0∞)⁻¹ * ∫⁻ z : ℝ × ℝ, ENNReal.ofReal ((f z.2-f z.1)^2) ∂μ.prod μ

theorem pairVariance_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → ℝ) (hf : MemLp f 2 μ) :
    pairVariance μ f = ENNReal.ofReal (variance f μ) := by
  have h1 : MemLp (fun z : ℝ × ℝ => f z.1) 2 (μ.prod μ) :=
    hf.comp_measurePreserving measurePreserving_fst
  have h2 : MemLp (fun z : ℝ × ℝ => f z.2) 2 (μ.prod μ) :=
    hf.comp_measurePreserving measurePreserving_snd
  have H : Integrable (fun z : ℝ × ℝ => (f z.2-f z.1)^2) (μ.prod μ) := (h2.sub h1).integrable_sq
  have hm : Integrable (fun z : ℝ × ℝ => f z.1*f z.2) (μ.prod μ) := h1.integrable_mul h2
  have calcI : (∫ z : ℝ × ℝ, (f z.2-f z.1)^2 ∂μ.prod μ) = 2 * variance f μ := by
    simp_rw [show ∀ z : ℝ × ℝ, (f z.2-f z.1)^2 = (f z.2)^2+(f z.1)^2-2*(f z.1*f z.2) by intro z;ring]
    have hadd : Integrable (fun z : ℝ × ℝ => (f z.2)^2+(f z.1)^2) (μ.prod μ) :=
      h2.integrable_sq.add h1.integrable_sq
    rw [integral_sub hadd (hm.const_mul 2),
      integral_add h2.integrable_sq h1.integrable_sq,integral_const_mul,
      integral_fun_fst (fun x => f x^2),integral_fun_snd (fun x => f x^2),integral_prod_mul,variance_eq_sub hf]
    simp
    ring
  rw [pairVariance,←ofReal_integral_eq_lintegral_ofReal H (Eventually.of_forall (fun _ => sq_nonneg _)),
    calcI, ENNReal.ofReal_mul (by norm_num)]
  norm_num [←mul_assoc, ENNReal.inv_mul_cancel]

end OptimalPoincare
end

section
namespace OptimalPoincare
open MeasureTheory Set Filter
open scoped ENNReal Interval
noncomputable section

/-- A pair of endpoints contributes its increment of the increasing primitive
at each intervening point. -/
def edge (G : ℝ → ℝ) (z : ℝ × ℝ) (t : ℝ) : ℝ≥0∞ :=
  if t ∈ Ioc (min z.1 z.2) (max z.1 z.2) then
    ENNReal.ofReal (G (max z.1 z.2)-G (min z.1 z.2)) else 0

theorem measurable_edge {G : ℝ → ℝ} (hG : Continuous G) :
    Measurable (Function.uncurry (edge G)) := by
  unfold Function.uncurry edge
  apply Measurable.ite
  · have ha : Measurable (fun p : (ℝ × ℝ) × ℝ => min p.1.1 p.1.2) := by fun_prop
    have hb : Measurable (fun p : (ℝ × ℝ) × ℝ => max p.1.1 p.1.2) := by fun_prop
    exact (measurableSet_lt ha measurable_snd).inter (measurableSet_le measurable_snd hb)
  · fun_prop
  · fun_prop

def crossingMass (μ : Measure ℝ) (G : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  (2:ℝ≥0∞)⁻¹ * ∫⁻ z, edge G z t ∂μ.prod μ

theorem swap_crossings {μ : Measure ℝ} [SFinite μ] {G : ℝ → ℝ} (hG : Continuous G)
    (v : ℝ → ℝ≥0∞) (hv : Measurable v) :
    (2:ℝ≥0∞)⁻¹ * (∫⁻ z, ∫⁻ t, edge G z t * v t ∂volume ∂μ.prod μ) =
    ∫⁻ t, crossingMass μ G t * v t := by
  have joint : Measurable (Function.uncurry (fun z t => edge G z t * v t)) :=
    (measurable_edge hG).mul (hv.comp measurable_snd)
  rw [lintegral_lintegral_swap joint.aemeasurable]
  have hi (t : ℝ) : (∫⁻ z, edge G z t * v t ∂μ.prod μ) = (∫⁻ z, edge G z t ∂μ.prod μ)*v t :=
    lintegral_mul_const (v t) (show Measurable (fun z => edge G z t) from
      (measurable_edge hG).comp (measurable_id.prodMk measurable_const))
  simp_rw [hi]
  rw [←lintegral_const_mul' _ _ (by norm_num)]
  simp [crossingMass, mul_assoc]

theorem path_integral {G h u : ℝ → ℝ} (hh : Continuous h) (hpos : ∀ t, 0<h t)
    (hu : Continuous u) (z : ℝ × ℝ) :
    (∫⁻ t, edge G z t * ENNReal.ofReal (u t^2/h t)) =
      ENNReal.ofReal (G (max z.1 z.2)-G (min z.1 z.2)) *
      ENNReal.ofReal (∫ t in min z.1 z.2..max z.1 z.2, u t^2/h t) := by
  let a := min z.1 z.2
  let b := max z.1 z.2
  have hab : a≤b := (min_le_left _ _).trans (le_max_left _ _)
  have hc : Continuous (fun t => u t^2/h t) := (hu.pow 2).div hh (fun t => (hpos t).ne')
  let C := ENNReal.ofReal (G b-G a)
  calc
    _ = ∫⁻ t, (Ioc a b).indicator (fun t => C * ENNReal.ofReal (u t^2/h t)) t := by
      apply lintegral_congr; intro t
      by_cases ht : t∈Ioc a b <;> simp [edge,a,b,C] at ht ⊢ <;> aesop
    _ = _ := by
      rw [lintegral_indicator measurableSet_Ioc,lintegral_const_mul _ hc.measurable.ennreal_ofReal]
      congr 1
      rw [intervalIntegral.integral_of_le hab]
      apply (ofReal_integral_eq_lintegral_ofReal _ _).symm
      · exact (hc.intervalIntegrable a b).1
      · exact Eventually.of_forall (fun t => div_nonneg (sq_nonneg _) (hpos t).le)

theorem pair_bound {G h f u : ℝ → ℝ} (hh : Continuous h) (hpos : ∀ t, 0<h t)
    (hG : ∀ t, HasDerivAt G (h t) t) (hu : Continuous u) (hf : ∀ t, HasDerivAt f (u t) t)
    (z : ℝ × ℝ) : ENNReal.ofReal ((f z.2-f z.1)^2) ≤
    ∫⁻ t, edge G z t * ENNReal.ofReal (u t^2/h t) := by
  rw [path_integral hh hpos hu]
  have mono : StrictMono G := strictMono_of_deriv_pos (fun t => (hG t).deriv ▸ hpos t)
  rw [←ENNReal.ofReal_mul (sub_nonneg.mpr (mono.monotone ((min_le_left _ _).trans (le_max_left _ _))))]
  apply ENNReal.ofReal_le_ofReal
  rcases le_total z.1 z.2 with hl|hl
  · simpa [min_eq_left hl,max_eq_right hl] using path_estimate hh hpos hG hu hf hl
  · simpa [min_eq_right hl,max_eq_left hl,sub_sq_comm (f z.2) (f z.1)] using path_estimate hh hpos hG hu hf hl

theorem primitive_pair_eq {G h : ℝ → ℝ} (hh : Continuous h) (hpos : ∀ t, 0<h t)
    (hG : ∀ t, HasDerivAt G (h t) t) (z : ℝ × ℝ) :
    ENNReal.ofReal ((G z.2-G z.1)^2) = ∫⁻ t, edge G z t * ENNReal.ofReal (h t^2/h t) := by
  rw [path_integral hh hpos hh]
  have eq (t : ℝ) : h t^2/h t=h t := by field_simp [(hpos t).ne']
  simp_rw [eq]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t) (hh.intervalIntegrable _ _)]
  have mono : StrictMono G := strictMono_of_deriv_pos (fun t => (hG t).deriv ▸ hpos t)
  rw [←ENNReal.ofReal_mul (sub_nonneg.mpr (mono.monotone ((min_le_left _ _).trans (le_max_left _ _))))]
  rcases le_total z.1 z.2 with hl|hl
  · simp [min_eq_left hl,max_eq_right hl,pow_two]
  · simp only [min_eq_right hl,max_eq_left hl]; congr 1; ring

end
end OptimalPoincare
end

section
namespace OptimalPoincare
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

/-- The coefficient against Lebesgue measure. For a positive law density ρ,
this equals ρ times the square of the weight named in the source. -/
noncomputable def weightedDensity (μ : Measure ℝ) (G h : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  crossingMass μ G t / ENNReal.ofReal (h t)

noncomputable def dirichlet (W : ℝ → ℝ≥0∞) (u : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t, W t * ENNReal.ofReal ((u t)^2)

def Admissible (μ : Measure ℝ) (W : ℝ → ℝ≥0∞) : Prop :=
  ∀ (f u : ℝ → ℝ), Continuous u → (∀ t, HasDerivAt f (u t) t) → MemLp f 2 μ →
    ENNReal.ofReal (variance f μ) ≤ dirichlet W u

theorem energy_eq {μ : Measure ℝ} [SFinite μ] {G h u : ℝ → ℝ} (hG : Continuous G)
    (hh : Continuous h) (hp : ∀ t, 0<h t) (hu : Continuous u) :
    (2:ℝ≥0∞)⁻¹ * (∫⁻ z, ∫⁻ t, edge G z t * ENNReal.ofReal (u t^2/h t) ∂volume ∂μ.prod μ) =
    dirichlet (weightedDensity μ G h) u := by
  have hm : Measurable (fun t => ENNReal.ofReal (u t^2/h t)) :=
    ((hu.pow 2).div hh (fun t => (hp t).ne')).measurable.ennreal_ofReal
  rw [swap_crossings (μ:=μ) hG (fun t => ENNReal.ofReal (u t^2/h t)) hm]
  apply lintegral_congr;intro t
  rw [weightedDensity, ENNReal.ofReal_div_of_pos (hp t)]
  simp only [div_eq_mul_inv]
  ac_rfl

theorem pinching {μ : Measure ℝ} [IsProbabilityMeasure μ] {G h : ℝ → ℝ}
    (hh : Continuous h) (hp : ∀ t, 0<h t) (hG : ∀ t, HasDerivAt G (h t) t) (hm : MemLp G 2 μ) :
    Admissible μ (weightedDensity μ G h) ∧
      dirichlet (weightedDensity μ G h) h = ENNReal.ofReal (variance G μ) ∧
      ∀ W : ℝ → ℝ≥0∞, Admissible μ W → dirichlet (weightedDensity μ G h) h ≤ dirichlet W h := by
  have cont : Continuous G := continuous_iff_continuousAt.mpr (fun t => (hG t).continuousAt)
  have eq : dirichlet (weightedDensity μ G h) h = ENNReal.ofReal (variance G μ) := by
    rw [←pairVariance_eq μ G hm,←energy_eq cont hh hp hh,pairVariance]
    simp_rw [←primitive_pair_eq hh hp hG]
  refine ⟨?_,eq,fun W admiss => eq.le.trans (admiss G h hh hG hm)⟩
  intro f u hu hf hm
  rw [←pairVariance_eq μ f hm,←energy_eq cont hh hp hu,pairVariance]
  gcongr with z
  exact pair_bound hh hp hG hu hf z

end OptimalPoincare
end

section
namespace OptimalPoincare
open MeasureTheory Set Filter
open scoped ENNReal

theorem crossingMass_tail {μ : Measure ℝ} [IsProbabilityMeasure μ] {G : ℝ → ℝ}
    (hc : Continuous G) (hi : Integrable G μ) (hmono : Monotone G) (t : ℝ) :
    crossingMass μ G t = ENNReal.ofReal (∫ x in Ici t, (G x - ∫ y, G y ∂μ) ∂μ) := by
  classical
  let S := Iio t
  let T := Ici t
  let R := S ×ˢ T
  have hS : MeasurableSet S := measurableSet_Iio
  have hT : MeasurableSet T := measurableSet_Ici
  have hR : MeasurableSet R := hS.prod hT
  let L (z : ℝ × ℝ) := R.indicator (fun z => ENNReal.ofReal (G z.2-G z.1)) z
  have meas : Measurable L := ((hc.measurable.comp measurable_snd).sub (hc.measurable.comp measurable_fst)).ennreal_ofReal.indicator hR
  have split (z : ℝ × ℝ) : edge G z t = L z + L z.swap := by
    obtain ⟨x,y⟩ := z
    by_cases hx : x<t <;> by_cases hy : y<t
    · simp [edge,L,R,S,T,hx,hy,not_le.mpr hx,not_le.mpr hy]
    · simp [edge,L,R,S,T,hx,hy,not_le.mpr hx,le_of_not_gt hy,min_eq_left (hx.le.trans (le_of_not_gt hy)), max_eq_right (hx.le.trans (le_of_not_gt hy))]
    · simp [edge,L,R,S,T,hx,hy,not_le.mpr hy,le_of_not_gt hx,min_eq_right (hy.le.trans (le_of_not_gt hx)),max_eq_left (hy.le.trans (le_of_not_gt hx))]
    · simp [edge,L,R,S,T,hx,hy]
  have first : crossingMass μ G t = ∫⁻ z, L z ∂μ.prod μ := by
    simp_rw [crossingMass,split]
    rw [lintegral_add_left meas,lintegral_prod_swap]
    rw [←two_mul,←mul_assoc]
    norm_num [ENNReal.inv_mul_cancel]
  rw [first]
  have hfi : Integrable (fun z : ℝ × ℝ => G z.2-G z.1) (μ.prod μ) :=
    (hi.comp_snd μ).sub (hi.comp_fst μ)
  change (∫⁻ z, R.indicator (fun z => ENNReal.ofReal (G z.2-G z.1)) z ∂μ.prod μ) = _
  rw [lintegral_indicator hR,←ofReal_integral_eq_lintegral_ofReal hfi.integrableOn]
  · congr 1
    have msum : μ.real S + μ.real T = 1 := by
      have hh := probReal_compl_eq_one_sub (μ:=μ) hS
      have hcomp : Sᶜ=T := compl_Iio
      rw [hcomp] at hh
      linarith
    have isum : (∫ x in S, G x ∂μ) + (∫ x in T, G x ∂μ) = ∫ x, G x ∂μ := by
      simpa [S,T] using integral_add_compl hS hi
    have iY : IntegrableOn (fun z : ℝ × ℝ => G z.2) R (μ.prod μ) :=
      (hi.comp_snd μ).integrableOn
    have iX : IntegrableOn (fun z : ℝ × ℝ => G z.1) R (μ.prod μ) :=
      (hi.comp_fst μ).integrableOn
    rw [integral_sub iY iX,show R=S ×ˢ T by rfl,←Measure.prod_restrict]
    rw [integral_fun_fst,integral_fun_snd,integral_sub hi.integrableOn integrableOn_const,setIntegral_const]
    simp only [measureReal_restrict_apply_univ,smul_eq_mul]
    nlinarith only [isum,msum,congrArg (fun v : ℝ => v * ∫ x in T, G x ∂μ) msum,
      congrArg (fun v : ℝ => μ.real T * v) isum]
  · apply (ae_restrict_iff' hR).mpr
    exact Eventually.of_forall (fun z hz => sub_nonneg.mpr (hmono (le_trans hz.1.le hz.2)))

end OptimalPoincare
end

section
namespace OptimalPoincare
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

noncomputable def optimizer (μ : Measure ℝ) (ρ G h : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt ((∫ x in Ici t, (G x - ∫ y, G y ∂μ) ∂μ) / (h t * ρ t))

noncomputable def energy (μ : Measure ℝ) (w u : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal ((w t)^2) * ENNReal.ofReal ((u t)^2) ∂μ

def validWeight (μ : Measure ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ (f u : ℝ → ℝ), Continuous u → (∀ t, HasDerivAt f (u t) t) → MemLp f 2 μ →
    ENNReal.ofReal (variance f μ) ≤ energy μ w u

theorem optimizer_measurable {μ : Measure ℝ} [SFinite μ] {ρ G h : ℝ → ℝ}
    (hρ : Measurable ρ) (hG : Continuous G) (hh : Continuous h) : Measurable (optimizer μ ρ G h) := by
  let m := ∫ y, G y ∂μ
  let F (z : ℝ × ℝ) := if z.1≤z.2 then G z.2-m else 0
  have mF : Measurable F := ((hG.measurable.comp measurable_snd).sub measurable_const).ite
    (measurableSet_le measurable_fst measurable_snd) measurable_const
  have hF : Measurable (fun t => ∫ x, F (t,x) ∂μ) := mF.stronglyMeasurable.integral_prod_right'.measurable
  have eq (t : ℝ) : (∫ x, F (t,x) ∂μ) = ∫ x in Ici t, G x - m ∂μ := by
    rw [←integral_indicator measurableSet_Ici]
    rfl
  simp_rw [eq] at hF
  exact Real.continuous_sqrt.measurable.comp (hF.div (hh.measurable.mul hρ))

theorem energy_translate {μ : Measure ℝ} [IsProbabilityMeasure μ] {ρ G h : ℝ → ℝ}
    (hρ : Measurable ρ) (hρpos : ∀ t, 0<ρ t) (hμ : μ=volume.withDensity (fun t => ENNReal.ofReal (ρ t)))
    (hpos : ∀ t, 0<h t) (hc : Continuous G) (hm : Integrable G μ) (hmono : Monotone G)
    (u : ℝ → ℝ) :
    energy μ (optimizer μ ρ G h) u = dirichlet (weightedDensity μ G h) u := by
  have transform (v : ℝ → ℝ≥0∞) : (∫⁻ t, v t ∂μ) = ∫⁻ t, ENNReal.ofReal (ρ t)*v t := by
    rw [hμ]
    exact lintegral_withDensity_eq_lintegral_mul_non_measurable _ hρ.ennreal_ofReal
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) v
  rw [energy,transform]
  apply lintegral_congr;intro t
  simp only [optimizer,weightedDensity,crossingMass_tail hc hm hmono t]
  have sqrtE (v : ℝ) : ENNReal.ofReal ((Real.sqrt v)^2)=ENNReal.ofReal v := by
    rcases le_total 0 v with hv|hv
    · rw [Real.sq_sqrt hv]
    · simp [Real.sqrt_eq_zero_of_nonpos hv,ENNReal.ofReal_of_nonpos hv]
  rw [sqrtE,ENNReal.ofReal_div_of_pos (mul_pos (hpos t) (hρpos t)),
    ENNReal.ofReal_mul (hpos t).le,div_eq_mul_inv,div_eq_mul_inv,
    ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top)]
  have H := ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr (hρpos t)) ENNReal.ofReal_ne_top
  calc
    _ = (ENNReal.ofReal (ρ t)*(ENNReal.ofReal (ρ t))⁻¹) *
        ((ENNReal.ofReal (∫ x in Ici t, (G x - ∫ y, G y ∂μ) ∂μ))*
        (ENNReal.ofReal (h t))⁻¹ * ENNReal.ofReal (u t ^ 2)) := by ac_rfl
    _ = _ := by rw [H,one_mul]

theorem source_optimum {μ : Measure ℝ} [IsProbabilityMeasure μ] {ρ G h : ℝ → ℝ}
    (hρ : Measurable ρ) (hρpos : ∀ t, 0<ρ t) (hμ : μ=volume.withDensity (fun t => ENNReal.ofReal (ρ t)))
    (hh : Continuous h) (hp : ∀ t, 0<h t) (hG : ∀ t, HasDerivAt G (h t) t) (hm : MemLp G 2 μ) :
    validWeight μ (optimizer μ ρ G h) ∧ energy μ (optimizer μ ρ G h) h = ENNReal.ofReal (variance G μ) ∧
    ∀ w : ℝ → ℝ, validWeight μ w → energy μ (optimizer μ ρ G h) h ≤ energy μ w h := by
  have hc : Continuous G := continuous_iff_continuousAt.mpr (fun t => (hG t).continuousAt)
  have ho : Monotone G := (strictMono_of_deriv_pos (fun t => (hG t).deriv ▸ hp t)).monotone
  have tr := energy_translate hρ hρpos hμ hp hc (hm.integrable (by norm_num)) ho
  obtain ⟨had,he,_⟩ := pinching hh hp hG hm
  have H := (tr h).trans he
  refine ⟨?_,H,fun w hw => H.le.trans (hw G h hh hG hm)⟩
  intro f u hu hf hfm
  rw [tr u]
  exact had f u hu hf hfm

end OptimalPoincare
end

#print axioms OptimalPoincare.source_optimum


namespace OptimalPoincare
open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- A C¹, bounded approximation with derivative bounded by the original
positive slope. It converges pointwise to the original primitive. -/
theorem bounded_primitives {G h : ℝ → ℝ} (hh : Continuous h) (hp : ∀ t, 0<h t)
    (hG : ∀ t, HasDerivAt G (h t) t) :
    ∃ F U : ℕ → ℝ → ℝ,
      (∀ n, Continuous (U n)) ∧ (∀ n t, HasDerivAt (F n) (U n t) t) ∧
      (∀ n t, |U n t| ≤ h t) ∧ (∀ n, ∃ B : ℝ, ∀ t, |F n t| ≤ B) ∧
      ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (G t)) := by
  let a (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  let D (n : ℕ) (t : ℝ) := 1+a n*(G t)^2
  let F (n : ℕ) (t : ℝ) := G t/D n t
  let U (n : ℕ) (t : ℝ) := (1-a n*(G t)^2)*h t/(D n t)^2
  have ha (n : ℕ) : 0<a n := by dsimp [a]; positivity
  have hD (n : ℕ) (t : ℝ) : 1 ≤ D n t := by dsimp [D]; linarith [mul_nonneg (ha n).le (sq_nonneg (G t))]
  have hDpos (n : ℕ) (t : ℝ) : 0<D n t := lt_of_lt_of_le zero_lt_one (hD n t)
  have hGc : Continuous G := continuous_iff_continuousAt.mpr (fun x => (hG x).continuousAt)
  refine ⟨F,U,?_,?_,?_,?_,?_⟩
  · intro n
    dsimp [U,D]
    exact ((continuous_const.sub ((hGc.pow 2).const_mul _)).mul hh).div
      ((continuous_const.add ((hGc.pow 2).const_mul _)).pow 2) (fun t => pow_ne_zero _ (hDpos n t).ne')
  · intro n t
    have hdd := (((hG t).pow 2).const_mul (a n)).const_add 1
    have hd := (hG t).div hdd (hDpos n t).ne'
    have hu : U n t = (h t * (1 + a n * (G ^ 2) t) -
        G t * (a n * ((2 : ℝ) * G t ^ (2-1) * h t))) / (1 + a n * (G ^ 2) t)^2 := by
      simp [U,D]
      ring
    rw [hu]
    exact hd
  · intro n t
    rw [show U n t = (1-a n*(G t)^2)*h t/(D n t)^2 by rfl,abs_div,abs_mul, abs_of_pos (hp t),
      abs_of_nonneg (sq_nonneg (D n t)), div_le_iff₀ (sq_pos_of_pos (hDpos n t))]
    have ha' : 0 ≤ a n*(G t)^2 := mul_nonneg (ha n).le (sq_nonneg _)
    have hnum : |1-a n*(G t)^2| ≤ D n t := abs_le.mpr ⟨by dsimp [D];linarith,by dsimp [D];linarith⟩
    have hd2 : D n t ≤ (D n t)^2 := by nlinarith [hD n t,sq_nonneg (D n t-1)]
    nlinarith [mul_le_mul_of_nonneg_right (hnum.trans hd2) (hp t).le]
  · intro n
    refine ⟨(a n)⁻¹+1,fun t => ?_⟩
    rw [show F n t=G t/D n t by rfl,abs_div,abs_of_pos (hDpos n t),div_le_iff₀ (hDpos n t)]
    have hsq := sq_nonneg (|G t|-1)
    have he : (a n)⁻¹*(a n)=1 := inv_mul_cancel₀ (ha n).ne'
    dsimp [D]
    nlinarith [sq_abs (G t),mul_nonneg (ha n).le (sq_nonneg (G t)),inv_pos.mpr (ha n),
      congrArg (fun v : ℝ => v*(G t)^2) he]
  · intro t
    have h0 : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hd : Tendsto (fun n => D n t) atTop (𝓝 1) := by
      simpa [D] using (tendsto_const_nhds (x:=(1:ℝ))).add (h0.mul_const ((G t)^2))
    simpa [F,Pi.div_def] using ((tendsto_const_nhds (x:=G t)).div hd one_ne_zero)

theorem infinite_pair_variance {μ : Measure ℝ} [IsProbabilityMeasure μ] {G : ℝ → ℝ}
    (hc : Continuous G) (hn : ¬MemLp G 2 μ) : pairVariance μ G=⊤ := by
  have H (x : ℝ) : (∫⁻ y, ENNReal.ofReal ((G y-G x)^2) ∂μ)=⊤ := by
    by_contra hfin
    have hh : Integrable (fun y => (G y-G x)^2) μ := by
      refine ⟨((hc.sub continuous_const).pow 2).aestronglyMeasurable,?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun t => sq_nonneg _))]
      exact lt_top_iff_ne_top.mpr hfin
    have hx := (memLp_two_iff_integrable_sq (f:=fun y => G y-G x) (hc.sub continuous_const).aestronglyMeasurable).mpr hh
    have eq : (fun y => G y-G x) + (fun _ : ℝ => G x) = G := by ext y; simp
    exact hn (by simpa [eq] using hx.add (memLp_const (G x) : MemLp (fun _ : ℝ => G x) 2 μ))
  rw [pairVariance,lintegral_prod _ (by fun_prop)]
  simp [H]

#print axioms bounded_primitives
#print axioms infinite_pair_variance
end OptimalPoincare

namespace OptimalPoincare
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

theorem pairVariance_scaled (μ : Measure ℝ) (g : ℝ → ℝ) :
    pairVariance μ g = ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (((g z.2-g z.1)^2)/2) ∂μ.prod μ := by
  rw [pairVariance,←lintegral_const_mul' _ _ (by norm_num)]
  apply lintegral_congr;intro z
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
  norm_num [div_eq_mul_inv,mul_comm]

/-- If the primitive fails to belong to L², every admissible weight has
infinite cost, even though the test class requires square integrability. -/
theorem infinite_cost {μ : Measure ℝ} [IsProbabilityMeasure μ] {G h : ℝ → ℝ}
    (hh : Continuous h) (hp : ∀ t, 0<h t) (hG : ∀ t, HasDerivAt G (h t) t)
    (hn : ¬MemLp G 2 μ) (w : ℝ → ℝ) (had : validWeight μ w) :
    energy μ w h=⊤ := by
  have hc := continuous_iff_continuousAt.mpr (fun x => (hG x).continuousAt)
  obtain ⟨F,U,hU,hF,habs,hb,ht⟩ := bounded_primitives hh hp hG
  have fc (n) := continuous_iff_continuousAt.mpr (fun t => (hF n t).continuousAt)
  have mem (n) : MemLp (F n) 2 μ := by
    obtain ⟨B,hB⟩ := hb n
    exact MemLp.of_bound (fc n).aestronglyMeasurable B (Eventually.of_forall (fun t => hB t))
  let q (n : ℕ) (z : ℝ × ℝ) := ENNReal.ofReal (((F n z.2-F n z.1)^2)/2)
  have meas (n) : Measurable (q n) := by dsimp [q]; fun_prop
  have hbound (n) : (∫⁻ z, q n z ∂μ.prod μ) ≤ energy μ w h := by
    change (∫⁻ z : ℝ × ℝ, ENNReal.ofReal ((F n z.2-F n z.1)^2/2) ∂μ.prod μ) ≤ _
    rw [←pairVariance_scaled,pairVariance_eq μ _ (mem n)]
    apply (had (F n) (U n) (hU n) (hF n) (mem n)).trans
    apply lintegral_mono;intro t
    have hsq : (U n t)^2 ≤ (h t)^2 := by
      rw [sq_le_sq]
      simpa [abs_of_pos (hp t)] using habs n t
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hsq) (by positivity)
  have hcv (z : ℝ × ℝ) : Tendsto (fun n => q n z) atTop (𝓝 (ENNReal.ofReal (((G z.2-G z.1)^2)/2))) := by
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (((ht z.2).sub (ht z.1)).pow 2 |>.div_const 2)
  have H : pairVariance μ G ≤ energy μ w h := by
    rw [pairVariance_scaled]
    calc
      _ = ∫⁻ z : ℝ × ℝ, liminf (fun n => q n z) atTop ∂μ.prod μ := by
        apply lintegral_congr;intro z; exact (hcv z).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ z, q n z ∂μ.prod μ) atTop := lintegral_liminf_le meas
      _ ≤ liminf (fun _ : ℕ => energy μ w h) atTop := liminf_le_liminf (Eventually.of_forall hbound)
      _ = energy μ w h := by simp
  rw [infinite_pair_variance hc hn] at H
  exact top_unique H

#print axioms infinite_cost
end OptimalPoincare
