import SharpClipping

open MeasureTheory ProbabilityTheory

namespace SharpClipping

noncomputable def mixed (a b x y : ℝ) := x*y - clip x a * clip y b
private noncomputable def loss (a b x y : ℝ) := x*y - min x a * min y b
private noncomputable def leftCost (a x : ℝ) := x^2 - (min x a)^2
private noncomputable def rightCost (a b y : ℝ) :=
  (y - min y a)^2 + 2 * min y a * (y - min y b)

private theorem diagonal (a b z : ℝ) :
    leftCost a z + rightCost a b z = 2 * loss a b z z := by
  unfold leftCost rightCost loss
  ring

private theorem cost_nonneg {a b z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) :
    0 ≤ leftCost a z ∧ 0 ≤ rightCost a b z := by
  have hm : 0 ≤ min z a := le_min hz ha
  constructor
  · exact sub_nonneg.mpr (pow_le_pow_left₀ hm (min_le_left _ _) 2)
  · unfold rightCost
    exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hm)
      (sub_nonneg.mpr (min_le_left _ _)))

private theorem loss_nonneg {a b x y : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ loss a b x y :=
  sub_nonneg.mpr (mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min hy hb) hx)

/-- Separable majorant with equality on the diagonal. -/
private theorem dual {a b : ℝ} (hab : a ≤ b) (x y : ℝ) :
    2 * loss a b x y ≤ leftCost a x + rightCost a b y := by
  unfold loss leftCost rightCost
  rcases le_total x a with hx | hx <;> rcases le_total y a with hy | hy
  · simp [min_eq_left hx, min_eq_left hy, min_eq_left (hy.trans hab)]
  · rcases le_total y b with hb | hb
    · simp [min_eq_left hx, min_eq_right hy, min_eq_left hb, sq_nonneg]
    · simp only [min_eq_left hx, min_eq_right hy, min_eq_right hb]
      nlinarith [sq_nonneg (y-a), mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hb)]
  · simp only [min_eq_right hx, min_eq_left hy, min_eq_left (hy.trans hab)]
    nlinarith [sq_nonneg (x-a), mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  · simp only [min_eq_right hx, min_eq_right hy]
    nlinarith [sq_nonneg (x-y)]

private noncomputable def sgn (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

private theorem sgn_abs (x : ℝ) : |sgn x| = 1 := by unfold sgn; split <;> norm_num

private theorem x_as_sgn (x : ℝ) : x = sgn x * |x| := by
  by_cases h : 0 ≤ x <;> simp [sgn, h, abs_of_nonneg, abs_of_neg, lt_of_not_ge] at *

private theorem clip_as_sgn {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    clip x t = sgn x * min |x| t := by
  have pos {z : ℝ} (hz : 0 ≤ z) : clip z t = min z t := by
    exact max_eq_right ((neg_nonpos.mpr ht).trans (le_min hz ht))
  by_cases hx : 0 ≤ x
  · simp [pos hx, sgn, hx, abs_of_nonneg hx]
  · have hn : 0 ≤ -x := by linarith
    have heq := clip_odd ht (-x)
    rw [neg_neg, pos hn] at heq
    simp [heq, sgn, hx, abs_of_neg (lt_of_not_ge hx)]

private theorem mixed_abs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℝ) :
    |mixed a b x y| = loss a b |x| |y| := by
  have eq : mixed a b x y = (sgn x * sgn y) * loss a b |x| |y| := by
    unfold mixed loss
    rw [clip_as_sgn ha, clip_as_sgn hb]
    have xy := congrArg₂ (· * ·) (x_as_sgn x) (x_as_sgn y)
    rw [show x*y = (sgn x * |x|) * (sgn y * |y|) from xy]
    ring
  rw [eq, abs_mul, abs_mul, sgn_abs, sgn_abs, one_mul, one_mul,
    abs_of_nonneg (loss_nonneg ha hb (abs_nonneg _) (abs_nonneg _))]

private theorem mixed_diag {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : ℝ) :
    mixed a b x x = loss a b |x| |x| := by
  have eq : x*x = |x| * |x| := by rw [← sq, ← sq, sq_abs]
  unfold mixed loss
  rw [eq, clip_as_sgn ha, clip_as_sgn hb]
  have hs : sgn x * sgn x = 1 := by unfold sgn; split <;> norm_num
  linear_combination -(min |x| a * min |x| b) * hs

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}

private theorem ordered_bound {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hX : MemLp X 2 μ) (law : IdentDistrib X Y μ μ) :
    |∫ ω, mixed a b (X ω) (Y ω) ∂μ| ≤ ∫ ω, mixed a b (X ω) (X ω) ∂μ := by
  have hb := ha.trans hab
  let p (x : ℝ) := leftCost a |x|
  let q (x : ℝ) := rightCost a b |x|
  have hp : Continuous p := by unfold p leftCost; fun_prop
  have hq : Continuous q := by unfold q rightCost; fun_prop
  have hs (x : ℝ) : p x + q x = 2 * mixed a b x x := by
    rw [mixed_diag ha hb]; exact diagonal _ _ _
  have hle (x : ℝ) : p x + q x ≤ 2 * x^2 := by
    rw [hs, mixed_diag ha hb]
    unfold loss
    nlinarith [sq_abs x, mul_nonneg (le_min (abs_nonneg x) ha) (le_min (abs_nonneg x) hb)]
  have hnon (x : ℝ) : 0 ≤ p x ∧ 0 ≤ q x := cost_nonneg ha (abs_nonneg x)
  have ip : Integrable (fun ω => p (X ω)) μ := by
    apply (hX.integrable_sq.const_mul 2).mono' (hp.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    exact ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnon _).1]
      linarith [hle (X ω), (hnon (X ω)).2]
  have iq : Integrable (fun ω => q (X ω)) μ := by
    apply (hX.integrable_sq.const_mul 2).mono' (hq.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    exact ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnon _).2]
      linarith [hle (X ω), (hnon (X ω)).1]
  have iq' : Integrable (fun ω => q (Y ω)) μ := (law.comp hq.measurable).integrable_snd iq
  have major (ω) : |mixed a b (X ω) (Y ω)| ≤ (p (X ω) + q (Y ω))/2 := by
    rw [mixed_abs ha hb]
    linarith [dual hab |X ω| |Y ω|]
  have boundInt : Integrable (fun ω => (p (X ω)+q (Y ω))/2) μ := (ip.add iq').div_const 2
  have integr : Integrable (fun ω => mixed a b (X ω) (Y ω)) μ := by
    apply boundInt.mono' ?_ (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using major ω)
    have hY := law.memLp_snd hX
    exact (hX.aestronglyMeasurable.mul hY.aestronglyMeasurable).sub
      (((clip_lipschitz a).continuous.comp_aestronglyMeasurable hX.aestronglyMeasurable).mul
       ((clip_lipschitz b).continuous.comp_aestronglyMeasurable hY.aestronglyMeasurable))
  have eq : (∫ ω, q (X ω) ∂μ) = ∫ ω, q (Y ω) ∂μ := (law.comp hq.measurable).integral_eq
  calc
    _ ≤ ∫ ω, |mixed a b (X ω) (Y ω)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (p (X ω)+q (Y ω))/2 ∂μ := integral_mono integr.abs boundInt major
    _ = ∫ ω, (p (X ω)+q (X ω))/2 ∂μ := by
      rw [integral_div, integral_div, integral_add ip iq', integral_add ip iq, eq]
    _ = _ := integral_congr_ae (ae_of_all _ fun ω => by linarith [hs (X ω)])

/-- The common standardized variable may have any finite-second-moment law.
Different thresholds are permitted. Coupling the variables identically attains the bound. -/
theorem unequal_thresholds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hX : MemLp X 2 μ) (law : IdentDistrib X Y μ μ) :
    |∫ ω, mixed a b (X ω) (Y ω) ∂μ| ≤ ∫ ω, mixed a b (X ω) (X ω) ∂μ := by
  rcases le_total a b with h | h
  · exact ordered_bound ha h hX law
  · have flip (x y : ℝ) : mixed b a y x = mixed a b x y := by simp [mixed, mul_comm]
    have hr := ordered_bound hb h (law.memLp_snd hX) law.symm
    simp_rw [flip] at hr
    have hc : Continuous (fun z => mixed a b z z) :=
      (continuous_id.mul continuous_id).sub ((clip_lipschitz a).continuous.mul (clip_lipschitz b).continuous)
    exact hr.trans_eq (law.symm.comp hc.measurable).integral_eq

theorem clip_scale (s t x : ℝ) (hs : 0 < s) : clip (s*x) t = s*clip x (t/s) := by
  unfold clip
  rw [mul_max_of_nonneg _ _ hs.le, mul_min_of_nonneg _ _ hs.le, mul_neg, mul_div_cancel₀ _ hs.ne']

private theorem mixed_scale (s r a b x y : ℝ) (hs : 0 < s) (hr : 0 < r) :
    mixed a b (s*x) (r*y) = (s*r) * mixed (a/s) (b/r) x y := by
  simp only [mixed, clip_scale s a x hs, clip_scale r b y hr]
  ring

/-- Separate positive scales and separate thresholds. A shared underlying
variable attains the upper endpoint, without any joint Gaussian hypothesis. -/
theorem unequal_scales {s r a b : ℝ} (hs : 0 < s) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hX : MemLp X 2 μ) (law : IdentDistrib X Y μ μ) :
    |∫ ω, mixed a b (s*X ω) (r*Y ω) ∂μ| ≤ ∫ ω, mixed a b (s*X ω) (r*X ω) ∂μ := by
  simp_rw [mixed_scale s r a b _ _ hs hr]
  rw [integral_const_mul, integral_const_mul, abs_mul, abs_of_nonneg (mul_nonneg hs.le hr.le)]
  exact mul_le_mul_of_nonneg_left (unequal_thresholds (div_nonneg ha hs.le)
    (div_nonneg hb hr.le) hX law) (mul_nonneg hs.le hr.le)

theorem unequal_gaussian {s r a b : ℝ} (hs : 0 < s) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hX : HasLaw X (gaussianReal 0 1) μ) (hY : HasLaw Y (gaussianReal 0 1) μ) :
    |∫ ω, mixed a b (s*X ω) (r*Y ω) ∂μ| ≤ ∫ z, mixed a b (s*z) (r*z) ∂gaussianReal 0 1 := by
  have idLaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have xid := hX.identDistrib idLaw
  have hx := xid.symm.memLp_snd (memLp_id_gaussianReal' 2 (by norm_num))
  have h := unequal_scales hs hr ha hb hx (hX.identDistrib hY)
  have cs : Continuous (fun z : ℝ => s*z) := continuous_const.mul continuous_id
  have cr : Continuous (fun z : ℝ => r*z) := continuous_const.mul continuous_id
  have hc : Continuous (fun z => mixed a b (s*z) (r*z)) := (cs.mul cr).sub
    (((clip_lipschitz a).continuous.comp cs).mul ((clip_lipschitz b).continuous.comp cr))
  exact h.trans_eq (xid.comp hc.measurable).integral_eq

theorem unequal_gaussian_endpoints (s r a b : ℝ) (hb : 0 ≤ b) :
    let ν := gaussianReal 0 1
    HasLaw (fun x => -x) ν ν ∧
      (∫ z, mixed a b (s*z) (r*(-z)) ∂ν) = -(∫ z, mixed a b (s*z) (r*z) ∂ν) := by
  refine ⟨⟨measurable_neg.aemeasurable, by simp [gaussianReal_map_neg]⟩, ?_⟩
  rw [← integral_neg]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by simp only [mixed, mul_neg, clip_odd hb]; ring

end SharpClipping

#print axioms SharpClipping.unequal_thresholds
#print axioms SharpClipping.unequal_gaussian
#print axioms SharpClipping.unequal_gaussian_endpoints
