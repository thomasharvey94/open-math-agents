import Mathlib

namespace ReflectedPrism

open Set MeasureTheory
noncomputable section

/-- The physical coordinates are (x, √3 y). -/
def triangle (p : ℝ × ℝ) : Prop :=
  -1 ≤ p.1 ∧ p.1 + 3 * p.2 ≤ 2 ∧ p.1 - 3 * p.2 ≤ 2

def inside (p : ℝ × ℝ) : Prop :=
  -1 < p.1 ∧ p.1 + 3 * p.2 < 2 ∧ p.1 - 3 * p.2 < 2

inductive Side | left | upper | lower

def side : Side → ℝ → ℝ × ℝ
  | .left, u => (-1, u)
  | .upper, u => ((1 + 3*u)/2, (1-u)/2)
  | .lower, u => ((1 + 3*u)/2, (u-1)/2)

theorem side_reflection_inside (s : Side) (u : ℝ) :
    inside (-side s u) ↔ -(1/3 : ℝ) < u ∧ u < 1/3 := by
  cases s <;> simp [side, inside] <;> constructor <;> intro h <;> (repeat' constructor) <;> linarith

theorem side_reflection_outside (s : Side) (u : ℝ) :
    ¬ triangle (-side s u) ↔ u < -(1/3 : ℝ) ∨ 1/3 < u := by
  cases s <;> simp [side, triangle] <;> grind

private def ar (s : Set (ℝ × ℝ)) := (volume : Measure ℝ).prod volume s

private lemma integral_affine (a b m c : ℝ) :
    (∫ x in a..b, m*x+c) = m*((b^2-a^2)/2) + (b-a)*c := by
  have h : Continuous (fun x : ℝ => m*x) := by fun_prop
  rw [intervalIntegral.integral_add (h.intervalIntegrable ..) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  simp

private def strip (a b m c : ℝ) : Set (ℝ × ℝ) :=
  regionBetween (fun x : ℝ => -(m*x+c)) (fun x : ℝ => m*x+c) (Ioc a b)

private theorem strip_area {a b : ℝ} (hab : a ≤ b) (m c : ℝ)
    (hn : ∀ x ∈ Ioc a b, 0 ≤ m*x+c) :
    ar (strip a b m c) = ENNReal.ofReal (2*m*((b^2-a^2)/2)+(b-a)*(2*c)) := by
  have h₁ : Continuous (fun x : ℝ => -(m*x+c)) := by fun_prop
  have h₂ : Continuous (fun x : ℝ => m*x+c) := by fun_prop
  unfold ar strip
  rw [volume_regionBetween_eq_integral (h₁.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (h₂.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
    (fun x hx => by have := hn x hx; linarith), ← intervalIntegral.integral_of_le hab]
  congr 1
  convert integral_affine a b (2*m) (2*c) using 1
  apply intervalIntegral.integral_congr
  intro x _
  dsimp
  ring

private def triStrip := strip (-1) 2 (-1/3) (2/3)
private def coreLeft := strip (-1) 0 (1/3) (2/3)
private def coreRight := strip 0 1 (-1/3) (2/3)

theorem triangle_and_core_areas :
    ar triStrip = 3 ∧ ar (coreLeft ∪ coreRight) = 2 := by
  have disj : Disjoint coreLeft coreRight := by
    apply Set.disjoint_left.mpr
    intro p hp hq
    obtain ⟨⟨_,ha⟩,_⟩ := hp
    obtain ⟨⟨hb,_⟩,_⟩ := hq
    exact (not_lt_of_ge ha) hb
  have meas : MeasurableSet coreRight := by
    unfold coreRight strip
    exact measurableSet_regionBetween (by fun_prop) (by fun_prop) measurableSet_Ioc
  constructor
  · unfold triStrip
    rw [strip_area (by norm_num) _ _ (by intro x hx; obtain ⟨_,h⟩ := hx; linarith)]
    norm_num
  · unfold ar
    rw [measure_union disj meas]
    change ar (strip (-1) 0 (1/3) (2/3)) + ar (strip 0 1 (-1/3) (2/3)) = 2
    rw [strip_area (by norm_num) _ _ (by intro x hx; obtain ⟨h,_⟩ := hx; linarith),
      strip_area (by norm_num) _ _ (by intro x hx; obtain ⟨_,h⟩ := hx; linarith)]
    norm_num

/-- Removing finitely many vertical slice endpoints does not affect the area.
Away from them, the actual triangle and its reflected core are the measured strips. -/
theorem strips_classify (x y : ℝ) (hr : x ≠ 1) :
    ((x,y) ∈ triStrip ↔ inside (x,y)) ∧
    ((x,y) ∈ coreLeft ∪ coreRight ↔ inside (x,y) ∧ inside (-(x,y))) := by
  simp only [triStrip, coreLeft, coreRight, strip, regionBetween, Set.mem_ofPred_eq,
    Set.mem_Ioc, Set.mem_Ioo, Set.mem_union, inside, Prod.fst_neg, Prod.snd_neg]
  constructor <;> constructor <;> intro h <;> grind

private theorem strip_measurable (a b m c : ℝ) : MeasurableSet (strip a b m c) := by
  unfold strip
  exact measurableSet_regionBetween (by fun_prop) (by fun_prop) measurableSet_Ioc

private theorem generic_points :
    ∀ᵐ p ∂(volume : Measure ℝ).prod volume,
      p.1 ≠ -1 ∧ p.1 ≠ 1 ∧ p.2 ≠ (2-p.1)/3 ∧ p.2 ≠ (p.1-2)/3 ∧
      p.2 ≠ (2+p.1)/3 ∧ p.2 ≠ (-2-p.1)/3 := by
  apply (Measure.ae_prod_iff_ae_ae ?_).2
  · filter_upwards [volume.ae_ne (-1 : ℝ), volume.ae_ne (1 : ℝ)] with x hx hx'
    filter_upwards [volume.ae_ne ((2-x)/3), volume.ae_ne ((x-2)/3),
      volume.ae_ne ((2+x)/3), volume.ae_ne ((-2-x)/3)] with y ha hb hc hd
    exact ⟨hx,hx',ha,hb,hc,hd⟩
  · simp only [Set.ofPred_and]
    repeat' apply MeasurableSet.inter
    all_goals
      apply MeasurableSet.compl (s := {p | _ = _})
      apply measurableSet_eq_fun <;> fun_prop

/-- Actual Lebesgue area of triangle points whose reflection is exterior,
in the coordinates (x,y) native to this file. The physical area is √3 times this. -/
theorem outside_area : ar {p | triangle p ∧ ¬ triangle (-p)} = 1 := by
  have eqv : {p | triangle p ∧ ¬ triangle (-p)} =ᵐ[(volume : Measure ℝ).prod volume]
      (triStrip \ (coreLeft ∪ coreRight) : Set (ℝ × ℝ)) := by
    filter_upwards [generic_points] with p hp
    obtain ⟨x,y⟩ := p
    obtain ⟨ha,hb,hc,hd,he,hf⟩ := hp
    have hs := strips_classify x y hb
    apply propext
    change (triangle (x,y) ∧ ¬ triangle (-(x,y))) ↔ (x,y) ∈ triStrip \ (coreLeft ∪ coreRight)
    simp only [Set.mem_sdiff, triangle, inside,
      Prod.fst_neg, Prod.snd_neg] at *
    grind
  have sub : coreLeft ∪ coreRight ⊆ triStrip := by
    intro p hp
    rcases hp with hl | hr
    · obtain ⟨⟨ha,hb⟩,hc,hd⟩ := hl
      exact ⟨⟨ha,by linarith⟩,by linarith,by linarith⟩
    · obtain ⟨⟨ha,hb⟩,hc,hd⟩ := hr
      exact ⟨⟨by linarith,by linarith⟩,hc,hd⟩
  change (volume : Measure ℝ).prod volume _ = 1
  rw [measure_congr eqv, measure_sdiff sub
    ((strip_measurable ..).union (strip_measurable ..)).nullMeasurableSet]
  · change ar triStrip - ar (coreLeft ∪ coreRight) = 1
    rw [triangle_and_core_areas.1, triangle_and_core_areas.2]
    rw [show (3 : ENNReal) = 2+1 by norm_num, ENNReal.add_sub_cancel_left (by norm_num)]
  · change ar (coreLeft ∪ coreRight) ≠ ⊤
    rw [triangle_and_core_areas.2]
    norm_num

/-- For k+1 positive cube dimensions, sum the triangle-side and cube-face contributions. -/
theorem product_facet_ratio (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ((2*t)^(k+1)*4 + 2*(k+1 : ℝ)*(2*t)^k*1) / ((2*t)^(k+1)*2)
      = 2+(k+1 : ℝ)/(2*t) := by
  rw [pow_succ]
  field_simp
  ring

theorem unbounded_ratio (k : ℕ) (bound : ℝ) :
    ∃ t : ℝ, 0 < t ∧ bound < 2+(k+1 : ℝ)/(2*t) := by
  refine ⟨((k:ℝ)+1) / (2*(|bound|+1)), by positivity, ?_⟩
  have pos : (0:ℝ) < (k:ℝ)+1 := by positivity
  have abspos : 0 < |bound| + 1 := by positivity
  field_simp
  nlinarith [le_abs_self bound, mul_nonneg pos.le (sub_nonneg.mpr (le_abs_self bound))]

end
end ReflectedPrism
