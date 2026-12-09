import PhaseLaw
import ScaleLaw
import ExecutableProbability

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace OMA.S_mo_360554

private def SameSide (v w a : ℝ) : Prop :=
  (a ≤ v ↔ a ≤ w) ∧ (v ≤ a ↔ w ≤ a) ∧ (a < v ↔ a < w)

private theorem side_stable {w a : ℝ} (hne : w ≠ a) :
    ∀ᶠ v in 𝓝 w, SameSide v w a := by
  rcases lt_or_gt_of_ne hne with h | h
  · filter_upwards [gt_mem_nhds h] with v hv
    exact ⟨by simp [not_le.mpr hv, not_le.mpr h], by simp [hv.le, h.le],
      by simp [not_lt.mpr hv.le, not_lt.mpr h.le]⟩
  · filter_upwards [lt_mem_nhds h] with v hv
    exact ⟨by simp [hv.le, h.le], by simp [not_le.mpr hv, not_le.mpr h],
      by simp [hv, h]⟩

/-- A sample can change its hit status only at the horizon, an endpoint
offset, or the difference between two arrival times. -/
theorem window_width_stable {T w : ℝ} {n k : ℕ} (x : Fin k → ℝ) (hT : w ≠ T)
    (hp : ∀ i, w ≠ x i) (he : ∀ i, w ≠ T - x i)
    (hd : ∀ i j, w ≠ x i - x j) :
    ∀ᶠ v in 𝓝 w, window T v n k x ↔ window T w n k x := by
  have pairs : ∀ᶠ v in 𝓝 w, ∀ i j, SameSide v w (x i - x j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => side_stable (hd i j)
  filter_upwards [side_stable hT, eventually_all.mpr (fun i => side_stable (hp i)),
      eventually_all.mpr (fun i => side_stable (he i)), pairs] with v hv hpoint hend hdiff
  have chk (a b : ℝ) (hl : 0 ≤ a ↔ 0 ≤ b) (hr : a+v ≤ T ↔ b+w ≤ T)
      (hin : ∀ i, (a < x i ∧ x i ≤ a+v) ↔ (b < x i ∧ x i ≤ b+w)) :
      (0 ≤ a ∧ a+v ≤ T ∧ (Finset.univ.filter (fun i => a < x i ∧ x i ≤ a+v)).card = n) ↔
      (0 ≤ b ∧ b+w ≤ T ∧ (Finset.univ.filter (fun i => b < x i ∧ x i ≤ b+w)).card = n) := by
    have eq : Finset.univ.filter (fun i => a < x i ∧ x i ≤ a+v) =
        Finset.univ.filter (fun i => b < x i ∧ x i ≤ b+w) := by
      ext i
      simp [hin i]
    rw [hl, hr, eq]
  simp only [window_iff_candidate]
  apply exists_congr
  intro j
  cases j with
  | none =>
    apply chk 0 0 Iff.rfl (by simpa using hv.2.1)
    intro i
    simpa using and_congr_right (fun (_ : 0 < x i) => (hpoint i).1)
  | some a =>
    cases a with
    | inl j =>
      apply chk (x j) (x j) Iff.rfl
      · have h := (hend j).2.1
        grind
      · intro i
        have h := (hdiff i j).1
        grind
    | inr j =>
      apply chk (x j - v) (x j - w)
      · have h := (hpoint j).2.1
        grind
      · simp
      · intro i
        have h := (hdiff j i).2.2
        grind

/-- Every nonzero level of a linear functional has zero volume, even if the
functional itself vanishes identically. -/
private theorem ae_ne_nonzero_level {k : ℕ} (f : (Fin k → ℝ) →ₗ[ℝ] ℝ)
    (a : ℝ) (h : a ≠ 0) : ∀ᵐ u ∂sampleLaw 1 k, f u ≠ a := by
  rw [unit_phase_cube]
  apply ae_restrict_of_ae
  let flat : AffineSubspace ℝ (Fin k → ℝ) :=
    { carrier := {u | f u = a}
      smul_vsub_vadd_mem' := by
        intro c p q r hp hq hr
        change f p = a at hp
        change f q = a at hq
        change f r = a at hr
        change f (c • (p-q) + r) = a
        simp [hp,hq,hr] }
  have proper : flat ≠ ⊤ := by
    intro htop
    have hzero : (0 : Fin k → ℝ) ∈ flat := htop ▸ trivial
    exact h (by simpa [flat] using hzero.symm)
  exact compl_mem_ae_iff.mpr (Measure.addHaar_affineSubspace volume flat proper)

private theorem sample_avoids_level {k : ℕ} (T : ℝ) (hT : 0 < T)
    (f : (Fin k → ℝ) →ₗ[ℝ] ℝ) (a : ℝ) (ha : a ≠ 0) :
    ∀ᵐ x ∂sampleLaw T k, f x ≠ a := by
  have push := sampleLaw_scale 1 T zero_le_one hT k
  rw [one_mul] at push
  have hm : Measurable (fun x : Fin k → ℝ => fun i => x i * T) := by fun_prop
  rw [← push, ae_map_iff hm.aemeasurable]
  · filter_upwards [ae_ne_nonzero_level (T • f) a ha] with u hu
    have heq : (fun i => u i * T) = T • u := by ext i; simp [mul_comm]
    simpa [heq] using hu
  · exact (measurableSet_eq_fun f.continuous_of_finiteDimensional.measurable measurable_const).compl

theorem ae_window_width_stable {T w : ℝ} (hw : 0 < w) (hwT : w < T) (n k : ℕ) :
    ∀ᵐ x ∂sampleLaw T k, ∀ᶠ v in 𝓝 w, window T v n k x ↔ window T w n k x := by
  have hT := hw.trans hwT
  let e (i : Fin k) : (Fin k → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  have p : ∀ᵐ x ∂sampleLaw T k, ∀ i, x i ≠ w :=
    ae_all_iff.mpr fun i => sample_avoids_level T hT (e i) w hw.ne'
  have edge : ∀ᵐ x ∂sampleLaw T k, ∀ i, x i ≠ T-w :=
    ae_all_iff.mpr fun i => sample_avoids_level T hT (e i) (T-w) (sub_ne_zero.mpr hwT.ne')
  have diff : ∀ᵐ x ∂sampleLaw T k, ∀ i j, x i - x j ≠ w :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => sample_avoids_level T hT (e i - e j) w hw.ne'
  filter_upwards [p, edge, diff] with x hp he hd
  refine window_width_stable x hwT.ne (fun i => (hp i).symm) ?_ (fun i j => (hd i j).symm)
  intro i h
  exact he i (by linarith)

/-- With a fixed finite sample size, the conditional probability of hitting
an exact window count is continuous at every interior window width. -/
theorem conditional_scan_width_continuousAt {T w : ℝ} (hw : 0 < w) (hwT : w < T) (n k : ℕ) :
    ContinuousAt (fun v => sampleLaw T k {x | window T v n k x}) w := by
  let _ : IsFiniteMeasure (timeLaw T) := by
    unfold timeLaw
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  let _ : IsFiniteMeasure (sampleLaw T k) := by unfold sampleLaw; infer_instance
  exact tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝 w)
    (measurableSet_window T w n k) (fun v => measurableSet_window T v n k)
    (ae_window_width_stable hw hwT n k)

#print axioms conditional_scan_width_continuousAt

/-- For any real interior width, including an irrational fraction of the
horizon, round the width down on grids of m+1 cells. The resulting executable
finite word probabilities converge to the exact conditional scan probability. -/
theorem conditional_scan_limit (T w : ℝ) (hw : 0 < w) (hwT : w < T) (n k : ℕ) :
    Tendsto (fun m : ℕ =>
      (IntegerScan.good (m+1) ⌊(w/T) * (m+1 : ℕ)⌋₊ n k : ℝ≥0∞) /
        ((m+1 : ℕ) : ℝ≥0∞)^k)
      atTop (𝓝 (sampleLaw T k {x | window T w n k x})) := by
  have hT := hw.trans hwT
  let cells (m : ℕ) : ℝ := (m+1 : ℕ)
  let width (m : ℕ) : ℕ := ⌊(w/T) * cells m⌋₊
  have hc (m : ℕ) : 0 < cells m := by dsimp [cells]; positivity
  have hinf : Tendsto cells atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have ratio : Tendsto (fun m => (width m : ℝ) / cells m) atTop (𝓝 (w/T)) :=
    (tendsto_nat_floor_mul_div_atTop (div_nonneg hw.le hT.le)).comp hinf
  have hwidth : Tendsto (fun m => (width m : ℝ) * (T/cells m)) atTop (𝓝 w) := by
    simpa only [div_mul_cancel₀ w hT.ne', div_mul_eq_mul_div, mul_div_assoc]
      using ratio.mul_const T
  have hprob := (conditional_scan_width_continuousAt hw hwT n k).tendsto.comp hwidth
  apply hprob.congr
  intro m
  have p := executable_conditional_probability (m+1) (width m) n k (by omega)
    (T/cells m) (div_pos hT (hc m))
  have hcancel : ((m+1 : ℕ) : ℝ) * (T / cells m) = T :=
    mul_div_cancel₀ T (hc m).ne'
  rw [hcancel] at p
  simpa [Function.comp_apply, width, cells] using p

#print axioms conditional_scan_limit

end OMA.S_mo_360554
