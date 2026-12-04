import OMAStatements.S_mo_147288

/-! Proof for Andrei MF's optical aperture Fourier-transform question,
https://mathoverflow.net/questions/147288 (CC BY-SA 3.0). Credit: @thomasharvey94. -/

open MeasureTheory Set OMA.S_mo_147288
open scoped BigOperators
noncomputable section
namespace ApertureProof


private theorem cis_norm (u : ℝ) : ‖cis u‖ = 1 := Complex.norm_exp_ofReal_mul_I u

private theorem cis_chord (a b : ℝ) : ‖cis a - cis b‖ ≤ ‖a-b‖ := by
  have hadd : cis (a-b) * cis b = cis a := by
    unfold cis
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have heq : cis a - cis b = (cis (a-b) - 1) * cis b := by rw [sub_mul, hadd, one_mul]
  rw [heq, norm_mul, cis_norm, mul_one]
  simpa [cis, mul_comm] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := a-b))

private theorem wave_change (k x p : Point) :
    ‖wave k x - wave k p‖ ≤ 2 * Real.pi * ‖k‖ * ‖x-p‖ := by
  apply (cis_chord _ _).trans
  rw [← mul_sub, ← inner_sub_right, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  calc
    _ ≤ 2 * Real.pi * (‖k‖ * ‖x-p‖) := by
      gcongr
      exact norm_inner_le_norm (𝕜 := ℝ) k (x-p)
    _ = _ := by ring

private theorem cell_error (k x p : Point) (a b : ℂ) (r e : ℝ)
    (hr : ‖x-p‖ ≤ r) (he : ‖a-b‖ ≤ e) :
    ‖a * wave k x - b * wave k p‖ ≤ e + ‖b‖ * (2 * Real.pi * ‖k‖ * r) := by
  have h : a * wave k x - b * wave k p =
      (a-b) * wave k x + b * (wave k x-wave k p) := by ring
  have hw : ‖wave k x‖ = 1 := cis_norm _
  rw [h]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, hw, mul_one]
  gcongr
  exact (wave_change k x p).trans (by gcongr)



theorem certificate {n : ℕ} (cells : Fin n → Measure Point) [∀ i, IsFiniteMeasure (cells i)]
    (nodes : Fin n → Point) (samples : Fin n → ℂ) (radius err : Fin n → ℝ)
    (f : Point → ℂ) (k : Point) (value : ℂ) (tolerance : ℝ)
    (hcover : diskArea = ∑ i, cells i)
    (hint : ∀ i, Integrable (fun x => f x * wave k x) (cells i))
    (hdata : ∀ i, ∀ᵐ x ∂cells i, ‖x - nodes i‖ ≤ radius i ∧ ‖f x - samples i‖ ≤ err i)
    (hcompute : ‖rule cells nodes samples k - value‖ ≤ tolerance) :
    ‖field f k - value‖ ≤
      (∑ i, (err i + ‖samples i‖ * (2 * Real.pi * ‖k‖ * radius i)) *
        (cells i).real univ) + tolerance := by
  have hlocal (i : Fin n) :
      ‖(∫ x, f x * wave k x ∂cells i) - (cells i).real univ • (samples i * wave k (nodes i))‖ ≤
        (err i + ‖samples i‖ * (2 * Real.pi * ‖k‖ * radius i)) * (cells i).real univ := by
    rw [← integral_const (μ := cells i) (samples i * wave k (nodes i)),
        ← integral_sub (hint i) (integrable_const _)]
    apply norm_integral_le_of_norm_le_const
    filter_upwards [hdata i] with x hx
    exact cell_error _ _ _ _ _ _ _ hx.1 hx.2
  apply (norm_sub_le_norm_sub_add_norm_sub (field f k) (rule cells nodes samples k) value).trans
  apply add_le_add _ hcompute
  unfold field rule
  rw [hcover, integral_finsetSum_measure (fun i _ => hint i), ← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hlocal i)

end ApertureProof

theorem OMA.solution : type_of% @OMA.S_mo_147288.main := @ApertureProof.certificate
