import Mathlib

open Filter Set MeasureTheory
open scoped Topology ENNReal Function

namespace OMA.S_mo_277737

noncomputable def potential (x : ℝ) : ℝ := 1 / Real.sinh x ^ 2
noncomputable def coth (x : ℝ) : ℝ := Real.cosh x / Real.sinh x
noncomputable def tail (x : ℝ) : ℝ := 2 / (Real.exp (2 * x) - 1)
noncomputable def regularPower : ℝ := (1 + Real.sqrt 5) / 2

def PhaseEquation (k : ℝ) (phase : ℝ → ℝ) : Prop :=
  ∀ x, 0 < x → HasDerivAt phase (k - potential x / k * Real.sin (phase x) ^ 2) x

def AmplitudeEquation (k : ℝ) (phase logAmplitude : ℝ → ℝ) : Prop :=
  ∀ x, 0 < x → HasDerivAt logAmplitude
    (potential x / k * (Real.sin (phase x) * Real.cos (phase x))) x

noncomputable def phaseShift (k : ℝ) (phase : ℝ → ℝ) (x : ℝ) : ℝ := phase x - k * x

noncomputable def wave (phase logAmplitude : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (logAmplitude x) * Real.sin (phase x)

noncomputable def waveSlope (k : ℝ) (phase logAmplitude : ℝ → ℝ) (x : ℝ) : ℝ :=
  k * Real.exp (logAmplitude x) * Real.cos (phase x)

noncomputable def originFactor (x : ℝ) : ℝ := Real.sinh x ^ regularPower

noncomputable def originWeight (x : ℝ) : ℝ := originFactor x ^ 2

noncomputable def originFlux (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x in 0..t, originWeight x * u x) / originWeight t

theorem potential_nonnegative (x : ℝ) : 0 ≤ potential x := by unfold potential; positivity

theorem tail_positive {x : ℝ} (hx : 0 < x) : 0 < tail x := by
  have he : 1 < Real.exp (2 * x) := Real.one_lt_exp_iff.mpr (by linarith)
  unfold tail
  positivity

theorem tail_derivative {x : ℝ} (hx : 0 < x) : HasDerivAt tail (-potential x) x := by
  have hs : Real.sinh x ≠ 0 := (Real.sinh_pos_iff.mpr hx).ne'
  have he : Real.exp (2 * x) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))).ne'
  have h := (hasDerivAt_const x (2 : ℝ)).div
    ((((hasDerivAt_id x).const_mul 2).exp).sub_const 1) he
  convert h using 1 <;> try rfl
  unfold potential
  have hid : Real.exp (2 * x) - 1 = 2 * Real.exp x * Real.sinh x := by
    rw [show 2 * x = x + x by ring, Real.exp_add, Real.sinh_eq, Real.exp_neg]
    field_simp [(Real.exp_pos x).ne']
  simp only [id_eq, mul_one, zero_mul, zero_sub]
  rw [hid, show Real.exp (2 * x) = (Real.exp x)^2 by
    rw [show 2 * x = x + x by ring, Real.exp_add, pow_two]]
  field_simp [(Real.exp_pos x).ne', hs]

theorem tail_limit : Tendsto tail atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => Real.exp (2 * x) - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-1 : ℝ)
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
  exact tendsto_const_nhds.div_atTop h

theorem tail_cutoff (k ε x : ℝ) (hk : 0 < k) (hε : 0 < ε)
    (hx : Real.log (1 + 2/(k*ε)) / 2 ≤ x) : tail x / k ≤ ε := by
  have hp : 0 < 2/(k*ε) := by positivity
  have hlog : Real.log (1 + 2/(k*ε)) ≤ 2*x := by linarith
  have hExp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (by positivity : 0 < 1 + 2/(k*ε))] at hExp
  have hden : 0 < Real.exp (2*x) - 1 := by linarith
  have hineq : 2/(k*ε) ≤ Real.exp (2*x)-1 := by linarith
  have hmul := (div_le_iff₀ (show 0 < k*ε by positivity)).mp hineq
  unfold tail
  apply (div_le_iff₀ hk).2
  apply (div_le_iff₀ hden).2
  convert hmul using 1 <;> ring

private theorem increasing_on_positive {f d : ℝ → ℝ}
    (hf : ∀ x, 0 < x → HasDerivAt f (d x) x) (hd : ∀ x, 0 < x → 0 ≤ d x) :
    MonotoneOn f (Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioi]
    exact fun x hx => (hf x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx
    rw [(hf x hx).deriv]
    exact hd x hx

private theorem decreasing_on_positive {f d : ℝ → ℝ}
    (hf : ∀ x, 0 < x → HasDerivAt f (d x) x) (hd : ∀ x, 0 < x → d x ≤ 0) :
    AntitoneOn f (Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Ioi]
    exact fun x hx => (hf x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx
    rw [(hf x hx).deriv]
    exact hd x hx

private theorem monotone_with_tail_convergence (c : ℝ) (hc : 0 ≤ c) (f : ℝ → ℝ)
    (hanti : AntitoneOn (fun x => f x + c * tail x) (Ioi 0))
    (hmono : MonotoneOn (fun x => f x - c * tail x) (Ioi 0)) :
    ∃ L : ℝ, Tendsto f atTop (𝓝 L) ∧
      ∀ x, 0 < x → f x - c * tail x ≤ L ∧ L ≤ f x + c * tail x := by
  let F (x : ℝ) := f x + c * tail x
  let G (x : ℝ) := f x - c * tail x
  have hFG (x : ℝ) (hx : 0 < x) : G x ≤ F x := by
    dsimp [F, G]
    linarith [mul_nonneg hc (tail_positive hx).le]
  have hpos (x : ℝ) : (0 : ℝ) < max x 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hclamp : Antitone (fun x : ℝ => F (max x 1)) :=
    fun x y hxy => hanti (hpos x) (hpos y) (max_le_max hxy le_rfl)
  have hbelow : BddBelow (range fun x : ℝ => F (max x 1)) := by
    refine ⟨G 1, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (hmono (show (1 : ℝ) ∈ Ioi (0 : ℝ) by norm_num) (hpos x)
      (le_max_right _ _)).trans (hFG _ (hpos x))
  let L := ⨅ x : ℝ, F (max x 1)
  have hL : Tendsto F atTop (𝓝 L) := by
    apply (tendsto_atTop_ciInf hclamp hbelow).congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    simp [max_eq_left hx]
  have ht : Tendsto (fun x => c * tail x) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := c)).mul tail_limit
  have hf : Tendsto f atTop (𝓝 L) := by
    simpa [F] using hL.sub ht
  have hG : Tendsto G atTop (𝓝 L) := by simpa [G] using hf.sub ht
  refine ⟨L, hf, fun x hx => ⟨?_, ?_⟩⟩
  · exact ge_of_tendsto hG (by
      filter_upwards [eventually_ge_atTop x] with y hxy
      exact hmono hx (hx.trans_le hxy) hxy)
  · exact le_of_tendsto hL (by
      filter_upwards [eventually_ge_atTop x] with y hxy
      exact hanti hx (hx.trans_le hxy) hxy)

theorem phase_limit (k : ℝ) (hk : 0 < k) (phase : ℝ → ℝ) (hφ : PhaseEquation k phase) :
    ∃ L : ℝ, Tendsto (phaseShift k phase) atTop (𝓝 L) ∧
      ∀ x, 0 < x → phaseShift k phase x - tail x / k ≤ L ∧ L ≤ phaseShift k phase x := by
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (phaseShift k phase)
      (-(potential x / k * Real.sin (phase x) ^ 2)) x := by
    convert (hφ x hx).sub ((hasDerivAt_id x).const_mul k) using 1 <;> try rfl
    simp only [mul_one]
    ring
  have hanti : AntitoneOn (phaseShift k phase) (Ioi 0) :=
    decreasing_on_positive hd (fun x _ => neg_nonpos.mpr (by
      exact mul_nonneg (div_nonneg (potential_nonnegative x) hk.le) (sq_nonneg _)))
  have hmono : MonotoneOn (fun x => phaseShift k phase x - (1 / k) * tail x) (Ioi 0) := by
    apply increasing_on_positive (fun x hx => (hd x hx).sub ((tail_derivative hx).const_mul (1 / k)))
    intro x _
    have hb : Real.sin (phase x) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hm := mul_le_mul_of_nonneg_left hb (div_nonneg (potential_nonnegative x) hk.le)
    linarith [show (1 / k) * -potential x = -(potential x / k) by ring]
  have htailAnti : AntitoneOn tail (Ioi 0) :=
    decreasing_on_positive (fun _ hx => tail_derivative hx)
      (fun x _ => neg_nonpos.mpr (potential_nonnegative x))
  obtain ⟨L, hlim, hbounds⟩ := monotone_with_tail_convergence (1 / k) (by positivity)
    (phaseShift k phase) (fun x hx y hy hxy => add_le_add (hanti hx hy hxy)
      (mul_le_mul_of_nonneg_left (htailAnti hx hy hxy) (by positivity))) hmono
  refine ⟨L, hlim, fun x hx => ⟨?_, ?_⟩⟩
  · have e : (1 / k) * tail x = tail x / k := by ring
    simpa only [e] using (hbounds x hx).1
  · exact le_of_tendsto hlim (by
      filter_upwards [eventually_ge_atTop x] with y hxy
      exact hanti hx (hx.trans_le hxy) hxy)

theorem logAmplitude_limit (k : ℝ) (hk : 0 < k) (phase logAmplitude : ℝ → ℝ)
    (ha : AmplitudeEquation k phase logAmplitude) :
    ∃ L : ℝ, Tendsto logAmplitude atTop (𝓝 L) ∧
      ∀ x, 0 < x → |logAmplitude x - L| ≤ tail x / k := by
  have hbound (x : ℝ) : |potential x / k * (Real.sin (phase x) * Real.cos (phase x))| ≤
      potential x / k := by
    rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (potential_nonnegative x) hk.le)]
    exact mul_le_of_le_one_right (div_nonneg (potential_nonnegative x) hk.le)
      (mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _))
  have hanti : AntitoneOn (fun x => logAmplitude x + (1 / k) * tail x) (Ioi 0) := by
    apply decreasing_on_positive
      (fun x hx => (ha x hx).add ((tail_derivative hx).const_mul (1 / k)))
    intro x _
    have e : (1 / k) * -potential x = -(potential x / k) := by ring
    linarith [(abs_le.mp (hbound x)).2]
  have hmono : MonotoneOn (fun x => logAmplitude x - (1 / k) * tail x) (Ioi 0) := by
    apply increasing_on_positive
      (fun x hx => (ha x hx).sub ((tail_derivative hx).const_mul (1 / k)))
    intro x _
    have e : (1 / k) * -potential x = -(potential x / k) := by ring
    linarith [(abs_le.mp (hbound x)).1]
  obtain ⟨L, hlim, hb⟩ := monotone_with_tail_convergence (1 / k) (by positivity) logAmplitude hanti hmono
  refine ⟨L, hlim, fun x hx => abs_le.mpr ?_⟩
  obtain ⟨hl, hu⟩ := hb x hx
  have e : (1 / k) * tail x = tail x / k := by ring
  rw [e] at hl hu
  exact ⟨by linarith, by linarith⟩

theorem reconstruct_ode (k : ℝ) (hk : 0 < k) (phase logAmplitude : ℝ → ℝ)
    (hφ : PhaseEquation k phase) (ha : AmplitudeEquation k phase logAmplitude) :
    ∀ x, 0 < x → HasDerivAt (wave phase logAmplitude) (waveSlope k phase logAmplitude x) x ∧
      HasDerivAt (waveSlope k phase logAmplitude)
        ((potential x - k ^ 2) * wave phase logAmplitude x) x := by
  intro x hx
  constructor
  · convert (ha x hx).exp.mul (hφ x hx).sin using 1 <;> try rfl
    unfold waveSlope
    ring
  · convert ((ha x hx).exp.mul (hφ x hx).cos).const_mul k using 1 <;> try rfl
    · funext y
      simp [waveSlope, mul_assoc]
    · unfold wave
      have htrig := Real.sin_sq_add_cos_sq (phase x)
      field_simp [hk.ne']
      linear_combination (-potential x * Real.sin (phase x)) * htrig

theorem regularPower_eq : regularPower ^ 2 - regularPower = 1 := by
  unfold regularPower
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

theorem coth_derivative {x : ℝ} (hx : 0 < x) : HasDerivAt coth (-potential x) x := by
  have hs := (Real.sinh_pos_iff.mpr hx).ne'
  convert (Real.hasDerivAt_cosh x).div (Real.hasDerivAt_sinh x) hs using 1 <;> try rfl
  unfold potential
  rw [show Real.sinh x * Real.sinh x - Real.cosh x * Real.cosh x = -1 by
    nlinarith [Real.cosh_sq_sub_sinh_sq x]]
  ring

theorem coth_sq {x : ℝ} (hx : 0 < x) : coth x ^ 2 = 1 + potential x := by
  unfold coth potential
  field_simp [(Real.sinh_pos_iff.mpr hx).ne']
  nlinarith [Real.cosh_sq_sub_sinh_sq x]

theorem originFactor_derivative {x : ℝ} (hx : 0 < x) :
    HasDerivAt originFactor (originFactor x * regularPower * coth x) x := by
  have hs := Real.sinh_pos_iff.mpr hx
  convert (Real.hasDerivAt_sinh x).rpow_const (p := regularPower) (Or.inl hs.ne') using 1 <;> try rfl
  unfold originFactor coth
  rw [Real.rpow_sub hs]
  simp
  ring

theorem originFactor_second_derivative {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => originFactor y * regularPower * coth y)
      (originFactor x * (regularPower ^ 2 + potential x)) x := by
  have h := ((originFactor_derivative hx).mul_const regularPower).mul (coth_derivative hx)
  convert h using 1 <;> try rfl
  calc
    _ = originFactor x * (regularPower ^ 2 + (regularPower ^ 2 - regularPower) * potential x) := by
      rw [regularPower_eq, one_mul]
    _ = _ := by linear_combination (-originFactor x * regularPower ^ 2) * coth_sq hx

theorem origin_substitution (k : ℝ) (u u' u'' : ℝ → ℝ)
    (h₁ : ∀ x, 0 < x → HasDerivAt u (u' x) x)
    (h₂ : ∀ x, 0 < x → HasDerivAt u' (u'' x) x) :
    ∀ x, 0 < x →
      HasDerivAt (fun y => originFactor y * u y)
        (originFactor x * (u' x + regularPower * coth x * u x)) x ∧
      (HasDerivAt (fun y => originFactor y * (u' y + regularPower * coth y * u y))
          ((potential x - k ^ 2) * (originFactor x * u x)) x ↔
        u'' x + 2 * regularPower * coth x * u' x + (k ^ 2 + regularPower ^ 2) * u x = 0) := by
  intro x hx
  have ho := originFactor_derivative hx
  have hc := (coth_derivative hx).const_mul regularPower
  have hs := ho.mul ((h₂ x hx).add (hc.mul (h₁ x hx)))
  have hp : originFactor x ≠ 0 := (Real.rpow_pos_of_pos (Real.sinh_pos_iff.mpr hx) _).ne'
  constructor
  · convert ho.mul (h₁ x hx) using 1 <;> try rfl
    ring
  · have he : HasDerivAt
        (fun y => originFactor y * (u' y + regularPower * coth y * u y))
        (originFactor x * (u'' x + 2 * regularPower * coth x * u' x +
          (regularPower ^ 2 + potential x) * u x)) x := by
      convert hs using 1 <;> try rfl
      simp only [Pi.add_apply, Pi.mul_apply]
      linear_combination (-originFactor x * regularPower ^ 2 * u x) * coth_sq hx +
        (-originFactor x * potential x * u x) * regularPower_eq
    constructor
    · intro h
      have hr := he.unique h
      apply (mul_eq_zero.mp ?_).resolve_left hp
      linear_combination hr
    · intro h
      convert he using 1
      linear_combination -originFactor x * h

theorem phase_speed_bounds (k x z : ℝ) (hk : 0 < k) (hx : 0 < x) (hz : 0 ≤ z)
    (hu : z ≤ k * x) : 0 ≤ k - potential x / k * Real.sin z ^ 2 ∧
      k - potential x / k * Real.sin z ^ 2 ≤ k := by
  have hsin : |Real.sin z| ≤ z := by
    simpa [abs_of_nonneg hz] using Real.abs_sin_sub_sin_le z 0
  have hsh := Real.self_le_sinh_iff.mpr hx.le
  have hs : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  have hh : |Real.sin z| ≤ k * Real.sinh x := hsin.trans (hu.trans (mul_le_mul_of_nonneg_left hsh hk.le))
  have hb : 0 ≤ potential x / k * Real.sin z ^ 2 := by
    exact mul_nonneg (div_nonneg (potential_nonnegative x) hk.le) (sq_nonneg _)
  refine ⟨?_, by linarith⟩
  have hw := mul_le_mul_of_nonneg_left hh (abs_nonneg (Real.sin z))
  have hw' := mul_le_mul_of_nonneg_right hh (show 0 ≤ k * Real.sinh x by positivity)
  have hsq : Real.sin z ^ 2 ≤ (k * Real.sinh x) ^ 2 := by
    rw [← sq_abs]
    nlinarith only [hw, hw']
  unfold potential
  apply sub_nonneg.mpr
  rw [show (1 / Real.sinh x ^ 2 / k) * Real.sin z ^ 2 =
      Real.sin z ^ 2 / (Real.sinh x ^ 2 * k) by ring]
  apply (div_le_iff₀ (by positivity)).2
  nlinarith only [hsq]

theorem oscillatory_asymptotic (k : ℝ) (hk : 0 < k) (phase logAmplitude : ℝ → ℝ)
    (hφ : PhaseEquation k phase) (ha : AmplitudeEquation k phase logAmplitude) :
    ∃ (δ R : ℝ), 0 < R ∧ Tendsto (phaseShift k phase) atTop (𝓝 δ) ∧
      Tendsto (fun x => wave phase logAmplitude x - R * Real.sin (k * x + δ)) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, _⟩ := phase_limit k hk phase hφ
  obtain ⟨L, hL, _⟩ := logAmplitude_limit k hk phase logAmplitude ha
  let R := Real.exp L
  have hR : 0 < R := Real.exp_pos _
  have hAmp : Tendsto (fun x => Real.exp (logAmplitude x) - R) atTop (𝓝 0) := by
    simpa [R] using ((Real.continuous_exp.continuousAt.tendsto).comp hL).sub
      (tendsto_const_nhds (x := R))
  have hA := hAmp.abs
  have hD := (hδ.sub (tendsto_const_nhds (x := δ))).abs
  refine ⟨δ, R, hR, hδ, ?_⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hUpper (x : ℝ) : ‖wave phase logAmplitude x - R * Real.sin (k * x + δ)‖ ≤
      |Real.exp (logAmplitude x) - R| + R * |phaseShift k phase x - δ| := by
    rw [Real.norm_eq_abs, show wave phase logAmplitude x - R * Real.sin (k * x + δ) =
        (Real.exp (logAmplitude x) - R) * Real.sin (phase x) +
          R * (Real.sin (phase x) - Real.sin (k * x + δ)) by unfold wave; ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_pos hR]
    apply add_le_add
    · exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    · apply mul_le_mul_of_nonneg_left _ hR.le
      simpa [phaseShift, sub_sub] using Real.abs_sin_sub_sin_le (phase x) (k*x+δ)
  refine squeeze_zero (fun _ => norm_nonneg _) hUpper ?_
  simpa using hA.add ((tendsto_const_nhds (x := R)).mul hD)

private theorem nonintegrable_of_oscillation (f : ℝ → ℝ) (k δ R : ℝ)
    (hk : 0 < k) (hR : 0 < R)
    (hf : Tendsto (fun x => f x - R * Real.sin (k*x+δ)) atTop (𝓝 0)) :
    ¬ IntegrableOn (fun x => f x ^ 2) (Ioi 0) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp hf (R/4) (by positivity))
  have hO : IsOpen (Real.sin ⁻¹' Ioi (1 / 2)) := isOpen_Ioi.preimage Real.continuous_sin
  have hm : (Real.pi/2) ∈ Real.sin ⁻¹' Ioi (1/2) := by simp; norm_num
  obtain ⟨ε, hε, hsin⟩ := Metric.isOpen_iff.mp hO (Real.pi/2) hm
  let r := min ε (Real.pi / 2)
  have hr : 0 < r := lt_min hε (by positivity)
  have hrπ : r ≤ Real.pi / 2 := min_le_right _ _
  obtain ⟨N, hN⟩ := exists_nat_gt ((k * max T 0 + r + δ - Real.pi/2) / (2 * Real.pi))
  let c (j : ℕ) := (Real.pi/2 + ((N+j : ℕ) : ℝ) * (2 * Real.pi) - δ) / k
  let S (j : ℕ) := Metric.ball (c j) (r/k)
  have hN' := (div_lt_iff₀ (show 0 < 2 * Real.pi by positivity)).mp hN
  have hcx (j : ℕ) (x : ℝ) (hx : x ∈ S j) : max T 0 < x := by
    change |x - c j| < r / k at hx
    have hl := (abs_lt.mp hx).1
    have hl' := mul_lt_mul_of_pos_left hl hk
    have hC : k * c j = Real.pi/2 + ((N+j : ℕ) : ℝ) * (2 * Real.pi) - δ := by
      unfold c
      rw [mul_div_cancel₀ _ hk.ne']
    have hNr : (N : ℝ) ≤ ((N+j : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N j
    have hshift := mul_le_mul_of_nonneg_right hNr (show 0 ≤ 2 * Real.pi by positivity)
    have hdiv : k * (r / k) = r := mul_div_cancel₀ _ hk.ne'
    apply (mul_lt_mul_iff_right₀ hk).1
    linarith
  have hsep (i j : ℕ) (h : i ≠ j) : 2 * r / k ≤ dist (c i) (c j) := by
    rw [Real.dist_eq, show c i - c j = ((i : ℝ) - (j : ℝ)) * (2 * Real.pi / k) by
      unfold c
      push_cast
      ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi / k)]
    have hn : 1 ≤ |(i : ℝ) - (j : ℝ)| := by
      rcases lt_or_gt_of_ne h with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h.le))]
        have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le))]
        have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        linarith
    have hle : 2 * r ≤ 2 * Real.pi := by linarith [Real.pi_pos]
    exact (div_le_div_of_nonneg_right hle hk.le).trans
      (by simpa using mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 2 * Real.pi / k))
  have hd : Pairwise (Disjoint on S) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hi hj => ?_
    have hi' : dist x (c i) < r / k := hi
    have hj' : dist x (c j) < r / k := hj
    have ht := dist_triangle (c i) x (c j)
    rw [dist_comm (c i) x] at ht
    have h2 := hsep i j hij
    linarith [show 2 * r / k = r / k + r / k by ring]
  have hsmall (j : ℕ) (x : ℝ) (hx : x ∈ S j) : R/4 ≤ f x := by
    have hx₁ : T ≤ x := (le_max_left _ _).trans (hcx j x hx).le
    have hnear : |(k * x + δ - ((N+j : ℕ) : ℝ) * (2 * Real.pi)) - Real.pi/2| < r := by
      change |x-c j| < r/k at hx
      have heq : (k * x + δ - ((N+j : ℕ) : ℝ) * (2 * Real.pi)) - Real.pi/2 =
          k * (x-c j) := by dsimp [c]; field_simp [hk.ne']; ring
      rw [heq, abs_mul, abs_of_pos hk]
      exact (lt_div_iff₀' hk).mp hx
    have hsin' : 1/2 < Real.sin (k*x+δ-((N+j : ℕ) : ℝ) * (2*Real.pi)) :=
      hsin (show dist _ _ < ε from by rw [Real.dist_eq]; exact hnear.trans_le (min_le_left _ _))
    have himg := Real.sin_add_nat_mul_two_pi (k*x+δ-((N+j : ℕ) : ℝ) * (2*Real.pi)) (N+j)
    rw [sub_add_cancel] at himg
    have he := hT x hx₁
    rw [Real.dist_eq, sub_zero] at he
    linarith [(abs_lt.mp he).1, mul_lt_mul_of_pos_left (himg ▸ hsin') hR]
  have hB (j : ℕ) : MeasurableSet (S j) := measurableSet_ball
  have hsub : (⋃ j, S j) ⊆ Ioi 0 := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact (le_max_right T 0).trans_lt (hcx j x hj)
  let d := ENNReal.ofReal ((R/4) ^ 2) * ENNReal.ofReal (2 * (r/k))
  have hdp : d ≠ 0 := mul_ne_zero (by positivity) (by positivity)
  have hinf : (∫⁻ x in Ioi 0, ENNReal.ofReal (f x ^ 2)) = ∞ := by
    apply top_unique
    calc
      ∞ = ∑' _ : ℕ, d := (ENNReal.tsum_const_eq_top_of_ne_zero hdp).symm
      _ ≤ ∑' j, ∫⁻ x in S j, ENNReal.ofReal (f x ^ 2) := by
        apply ENNReal.tsum_le_tsum
        intro j
        rw [show d = ∫⁻ _ in S j, ENNReal.ofReal ((R/4)^2) by
          rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
          simp [d, S, Real.volume_ball]]
        exact setLIntegral_mono' (hB j) (fun x hx => ENNReal.ofReal_le_ofReal
          (pow_le_pow_left₀ (by positivity) (hsmall j x hx) 2))
      _ = ∫⁻ x in ⋃ j, S j, ENNReal.ofReal (f x ^ 2) := (lintegral_iUnion hB hd _).symm
      _ ≤ ∫⁻ x in Ioi 0, ENNReal.ofReal (f x ^ 2) := lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
  intro he
  have hfin := he.hasFiniteIntegral
  have hfin' : (∫⁻ x in Ioi 0, ENNReal.ofReal (f x^2)) < ∞ := by
    have hsq (x : ℝ) : 0 ≤ f x ^ 2 := sq_nonneg _
    simpa only [HasFiniteIntegral, Real.enorm_eq_ofReal_abs, abs_of_nonneg (hsq _)] using hfin
  exact (ne_of_lt hfin') hinf

theorem wave_not_square_integrable (k : ℝ) (hk : 0 < k) (phase logAmplitude : ℝ → ℝ)
    (hφ : PhaseEquation k phase) (ha : AmplitudeEquation k phase logAmplitude) :
    ¬ IntegrableOn (fun x => wave phase logAmplitude x ^ 2) (Ioi 0) := by
  obtain ⟨δ, R, hR, _, hlim⟩ := oscillatory_asymptotic k hk phase logAmplitude hφ ha
  exact nonintegrable_of_oscillation (wave phase logAmplitude) k δ R hk hR hlim

theorem originWeight_monotone : MonotoneOn originWeight (Ici 0) := by
  intro x hx y hy hxy
  unfold originWeight originFactor
  have hα : 0 ≤ regularPower := by unfold regularPower; positivity
  have h₁ : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.mpr hx
  have h₂ : Real.sinh x ≤ Real.sinh y := Real.sinh_le_sinh.mpr hxy
  exact pow_le_pow_left₀ (Real.rpow_nonneg h₁ _) (Real.rpow_le_rpow h₁ h₂ hα) 2

theorem originWeight_pos {x : ℝ} (hx : 0 < x) : 0 < originWeight x :=
  pow_pos (Real.rpow_pos_of_pos (Real.sinh_pos_iff.mpr hx) _) _

theorem originWeight_continuousOn : ContinuousOn originWeight (Ici 0) := by
  unfold originWeight originFactor
  have hα : 0 ≤ regularPower := by unfold regularPower; positivity
  exact (Real.continuous_sinh.continuousOn.rpow_const (fun _ _ => Or.inr hα)).pow 2

private theorem originFlux_bound (u : ℝ → ℝ) (M t : ℝ) (ht : 0 ≤ t)
    (hM : ∀ s ∈ Icc 0 t, |u s| ≤ M) : |originFlux u t| ≤ M * t := by
  rcases ht.eq_or_lt with ht | ht
  · subst t
    simp [originFlux]
  have hw := originWeight_pos ht
  have hMn := (abs_nonneg _).trans (hM 0 ⟨le_rfl, ht.le⟩)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s => originWeight s * u s) (C := originWeight t * M) (fun s hs => by
      rw [uIoc_of_le ht.le] at hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (originWeight_monotone hs.1.le ht.le hs.2) (hM s ⟨hs.1.le, hs.2⟩)
        (abs_nonneg _) hw.le)
  unfold originFlux
  rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]
  simpa [Real.norm_eq_abs, abs_of_pos ht, mul_assoc, mul_left_comm, mul_comm] using h

private theorem originVolterra_bound (u : ℝ → ℝ) (M t : ℝ) (ht : 0 ≤ t)
    (hM : ∀ s ∈ Icc 0 t, |u s| ≤ M) : |∫ x in 0..t, originFlux u x| ≤ M * t ^ 2 / 2 := by
  have hc : IntervalIntegrable (fun x : ℝ => M*x) volume 0 t := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h := intervalIntegral.norm_integral_le_of_norm_le (f := originFlux u) ht
    (ae_of_all _ fun x hx => by
      rw [Real.norm_eq_abs]
      exact originFlux_bound u M x hx.1.le (fun s hs => hM s ⟨hs.1, hs.2.trans hx.2⟩)) hc
  rw [intervalIntegral.integral_const_mul, integral_id, zero_pow (by decide : 2 ≠ 0), sub_zero] at h
  simpa [Real.norm_eq_abs, ← mul_div_assoc] using h

theorem origin_log_slope_bracket (q a : ℝ) (hq : 0 < q) (ha : 0 < a)
    (hsmall : q * a ^ 2 / 2 < 1 / 2) (u : ℝ → ℝ) (hu : ContinuousOn u (Icc 0 a))
    (heq : ∀ t ∈ Icc 0 a, u t = 1 - q * ∫ x in 0..t, originFlux u x) :
    0 < u a ∧
      -(q * a) / (1 - q * a ^ 2) ≤ (-q * originFlux u a) / u a ∧
      (-q * originFlux u a) / u a ≤ 0 := by
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ha.le) hu.abs
  let M := |u t₀|
  let z := q * a^2/2
  have hz : 0 ≤ z := by positivity
  have hzs : z < 1 / 2 := hsmall
  have hz₁ : 0 < 1 - z := by linarith
  have hz₂ : 0 < 1 - 2*z := by linarith
  have hM : 0 ≤ M := abs_nonneg _
  have hMv (t : ℝ) (ht : t ∈ Icc 0 a) : |u t| ≤ M := hmax ht
  have hbnd (t : ℝ) (ht : t ∈ Icc 0 a) : |u t - 1| ≤ z * M := by
    rw [heq t ht, sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hq]
    have hv := originVolterra_bound u M t ht.1
      (fun s hs => hMv s ⟨hs.1, hs.2.trans ht.2⟩)
    have hpow := pow_le_pow_left₀ ht.1 ht.2 2
    have hbound := (mul_le_mul_of_nonneg_left hv hq.le).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hM)
        (by norm_num)) hq.le)
    exact hbound.trans_eq (by dsimp [z]; ring)
  have hM' : M ≤ 1 / (1 - z) := by
    apply (le_div_iff₀ hz₁).2
    have htri := abs_add_le (u t₀-1) 1
    rw [sub_add_cancel, abs_one] at htri
    have he := hbnd t₀ ht₀
    dsimp [M] at *
    nlinarith only [htri, he]
  have hl (t : ℝ) (ht : t ∈ Icc 0 a) : (1 - 2*z)/(1-z) ≤ u t := by
    have h := (abs_le.mp (hbnd t ht)).1
    have hm := mul_le_mul_of_nonneg_left hM' hz
    have hid : 1 - z * (1/(1-z)) = (1-2*z)/(1-z) := by field_simp [hz₁.ne']; ring
    linarith
  have hpa : 0 < u a := (div_pos hz₂ hz₁).trans_le (hl a ⟨ha.le, le_rfl⟩)
  have hf : 0 ≤ originFlux u a := by
    apply div_nonneg _ (originWeight_pos ha).le
    apply intervalIntegral.integral_nonneg ha.le
    intro x hx
    exact mul_nonneg (sq_nonneg _) ((div_pos hz₂ hz₁).le.trans (hl x hx))
  refine ⟨hpa, ?_, div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) hf) hpa.le⟩
  have hupper : originFlux u a ≤ M * a := (le_abs_self _).trans
    (originFlux_bound u M a ha.le hMv)
  have hm := mul_le_mul_of_nonneg_right hM' ha.le
  have hqa : 0 ≤ q * a := by positivity
  have hscale := mul_le_mul_of_nonneg_left (hl a ⟨ha.le, le_rfl⟩) (div_nonneg hqa hz₂.le)
  have hpre : q * originFlux u a ≤ q * a / (1 - z) := by
    have h := mul_le_mul_of_nonneg_left (hupper.trans hm) hq.le
    rwa [show q * (1 / (1 - z) * a) = q * a / (1 - z) by ring] at h
  have hcan : q * a / (1 - 2*z) * ((1 - 2*z)/(1-z)) = q * a / (1-z) := by
    field_simp [hz₁.ne', hz₂.ne']
  have hfin : q * originFlux u a ≤ q * a / (1 - 2*z) * u a := by
    rw [hcan] at hscale
    exact hpre.trans hscale
  have hden : 1 - q*a^2 = 1 - 2*z := by dsimp [z]; ring
  rw [hden, neg_div]
  apply (le_div_iff₀ hpa).2
  nlinarith only [hfin]

/-- A regular initialization and scattering-phase enclosure for the half-line
equation with the repulsive inverse-sinh-squared potential. Positive-energy
reconstructed waves solve the equation and are not square integrable. -/
theorem main :
    (∀ (k : ℝ) (u u' u'' : ℝ → ℝ),
      (∀ x, 0 < x → HasDerivAt u (u' x) x) →
      (∀ x, 0 < x → HasDerivAt u' (u'' x) x) → ∀ x, 0 < x →
        HasDerivAt (fun y => originFactor y * u y)
          (originFactor x * (u' x + regularPower * coth x * u x)) x ∧
        (HasDerivAt (fun y => originFactor y * (u' y + regularPower * coth y * u y))
            ((potential x - k ^ 2) * (originFactor x * u x)) x ↔
          u'' x + 2 * regularPower * coth x * u' x + (k ^ 2 + regularPower ^ 2) * u x = 0)) ∧
    (∀ (q a : ℝ), 0 < q → 0 < a → q * a ^ 2 / 2 < 1 / 2 →
      ∀ (u : ℝ → ℝ), ContinuousOn u (Icc 0 a) →
      (∀ t ∈ Icc 0 a, u t = 1 - q * ∫ x in 0..t, originFlux u x) →
        0 < u a ∧ -(q * a) / (1 - q * a ^ 2) ≤ (-q * originFlux u a) / u a ∧
          (-q * originFlux u a) / u a ≤ 0) ∧
    (∀ k > 0, ∀ phase : ℝ → ℝ, PhaseEquation k phase →
      ∃ L : ℝ, Tendsto (phaseShift k phase) atTop (𝓝 L) ∧
        ∀ x, 0 < x → phaseShift k phase x - tail x / k ≤ L ∧ L ≤ phaseShift k phase x) ∧
    (∀ k ε x : ℝ, 0 < k → 0 < ε → Real.log (1 + 2/(k*ε)) / 2 ≤ x → tail x / k ≤ ε) ∧
    (∀ k x z : ℝ, 0 < k → 0 < x → 0 ≤ z → z ≤ k*x →
      0 ≤ k - potential x / k * Real.sin z ^ 2 ∧ k - potential x / k * Real.sin z ^ 2 ≤ k) ∧
    (∀ k > 0, ∀ phase logAmplitude : ℝ → ℝ,
      PhaseEquation k phase → AmplitudeEquation k phase logAmplitude →
      (∀ x, 0 < x → HasDerivAt (wave phase logAmplitude) (waveSlope k phase logAmplitude x) x ∧
        HasDerivAt (waveSlope k phase logAmplitude)
          ((potential x - k ^ 2) * wave phase logAmplitude x) x) ∧
      (∃ (δ R : ℝ), 0 < R ∧ Tendsto (phaseShift k phase) atTop (𝓝 δ) ∧
        Tendsto (fun x => wave phase logAmplitude x - R * Real.sin (k * x + δ)) atTop (𝓝 0)) ∧
      ¬ IntegrableOn (fun x => wave phase logAmplitude x ^ 2) (Ioi 0)) := by
  exact ⟨origin_substitution, origin_log_slope_bracket, phase_limit, tail_cutoff, phase_speed_bounds,
    fun k hk phase a hp ha => ⟨reconstruct_ode k hk phase a hp ha,
      oscillatory_asymptotic k hk phase a hp ha, wave_not_square_integrable k hk phase a hp ha⟩⟩

#print axioms main

end OMA.S_mo_277737
