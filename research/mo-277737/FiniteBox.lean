import SingularWave

/-! Finite-box Dirichlet root bounds and the half-line energy obstruction. -/

open MeasureTheory Set Filter

namespace OMA.S_mo_277737

theorem finite_phase_step (k a b : ℝ) (hk : 0 < k) (ha : 0 < a) (hab : a ≤ b)
    (phase : ℝ → ℝ) (hp : PhaseEquation k phase) :
    phase a + k * (b - a) - (tail a - tail b) / k ≤ phase b ∧
      phase b ≤ phase a + k * (b - a) := by
  have hδ (x : ℝ) (hx : 0 < x) : HasDerivAt (phaseShift k phase)
      (-(potential x / k * Real.sin (phase x) ^ 2)) x := by
    convert (hp x hx).sub ((hasDerivAt_id x).const_mul k) using 1 <;> try rfl
    simp only [mul_one]
    ring
  have hplus (x : ℝ) (hx : 0 < x) :=
    (hδ x hx).sub ((tail_derivative hx).div_const k)
  have hupper : AntitoneOn (phaseShift k phase) (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun x hx => (hδ x hx).continuousAt.continuousWithinAt)
    · rw [interior_Ioi]
      exact fun x hx => (hδ x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro x hx
      rw [(hδ x hx).deriv]
      exact neg_nonpos.mpr (mul_nonneg (div_nonneg (potential_nonnegative x) hk.le) (sq_nonneg _))
  have hlower : MonotoneOn (fun x => phaseShift k phase x - tail x / k) (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun x hx => (hplus x hx).continuousAt.continuousWithinAt)
    · rw [interior_Ioi]
      exact fun x hx => (hplus x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro x hx
      rw [(hplus x hx).deriv, neg_div]
      have h := mul_le_of_le_one_right (div_nonneg (potential_nonnegative x) hk.le)
        (Real.sin_sq_le_one (phase x))
      linarith
  have hlo := hlower ha (ha.trans_le hab) hab
  have hhi := hupper ha (ha.trans_le hab) hab
  dsimp [phaseShift] at hlo hhi
  constructor
  · rw [sub_div]
    linarith
  · linarith

/-- Any `n`th phase crossing in a Dirichlet box lies between explicit bounds.
The upper bound uses only the initial nonnegative phase and the integrated tail. -/
theorem finite_box_root_bounds (k a b : ℝ) (n : ℕ) (hk : 0 < k) (ha : 0 < a) (hab : a < b)
    (phase : ℝ → ℝ) (hp : PhaseEquation k phase) (h₀ : 0 ≤ phase a)
    (h₁ : phase a ≤ k*a) (hroot : phase b = n*Real.pi) :
    (n*Real.pi) / b ≤ k ∧
      k ≤ (n*Real.pi + Real.sqrt ((n*Real.pi)^2 + 4*(b-a)*tail a)) / (2*(b-a)) := by
  obtain ⟨hlo, hhi⟩ := finite_phase_step k a b hk ha hab.le phase hp
  have hb := ha.trans hab
  have hQ := tail_positive hb
  have hL := sub_pos.mpr hab
  rw [hroot] at hlo hhi
  refine ⟨(div_le_iff₀ hb).mpr ?_, ?_⟩
  · nlinarith only [hhi, h₁]
  · let L := b-a
    let s := (n : ℝ)*Real.pi
    let D := s^2 + 4*L*tail a
    have hD : 0 ≤ D := add_nonneg (sq_nonneg _) (by positivity [tail_positive ha] )
    have hq : L*k^2 ≤ s*k + tail a := by
      have hl : L*k ≤ s + tail a/k := by
        rw [sub_div] at hlo
        linarith [div_nonneg hQ.le hk.le]
      have hp := mul_le_mul_of_nonneg_right hl hk.le
      have hcancel : tail a/k*k = tail a := div_mul_cancel₀ _ hk.ne'
      nlinarith only [hp, hcancel]
    have hsq : (2*L*k-s)^2 ≤ D := by
      have hmul := mul_le_mul_of_nonneg_left hq (show 0 ≤ 4*L by positivity)
      dsimp [D]
      nlinarith only [hmul]
    have hroot' : 2*L*k-s ≤ Real.sqrt D := by
      by_contra! hneg
      have hm := mul_pos (sub_pos.mpr hneg)
        (show 0 < (2*L*k-s) + Real.sqrt D by linarith [Real.sqrt_nonneg D])
      nlinarith only [hm, Real.sq_sqrt hD, hsq]
    change k ≤ (s + Real.sqrt D)/(2*L)
    apply (le_div_iff₀ (by positivity)).2
    linarith [show k*(2*L) = 2*L*k by ring]

/-- The natural quadratic-form identity excludes zero and negative eigenvalues.
Only finite squared mass and the finite form terms are needed here. -/
theorem positive_energy_of_form_identity (f g : ℝ → ℝ) (energy : ℝ)
    (hm : 0 < ∫ x in Ioi 0, f x ^ 2)
    (hp : IntegrableOn (fun x => potential x * f x ^ 2) (Ioi 0))
    (he : (∫ x in Ioi 0, g x ^ 2) + (∫ x in Ioi 0, potential x * f x ^ 2) =
      energy * (∫ x in Ioi 0, f x ^ 2)) : 0 < energy := by
  have hg : 0 ≤ ∫ x in Ioi 0, g x ^ 2 := integral_nonneg (fun x => sq_nonneg _)
  have hpn (x : ℝ) : 0 ≤ potential x * f x ^ 2 := mul_nonneg (potential_nonnegative x) (sq_nonneg _)
  have hpp : 0 < ∫ x in Ioi 0, potential x * f x ^ 2 := by
    apply lt_of_le_of_ne (integral_nonneg hpn)
    intro heq
    have haz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hpn) hp).mp heq.symm
    have hzero : (fun x => f x ^ 2) =ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] 0 := by
      filter_upwards [haz, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with x hx hx'
      have hv : 0 < potential x := by
        unfold potential
        have hs := Real.sinh_pos_iff.mpr (show 0 < x from hx')
        positivity
      exact (mul_eq_zero.mp hx).resolve_left hv.ne'
    have hmass := integral_congr_ae hzero
    simp only [Pi.zero_apply, integral_zero] at hmass
    linarith
  have hproduct : 0 < energy * (∫ x in Ioi 0, f x ^ 2) := by linarith
  exact (mul_pos_iff.mp hproduct).resolve_right (by
    rintro ⟨_, hn⟩
    exact (lt_asymm hm hn)) |>.1

#print axioms finite_box_root_bounds
#print axioms positive_energy_of_form_identity

end OMA.S_mo_277737
