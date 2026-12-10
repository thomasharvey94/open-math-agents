import OMAStatements.S_mo_302814
import Mathlib.Tactic

open Real MeasureTheory Set Finset OMA.S_mo_302814

namespace RodObs

private noncomputable def kernel (q T a b : ℝ) :=
  ∫ t in a..b, exp (q * (t-T))

private theorem cont (q T : ℝ) : Continuous (fun t => exp (q * (t-T))) := by fun_prop

private theorem kernel_eq (q T a b : ℝ) (hq : q ≠ 0) :
    kernel q T a b = (exp (q*(b-T))-exp (q*(a-T))) / q := by
  have h (t : ℝ) : HasDerivAt (fun t => exp (q*(t-T)) / q) (exp (q*(t-T))) t := by
    have d := ((((hasDerivAt_id t).sub_const T).const_mul q).exp.div_const q)
    simpa [id_eq, mul_div_cancel_right₀, hq] using d
  unfold kernel
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    ((cont q T).intervalIntegrable ..)]
  ring

private theorem evol (k : ℕ) (A T x t : ℝ) :
    mode k A T 0 t = 0 ∧ mode k A T π t = 0 ∧
    deriv (mode k A T x) t + deriv (deriv (fun z => mode k A T z t)) x = 0 := by
  refine ⟨by simp [mode], by simp [mode, Real.sin_nat_mul_pi], ?_⟩
  have ht := (((hasDerivAt_id t).sub_const T).const_mul ((k:ℝ)^2)).exp.const_mul
    (A * sin ((k:ℝ)*x))
  have hx (z : ℝ) := (((hasDerivAt_id z).const_mul (k:ℝ)).sin.const_mul A).mul_const
    (exp ((k:ℝ)^2*(t-T)))
  have hx' (z : ℝ) : deriv (fun y => mode k A T y t) z =
      A * (cos ((k:ℝ)*z) * (k:ℝ)) * exp ((k:ℝ)^2*(t-T)) := by
    simpa [mode, mul_comm, mul_left_comm, mul_assoc] using (hx z).deriv
  have hxx := ((((hasDerivAt_id x).const_mul (k:ℝ)).cos.mul_const
    (k:ℝ)).const_mul A).mul_const (exp ((k:ℝ)^2*(t-T)))
  simp only [id_eq, mul_one] at ht hxx
  rw [show deriv (fun z => mode k A T z t) = _ from funext hx', hxx.deriv]
  change deriv (fun s => A * sin ((k:ℝ)*x) * exp ((k:ℝ)^2*(s-T))) t + _ = 0
  rw [ht.deriv]
  simp [id_eq]
  <;> ring

private theorem signed_eq (k : ℕ) (A T a b : ℝ) (hk : 0 < k) :
    signedObs k A T a b =
      A * ((1-(-1:ℝ)^k)/(k:ℝ)) * kernel ((k:ℝ)^2) T a b := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold signedObs mode kernel
  simp_rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left sin hk', integral_sin]
  simp [Real.cos_nat_mul_pi, div_eq_inv_mul, mul_assoc]

private theorem energy_one (A T t : ℝ) :
    energy 1 A T t = (A * exp (t-T))^2 * (π / 2) := by
  unfold energy
  simp only [mode, Nat.cast_one, one_mul, one_pow]
  have h (x : ℝ) : (A * sin x * exp (t-T))^2 = (A*exp (t-T))^2 * sin x^2 := by ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, integral_sin_sq]
  simp

private theorem signed_end (T C : ℝ) (hT : 0 < T) :
    ∃ A : ℝ, C * signedObs 1 A T 0 T < energy 1 A T 0 ∧
      C * signedObs 1 A T 0 T < energy 1 A T T := by
  have hk : 0 ≤ kernel 1 T 0 T :=
    intervalIntegral.integral_nonneg_of_forall hT.le (fun t => (Real.exp_pos _).le)
  have pick (A : ℝ) (ha : A ≠ 0) (hs : C * A ≤ 0) :
      C * signedObs 1 A T 0 T < energy 1 A T 0 ∧
      C * signedObs 1 A T 0 T < energy 1 A T T := by
    rw [signed_eq _ _ _ _ _ (by decide)]
    norm_num only [Nat.cast_one, one_pow, pow_one, sub_neg_eq_add, div_one] 
    have left : C * (A * 2 * kernel 1 T 0 T) ≤ 0 := by
      have := mul_nonpos_of_nonpos_of_nonneg hs hk
      nlinarith
    have pos (t : ℝ) : 0 < energy 1 A T t := by
      rw [energy_one]
      exact mul_pos (sq_pos_of_ne_zero (mul_ne_zero ha (Real.exp_ne_zero _))) (by positivity)
    exact ⟨left.trans_lt (pos _), left.trans_lt (pos _)⟩
  by_cases hc : C ≤ 0
  · exact ⟨1, pick 1 (by norm_num) (by simpa using hc)⟩
  · exact ⟨-1, pick (-1) (by norm_num) (by linarith)⟩

private theorem signed_middle :
    ∃ T : ℝ, 0 < T ∧ ∀ C : ℝ, ∃ (k : ℕ) (A : ℝ),
      0 < k ∧ C * signedObs k A T 0 T < signedObs k A T (T/4) (3*T/4) := by
  let T := 4 * Real.log 2
  refine ⟨T, by dsimp [T]; positivity, ?_⟩
  intro C
  by_contra! h
  have H (k : ℕ) (hk : 0 < k) :
      signedObs k 1 T (T/4) (3*T/4) = C * signedObs k 1 T 0 T := by
    apply le_antisymm (h k 1 hk)
    have hneg := h k (-1) hk
    rw [signed_eq _ _ _ _ _ hk, signed_eq _ _ _ _ _ hk] at hneg ⊢
    linarith only [hneg]
  have E (n : ℕ) : exp (-(n:ℝ) * log 2) = (2:ℝ)⁻¹ ^ n := by
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), inv_pow]
  have one := H 1 (by decide)
  have three := H 3 (by decide)
  simp only [signed_eq _ _ _ _ _ (by decide : 0 < 1),
    signed_eq _ _ _ _ _ (by decide : 0 < 3)] at one three
  unfold T at one three
  rw [kernel_eq _ _ _ _ (by norm_num), kernel_eq _ _ _ _ (by norm_num)] at one three
  ring_nf at one three
  have ev1 := E 1
  have ev3 := E 3
  have ev4 := E 4
  have ev9 := E 9
  have ev27 := E 27
  have ev36 := E 36
  ring_nf at ev1 ev3 ev4 ev9 ev27 ev36
  norm_num [ev1, ev3, ev4, ev9, ev27, ev36] at one three
  linarith

private theorem obs_formula (k : ℕ) (T a b : ℝ) (hk : 0 < k) :
    W k T a b = (exp (2*(k:ℝ)^2*(b-T))-exp (2*(k:ℝ)^2*(a-T))) / (2*(k:ℝ)^2) :=
  kernel_eq _ _ _ _ (by positivity)

private theorem actual_obs (k : ℕ) (A T a b : ℝ) (hk : 0 < k) :
    (∫ t in a..b, energy k A T t) = ((π/2) * A^2) * W k T a b := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have spatial : (∫ x in 0..π, sin ((k:ℝ)*x)^2) = π/2 := by
    rw [intervalIntegral.integral_comp_mul_left (fun z => sin z^2) hk', integral_sin_sq]
    simp [Real.sin_nat_mul_pi, smul_eq_mul]
    field_simp
  have E (t : ℝ) : energy k A T t = (π/2 * A^2) * exp (2*(k:ℝ)^2*(t-T)) := by
    unfold energy mode
    have h (x : ℝ) : (A * sin ((k:ℝ)*x) * exp ((k:ℝ)^2*(t-T)))^2 =
        (A^2 * exp (2*(k:ℝ)^2*(t-T))) * sin ((k:ℝ)*x)^2 := by
      rw [show 2*(k:ℝ)^2*(t-T) = (k:ℝ)^2*(t-T) + (k:ℝ)^2*(t-T) by ring, exp_add]
      ring
    simp_rw [h]
    rw [intervalIntegral.integral_const_mul, spatial]
    ring
  simp_rw [E]
  rw [intervalIntegral.integral_const_mul]; rfl

private theorem kernel_mono (k l : ℕ) (T a b : ℝ) (hkl : k ≤ l) (hab : a ≤ b) (hb : b ≤ T) :
    W l T a b ≤ W k T a b := by
  apply intervalIntegral.integral_mono_on hab ((cont ..).intervalIntegrable ..)
    ((cont ..).intervalIntegrable ..)
  intro t ht
  apply Real.exp_le_exp.mpr
  have hp : (k:ℝ)^2 ≤ (l:ℝ)^2 := by gcongr
  exact mul_le_mul_of_nonpos_right (by linarith) (sub_nonpos.mpr (ht.2.trans hb))

private theorem bands (N : ℕ) (u : Fin (N+1) → ℝ) (T : ℝ) (hT : 0 < T) :
    T * bandEnergy u T 0 ≤ bandObs u T 0 T ∧
    bandObs u T (T/4) (3*T/4) ≤ bandObs u T 0 T := by
  constructor
  · unfold bandEnergy bandObs
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    let q := 2 * ((i.val+1 : ℕ):ℝ)^2
    have hq : 0 ≤ q := by dsimp [q]; positivity
    have h := intervalIntegral.integral_mono_on (μ := volume) hT.le
      (f := fun _ : ℝ => exp (q*(0-T))) (g := fun t => exp (q*(t-T)))
      (continuous_const.intervalIntegrable ..) ((cont q T).intervalIntegrable ..)
      (fun t ht => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hq))
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    change T * ((u i)^2 * exp (q*(0-T))) ≤ (u i)^2 * _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  · apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall (fun t => (exp_pos _).le)) ((cont ..).intervalIntegrable ..)

private theorem sharp (N : ℕ) (T a b G : ℝ) (hab : a ≤ b) (hb : b ≤ T) :
    (∀ u : Fin (N+1) → ℝ, bandEnergy u T T ≤ G * bandObs u T a b) ↔
    1 ≤ G * W (N+1) T a b := by
  constructor
  · intro h
    simpa [bandEnergy, bandObs] using
      h (fun i => if i = Fin.last N then 1 else 0)
  · intro h u
    have hw : 0 ≤ W (N+1) T a b :=
      intervalIntegral.integral_nonneg_of_forall hab (fun t => (exp_pos _).le)
    have hG : 0 ≤ G := by
      by_contra! hn
      have := mul_nonpos_of_nonpos_of_nonneg hn.le hw
      linarith
    unfold bandObs bandEnergy
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simp only [sub_self, mul_zero, exp_zero, mul_one]
    rw [mul_left_comm]
    have h' := kernel_mono (i.val+1) (N+1) T a b (by omega) hab hb
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_left h' hG)) (sq_nonneg (u i))

private theorem no_terminal (T C : ℝ) (hT : 0 < T) :
    ∃ k : ℕ, 0 < k ∧ C * W k T 0 T < 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max C 1)
  have h1 : (1:ℝ) < n := lt_of_le_of_lt (le_max_right ..) hn
  have hc : C < n := lt_of_le_of_lt (le_max_left ..) hn
  have hn' : 0 < n := by exact_mod_cast (by linarith : (0:ℝ) < n)
  refine ⟨n, hn', ?_⟩
  have hw : 0 ≤ W n T 0 T :=
    intervalIntegral.integral_nonneg_of_forall hT.le (fun t => (exp_pos _).le)
  by_cases hC : C ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hC hw).trans_lt zero_lt_one
  rw [obs_formula _ _ _ _ hn', sub_self, mul_zero, exp_zero, ← mul_div_assoc,
    div_lt_iff₀ (by positivity)]
  have hpos := Real.exp_pos (2*(n:ℝ)^2*(0-T))
  nlinarith [mul_nonneg (le_of_not_ge hC) hpos.le, sq_nonneg ((n:ℝ)-1)]

end RodObs

theorem OMA.solution : type_of% @OMA.S_mo_302814.main :=
  ⟨RodObs.evol, RodObs.signed_end, RodObs.signed_middle, RodObs.obs_formula,
    RodObs.actual_obs, RodObs.bands, RodObs.sharp, RodObs.no_terminal⟩
