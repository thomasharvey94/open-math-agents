import OMAStatements.S_mo_120435

open OMA.S_mo_120435 Set
open scoped BigOperators Matrix

private lemma norm_derivative {n : ℕ} (x : ℝ → Fin n → ℝ) (dx : Fin n → ℝ) (t : ℝ)
    (h : ∀ i, HasDerivAt (fun s => x s i) (dx i) t) :
    HasDerivAt (fun s => normSquared (x s)) (2 * (x t ⬝ᵥ dx)) t := by
  have hterm (i : Fin n) : HasDerivAt (fun s => (x s i)^2) (2 * (x t i * dx i)) t := by
    convert! (h i).pow 2 using 1
    norm_num
    ring
  simpa only [normSquared, dotProduct, Finset.mul_sum] using
    HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)

private lemma galerkin_identity {m n : ℕ} (side : Heating) (pr ra : ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (u fu : ℝ → Fin m → ℝ) (θ fθ : ℝ → Fin n → ℝ)
    (h : GalerkinEvolution side pr ra A D B u fu θ fθ) (t : ℝ) :
    HasDerivAt (fun s => normSquared (u s))
      (2 * pr * (-diffusion A (u t) + ra * coupling B (u t) (θ t))) t ∧
    HasDerivAt (fun s => normSquared (θ s))
      (2 * (-diffusion D (θ t) + side.sign * coupling B (u t) (θ t))) t := by
  obtain ⟨hnu, hnt, hu, ht⟩ := h
  let du : Fin m → ℝ := pr • (-(A *ᵥ u t) + ra • (B *ᵥ θ t)) + fu t
  let dθ : Fin n → ℝ := -(D *ᵥ θ t) + side.sign • (Bᵀ *ᵥ u t) + fθ t
  have hU : HasDerivAt (fun s => normSquared (u s)) (2 * (u t ⬝ᵥ du)) t :=
    norm_derivative u du t (hu t)
  have hT := norm_derivative θ dθ t (ht t)
  constructor
  · convert! hU using 1
    simp only [du, dotProduct_add, dotProduct_neg, dotProduct_smul, hnu t, add_zero,
      smul_eq_mul, diffusion, coupling]
    ring
  · convert! hT using 1
    simp only [dθ, dotProduct_add, dotProduct_neg, dotProduct_smul, hnt t, add_zero,
      smul_eq_mul, diffusion, coupling, Matrix.dotProduct_transpose_mulVec]

section Balance

variable {side : Heating} {pr ra lu lt corr : ℝ}

private lemma energy_nonneg (b : EnergyBalance side pr ra lu lt corr) (hp : 0 < pr)
    (hr : 0 < ra) (t : ℝ) (h0 : 0 ≤ t) : 0 ≤ b.energy t := by
  unfold EnergyBalance.energy
  have hU := b.kinetic_nonneg t h0
  have hT := b.thermal_nonneg t h0
  positivity

private lemma energy_derivative (b : EnergyBalance side pr ra lu lt corr) (hp : 0 < pr)
    (t : ℝ) (h0 : 0 ≤ t) :
    HasDerivAt b.energy
      (-b.kineticLoss t - ra*b.thermalLoss t + (1+side.sign)*ra*b.transport t) t := by
  have h := ((b.kinetic_balance t h0).div_const (2*pr)).add
    (((b.thermal_balance t h0).const_mul ra).div_const 2)
  convert! h using 1
  field_simp
  ring

private lemma margin_pos (hr : 0 < ra) (hc : 0 ≤ corr) (hs : stable side ra corr) :
    0 < margin side ra corr := by
  cases side with
  | top => norm_num [margin]
  | bottom =>
    change ra*corr < 1 at hs
    have hq := Real.sq_sqrt (mul_nonneg hr.le hc)
    have h0 := Real.sqrt_nonneg (ra*corr)
    dsimp only [margin]
    by_contra! hbad
    nlinarith

private lemma damping (b : EnergyBalance side pr ra lu lt corr) (hr : 0 < ra)
    (hlu : 0 < lu) (hlt : 0 < lt) (hc : 0 ≤ corr) (t : ℝ) (h0 : 0 ≤ t) :
    -b.kineticLoss t - ra*b.thermalLoss t + (1+side.sign)*ra*b.transport t ≤
      -margin side ra corr * (b.kineticLoss t+ra*b.thermalLoss t) := by
  have hu := (mul_nonneg hlu.le (b.kinetic_nonneg t h0)).trans (b.kinetic_coercive t h0)
  have ht := (mul_nonneg hlt.le (b.thermal_nonneg t h0)).trans (b.thermal_coercive t h0)
  cases side with
  | top => simp [margin, Heating.sign]; linarith
  | bottom =>
    have h1 := mul_le_mul_of_nonneg_left (b.transport_loss_bound t h0) (show 0 ≤ 4*ra^2 by positivity)
    have h2 := mul_nonneg hc (sq_nonneg (b.kineticLoss t-ra*b.thermalLoss t))
    have h3 := mul_nonneg hr.le h2
    have hsq : (2*ra*b.transport t)^2 ≤
        (Real.sqrt (ra*corr) * (b.kineticLoss t+ra*b.thermalLoss t))^2 := by
      simp only [mul_pow, Real.sq_sqrt (mul_nonneg hr.le hc)]
      nlinarith only [h1, h3]
    have hsign : 0 ≤ Real.sqrt (ra*corr) * (b.kineticLoss t+ra*b.thermalLoss t) := by positivity
    have hcross := (le_abs_self _).trans ((sq_le_sq.mp hsq).trans_eq (abs_of_nonneg hsign))
    simp only [Heating.sign, margin]
    linarith

private lemma energy_coercive (b : EnergyBalance side pr ra lu lt corr) (hp : 0 < pr)
    (hr : 0 < ra) (t : ℝ) (h0 : 0 ≤ t) :
    2 * min (pr*lu) lt * b.energy t ≤ b.kineticLoss t+ra*b.thermalLoss t := by
  let c := min (pr*lu) lt
  have h1 : c/pr ≤ lu := (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using min_le_left (pr*lu) lt)
  have h2 : c ≤ lt := min_le_right (pr*lu) lt
  have hU := (mul_le_mul_of_nonneg_right h1 (b.kinetic_nonneg t h0)).trans (b.kinetic_coercive t h0)
  have hT := (mul_le_mul_of_nonneg_right h2 (b.thermal_nonneg t h0)).trans (b.thermal_coercive t h0)
  calc
    2*c*b.energy t = (c/pr)*b.kinetic t + ra*(c*b.thermal t) := by
      unfold EnergyBalance.energy
      field_simp
    _ ≤ _ := add_le_add hU (mul_le_mul_of_nonneg_left hT hr.le)

private lemma flux_energy (b : EnergyBalance side pr ra lu lt corr) (hp : 0 < pr)
    (hr : 0 < ra) (t : ℝ) (h0 : 0 ≤ t) : |b.nu t - 1| ≤ 2*Real.sqrt (pr/ra)*b.energy t := by
  have hE := energy_nonneg b hp hr t h0
  have hU₀ := b.kinetic_nonneg t h0
  have hT₀ := b.thermal_nonneg t h0
  have hU : b.kinetic t ≤ 2*pr*b.energy t := by
    unfold EnergyBalance.energy
    have hcancel : 2*pr*(b.kinetic t/(2*pr)) = b.kinetic t := by field_simp
    linarith [mul_nonneg (show 0 ≤ 2*pr by positivity)
      (show 0 ≤ ra*b.thermal t/2 by positivity)]
  have hT : b.thermal t ≤ (2/ra)*b.energy t := by
    unfold EnergyBalance.energy
    have hcancel : (2/ra)*(ra*b.thermal t/2) = b.thermal t := by field_simp
    linarith [mul_nonneg (show 0 ≤ 2/ra by positivity)
      (show 0 ≤ b.kinetic t/(2*pr) by positivity)]
  have hC := (b.transport_energy_bound t h0).trans (mul_le_mul hU hT hT₀ (by positivity))
  have hsq : (b.transport t)^2 ≤ (2*Real.sqrt (pr/ra)*b.energy t)^2 := by
    convert! hC using 1
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hp.le hr.le)]
    ring
  have habs := (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg (by positivity))
  cases side <;> simpa [EnergyBalance.nu, Heating.sign] using habs

private lemma stability (b : EnergyBalance side pr ra lu lt corr) (hp : 0 < pr)
    (hr : 0 < ra) (hlu : 0 < lu) (hlt : 0 < lt) (hc : 0 ≤ corr) (hs : stable side ra corr) :
    let rate := 2 * margin side ra corr * min (pr * lu) lt
    0 < rate ∧
    (∀ t, 0 ≤ t → b.energy t ≤ b.energy 0 * Real.exp (-rate*t)) ∧
    (∀ t, 0 ≤ t → |b.nu t - 1| ≤ 2 * Real.sqrt (pr/ra) * b.energy 0 * Real.exp (-rate*t)) ∧
    (∀ t, 0 ≤ t → HasDerivAt b.kinetic 0 t → HasDerivAt b.thermal 0 t →
      b.kinetic t = 0 ∧ b.thermal t = 0 ∧ b.nu t = 1) := by
  let rate := 2 * margin side ra corr * min (pr * lu) lt
  have hm := margin_pos hr hc hs
  have hrate : 0 < rate := by dsimp [rate]; positivity
  let dE (t : ℝ) := -b.kineticLoss t - ra*b.thermalLoss t + (1+side.sign)*ra*b.transport t
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt b.energy (dE t) t := energy_derivative b hp t ht
  have hdecay (t : ℝ) (ht : 0 ≤ t) : dE t ≤ -rate * b.energy t := by
    have h1 := damping b hr hlu hlt hc t ht
    have h2 := mul_le_mul_of_nonneg_left (energy_coercive b hp hr t ht) hm.le
    dsimp only [dE, rate] at *
    nlinarith only [h1, h2]
  let g (t : ℝ) := Real.exp (rate*t)*b.energy t
  have hg (t : ℝ) (ht : 0 ≤ t) : HasDerivAt g
      (Real.exp (rate*t)*(rate*b.energy t+dE t)) t := by
    have hex := (((hasDerivAt_id t).const_mul rate).exp).mul (hd t ht)
    convert! hex using 1
    simp only [id_eq, mul_one]
    ring
  have hanti : AntitoneOn g (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun t ht => (hg t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hg t ht0).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith [hdecay t ht0])
  have henergy (t : ℝ) (ht : 0 ≤ t) : b.energy t ≤ b.energy 0 * Real.exp (-rate*t) := by
    have hh : Real.exp (rate*t)*b.energy t ≤ b.energy 0 := by
      simpa only [g, mul_zero, Real.exp_zero, one_mul] using
        hanti (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr ht) ht
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact (mul_comm _ _).le.trans hh
  refine ⟨hrate, henergy, ?_, ?_⟩
  · intro t ht
    refine (flux_energy b hp hr t ht).trans ?_
    have hh := mul_le_mul_of_nonneg_left (henergy t ht)
      (show 0 ≤ 2 * Real.sqrt (pr/ra) by positivity)
    dsimp only [rate] at hh
    simpa only [mul_assoc] using hh
  · intro t ht hU hT
    have hzero : dE t = 0 := by
      have hh := (hU.div_const (2*pr)).add ((hT.const_mul ra).div_const 2)
      apply (hd t ht).unique
      convert! hh using 1
      norm_num
    have hE : b.energy t = 0 := by
      have hh := hdecay t ht
      rw [hzero] at hh
      have h0 := energy_nonneg b hp hr t ht
      nlinarith [mul_nonneg hrate.le h0]
    have hU₀ := b.kinetic_nonneg t ht
    have hT₀ := b.thermal_nonneg t ht
    have h1 : b.kinetic t = 0 := by
      have hp' : 0 ≤ ra*b.thermal t/2 := by positivity
      have hx : b.kinetic t/(2*pr) ≤ 0 := by
        unfold EnergyBalance.energy at hE
        linarith
      have h' := (div_le_iff₀ (by positivity : 0 < 2*pr)).mp hx
      exact le_antisymm (by simpa only [zero_mul] using h') hU₀
    have h2 : b.thermal t = 0 := by
      unfold EnergyBalance.energy at hE
      rw [h1, zero_div, zero_add] at hE
      have hh : ra*b.thermal t = 0 := (div_eq_zero_iff.mp hE).resolve_right (by norm_num)
      exact (mul_eq_zero.mp hh).resolve_left hr.ne'
    have h3 := flux_energy b hp hr t ht
    rw [hE, mul_zero, abs_nonpos_iff, sub_eq_zero] at h3
    exact ⟨h1, h2, h3⟩

end Balance

private lemma contact_solution (height conductivity rBottom rTop resBottom resTop : ℝ)
    (hH : 0 < height) (hk : 0 < conductivity) (hb : 0 ≤ rBottom) (ht : 0 ≤ rTop) :
    ∃ fluidBottom fluidTop flux : ℝ,
      ContactModel height conductivity rBottom rTop resBottom resTop fluidBottom fluidTop flux ∧
      ∀ x y q, ContactModel height conductivity rBottom rTop resBottom resTop x y q →
        q = (resBottom-resTop)/(height/conductivity+rBottom+rTop) := by
  let R := height/conductivity+rBottom+rTop
  have hR : 0 < R := by dsimp [R]; positivity
  let flux := (resBottom-resTop)/R
  have hf : flux*R = resBottom-resTop := div_mul_cancel₀ _ hR.ne'
  refine ⟨resBottom-rBottom*flux, resTop+rTop*flux, flux, ⟨rfl,rfl,?_⟩, ?_⟩
  · have he : height/conductivity*flux =
        (resBottom-rBottom*flux)-(resTop+rTop*flux) := by
      dsimp only [R] at hf
      linarith
    rw [← he]
    field_simp
  · rintro x y q ⟨rfl,rfl,hq⟩
    apply (eq_div_iff hR.ne').mpr
    have he : height/conductivity*q = (resBottom-rBottom*q)-(resTop+rTop*q) := calc
      _ = (height/conductivity) * (conductivity/height *
          ((resBottom-rBottom*q)-(resTop+rTop*q))) := congrArg ((height/conductivity)* ·) hq
      _ = _ := by field_simp
    dsimp only [R]
    linarith

private lemma two_effective_coefficients (height conductivity resBottom resTop : ℝ)
    (hH : 0 < height) (hk : 0 < conductivity) (hres : resBottom < resTop) :
    ∃ fluidB₁ fluidT₁ flux₁ fluidB₂ fluidT₂ flux₂ : ℝ,
      ContactModel height conductivity 0 0 resBottom resTop fluidB₁ fluidT₁ flux₁ ∧
      ContactModel height conductivity (height/conductivity) 0 resBottom resTop fluidB₂ fluidT₂ flux₂ ∧
      flux₁/(resBottom-resTop) = conductivity/height ∧
      flux₂/(resBottom-resTop) = conductivity/(2*height) ∧
      flux₂/(resBottom-resTop) < flux₁/(resBottom-resTop) := by
  obtain ⟨a,b,p,hp,hfp⟩ := contact_solution height conductivity 0 0 resBottom resTop hH hk le_rfl le_rfl
  obtain ⟨c,d,q,hq,hfq⟩ := contact_solution height conductivity (height/conductivity) 0 resBottom
    resTop hH hk (by positivity) le_rfl
  have hdelta : resBottom-resTop ≠ 0 := sub_ne_zero.mpr hres.ne
  have hp' : p/(resBottom-resTop) = conductivity/height := by
    rw [hfp a b p hp]
    simp only [add_zero]
    field_simp
  have hq' : q/(resBottom-resTop) = conductivity/(2*height) := by
    rw [hfq c d q hq]
    simp only [add_zero, ← two_mul]
    field_simp
  refine ⟨a,b,p,c,d,q,hp,hq,hp',hq',?_⟩
  rw [hp', hq', div_lt_div_iff₀ (by positivity : 0 < 2*height) hH]
  nlinarith [mul_pos hH hk]

private lemma source_numbers (pr : ℝ) (hpr : 1/100 ≤ pr) :
    cylinderThreshold (7/100) < heightRayleigh 417200 pr (7/100) := by
  have hp : Real.pi^2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hsmall : Real.pi^2 * (1+1/(7/100 : ℝ)^2) ≤ 16 * (1+1/(7/100 : ℝ)^2) :=
    mul_le_mul_of_nonneg_right hp (by positivity)
  unfold cylinderThreshold heightRayleigh
  calc
    _ ≤ (16*(1+1/(7/100 : ℝ)^2))^2 := pow_le_pow_left₀ (by positivity) hsmall 2
    _ < _ := by norm_num at *; linarith

theorem OMA.solution : type_of% @OMA.S_mo_120435.main := by
  refine ⟨galerkin_identity, ?_, contact_solution, two_effective_coefficients, source_numbers⟩
  intro side pr ra lu lt corr b hp hr hlu hlt hc hs
  exact stability b hp hr hlu hlt hc hs
