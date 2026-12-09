import OMAStatements.S_mo_382717

open OMA.S_mo_382717 Set

private lemma cosine_derivative (Ω t : ℝ) :
    HasDerivAt (fun s => Real.cos (Ω*s)) (-Real.sin (Ω*t)*Ω) t := by
  simpa using ((hasDerivAt_id t).const_mul Ω).cos

private lemma sine_derivative (Ω t : ℝ) :
    HasDerivAt (fun s => Real.sin (Ω*s)) (Real.cos (Ω*t)*Ω) t := by
  simpa using ((hasDerivAt_id t).const_mul Ω).sin

private lemma reconstruct (Ω : ℝ) (hΩ : Ω ≠ 0) (x v : ℝ → ℝ) (t : ℝ) :
    displacement Ω (rotateX Ω x v) (rotateY Ω x v) t = x t ∧
    velocity Ω (rotateX Ω x v) (rotateY Ω x v) t = v t := by
  have htrig := Real.sin_sq_add_cos_sq (Ω*t)
  constructor
  · calc
      _ = x t * ((Real.sin (Ω*t))^2+(Real.cos (Ω*t))^2) := by
        unfold displacement rotateX rotateY
        ring
      _ = _ := by rw [htrig, mul_one]
  · calc
      _ = v t * ((Real.sin (Ω*t))^2+(Real.cos (Ω*t))^2) := by
        unfold velocity rotateX rotateY
        field_simp
        ring
      _ = _ := by rw [htrig, mul_one]

private lemma exact_rotor (Ω ω γ β T : ℝ) (hΩ : Ω ≠ 0) (force x v : ℝ → ℝ)
    (h : DuffingOn ω γ β force 0 x v T) :
    RotorOn Ω ω γ β force (rotateX Ω x v) (rotateY Ω x v) T ∧
    ∀ t, displacement Ω (rotateX Ω x v) (rotateY Ω x v) t = x t ∧
      velocity Ω (rotateX Ω x v) (rotateY Ω x v) t = v t := by
  refine ⟨?_, reconstruct Ω hΩ x v⟩
  intro t ht
  dsimp only
  rw [(reconstruct Ω hΩ x v t).1, (reconstruct Ω hΩ x v t).2]
  obtain ⟨hx,hv⟩ := h t ht
  have hc := cosine_derivative Ω t
  have hs := sine_derivative Ω t
  constructor
  · convert! (hx.mul hc).sub ((hv.div_const Ω).mul hs) using 1
    simp only [rotorForce, Pi.zero_apply, add_zero]
    field_simp
    ring
  · convert! (hx.mul hs).add ((hv.div_const Ω).mul hc) using 1
    simp only [rotorForce, Pi.zero_apply, add_zero]
    field_simp
    ring

private lemma rotor_to_exact (Ω ω γ β T : ℝ) (hΩ : Ω ≠ 0) (force X Y : ℝ → ℝ)
    (h : RotorOn Ω ω γ β force X Y T) :
    DuffingOn ω γ β force 0 (displacement Ω X Y) (velocity Ω X Y) T := by
  intro t ht
  let F := rotorForce Ω ω γ β (force t) (displacement Ω X Y t) (velocity Ω X Y t)
  have hX : HasDerivAt X (-(F/Ω)*Real.sin (Ω*t)) t := (h t ht).1
  have hY : HasDerivAt Y ((F/Ω)*Real.cos (Ω*t)) t := (h t ht).2
  have hc := cosine_derivative Ω t
  have hs := sine_derivative Ω t
  constructor
  · convert! (hX.mul hc).add (hY.mul hs) using 1
    unfold velocity
    ring
  · have hd := ((hX.neg.mul hs).add (hY.mul hc)).const_mul Ω
    have he := Real.sin_sq_add_cos_sq (Ω*t)
    have htr : F*((Real.sin (Ω*t))^2+(Real.cos (Ω*t))^2) = F := by rw [he, mul_one]
    convert! hd using 1
    simp only [Pi.zero_apply, add_zero]
    trans F - Ω^2 * displacement Ω X Y t
    · simp only [F, rotorForce]
      ring
    · unfold displacement
      simp only [Pi.neg_apply]
      field_simp
      linear_combination -htr

private lemma lag_norm (a ψ : ℝ → ℝ) (t : ℝ) : (lagX a ψ t)^2+(lagY a ψ t)^2 = (a t)^2 := by
  unfold lagX lagY
  linear_combination (a t)^2 * Real.sin_sq_add_cos_sq (ψ t)

private lemma original_polar (γ δ κ h t : ℝ) (a ψ : ℝ → ℝ) (ha : a t ≠ 0)
    (hA : HasDerivAt a (-γ*a t+h*Real.sin (ψ t)) t)
    (hψ : HasDerivAt ψ (δ+κ*(a t)^2-(h/a t)*Real.cos (ψ t)) t) :
    HasDerivAt (lagY a ψ) (postedY γ δ κ h (lagX a ψ t, lagY a ψ t)) t := by
  convert! hA.mul hψ.sin using 1
  unfold postedY
  dsimp only
  rw [lag_norm]
  unfold lagX lagY
  field_simp
  ring

private lemma polar_discontinuous (γ δ κ h : ℝ) (hh : h ≠ 0) :
    ¬ ∃ g : ℝ × ℝ → ℝ, Continuous g ∧ ∀ p ≠ (0,0), g p = postedY γ δ κ h p := by
  rintro ⟨g,hg,hG⟩
  let horizontal (z : ℝ) := (δ+κ*z^2)*z-h
  let vertical (z : ℝ) := -γ*z+h
  have hleft : IsClosed {z : ℝ | g (z,0) = horizontal z} :=
    isClosed_eq (hg.comp (continuous_id.prodMk continuous_const)) (by dsimp [horizontal]; fun_prop)
  have hright : IsClosed {z : ℝ | g (0,z) = vertical z} :=
    isClosed_eq (hg.comp (continuous_const.prodMk continuous_id)) (by dsimp [vertical]; fun_prop)
  have hL : Ioi (0 : ℝ) ⊆ {z : ℝ | g (z,0) = horizontal z} := by
    intro z hz
    have hz0 : z ≠ 0 := (mem_Ioi.mp hz).ne'
    change g (z,0) = horizontal z
    rw [hG (z,0) (fun he => hz0 (congrArg Prod.fst he))]
    simp [postedY, horizontal]
    field_simp
    ring
  have hV : Ioi (0 : ℝ) ⊆ {z : ℝ | g (0,z) = vertical z} := by
    intro z hz
    have hz0 : z ≠ 0 := (mem_Ioi.mp hz).ne'
    change g (0,z) = vertical z
    rw [hG (0,z) (fun he => hz0 (congrArg Prod.snd he))]
    unfold postedY vertical
    dsimp only
    field_simp
    ring
  have hz : (0 : ℝ) ∈ closure (Ioi 0) := by rw [closure_Ioi]; exact mem_Ici.mpr le_rfl
  have hneg : g (0,0) = -h := by simpa [horizontal] using closure_minimal hL hleft hz
  have hpos : g (0,0) = h := by simpa [vertical] using closure_minimal hV hright hz
  exact hh (by linarith)

private lemma corrected_polar (γ δ κ h t : ℝ) (a ψ : ℝ → ℝ) (ha : a t ≠ 0)
    (hA : HasDerivAt a (-γ*a t+h*Real.sin (ψ t)) t)
    (hψ : HasDerivAt ψ (δ-κ*(a t)^2+(h/a t)*Real.cos (ψ t)) t) :
    HasDerivAt (lagX a ψ) (-γ*lagX a ψ t-(δ-κ*(a t)^2)*lagY a ψ t) t ∧
    HasDerivAt (lagY a ψ) (-γ*lagY a ψ t+(δ-κ*(a t)^2)*lagX a ψ t+h) t := by
  constructor
  · convert! hA.mul hψ.cos using 1
    unfold lagX lagY
    field_simp
    ring
  · convert! hA.mul hψ.sin using 1
    unfold lagX lagY
    field_simp
    linear_combination -h*Real.sin_sq_add_cos_sq (ψ t)

private lemma decreasing (T : ℝ) (hT : 0 ≤ T) (f df : ℝ → ℝ)
    (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (df t) t) (hd : ∀ t ∈ Icc 0 T, df t ≤ 0)
    (t : ℝ) (ht : t ∈ Icc 0 T) : f t ≤ f 0 := by
  have ha : AntitoneOn f (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · exact fun s hs => (hf s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hf s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hf s (interior_subset hs)).deriv]
      exact hd s (interior_subset hs)
  exact ha ⟨le_rfl,hT⟩ ht ht.1

lemma mo382717_scalar_propagation (T : ℝ) (hT : 0 ≤ T) (l r : ℝ) (y dy : ℝ → ℝ)
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt y (dy t) t) (hd : ∀ t ∈ Icc 0 T, dy t ≤ l*y t+r)
    (t : ℝ) (ht : t ∈ Icc 0 T) : y t ≤ errorEnvelope l r (y 0) t := by
  by_cases hl : l = 0
  · subst l
    let g (s : ℝ) := y s - r*s
    have hg (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt g (dy s-r) s := by
      convert! (hy s hs).sub ((hasDerivAt_id s).const_mul r) using 1
      simp
    have hb := decreasing T hT g (fun s => dy s-r) hg
      (fun s hs => by simpa using sub_nonpos.mpr (by simpa using hd s hs : dy s ≤ r)) t ht
    simp only [g, mul_zero, sub_zero] at hb
    simp [errorEnvelope, growth]
    linarith
  · let g (s : ℝ) := Real.exp (-l*s)*(y s+r/l)
    let dg (s : ℝ) := Real.exp (-l*s)*(dy s-l*y s-r)
    have hg (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt g (dg s) s := by
      have he := ((hasDerivAt_id s).const_mul (-l)).exp
      convert! he.mul ((hy s hs).add_const (r/l)) using 1
      simp only [id_eq, mul_one, dg]
      field_simp
      ring
    have hnon (s : ℝ) (hs : s ∈ Icc 0 T) : dg s ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by linarith [hd s hs])
    have hb := decreasing T hT g dg hg hnon t ht
    have hscaled := mul_le_mul_of_nonneg_left hb (Real.exp_nonneg (l*t))
    simp only [g, mul_zero, neg_zero, Real.exp_zero, one_mul, neg_mul] at hscaled
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hscaled
    calc
      y t = (y t+r/l)-r/l := by ring
      _ ≤ Real.exp (l*t)*(y 0+r/l)-r/l := sub_le_sub_right hscaled _
      _ = errorEnvelope l r (y 0) t := by
        simp only [errorEnvelope, growth, if_neg hl]
        field_simp
        ring

private lemma growth_monotone {l : ℝ} (hl : 0 ≤ l) {s t : ℝ} (hst : s ≤ t) :
    growth l s ≤ growth l t := by
  by_cases h : l = 0
  · simpa [growth, h] using hst
  · simp only [growth, if_neg h]
    have hp : 0 < l := lt_of_le_of_ne hl (Ne.symm h)
    exact div_le_div_of_nonneg_right (sub_le_sub_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hst hl)) _) hp.le

private lemma errorEnvelope_monotone {l r y s t : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (hy : 0 ≤ y)
    (hst : s ≤ t) : errorEnvelope l r y s ≤ errorEnvelope l r y t := by
  unfold errorEnvelope
  exact add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hst hl)) hy)
    (mul_le_mul_of_nonneg_left (growth_monotone hl hst) hr)

private lemma rate_data (γ b c : ℝ) (hγ : 0 ≤ γ) :
    0 ≤ logRate γ b c ∧ logRate γ b c*(logRate γ b c+2*γ) = (b/(2*c))^2 := by
  let z := γ^2+(b/(2*c))^2
  have hs : (Real.sqrt z)^2 = z := Real.sq_sqrt (by dsimp [z]; positivity)
  have hg : γ^2 ≤ (Real.sqrt z)^2 := by rw [hs]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hle : γ ≤ Real.sqrt z := by
    simpa only [abs_of_nonneg hγ, abs_of_nonneg (Real.sqrt_nonneg z)] using sq_le_sq.mp hg
  refine ⟨sub_nonneg.mpr hle, ?_⟩
  change (Real.sqrt z-γ)*(Real.sqrt z-γ+2*γ) = _
  calc
    _ = (Real.sqrt z)^2-γ^2 := by ring
    _ = _ := by rw [hs]; dsimp [z]; ring

private lemma quadratic_bound (l γ k U V : ℝ) (hl : 0 ≤ l) (hγ : 0 ≤ γ) (hk : 0 ≤ k)
    (hid : l*(l+2*γ) = k^2) : 2*k* |U*V| ≤ l*U^2+(l+2*γ)*V^2 := by
  have ha : 0 ≤ 2*k* |U*V| := by positivity
  have hb : 0 ≤ l*U^2+(l+2*γ)*V^2 := by positivity
  have h := sq_nonneg (l*U^2-(l+2*γ)*V^2)
  have hsq : (2*k* |U*V|)^2 ≤ (l*U^2+(l+2*γ)*V^2)^2 := by
    simp only [mul_pow, sq_abs, ← hid]
    nlinarith only [h]
  simpa only [abs_of_nonneg ha, abs_of_nonneg hb] using sq_le_sq.mp hsq

private lemma square_root_le (a ε : ℝ) (ha : 0 ≤ a) (hε : 0 ≤ ε) :
    Real.sqrt (a+ε^2) ≤ Real.sqrt a + ε := by
  have hL := Real.sq_sqrt (show 0 ≤ a+ε^2 by positivity)
  have hR := Real.sq_sqrt ha
  have hs : (Real.sqrt (a+ε^2))^2 ≤ (Real.sqrt a+ε)^2 := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg a) hε]
  simpa only [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (add_nonneg (Real.sqrt_nonneg a) hε)]
    using sq_le_sq.mp hs

private lemma displacement_envelope (ω γ β F T : ℝ) (_hω : 0 < ω) (hγ : 0 < γ)
    (hβ : 0 ≤ β) (hF : 0 ≤ F) (hT : 0 ≤ T) (force x v : ℝ → ℝ)
    (h : DuffingOn ω γ β force 0 x v T) (hf : ∀ t ∈ Icc 0 T, |force t| ≤ F)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ω^2*(x t)^2 ≤ mechanicalEnergy ω β x v 0 + F^2/(4*γ)*t := by
  let y := mechanicalEnergy ω β x v
  let dy (s : ℝ) := -4*γ*(v s)^2+2*force s*v s
  have hy (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt y (dy s) s := by
    obtain ⟨hx,hv⟩ := h s hs
    have hh := ((hv.pow 2).add ((hx.pow 2).const_mul (ω^2))).add
      (((hx.pow 4).const_mul β).div_const 2)
    convert! hh using 1
    norm_num [dy]
    ring
  have hrate (s : ℝ) (hs : s ∈ Icc 0 T) : dy s ≤ 0*y s + F^2/(4*γ) := by
    have hf2 : (force s)^2 ≤ F^2 := by
      apply sq_le_sq.mpr
      simpa only [abs_of_nonneg hF] using hf s hs
    simp only [zero_mul, zero_add, dy]
    apply (le_div_iff₀ (show 0 < 4*γ by positivity)).mpr
    nlinarith only [sq_nonneg (4*γ*v s-force s), hf2]
  have hbound := mo382717_scalar_propagation T hT 0 (F^2/(4*γ)) y dy hy hrate t ht
  have hy' : ω^2*(x t)^2 ≤ y t := by
    dsimp [y,mechanicalEnergy]
    linarith [sq_nonneg (v t), show 0 ≤ β*(x t)^4/2 by positivity]
  exact hy'.trans (by simpa [errorEnvelope, growth, y] using hbound)

private lemma midpoint_stiffness (ω β A x y : ℝ) (hβ : 0 ≤ β) (hA : 0 ≤ A)
    (hx : |x| ≤ A) (hy : |y| ≤ A) :
    |(ω^2+β*(x^2+x*y+y^2))-(ω^2+3*β*A^2/2)| ≤ 3*β*A^2/2 := by
  have hx2 : x^2 ≤ A^2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hA])
  have hy2 : y^2 ≤ A^2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hA])
  have hh0 : 0 ≤ x^2+x*y+y^2 := by nlinarith only [sq_nonneg (x+y), sq_nonneg x, sq_nonneg y]
  have hh1 : x^2+x*y+y^2 ≤ 3*A^2 := by nlinarith only [sq_nonneg (x-y), hx2, hy2]
  rw [abs_le]
  constructor
  · linarith [mul_nonneg hβ hh0]
  · linarith [mul_le_mul_of_nonneg_left hh1 hβ]

private lemma growth_nonneg {l t : ℝ} (ht : 0 ≤ t) : 0 ≤ growth l t := by
  rcases lt_trichotomy l 0 with hl | hl | hl
  · rw [growth, if_neg hl.ne]
    rw [div_eq_mul_inv]
    refine mul_nonneg_of_nonpos_of_nonpos ?_ (inv_nonpos.mpr hl.le)
    rw [sub_nonpos, ← Real.exp_zero, Real.exp_le_exp]
    exact mul_nonpos_of_nonpos_of_nonneg hl.le ht
  · simpa [growth, hl] using ht
  · rw [growth, if_neg hl.ne']
    apply div_nonneg _ hl.le
    rw [sub_nonneg, ← Real.exp_zero, Real.exp_le_exp]
    exact mul_nonneg hl.le ht

lemma mo382717_energy_growth (T : ℝ) (hT : 0 ≤ T) (l r : ℝ) (hr : 0 ≤ r)
    (E dE : ℝ → ℝ) (hE : ∀ t ∈ Icc 0 T, 0 ≤ E t)
    (hde : ∀ t ∈ Icc 0 T, HasDerivAt E (dE t) t)
    (hd : ∀ t ∈ Icc 0 T, dE t ≤ 2*l*E t+2*r*Real.sqrt (E t))
    (t : ℝ) (ht : t ∈ Icc 0 T) : Real.sqrt (E t) ≤ errorEnvelope l r (Real.sqrt (E 0)) t := by
  have hregular (ε : ℝ) (hε : 0 < ε) : Real.sqrt (E t) ≤
      errorEnvelope l (r+|l| *ε) (Real.sqrt (E 0)+ε) t := by
    let y (s : ℝ) := Real.sqrt (E s+ε^2)
    let dy (s : ℝ) := dE s/(2*y s)
    have hypos (s : ℝ) (hs : s ∈ Icc 0 T) : 0 < y s := by
      have hh := hE s hs
      exact Real.sqrt_pos_of_pos (by positivity)
    have hy (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt y (dy s) s := by
      have hh : 0 < E s+ε^2 := by have hs' := hE s hs; positivity
      exact ((hde s hs).add_const (ε^2)).sqrt hh.ne'
    have he (s : ℝ) (hs : s ∈ Icc 0 T) : Real.sqrt (E s) ≤ y s :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have hyb (s : ℝ) (hs : s ∈ Icc 0 T) : dy s ≤ l*y s+(r+|l| *ε) := by
      have hysq : (y s)^2 = E s+ε^2 := Real.sq_sqrt (by have hh := hE s hs; positivity)
      have hεy : ε ≤ y s := by
        calc
          ε = Real.sqrt (ε^2) := (Real.sqrt_sq hε.le).symm
          _ ≤ y s := Real.sqrt_le_sqrt (le_add_of_nonneg_left (hE s hs))
      have hy0 := hypos s hs
      apply (div_le_iff₀ (show 0 < 2*y s by positivity)).mpr
      have ha := mul_le_mul_of_nonneg_right (neg_abs_le l) (sq_nonneg ε)
      have hb := mul_le_mul_of_nonneg_left (he s hs) (show 0 ≤ 2*r by positivity)
      have hc := mul_le_mul_of_nonneg_left hεy (show 0 ≤ 2* |l| *ε by positivity)
      have hid : 2*l*(y s)^2 = 2*l*(E s+ε^2) := congrArg (fun z => 2*l*z) hysq
      nlinarith only [hd s hs, ha, hb, hc, hid]
    have h0 := square_root_le (E 0) ε (hE 0 ⟨le_rfl,hT⟩) hε.le
    have hmain := mo382717_scalar_propagation T hT l (r+|l| *ε) y dy hy hyb t ht
    have hinit := mul_le_mul_of_nonneg_left h0 (Real.exp_nonneg (l*t))
    refine (he t ht).trans (hmain.trans ?_)
    unfold errorEnvelope
    exact add_le_add hinit le_rfl
  apply le_of_forall_pos_le_add
  intro ε hε
  let c := Real.exp (l*t)+|l| *growth l t
  have hc : 0 < c := add_pos_of_pos_of_nonneg (Real.exp_pos _) (mul_nonneg (abs_nonneg _) (growth_nonneg ht.1))
  let δ := ε/c
  have hδ : 0 < δ := div_pos hε hc
  have hδc : δ*c = ε := div_mul_cancel₀ _ hc.ne'
  refine (hregular δ hδ).trans_eq ?_
  unfold errorEnvelope
  dsimp only [c] at hδc
  linear_combination hδc

private lemma duffing_error_derivative (ω γ β c T : ℝ)
    (force residual x v u w : ℝ → ℝ)
    (hx : DuffingOn ω γ β force 0 x v T) (hu : DuffingOn ω γ β force residual u w T)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    let a := ω^2+β*((x t)^2+x t*u t+(u t)^2)
    let e := x t-u t
    let f := v t-w t
    HasDerivAt (errorSquared c x v u w)
      (2*(c^2-a)*e*f-4*γ*f^2-2*f*residual t) t := by
  obtain ⟨hX,hV⟩ := hx t ht
  obtain ⟨hU,hW⟩ := hu t ht
  have hE := (hX.sub hU).const_mul c
  have hF := hV.sub hW
  convert! (hE.pow 2).add (hF.pow 2) using 1
  norm_num
  ring

private lemma certified_response (ω γ β c b ρ T : ℝ) (hc : 0 < c) (hγ : 0 ≤ γ)
    (hb : 0 ≤ b) (hρ : 0 ≤ ρ) (hT : 0 ≤ T) (force residual x v u w : ℝ → ℝ)
    (hx : DuffingOn ω γ β force 0 x v T) (hu : DuffingOn ω γ β force residual u w T)
    (hr : ∀ t ∈ Icc 0 T, |residual t| ≤ ρ)
    (ha : ∀ t ∈ Icc 0 T, |(ω^2+β*((x t)^2+x t*u t+(u t)^2))-c^2| ≤ b) :
    let l := logRate γ b c
    let E := errorSquared c x v u w
    (∀ t ∈ Icc 0 T, Real.sqrt (E t) ≤ errorEnvelope l ρ (Real.sqrt (E 0)) t) ∧
    (∀ t ∈ Icc 0 T, abs (|x t| - |u t|) ≤ errorEnvelope l ρ (Real.sqrt (E 0)) T/c) := by
  let l := logRate γ b c
  let k := b/(2*c)
  let E := errorSquared c x v u w
  let a (t : ℝ) := ω^2+β*((x t)^2+x t*u t+(u t)^2)
  let e (t : ℝ) := x t-u t
  let f (t : ℝ) := v t-w t
  let dE (t : ℝ) := 2*(c^2-a t)*e t*f t-4*γ*(f t)^2-2*f t*residual t
  have hE (t : ℝ) : 0 ≤ E t := by dsimp [E,errorSquared]; positivity
  have hde (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt E (dE t) t :=
    duffing_error_derivative ω γ β c T force residual x v u w hx hu t ht
  obtain ⟨hl,hid⟩ : 0 ≤ l ∧ l*(l+2*γ) = k^2 := rate_data γ b c hγ
  have hk : 0 ≤ k := div_nonneg hb (by positivity)
  have hn (t : ℝ) : |f t| ≤ Real.sqrt (E t) := by
    have hh : (f t)^2 ≤ E t := le_add_of_nonneg_left (sq_nonneg (c*e t))
    rw [← Real.sq_sqrt (hE t)] at hh
    simpa only [abs_of_nonneg (Real.sqrt_nonneg _)] using sq_le_sq.mp hh
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) : dE t ≤ 2*l*E t+2*ρ*Real.sqrt (E t) := by
    have hq := quadratic_bound l γ k (c*e t) (f t) hl hγ hk hid
    have hsl : |c^2-a t| ≤ b := by rw [abs_sub_comm]; exact ha t ht
    have hcros : 2*(c^2-a t)*e t*f t ≤ 2*(l*(c*e t)^2+(l+2*γ)*(f t)^2) := calc
      _ ≤ |2*(c^2-a t)*e t*f t| := le_abs_self _
      _ = 2* |c^2-a t| * |e t*f t| := by simp only [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; ring
      _ ≤ 2*b* |e t*f t| := by gcongr
      _ = 2*(2*k* |(c*e t)*f t|) := by
        simp only [abs_mul, abs_of_pos hc, k]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hq (by norm_num)
    have hres : -2*f t*residual t ≤ 2*ρ*Real.sqrt (E t) := calc
      _ ≤ |-2*f t*residual t| := le_abs_self _
      _ = 2* |residual t| * |f t| := by simp only [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (hr t ht) (by norm_num))
        (hn t) (abs_nonneg _) (by positivity)
    change 2*(c^2-a t)*e t*f t-4*γ*(f t)^2-2*f t*residual t ≤
      2*l*((c*e t)^2+(f t)^2)+2*ρ*Real.sqrt (E t)
    linarith only [hcros, hres]
  have hmain (t : ℝ) (ht : t ∈ Icc 0 T) : Real.sqrt (E t) ≤ errorEnvelope l ρ (Real.sqrt (E 0)) t :=
    mo382717_energy_growth T hT l ρ hρ E dE (fun t _ => hE t) hde hd t ht
  refine ⟨hmain, ?_⟩
  intro t ht
  have he2 : (c*e t)^2 ≤ E t := le_add_of_nonneg_right (sq_nonneg (f t))
  rw [← Real.sq_sqrt (hE t)] at he2
  have heabs : c* |e t| ≤ Real.sqrt (E t) := by
    simpa only [abs_mul, abs_of_pos hc, abs_of_nonneg (Real.sqrt_nonneg _)] using sq_le_sq.mp he2
  have hh := heabs.trans ((hmain t ht).trans (errorEnvelope_monotone hl hρ (Real.sqrt_nonneg _) ht.2))
  refine (abs_abs_sub_abs_le _ _).trans ((le_div_iff₀ hc).mpr ?_)
  change |e t| * c ≤ errorEnvelope l ρ (Real.sqrt (E 0)) T
  exact (mul_comm (|e t|) c).le.trans hh

theorem OMA.solution : type_of% @OMA.S_mo_382717.main := by
  exact ⟨exact_rotor, rotor_to_exact, original_polar, polar_discontinuous, corrected_polar,
    certified_response, midpoint_stiffness, displacement_envelope⟩
