import DegreeIrreducible
import Mathlib

open Complex Filter Finset Metric Set MeasureTheory
open scoped Topology Real
noncomputable section
namespace BalancedSeries

def divided (m : ℕ) (s z : ℂ) := ∑ i ∈ range m, z^i*s^(m-1-i)

theorem divided_bound {m : ℕ} {s z : ℂ} (hs : ‖s‖≤1) (hz : ‖z‖≤1) : ‖divided m s z‖ ≤ m := by
  calc
    _ ≤ ∑ i ∈ range m, ‖z^i*s^(m-1-i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range m, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      rw [norm_mul,norm_pow,norm_pow]
      exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hz) (by positivity)
        (pow_le_one₀ (norm_nonneg _) hs)
    _ = _ := by simp

private theorem divided_diag (m : ℕ) (s : ℂ) : divided m s s = m*s^(m-1) := by
  unfold divided
  calc
    _ = ∑ i ∈ range m, s^(m-1) := by
      apply sum_congr rfl
      intro i hi
      rw [←pow_add,show i+(m-1-i)=m-1 by have := mem_range.mp hi; omega]
    _ = _ := by simp

theorem fixed_point (m : ℕ) (t : ℝ) (ht : 0<t) (ht' : 2*t<1) :
    ∃ s : ℝ, 0<s ∧ s<1 ∧ s=t*(1+s^m) := by
  let f (x : ℝ) := x-t*(1+x^m)
  have h0 : f 0 < 0 := by dsimp [f]; nlinarith [mul_nonneg ht.le (pow_nonneg (le_refl (0:ℝ)) m)]
  have h1 : 0 < f 1 := by simp [f]; linarith
  have hcont : ContinuousOn f (Set.Icc 0 1) := by unfold f; fun_prop
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1) hcont (show (0:ℝ) ∈ Icc (f 0) (f 1) from ⟨h0.le,h1.le⟩)
  refine ⟨s,lt_of_le_of_ne hs.1 (fun e => by rw [←e] at he; linarith),
    lt_of_le_of_ne hs.2 (fun e => by rw [e] at he; linarith),?_⟩
  dsimp [f] at he
  linarith

theorem cauchy_value {m : ℕ} {s t : ℂ} (hs : ‖s‖<1) (ht : ‖t‖*m<1)
    (eqs : s=t*(1+s^m)) :
    (∮ z in C(0,1), (z-t*(1+z^m))⁻¹) = 2*Real.pi*I*(1-t*m*s^(m-1))⁻¹ := by
  let f (z : ℂ) := (1-t*divided m s z)⁻¹
  have nonz {z : ℂ} (hz : ‖z‖≤1) : 1-t*divided m s z ≠ 0 := by
    intro he
    have := norm_mul t (divided m s z)
    rw [show t*divided m s z=1 by linear_combination -he,norm_one] at this
    have h := divided_bound (m:=m) hs.le hz
    nlinarith [mul_le_mul_of_nonneg_left h (norm_nonneg t)]
  have diff : DifferentiableOn ℂ f (closedBall 0 1) := by
    intro z hz
    unfold f
    apply DifferentiableWithinAt.inv
    · unfold divided
      fun_prop
    · apply nonz
      simpa using hz
  have cf := diff.circleIntegral_sub_inv_smul (show s ∈ ball (0:ℂ) 1 by simpa using hs)
  calc
    _ = ∮ z in C(0,1), (z-s)⁻¹ • f z := by
      apply circleIntegral.integral_congr (by norm_num)
      intro z hz
      have e := geom_sum₂_mul z s m
      have fac : (z-s)*(1-t*divided m s z)=z-t*(1+z^m) := by
        unfold divided
        linear_combination -t*e - eqs
      change (z-t*(1+z^m))⁻¹=(z-s)⁻¹*(1-t*divided m s z)⁻¹
      rw [←fac,mul_inv_rev,mul_comm]
    _ = _ := by rw [cf]; simp [f,divided_diag,mul_assoc]

def term (m j : ℕ) (t z : ℂ) := z⁻¹ * (t*(1+z^m)/z)^j

theorem geometric_integral {m : ℕ} {t : ℂ} (ht : 2*‖t‖<1) :
    Tendsto (fun N => ∑ j ∈ range N, ∮ z in C(0,1), term m j t z) atTop
    (𝓝 (∮ z in C(0,1), (z-t*(1+z^m))⁻¹)) := by
  have bnd (z : ℂ) (hz : z ∈ sphere (0:ℂ) 1) : ‖t*(1+z^m)/z‖ ≤ 2*‖t‖ := by
    have hn : ‖z‖=1 := by simpa using hz
    rw [norm_div,norm_mul,hn,div_one]
    have h : ‖1+z^m‖≤2 := by have h := norm_add_le (1:ℂ) (z^m); rw [norm_one,norm_pow,hn,one_pow] at h; linarith
    nlinarith [mul_le_mul_of_nonneg_left h (norm_nonneg t)]
  have hsum := tendstoUniformlyOn_tsum_nat
    (f:=fun j z => term m j t z) (summable_geometric_of_lt_one (by positivity : 0≤2*‖t‖) ht)
    (s:=sphere (0:ℂ) 1) (by
      intro j z hz
      have hn : ‖z‖=1 := by simpa using hz
      simp only [term,norm_mul,norm_inv,norm_pow,hn,inv_one,one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (bnd z hz) j)
  have cont (j : ℕ) : ContinuousOn (term m j t) (sphere 0 1) := by
    intro z hz
    have hn : ‖z‖=1 := by simpa using hz
    have hne : z≠0 := by intro he; simp [he] at hn
    unfold term
    fun_prop (disch := assumption)
  have hc := TendstoUniformlyOn.tendsto_circleIntegral_of_continuousOn (by norm_num : (0:ℝ)≤1)
    (Filter.Eventually.of_forall (fun N => continuousOn_finsetSum _ (fun i _ => cont i))) hsum
  have hlim : (∮ z in C(0,1), ∑' j, term m j t z) = ∮ z in C(0,1), (z-t*(1+z^m))⁻¹ := by
    apply circleIntegral.integral_congr (by norm_num)
    intro z hz
    have hn : ‖z‖=1 := by simpa using hz
    have hne : z≠0 := by intro he; simp [he] at hn
    have hlt := lt_of_le_of_lt (bnd z hz) ht
    have he := (hasSum_geometric_of_norm_lt_one hlt).mul_left z⁻¹
    change (∑' j, z⁻¹*(t*(1+z^m)/z)^j) = _
    rw [he.tsum_eq]
    field_simp

  rw [hlim] at hc
  convert hc using 1
  funext N
  exact (circleIntegral.integral_fun_sum (fun j _ => (cont j).circleIntegrable (by norm_num))).symm

def coefficient (m j : ℕ) : ℕ :=
  ∑ k ∈ range (j+1), if m*k=j then j.choose k else 0

theorem coefficient_closed {m : ℕ} (hm : 0 < m) (j : ℕ) :
    coefficient m j=if m ∣ j then j.choose (j/m) else 0 := by
  unfold coefficient
  by_cases h : m ∣ j
  · rw [if_pos h,Finset.sum_eq_single (j/m)]
    · rw [if_pos (Nat.mul_div_cancel' h)]
    · intro b _ hb
      rw [if_neg]
      intro eq
      exact hb (by rw [←eq,Nat.mul_div_cancel_left b hm])
    · have := Nat.div_le_self j m
      simp [show j/m < j+1 by omega]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro k _
    exact if_neg (fun he => h ⟨k,he.symm⟩)

private theorem zpower {k : ℤ} :
    (∮ z in C(0,1), z^k) = if k=(-1) then 2*Real.pi*I else 0 := by
  by_cases h : k=(-1)
  · subst k
    simpa using circleIntegral.integral_sub_center_inv (0:ℂ) (by norm_num : (1:ℝ)≠0)
  · simpa [h] using circleIntegral.integral_sub_zpow_of_ne h (0:ℂ) 0 1

theorem integrate_term (m j : ℕ) (t : ℂ) :
    (∮ z in C(0,1), term m j t z) = (2*Real.pi*I)*(coefficient m j:ℂ)*t^j := by
  let expn (k : ℕ) : ℤ := ((m*k:ℕ):ℤ)-j-1
  let coeff (k : ℕ) := t^j*(j.choose k:ℂ)
  have expand (z : ℂ) (hz : z≠0) : term m j t z=∑ k ∈ range (j+1), coeff k*z^(expn k) := by
    unfold term coeff expn
    rw [div_pow,mul_pow,add_comm (1:ℂ) (z^m),add_pow]
    simp only [one_pow,mul_one,←pow_mul,Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    rw [zpow_sub₀ hz,zpow_sub₀ hz]
    simp only [zpow_natCast, zpow_one]
    field_simp
  calc
    _ = ∮ z in C(0,1), ∑ k ∈ range (j+1), coeff k*z^(expn k) := by
      apply circleIntegral.integral_congr (by norm_num)
      intro z hz
      apply expand
      intro e
      simp [e] at hz
    _ = ∑ k ∈ range (j+1), coeff k*(∮ z in C(0,1), z^(expn k)) := by
      rw [circleIntegral.integral_fun_sum]
      · simp only [circleIntegral.integral_const_mul]
      · intro k _
        apply ContinuousOn.circleIntegrable (by norm_num)
        intro z hz
        have hn : z≠0 := by intro e; simp [e] at hz
        fun_prop (disch := first | exact hn | exact Or.inl hn)
    _ = _ := by
      unfold coefficient
      push_cast
      simp only [Finset.mul_sum,Finset.sum_mul,zpower]
      apply sum_congr rfl
      intro k _
      have eq : expn k=(-1) ↔ m*k=j := by unfold expn; omega
      by_cases a : m*k=j <;> simp [eq,a,coeff]; ring

theorem value {m : ℕ} {s t : ℂ} (hs : ‖s‖ < 1) (ht : 2*‖t‖ < 1) (hm : ‖t‖*m < 1)
    (eqs : s=t*(1+s^m)) :
    HasSum (fun j : ℕ => (coefficient m j:ℂ)*t^j) (1-t*m*s^(m-1))⁻¹ := by
  have lim := geometric_integral (m:=m) ht
  simp only [integrate_term,cauchy_value hs hm eqs,mul_assoc,←Finset.mul_sum] at lim
  let c : ℂ := 2*Real.pi*I
  have hne : c ≠ 0 := by dsimp [c]; exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have ll : Tendsto (fun N => c*(∑ j ∈ range N, (coefficient m j:ℂ)*t^j)) atTop (𝓝 (c*(1-t*m*s^(m-1))⁻¹)) := by simpa only [c,mul_assoc] using lim
  have h := ll.const_mul c⁻¹
  have hsum : Summable (fun j : ℕ => (coefficient m j:ℂ)*t^j) := by
    apply Summable.of_norm_bounded (g:=fun j : ℕ => (2*‖t‖)^j) (summable_geometric_of_lt_one (by positivity) ht)
    intro j
    have hc : coefficient m j ≤ 2^j := by
      unfold coefficient
      rw [←Nat.sum_range_choose]
      apply sum_le_sum
      intro k _
      split_ifs <;> omega
    rw [norm_mul,norm_natCast,norm_pow,mul_pow]
    gcongr
    exact_mod_cast hc
  apply (hasSum_iff_tendsto_nat_of_summable_norm hsum.norm).2
  simpa only [inv_mul_cancel_left₀ hne] using h


/-- The actual absolutely convergent count series at 1/3 has degree m.
The j-th coefficient counts j blocks whose total signed displacement is zero. -/
theorem degree_at_third (m : ℕ) (hm : 2 ≤ m) :
    let t := ((3:ℝ)^(2*(m-1)))⁻¹
    let v := 3*((∑' j : ℕ, (coefficient m j:ℝ)*t^j)-1)
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({v}:Set ℝ)) = m := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
  simp only [Nat.succ_sub_one]
  let q : ℝ := 3^(2*n)
  let t := q⁻¹
  let H := ∑' j : ℕ, (coefficient (n+1) j:ℝ)*t^j
  change Module.finrank ℚ (IntermediateField.adjoin ℚ ({3*(H-1)}:Set ℝ)) = n+1
  have hpos : 0 < q := by dsimp [q]; positivity
  have hbig (j : ℕ) (hj : 0 < j) : j+1 < 3^(2*j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases he : j=0
      · subst j; decide
      · have := ih (by omega)
        rw [Nat.mul_succ,pow_add]; omega
  have hmq : (n:ℝ)+1 < q := by dsimp [q]; exact_mod_cast hbig n (by omega)
  have htwo : (2:ℝ) ≤ n+1 := by exact_mod_cast hm
  have ht : 0 < t := inv_pos.mpr hpos
  have hmt : t*((n:ℝ)+1) < 1 := by
    dsimp [t]; rw [inv_mul_lt_iff₀ hpos]; linarith
  have htt : 2*t < 1 := by nlinarith [mul_le_mul_of_nonneg_right htwo ht.le]
  obtain ⟨s,hs,hs1,es⟩ := fixed_point (n+1) t ht htt
  have hs' : ‖(s:ℂ)‖ < 1 := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  have ht' : 2*‖(t:ℂ)‖ < 1 := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] using htt
  have hmt' : ‖(t:ℂ)‖*((n+1:ℕ):ℝ) < 1 := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] using hmt
  have hser := value (m:=n+1) hs' ht' hmt' (by exact_mod_cast es)
  have hreal : HasSum (fun j : ℕ => (coefficient (n+1) j:ℝ)*t^j) (1-t*(n+1)*s^n)⁻¹ := by
    apply (RCLike.hasSum_ofReal (𝕜:=ℂ)).mp
    simpa using hser
  have hev : H=(1-t*(n+1)*s^n)⁻¹ := hreal.tsum_eq
  have eq : q*s=1+s^(n+1) := by
    dsimp [t] at es
    calc
      q*s = q*(q⁻¹*(1+s^(n+1))) := congrArg (q*·) es
      _ = _ := by field_simp
  have ei : s⁻¹=q-s^n := by
    rw [inv_eq_one_div,div_eq_iff hs.ne']
    rw [pow_succ] at eq
    nlinarith
  have hz : 1-t*(n+1)*s^n ≠ 0 := by
    have hpow : s^n ≤ 1 := pow_le_one₀ hs.le hs1.le
    have := mul_le_mul_of_nonneg_left hpow (show 0≤t*(n+1) by positivity)
    linarith
  apply SignedPathDegree.signed_path_value_degree (n+1) hm s⁻¹
  · simp only [Nat.succ_sub_one]
    change (s⁻¹)^(n+1)-q*(s⁻¹)^n+1=0
    rw [pow_succ]
    have eprod : (s⁻¹)^n*s^n=1 := by rw [←mul_pow,inv_mul_cancel₀ hs.ne',one_pow]
    linear_combination (s⁻¹)^n*ei - eprod
  · simp only [Nat.succ_sub_one,Nat.cast_add,Nat.cast_one]
    change (3*(H-1)+3)*(((n:ℝ)+1)*s⁻¹-n*q)=3*q
    rw [hev,ei]
    have etq : t*q=1 := inv_mul_cancel₀ hpos.ne'
    have he : ((n:ℝ)+1)*(q-s^n)-n*q=q*(1-t*(n+1)*s^n) := by
      linear_combination ((n:ℝ)+1)*s^n*etq
    rw [he]
    have hcan := inv_mul_cancel₀ hz
    linear_combination 3*q*hcan

#print axioms degree_at_third


end BalancedSeries
end
