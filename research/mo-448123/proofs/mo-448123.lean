import OMAStatements.S_mo_448123

namespace ThermalDensity
open MeasureTheory ProbabilityTheory Set OMA.S_mo_448123
open scoped NNReal

private lemma dir (x p q : ℝ) (hx : 0 < x) : direction x p q = p*q/2 := by
  have hi : HasDerivAt (fun t : ℝ => x + t*(p*Real.sqrt x)) (p*Real.sqrt x) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (p*Real.sqrt x)).const_add x)
  have hn : x + (0 : ℝ)*(p*Real.sqrt x) ≠ 0 := by simpa using hx.ne'
  have hh := (hi.sqrt hn).const_mul q
  unfold direction
  rw [hh.deriv]
  simp only [zero_mul,add_zero]
  field_simp [(Real.sqrt_pos.mpr hx).ne']

private lemma correct {n : ℕ} (b dw : Fin n → ℝ) (x h : ℝ) (hx : 0 < x) :
    correction x h b dw = ((drive b dw)^2-h*rate b)/4 := by
  have term (j k : Fin n) : direction x (b j) (b k) * (dw j*dw k - if j=k then h else 0) =
      ((b j*dw j)*(b k*dw k) - (if k=j then h*(b j)^2 else 0))/2 := by
    rw [dir _ _ _ hx]
    by_cases e : k=j
    · subst k; simp only [if_true]; ring
    · simp [e,Ne.symm e]; ring
  have inner (j : Fin n) :
      (∑ k, direction x (b j) (b k) * (dw j*dw k - if j=k then h else 0)) =
        ((b j*dw j)*drive b dw-h*(b j)^2)/2 := by
    simp_rw [term]
    rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum]
    simp [drive]
  unfold correction
  simp_rw [inner]
  rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum]
  unfold drive rate
  ring

private lemma drift {n : ℕ} (b : Fin n → ℝ) (x a : ℝ) (hx : 0 < x) :
    stratonovichDrift x a b = a-rate b/4 := by
  unfold stratonovichDrift rate
  simp_rw [dir _ _ _ hx, ← sq]
  rw [← Finset.sum_div]
  ring

private lemma gaussianDrive {n : ℕ} (b : Fin n → ℝ) (h : ℝ) (hh : 0 < h) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun z => drive b (fun j => Real.sqrt h*z j)) =
      gaussianReal 0 (h*rate b).toNNReal := by
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j => Real.sqrt h*b j)
  let L := innerSL ℝ v
  have hl : (fun z : EuclideanSpace ℝ (Fin n) => drive b (fun j => Real.sqrt h*z j)) = L := by
    funext z
    simp only [drive,L,innerSL_apply_apply,PiLp.inner_apply,Real.inner_apply,v]
    apply Finset.sum_congr rfl
    intro j hj
    change b j*(Real.sqrt h*z j) = Real.sqrt h*b j*z j
    ring
  have hv : ‖L‖^2 = h*rate b := by
    rw [innerSL_apply_norm, EuclideanSpace.real_norm_sq_eq]
    unfold rate
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    change (Real.sqrt h*b j)^2 = h * b j^2
    rw [mul_pow,Real.sq_sqrt hh.le]
  rw [hl,IsGaussian.map_eq_gaussianReal,integral_strongDual_stdGaussian,variance_dual_stdGaussian,hv]

private lemma centered (h q : ℝ) (hh : 0 ≤ h) (hq : 0 ≤ q) :
    (∫ r, (r^2-h*q)/4 ∂gaussianReal 0 (h*q).toNNReal) = 0 ∧
    (∫ r, (r^2-h)/2 ∂gaussianReal 0 (h*q).toNNReal) = h*(q-1)/2 := by
  let v := (h*q).toNNReal
  let P := gaussianReal 0 v
  have hs : (∫ r : ℝ, r^2 ∂P) = h*q := by
    have he := variance_fun_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral measurable_id'.aemeasurable] at he
    simpa [P,v,Real.coe_toNNReal _ (mul_nonneg hh hq)] using he
  have hi : Integrable (fun r : ℝ => r^2) P :=
    (memLp_id_gaussianReal' (μ := 0) (v := v) 2 (by norm_num)).integrable_sq
  have mean (b c : ℝ) : (∫ r : ℝ, (r^2-b)/c ∂P) = (h*q-b)/c := by
    rw [integral_div,integral_sub hi (integrable_const _),hs]
    simp [P]
  exact ⟨(mean _ _).trans (by ring),(mean _ _).trans (by ring)⟩

private lemma negative (x a h q : ℝ) (hx : 0 < x) (hh : 0 < h) (hq : 0 < q) :
    0 < gaussianReal 0 (h*q).toNNReal {r | fullStep x a h q r < 0} ↔ a < q/4 := by
  have completed (r : ℝ) : fullStep x a h q r = (Real.sqrt x+r/2)^2+h*(a-q/4) := by
    unfold fullStep
    nlinarith only [Real.sq_sqrt hx.le]
  constructor
  · contrapose!
    intro ha
    have he : {r | fullStep x a h q r < 0} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro r
      change ¬ fullStep x a h q r < 0
      rw [completed]
      exact not_lt.mpr (add_nonneg (sq_nonneg _) (mul_nonneg hh.le (sub_nonneg.mpr ha)))
    simp [he]
  · intro ha
    have hne : {r | fullStep x a h q r < 0}.Nonempty := by
      refine ⟨-2*Real.sqrt x,?_⟩
      change fullStep x a h q (-2*Real.sqrt x) < 0
      rw [completed,show Real.sqrt x+(-2*Real.sqrt x)/2 = 0 by ring]
      simpa using mul_neg_of_pos_of_neg hh (sub_neg.mpr ha)
    have hop : IsOpen {r | fullStep x a h q r < 0} :=
      isOpen_lt (by unfold fullStep; fun_prop) continuous_const
    have hv : (h*q).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (mul_pos hh hq)).ne'
    exact pos_iff_ne_zero.mpr fun hz =>
      (hop.measure_pos volume hne).ne' (gaussianReal_absolutelyContinuous' 0 hv hz)

end ThermalDensity

open MeasureTheory ProbabilityTheory Set OMA.S_mo_448123 ThermalDensity

theorem OMA.solution : type_of% @OMA.S_mo_448123.main := by
  refine ⟨?_,?_,gaussianDrive,centered,negative,?_,?_⟩
  · intro x p q hx
    exact ⟨dir _ _ _ hx,by rw [dir _ _ _ hx, dir _ _ _ hx,mul_comm]⟩
  · intro n b dw x h a hx
    refine ⟨correct b dw x h hx,drift b x a hx,?_⟩
    rw [correct b dw x h hx]
    nlinarith only [Real.sq_sqrt hx.le]
  · intro n K ρ hsym
    constructor
    · intro h i j hij
      exact mul_right_cancel₀ hij (by simpa only [← hsym i j] using h i j)
    · intro h i j
      by_cases e : K i j = 0
      · simp [← hsym i j,e]
      · rw [← hsym i j,h i j e]
  · intro n m D v hv hD
    constructor
    · intro z
      unfold flux
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro e he
      rw [← Finset.sum_mul,← Finset.sum_mul,hD,zero_mul,zero_mul]
    · intro u w
      apply Finset.sum_congr rfl
      intro e he
      rw [← Finset.sum_mul,← Finset.sum_mul]
      calc
        _ = (Real.sqrt (v e))^2*(∑ i, u i*D i e)*(∑ i, w i*D i e) := by ring
        _ = _ := by rw [Real.sq_sqrt (hv e)]
