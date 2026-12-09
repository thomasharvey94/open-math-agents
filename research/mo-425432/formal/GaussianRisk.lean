import Kalman
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Prod

/-! Gaussian regression risk and exact complexity for continuous estimators attaining MMSE. -/

namespace KalmanRisk

open OMA.S_mo_425432 MeasureTheory ProbabilityTheory
open scoped NNReal

variable {n : ℕ}

noncomputable abbrev standard (n : ℕ) : Measure (Vec n) :=
  Measure.pi fun _ : Fin n => gaussianReal 0 1

/-- The independent coordinates of the product are the observation and the residual.
    The hidden state equals M times the observation plus that residual. -/
def loss (M : Mat n) (f : Vec n → Vec n) (z : Vec n × Vec n) : ℝ :=
  ∑ i, (M.mulVec z.1 i + z.2 i - f z.1 i) ^ 2

def excess (M : Mat n) (f : Vec n → Vec n) (y : Vec n) : ℝ :=
  ∑ i, (M.mulVec y i - f y i) ^ 2

noncomputable def risk (M : Mat n) (f : Vec n → Vec n) : ℝ :=
  ∫ z, loss M f z ∂(standard n).prod (standard n)

private theorem shifted (d : ℝ) :
    ∫ z, (z + d) ^ 2 ∂gaussianReal 0 1 = 1 + d ^ 2 := by
  have hZ := memLp_id_gaussianReal' 2 (by norm_num) (μ := 0) (v := 1)
  have h₁ : Integrable (fun z : ℝ => z) (gaussianReal 0 1) := hZ.integrable (by norm_num)
  have h₂ : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) := hZ.integrable_sq
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hv
  have hm : (∫ z, z ^ 2 ∂gaussianReal 0 1) = 1 := by simpa using hv
  have hsum : Integrable (fun z : ℝ => z^2 + (2*d)*z) (gaussianReal 0 1) :=
    h₂.add (h₁.const_mul _)
  have hlin : Integrable (fun z : ℝ => (2*d)*z) (gaussianReal 0 1) := h₁.const_mul _
  simp_rw [show ∀ z : ℝ, (z + d)^2 = z^2 + (2*d)*z + d^2 by intro z; ring]
  rw [integral_add hsum (integrable_const _), integral_add h₂ hlin, integral_const_mul, hm]
  simp

private theorem integral_coordinate (i : Fin n) (d : ℝ) :
    ∫ e : Vec n, (e i + d)^2 ∂standard n = 1 + d^2 := by
  have h := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i
  have he := integral_map (μ := standard n) h.measurable.aemeasurable
    (f := fun z : ℝ => (z+d)^2) (by fun_prop)
  rw [h.map_eq] at he
  exact he.symm.trans (shifted d)

private theorem coordinate_integrable (i : Fin n) (d : ℝ) :
    Integrable (fun e : Vec n => (e i + d)^2) (standard n) := by
  have h := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i
  have hZ := (memLp_id_gaussianReal' 2 (by norm_num) (μ := 0) (v := 1)).comp_measurePreserving h
  exact (hZ.add (memLp_const d)).integrable_sq

theorem conditional_risk (M : Mat n) (f : Vec n → Vec n) (y : Vec n) :
    ∫ e, loss M f (y,e) ∂standard n = n + excess M f y := by
  simp only [loss, excess]
  simp_rw [show ∀ i (e : Vec n), M.mulVec y i + e i - f y i =
      e i + (M.mulVec y i - f y i) by intro i e; ring]
  rw [integral_finsetSum _ (fun i _ => coordinate_integrable i _)]
  simp [integral_coordinate, Finset.sum_add_distrib]

theorem excess_integrable (M : Mat n) (f : Vec n → Vec n)
    (hf : Integrable (loss M f) ((standard n).prod (standard n))) :
    Integrable (excess M f) (standard n) := by
  have hi := hf.integral_prod_left
  simp_rw [conditional_risk] at hi
  simpa [Pi.sub_def] using hi.sub (integrable_const (n : ℝ))

theorem risk_decomposition (M : Mat n) (f : Vec n → Vec n)
    (hf : Integrable (loss M f) ((standard n).prod (standard n))) :
    risk M f = n + ∫ y, excess M f y ∂standard n := by
  rw [risk, integral_prod _ hf]
  simp_rw [conditional_risk]
  rw [integral_add (integrable_const _) (excess_integrable M f hf)]
  simp

theorem minimum_risk (M : Mat n) : risk M M.mulVec = n := by
  unfold risk
  have he : loss M M.mulVec = fun z : Vec n × Vec n => ∑ i, (z.2 i)^2 := by
    funext z; simp [loss]
  rw [he, integral_fun_snd (μ := standard n) (ν := standard n) (fun e => ∑ i, (e i)^2),
    integral_finsetSum _ (fun i _ => by
    simpa using coordinate_integrable (n := n) i 0)]
  simp [show ∀ i : Fin n, (∫ e : Vec n, (e i)^2 ∂standard n) = 1 by
    intro i; simpa using integral_coordinate i 0]

theorem attains_iff (M : Mat n) (f : Vec n → Vec n)
    (hf : Integrable (loss M f) ((standard n).prod (standard n))) :
    risk M f = n ↔ f =ᵐ[standard n] M.mulVec := by
  rw [risk_decomposition M f hf, add_eq_left,
    integral_eq_zero_iff_of_nonneg (f := excess M f) (fun y => Finset.sum_nonneg (fun i _ => sq_nonneg _))
      (excess_integrable M f hf)]
  constructor
  · intro h
    filter_upwards [h] with y hy
    funext i
    have hs : ∑ j, (M.mulVec y j - f y j)^2 = 0 := hy
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (M.mulVec y j - f y j))).mp hs i
      (Finset.mem_univ i)
    nlinarith [sq_nonneg (M.mulVec y i - f y i)]
  · intro h
    filter_upwards [h] with y hy
    simp [excess, hy]

theorem continuous_mmse_lower (M : Mat n) (C : List (Gate n)) (out : Fin n → Wire n)
    (hind : independentEntries M) (f : Vec n → Vec n)
    (heval : ∀ y i, f y i = readWire y (run y C 0) (out i))
    (hcont : Continuous f)
    (hf : Integrable (loss M f) ((standard n).prod (standard n))) (hmmse : risk M f = n) :
    n*n ≤ 2*C.length := by
  have : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0)).isOpenPosMeasure
  have htarget : Continuous M.mulVec := by
    change Continuous (fun y : Vec n => fun i => ∑ j, M i j * y j)
    fun_prop
  have hp := Measure.eq_of_ae_eq ((attains_iff M f hf).mp hmmse) hcont htarget
  apply KalmanCircuit.gate_lower M C out hind
  intro y i
  rw [← heval, hp]

private theorem read_continuous (v : Wire n) (r : Vec n → ℕ → ℝ)
    (hr : ∀ i, Continuous fun y => r y i) : Continuous (fun y => readWire y (r y) v) := by
  cases v with
  | input i => exact continuous_apply i
  | reg i => exact hr i
  | lit _ => exact continuous_const

private theorem registers_continuous (C : List (Gate n)) (hC : ∀ g ∈ C, g.op ≠ .div)
    (r : Vec n → ℕ → ℝ) (hr : ∀ i, Continuous fun y => r y i) :
    ∀ i, Continuous fun y => run y C (r y) i := by
  induction C generalizing r with
  | nil => exact hr
  | cons g gs ih =>
    apply ih (fun a ha => hC a (List.mem_cons_of_mem _ ha))
    intro i
    by_cases hi : i = g.dest
    · subst i
      simp only [Function.update_self]
      have hl := read_continuous g.lhs r hr
      have h := read_continuous g.rhs r hr
      have hop := hC g (List.mem_cons_self ..)
      cases hg : g.op with
      | add => exact hl.add h
      | sub => exact hl.sub h
      | mul => exact hl.mul h
      | div => exact (hop hg).elim
      | relu => exact continuous_const.max hl
    · simpa only [Function.update_of_ne hi] using hr i

/-- Arithmetic/ReLU circuits without division are continuous and thus inherit the lower
    bound even if their only specification is attaining Gaussian mean-square risk n. -/
theorem relu_mmse_lower (M : Mat n) (C : List (Gate n)) (out : Fin n → Wire n)
    (hind : independentEntries M) (hC : ∀ g ∈ C, g.op ≠ .div)
    (hf : Integrable (loss M (fun y i => readWire y (run y C 0) (out i)))
      ((standard n).prod (standard n)))
    (hmmse : risk M (fun y i => readWire y (run y C 0) (out i)) = n) :
    n*n ≤ 2*C.length := by
  apply continuous_mmse_lower M C out hind _ (fun _ _ => rfl) _ hf hmmse
  apply continuous_pi
  intro i
  exact read_continuous (out i) _ (registers_continuous C hC (fun _ => 0) (fun _ => continuous_const))

end KalmanRisk

#print axioms KalmanRisk.risk_decomposition
#print axioms KalmanRisk.minimum_risk
#print axioms KalmanRisk.attains_iff
#print axioms KalmanRisk.continuous_mmse_lower
#print axioms KalmanRisk.relu_mmse_lower
