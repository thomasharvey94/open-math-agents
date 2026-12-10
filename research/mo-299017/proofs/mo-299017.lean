import OMAStatements.S_mo_299017
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

namespace MeasurementDesign
open OMA.S_mo_299017 MeasureTheory ProbabilityTheory
open scoped ENNReal

private theorem null_direction {m n : ℕ} (h : m < n) (A : Sensor m n) :
    ∃ u : E n, ‖u‖ = 1 ∧ A u = 0 := by
  have hk : LinearMap.ker A ≠ ⊥ := by
    intro he
    have hdim := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp he)
    simp [E] at hdim
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀]
    exact norm_ne_zero_iff.mpr hx0
  · simp [map_smul, LinearMap.mem_ker.mp hx]

private theorem kernel_bound {m n : ℕ} (ν : Measure (E m)) [IsProbabilityMeasure ν]
    (A : Sensor m n) (u : E n) (hu : ‖u‖ = 1) (hz : A u = 0)
    (f : E m → E n) (hf : Measurable f) : 1 ≤ worst ν A f := by
  have hp : (2 : ℝ≥0∞) ≤ risk ν A f u + risk ν A f (-u) := by
    simp only [risk, hz, map_neg, neg_zero, zero_add, sub_neg_eq_add]
    rw [← lintegral_add_left (by fun_prop)]
    calc
      (2 : ℝ≥0∞) = ∫⁻ _ : E m, (2 : ℝ≥0∞) ∂ν := by simp
      _ ≤ _ := lintegral_mono fun z => by
        rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
        calc (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
             _ ≤ _ := ?_
        apply ENNReal.ofReal_le_ofReal
        have hh := parallelogram_law_with_norm ℝ (f z) u
        rw [hu] at hh
        nlinarith [sq_nonneg ‖f z‖]
  have hplus := le_iSup (fun x : {x : E n // ‖x‖ ≤ 1} => risk ν A f x.val) ⟨u, hu.le⟩
  have hminus := le_iSup (fun x : {x : E n // ‖x‖ ≤ 1} => risk ν A f x.val)
    ⟨-u, by simpa using hu.le⟩
  by_contra! hc
  have h₁ : risk ν A f u < 1 := lt_of_le_of_lt hplus hc
  have h₂ : risk ν A f (-u) < 1 := lt_of_le_of_lt hminus hc
  have hh := ENNReal.add_lt_add h₁ h₂
  norm_num at hh
  exact (not_lt_of_ge hp) hh

theorem underdetermined {m n : ℕ} (h : m < n) (ν : Measure (E m))
    [IsProbabilityMeasure ν] (A : Sensor m n) :
    worst ν A (fun _ => 0) = 1 ∧ ∀ f : E m → E n, Measurable f → 1 ≤ worst ν A f := by
  obtain ⟨u, hu, hz⟩ := null_direction h A
  have hl := kernel_bound ν A u hu hz
  refine ⟨le_antisymm ?_ (hl _ measurable_const), hl⟩
  apply iSup_le
  intro x
  simp only [risk, zero_sub, norm_neg, lintegral_const, measure_univ, mul_one]
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [x.property, norm_nonneg x.val, sq_nonneg (1-‖x.val‖),
    mul_self_le_mul_self (norm_nonneg x.val) x.property]

end MeasurementDesign

open OMA.S_mo_299017 MeasureTheory ProbabilityTheory

private theorem no_resolution : ∀ (m n : ℕ), m < n → minimax m n = 1 ∧ ∀ (ν : Measure (E m)) [IsProbabilityMeasure ν] (A : Sensor m n), worst ν A (fun _ => 0) = 1 ∧ ∀ f : E m → E n, Measurable f → 1 ≤ worst ν A f := by
  intro m n h
  have hd := @MeasurementDesign.underdetermined m n h
  refine ⟨le_antisymm ?_ ?_, hd⟩
  · let A : {A : Sensor m n // allowed A} := ⟨0, by simp [allowed]⟩
    let f : {f : E m → E n // Measurable f} := ⟨fun _ => 0, measurable_const⟩
    exact (iInf_le_of_le A <| iInf_le_of_le f <| (hd _ A.val).1.le)
  · apply le_iInf
    intro A
    apply le_iInf
    intro f
    exact (hd _ A.val).2 f.val f.property
namespace MeasurementLinear
open scoped BigOperators Matrix

variable {m n : ℕ}
abbrev Rows (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

/-- White-noise squared risk for a linear reconstruction at one fixed signal. -/
def linearRisk (A : Rows m n) (B : Rows n m) (x : Fin n → ℝ) : ℝ :=
  (∑ j, ((B * A).mulVec x j - x j)^2) + ∑ j, ∑ i, (B j i)^2

theorem basis_lower (hn : 0 < n) (A : Rows m n) (B : Rows n m)
    (hbudget : ∑ j, ∑ i, (A i j)^2 ≤ (m:ℝ))
    (R : ℝ) (hR : ∀ j : Fin n, linearRisk A B (Pi.single j 1) ≤ R) :
    (n:ℝ)^2 / ((m:ℝ)+(n:ℝ)^2) ≤ R := by
  classical
  let N : ℝ := n
  let M : ℝ := m
  let u := N^2/(M+N^2)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hn
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hden : 0 < M+N^2 := by positivity
  let v (j : Fin n) : ℝ := ∑ i, B j i * A i j
  let c (j : Fin n) : ℝ := ∑ i, (B j i)^2
  let a (j : Fin n) : ℝ := ∑ i, (A i j)^2
  have hcoord (j : Fin n) : (1-v j)^2 + ∑ k, c k ≤ R := by
    apply le_trans _ (hR j)
    dsimp [linearRisk, c]
    apply add_le_add_left
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun k : Fin n => ((B*A).mulVec (Pi.single j 1) k - (Pi.single j 1 : Fin n → ℝ) k)^2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    simpa [Matrix.mulVec_single_one, Matrix.mul_apply, v, sub_sq_comm] using h
  have hsq (j : Fin n) :
      2*u*v j ≤ N*c j + (u^2/N)*a j := by
    have one (i : Fin m) : 2*u*(B j i * A i j) ≤
        N*(B j i)^2 + u^2/N*(A i j)^2 := by
      have hz := sq_nonneg (N*B j i-u*A i j)
      field_simp [ne_of_gt hN]
      nlinarith
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => one i)
    simpa only [v, c, a, Finset.sum_add_distrib, ← Finset.mul_sum] using hh
  have each (j : Fin n) : 2*u-u^2 ≤ (1-v j)^2 + N*c j + (u^2/N)*a j := by
    nlinarith [hsq j, sq_nonneg (1-v j-u)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  have hr := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcoord i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hs hr
  change ∑ j, a j ≤ M at hbudget
  have had := mul_le_mul_of_nonneg_left hbudget (show 0 ≤ u^2/N by positivity)
  change N*(2*u-u^2) ≤ _ at hs
  change _ ≤ N*R at hr
  have key : N*(2*u-u^2) ≤ N*R+(u^2/N)*M := by
    dsimp [N] at *; linarith
  change u ≤ R
  have identity : N*(2*u-u^2) = N*u+(u^2/N)*M := by
    dsimp [u]
    field_simp [ne_of_gt hN, ne_of_gt hden]
    ring
  rw [identity] at key
  exact (mul_le_mul_iff_right₀ hN).mp (le_of_add_le_add_right key)

theorem tight_upper (hn : 0 < n) (A : Rows m n)
    (ht : Aᵀ * A = ((m:ℝ)/(n:ℝ)) • (1 : Rows n n))
    (x : Fin n → ℝ) (hx : ∑ j, (x j)^2 ≤ 1) :
    linearRisk A (((n:ℝ)/((m:ℝ)+(n:ℝ)^2)) • Aᵀ) x ≤
      (n:ℝ)^2 / ((m:ℝ)+(n:ℝ)^2) := by
  classical
  let N : ℝ := n
  let M : ℝ := m
  let b := N/(M+N^2)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hn
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hden : 0 < M+N^2 := by positivity
  have diag (j : Fin n) : ∑ i, (A i j)^2 = M/N := by
    have hh := congrArg (fun C : Rows n n => C j j) ht
    simpa [Matrix.mul_apply, Matrix.transpose_apply, pow_two, N, M] using hh
  have bias (j : Fin n) :
      (((b • Aᵀ) * A).mulVec x j - x j)^2 = (b*(M/N)-1)^2 * (x j)^2 := by
    rw [Matrix.smul_mul, ht]
    simp [Matrix.smul_mulVec, N, M]
    ring
  have noise (j : Fin n) : ∑ i, ((b • Aᵀ) j i)^2 = b^2 * (M/N) := by
    simp only [Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, mul_pow,
      ← Finset.mul_sum, diag]
  change linearRisk A (b • Aᵀ) x ≤ N^2/(M+N^2)
  simp only [linearRisk, bias, noise, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  change _ + b^2*(N*(M/N)) ≤ _
  have hb := mul_le_mul_of_nonneg_left hx (sq_nonneg (b*(M/N)-1))
  calc
    _ ≤ (b*(M/N)-1)^2 + b^2*(N*(M/N)) := by linarith
    _ = N^2/(M+N^2) := by
      dsimp [b]
      field_simp [ne_of_gt hN, ne_of_gt hden]
      ring

end MeasurementLinear

namespace MeasurementLinear
open MeasureTheory ProbabilityTheory
open scoped Matrix

abbrev Vec (d : ℕ) := Fin d → ℝ
noncomputable abbrev standard (d : ℕ) : Measure (Vec d) :=
  Measure.pi fun _ : Fin d => gaussianReal 0 1

variable {n m : ℕ}
private theorem coordLp (i : Fin n) : MemLp (fun y : Vec n => y i) 2 (standard n) :=
  (memLp_id_gaussianReal' 2 (by norm_num) (μ := 0) (v := 1)).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i)

private theorem mean (i : Fin n) : (∫ y : Vec n, y i ∂standard n) = 0 := by
  have h := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i
  have he := integral_map (μ := standard n) h.measurable.aemeasurable (f := id) (by fun_prop)
  simpa [h.map_eq] using he.symm

private theorem second (i j : Fin n) : (∫ y : Vec n, y i * y j ∂standard n) =
    if i = j then 1 else 0 := by
  by_cases heq : i = j
  · subst j
    have h := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i
    have he := integral_map (μ := standard n) h.measurable.aemeasurable
      (f := fun t : ℝ => t^2) (by fun_prop)
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at hv
    have hnorm : (∫ t, t^2 ∂gaussianReal 0 1) = 1 := by simpa using hv
    rw [h.map_eq] at he
    simpa [pow_two] using he.symm.trans hnorm
  · have hi : iIndepFun (fun i (y : Vec n) => y i) (standard n) :=
      iIndepFun_pi (X := fun _ : Fin n => id) (fun _ => aemeasurable_id)
    rw [(hi.indepFun heq).integral_fun_mul_eq_mul_integral
      (coordLp i).aestronglyMeasurable (coordLp j).aestronglyMeasurable,
      mean, if_neg heq, zero_mul]

private theorem rowLp (a : Vec n) : MemLp (fun y : Vec n => dotProduct a y) 2 (standard n) :=
  memLp_finsetSum _ fun i _ => (coordLp i).const_mul (a i)

private theorem row_second (a : Vec n) :
    (∫ y : Vec n, (dotProduct a y)^2 ∂standard n) = ∑ i, (a i)^2 := by
  let term (i j : Fin n) (y : Vec n) := (a i * a j) * (y i * y j)
  have hterm (i j : Fin n) : Integrable (term i j) (standard n) :=
    ((coordLp i).integrable_mul (coordLp j)).const_mul (a i * a j)
  have expand (y : Vec n) : (dotProduct a y)^2 = ∑ i, ∑ j, term i j y := by
    simp only [dotProduct, pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    dsimp [term]; ring
  simp_rw [expand]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hterm i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hterm _ j)]
  simp [term, integral_const_mul, second, mul_ite, pow_two]

private theorem row_mean (a : Vec n) : (∫ y, dotProduct a y ∂standard n) = 0 := by
  unfold dotProduct
  rw [integral_finsetSum _ (fun i _ =>
    ((coordLp i).integrable (by norm_num)).const_mul (a i))]
  simp [integral_const_mul, mean]

private theorem row_shifted (a : Vec n) (d : ℝ) :
    (∫ y, (d+dotProduct a y)^2 ∂standard n) = d^2 + ∑ i, (a i)^2 := by
  have h := rowLp a
  have hi := h.integrable (by norm_num)
  have hlin : Integrable (fun y : Vec n => (2*d)*dotProduct a y) (standard n) :=
    hi.const_mul _
  have hsum : Integrable (fun y : Vec n => d^2+(2*d)*dotProduct a y) (standard n) :=
    (integrable_const (d^2)).add hlin
  simp_rw [show ∀ z : ℝ, (d+z)^2 = (d^2+(2*d)*z)+z^2 by intro z; ring]
  rw [integral_add hsum h.integrable_sq, integral_add (integrable_const (d^2)) hlin,
    integral_const_mul, row_mean, row_second]
  simp

theorem gaussian_linearRisk (A : Rows m n) (B : Rows n m) (x : Vec n) :
    (∫ e, ∑ j, (B.mulVec (A.mulVec x + e) j - x j)^2 ∂standard m) =
    linearRisk A B x := by
  let d (j : Fin n) := (B*A).mulVec x j - x j
  have he (e : Vec m) (j : Fin n) :
      B.mulVec (A.mulVec x + e) j - x j = d j + dotProduct (B j) e := by
    rw [Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_mulVec]
    change _ + dotProduct (B j) e - _ = _ - _ + _
    ring
  simp_rw [he]
  have hInt (j : Fin n) : Integrable (fun e : Vec m => (d j + dotProduct (B j) e)^2)
      (standard m) := ((memLp_const (d j)).add (rowLp (B j))).integrable_sq
  rw [integral_finsetSum Finset.univ (fun j _ => hInt j)]
  simp_rw [row_shifted]
  simp [linearRisk, d, Finset.sum_add_distrib]

end MeasurementLinear

open scoped Matrix

private theorem repeat_frame (r n : ℕ) (hn : 0<n) :
    rowBudget (repeats r n) ∧ tight (repeats r n) := by
  classical
  constructor
  · intro i
    simp [repeats]
  · unfold tight
    ext j k
    classical
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp]
    simp only [Matrix.transpose_apply, repeats, Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    by_cases he : j=k
    · subst k
      simp [Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, ne_of_gt (Nat.cast_pos.mpr hn : (0:ℝ)<n)]
    · simp [he, Ne.symm he, Matrix.smul_apply, smul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_mo_299017.main := by
  refine ⟨no_resolution, ?_, repeat_frame⟩
  intro m n hn A hA
  have hbudget : ∑ j, ∑ i, (A i j)^2 ≤ (m:ℝ) := by
    rw [Finset.sum_comm]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hA i)
  constructor
  · intro B R hR
    apply MeasurementLinear.basis_lower hn A B hbudget R
    intro j
    have he : (∑ k, ((Pi.single j 1 : Fin n → ℝ) k)^2) ≤ 1 := by
      classical
      simp [Pi.single_apply]
    exact (MeasurementLinear.gaussian_linearRisk A B (Pi.single j 1)).symm.le.trans (hR _ he)
  · intro ht x hx
    exact (MeasurementLinear.gaussian_linearRisk A _ x).le.trans
      (MeasurementLinear.tight_upper hn A ht x hx)

