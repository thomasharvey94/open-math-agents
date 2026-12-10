import ExpEnvelope
import GaussianBound
import RowChernoff

open MeasureTheory ProbabilityTheory OMA.S_mo_215710
open scoped BigOperators

namespace PearsonSample

/-- A uniform local MGF bound for a centered product of any two coordinates
with standard Gaussian marginals. Their copula is arbitrary. -/
theorem gaussian_product_mgf {n : ℕ} (P : Measure (Row n)) [IsProbabilityMeasure P]
    (hmarg : gaussianMarginals n P) (i j : Fin n) {s : ℝ} (hs : |s| ≤ 1/64) :
    let Y := fun x : Row n => x i*x j - popCorr P i j
    Integrable (fun x => Real.exp (s * Y x)) P ∧ mgf Y P s ≤ Real.exp (16*s^2) := by
  classical
  let ρ := popCorr P i j
  let Y := fun x : Row n => x i*x j - ρ
  let g (k : Fin n) (x : Row n) := Real.exp (3*(x k)^2/8)
  let upper (x : Row n) := 1 + s * Y x + 4*s^2*(g i x + g j x)
  obtain ⟨_,_,hr,_,hp,_,_⟩ := normal_row_facts P hmarg
  have mp (k : Fin n) : MeasurePreserving (fun x : Row n => x k) P (gaussianReal 0 1) :=
    ⟨by fun_prop, hmarg k⟩
  have hg (k) : Integrable (g k) P :=
    (mp k).integrable_comp_of_integrable integrable_normal_square_exponential
  have hgint (k) : (∫ x, g k x ∂P) = 2 := by
    rw [← normal_square_exponential, ← (mp k).map_eq, integral_map (mp k).measurable.aemeasurable
      (by fun_prop)]
  have hy : Integrable Y P := ((hp i j).integrable (by norm_num)).sub (integrable_const ρ)
  have hcenter : (∫ x, Y x ∂P) = 0 := by
    rw [show (∫ x,Y x ∂P) = _ from integral_sub ((hp i j).integrable (by norm_num))
        (integrable_const ρ)]
    simp [ρ,popCorr]
  have hu : Integrable upper P := ((integrable_const 1).add (hy.const_mul s)).add
    (((hg i).add (hg j)).const_mul (4*s^2))
  have hle (x) : Real.exp (s*Y x) ≤ upper x := centered_product_envelope (hr i j) hs
  have hInt : Integrable (fun x => Real.exp (s*Y x)) P := by
    apply hu.mono' (by dsimp [Y]; fun_prop)
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hle x
  refine ⟨hInt, ?_⟩
  change (∫ x, Real.exp (s*Y x) ∂P) ≤ Real.exp (16*s^2)
  have hupper : (∫ x, upper x ∂P) = 1+16*s^2 := by
    dsimp only [upper]
    rw [integral_add (f := fun x => 1+s*Y x) (g := fun x => 4*s^2*(g i x+g j x))
        ((integrable_const 1).add (hy.const_mul s)) (((hg i).add (hg j)).const_mul _),
      integral_add (integrable_const 1) (hy.const_mul _), integral_const_mul, integral_const_mul,
      integral_add (hg i) (hg j), hgint, hgint, hcenter]
    simp; ring
  apply (integral_mono hInt hu hle).trans
  rw [hupper, add_comm]
  exact Real.add_one_le_exp _

private theorem power_exps {T : ℕ} {u v : ℝ} :
    Real.exp u * (Real.exp v)^T = Real.exp (u+T*v) := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]

theorem gaussian_raw_tail {n T : ℕ} (hT : 0 < T) (P : Measure (Row n))
    [IsProbabilityMeasure P] (hmarg : gaussianMarginals n P) (i j : Fin n)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2) :
    (Measure.pi fun _ : Fin T => P).real {x | a ≤ |raw x i j - popCorr P i j|} ≤
    2 * Real.exp (-(T : ℝ)*a^2/64) := by
  classical
  let ρ := popCorr P i j
  let Y := fun z : Row n => z i*z j - ρ
  let s := a/32
  have hs : |s| ≤ 1/64 := by dsimp [s]; rw [abs_of_pos (by positivity)]; linarith
  have ht : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have hp := gaussian_product_mgf P hmarg i j hs
  have hn := gaussian_product_mgf P hmarg i j (show |-s| ≤ 1/64 by simpa using hs)
  have hb := iid_row_chernoff P Y (by dsimp [Y]; fun_prop) hT (a := a) (show 0 ≤ s by
    dsimp [s]; positivity) hp.1 hn.1
  have he (x : Table n T) : (∑ k, Y (x k))/T = raw x i j - ρ := by
    simp [Y,raw,Finset.sum_sub_distrib]
    field_simp
  simp only [he] at hb
  apply hb.trans
  have hpn : mgf Y P s ^ T ≤ Real.exp (16*s^2)^T :=
    pow_le_pow_left₀ mgf_nonneg hp.2 T
  have hnn : mgf Y P (-s) ^ T ≤ Real.exp (16*s^2)^T :=
    pow_le_pow_left₀ mgf_nonneg (by simpa [neg_sq] using hn.2) T
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hpn hnn) (Real.exp_nonneg _)
    _ = 2 * Real.exp (-(T : ℝ)*a^2/64) := by
      rw [mul_add,power_exps]
      dsimp [s]
      rw [show -(a/32)*(T*a)+T*(16*(a/32)^2) = -(T:ℝ)*a^2/64 by ring]
      ring

theorem gaussian_mean_tail {n T : ℕ} (hT : 0 < T) (P : Measure (Row n))
    [IsProbabilityMeasure P] (hmarg : gaussianMarginals n P) (i : Fin n)
    {b : ℝ} (hb : 0 ≤ b) :
    (Measure.pi fun _ : Fin T => P).real {x | b ≤ |empiricalMean x i|} ≤
    2 * Real.exp (-(T : ℝ)*b^2/2) := by
  let F := fun x : Row n => x i
  have mp : MeasurePreserving F P (gaussianReal 0 1) := ⟨by dsimp [F]; fun_prop,hmarg i⟩
  have hint (u : ℝ) : Integrable (fun x => Real.exp (u*F x)) P :=
    mp.integrable_comp_of_integrable (integrable_exp_mul_gaussianReal u)
  have hh := iid_row_chernoff P F mp.measurable hT (a := b) hb (hint _) (hint _)
  apply hh.trans
  rw [mgf_gaussianReal mp.map_eq, mgf_gaussianReal mp.map_eq]
  simp only [zero_mul, zero_add, NNReal.coe_one, one_mul, neg_sq, mul_add, power_exps]
  rw [show -b*(T*b)+(T:ℝ)*(b^2/2) = -(T:ℝ)*b^2/2 by ring]
  exact le_of_eq (by ring)

end PearsonSample
