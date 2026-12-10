import Mathlib

open MeasureTheory ProbabilityTheory

namespace PearsonSample

private theorem exp_quad_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (t^2/2)) (x*Real.exp (x^2/2)) x := by
  convert (((hasDerivAt_id x).pow 2).div_const 2).exp using 1 <;> simp <;> ring

theorem normal_fourth :
    (∫ x : ℝ, x^4 ∂(gaussianReal 0 1)) = 3 := by
  let E := fun t : ℝ => Real.exp (t^2/2)
  have hd₁ : deriv E = fun t => t * E t := funext fun t => (exp_quad_deriv t).deriv
  have hd₂ : deriv (fun t : ℝ => t * E t) = fun t => (1+t^2)*E t := by
    funext t
    convert ((hasDerivAt_id t).mul (exp_quad_deriv t)).deriv using 1 <;> first | rfl | (dsimp [E]; ring)
  have hd₃ : deriv (fun t : ℝ => (1+t^2)*E t) = fun t => (3*t+t^3)*E t := by
    funext t
    convert (((hasDerivAt_const t (1:ℝ)).add ((hasDerivAt_id t).pow 2)).mul
      (exp_quad_deriv t)).deriv using 1 <;> first | rfl | (dsimp [E]; ring)
  have hd₄ : deriv (fun t : ℝ => (3*t+t^3)*E t) = fun t => (3+6*t^2+t^4)*E t := by
    funext t
    convert ((((hasDerivAt_id t).const_mul 3).add ((hasDerivAt_id t).pow 3)).mul
      (exp_quad_deriv t)).deriv using 1 <;> first | rfl | (dsimp [E]; ring)
  have eq : (∫ x : ℝ, x^4 ∂(gaussianReal 0 1)) =
      iteratedDeriv 4 (mgf (fun x : ℝ => x) (gaussianReal 0 1)) 0 := by
    rw [iteratedDeriv_mgf_zero] <;> simp
  rw [eq,mgf_fun_id_gaussianReal]
  simp only [zero_mul, zero_add, NNReal.coe_one, one_mul]
  change iteratedDeriv 4 E 0 = 3
  have h1 : iteratedDeriv 1 E = fun t => t*E t := by rw [iteratedDeriv_one, hd₁]
  have h2 : iteratedDeriv 2 E = fun t => (1+t^2)*E t := by
    rw [show 2 = 1+1 by rfl, iteratedDeriv_succ, h1, hd₂]
  have h3 : iteratedDeriv 3 E = fun t => (3*t+t^3)*E t := by
    rw [show 3 = 2+1 by rfl, iteratedDeriv_succ, h2, hd₃]
  rw [show 4 = 3+1 by rfl, iteratedDeriv_succ, h3, hd₄]
  norm_num [E]

end PearsonSample
