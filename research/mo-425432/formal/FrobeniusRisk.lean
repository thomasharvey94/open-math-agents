import GaussianRisk
import Mathlib.Probability.Independence.Integration

/-! One-step cost of replacing a gain, for whitened and general factored innovations. -/

namespace KalmanFrobenius

open OMA.S_mo_425432 KalmanRisk MeasureTheory ProbabilityTheory
open scoped Matrix

variable {n : ℕ}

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

theorem linear_energy (D : Mat n) :
    (∫ y : Vec n, ∑ i, (D.mulVec y i)^2 ∂standard n) = ∑ i, ∑ j, (D i j)^2 := by
  change (∫ y : Vec n, ∑ i, (dotProduct (D i) y)^2 ∂standard n) = _
  rw [integral_finsetSum Finset.univ (fun (i : Fin n) _ => (rowLp (D i)).integrable_sq)]
  exact Finset.sum_congr rfl (fun i _ => row_second _)

private theorem linear_loss_integrable (M A : Mat n) :
    Integrable (loss M A.mulVec) ((standard n).prod (standard n)) := by
  apply integrable_finsetSum
  intro i _
  have hm := (rowLp (M i)).comp_measurePreserving
    (measurePreserving_fst (μ := standard n) (ν := standard n))
  have ha := (rowLp (A i)).comp_measurePreserving
    (measurePreserving_fst (μ := standard n) (ν := standard n))
  have hz := (coordLp i).comp_measurePreserving
    (measurePreserving_snd (μ := standard n) (ν := standard n))
  exact ((hm.add hz).sub ha).integrable_sq

theorem one_step (M A : Mat n) :
    risk M A.mulVec = n + ∑ i, ∑ j, (M i j - A i j)^2 := by
  rw [risk_decomposition M A.mulVec (linear_loss_integrable M A)]
  have hpoint (y : Vec n) : excess M A.mulVec y = ∑ i, ((M-A).mulVec y i)^2 := by
    simp [excess, Matrix.sub_mulVec]
  simp_rw [hpoint]
  rw [linear_energy]
  rfl

/-- If the innovation equals L times a white standard-normal vector, its covariance
    is LLᵀ and the excess risk is the squared Frobenius norm of (M−A)L. -/
theorem weighted_one_step (M A L : Mat n) :
    risk (M * L) (A * L).mulVec = n + ∑ i, ∑ j, (((M-A)*L) i j)^2 := by
  simpa [sub_mul] using one_step (M*L) (A*L)

end KalmanFrobenius

#print axioms KalmanFrobenius.one_step
#print axioms KalmanFrobenius.weighted_one_step
