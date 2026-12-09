import Kalman
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.MeasureTheory.Measure.Prod

/-! An independent atomless draw of the gain entries satisfies the lower bound almost surely. -/

namespace KalmanGeneric

open OMA.S_mo_425432 MeasureTheory

/-- Draw independent scalars from μ, appending one new head on each step. -/
noncomputable def draws (μ : Measure ℝ) : (k : ℕ) → Measure (Fin k → ℝ)
  | 0 => Measure.dirac 0
  | k + 1 => ((draws μ k).prod μ).map fun z => Fin.cons z.2 z.1

private theorem measurable_cons (k : ℕ) :
    Measurable (fun z : (Fin k → ℝ) × ℝ => (Fin.cons z.2 z.1 : Fin (k+1) → ℝ)) := by
  apply measurable_pi_lambda
  intro i
  induction i using Fin.cases with
  | zero => exact measurable_snd
  | succ j => exact (measurable_pi_apply j).comp measurable_fst

theorem draws_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ) :
    IsProbabilityMeasure (draws μ k) := by
  induction k with
  | zero => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac _))
  | succ k ih =>
    dsimp only [draws]
    exact Measure.isProbabilityMeasure_map (measurable_cons k).aemeasurable

theorem polynomial_nonzero (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (k : ℕ) (p : MvPolynomial (Fin k) ℝ) (hp : p ≠ 0) :
    ∀ᵐ x ∂draws μ k, MvPolynomial.eval x p ≠ 0 := by
  induction k with
  | zero =>
    filter_upwards with x hx
    apply hp
    apply MvPolynomial.funext
    intro y
    simpa only [Subsingleton.elim y x, map_zero] using hx
  | succ k ih =>
    let Q := MvPolynomial.finSuccEquiv ℝ k p
    have hQ : Q ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.finSuccEquiv ℝ k).injective).mpr hp
    let j := Q.natDegree
    have hq : Q.coeff j ≠ 0 := by simpa [j, Polynomial.coeff_natDegree] using
      Polynomial.leadingCoeff_ne_zero.mpr hQ
    have htail := ih (Q.coeff j) hq
    have hprob := draws_probability μ k
    let B := (fun x : Fin (k+1) → ℝ => MvPolynomial.eval x p ≠ 0)
    have hB : MeasurableSet {x | B x} :=
      ((MvPolynomial.continuous_eval p).isOpen_preimage _ isOpen_ne).measurableSet
    change ∀ᵐ x ∂((draws μ k).prod μ).map _, B x
    rw [ae_map_iff (measurable_cons k).aemeasurable hB]
    apply (Measure.ae_prod_iff_ae_ae ((measurable_cons k) hB)).mpr
    filter_upwards [htail] with x hx
    let q := Polynomial.map (MvPolynomial.eval x) Q
    have hq' : q ≠ 0 := by
      intro hz
      have h := congrArg (fun a : Polynomial ℝ => a.coeff j) hz
      simp [q, Polynomial.coeff_map, hx] at h
    have hzero := (Polynomial.finite_setOfPred_isRoot hq').measure_zero μ
    have hgood : ∀ᵐ t ∂μ, ¬q.IsRoot t := by simpa only [ae_iff, not_not] using hzero
    filter_upwards [hgood] with t ht
    simpa only [B, MvPolynomial.eval_eq_eval_mv_eval', Q, q, Polynomial.IsRoot] using ht

theorem independent_draws (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (k : ℕ) : ∀ᵐ x ∂draws μ k, AlgebraicIndependent ℚ x := by
  have : Countable (MvPolynomial (Fin k) ℚ) := Cardinal.mk_le_aleph0_iff.mp
    ((MvPolynomial.cardinalMk_le_max (σ := Fin k) (R := ℚ)).trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  have h (p : MvPolynomial (Fin k) ℚ) :
      ∀ᵐ x ∂draws μ k, MvPolynomial.aeval x p = 0 → p = 0 := by
    by_cases hp : p = 0
    · exact Filter.Eventually.of_forall (fun _ _ => hp)
    let f := algebraMap ℚ ℝ
    have hg : MvPolynomial.map f p ≠ 0 :=
      (map_ne_zero_iff _ (MvPolynomial.map_injective f f.injective)).mpr hp
    filter_upwards [polynomial_nonzero μ k _ hg] with x hx
    exact fun ha => (hx (by simpa [MvPolynomial.aeval_def, MvPolynomial.eval_map, f] using ha)).elim
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact algebraicIndependent_iff.mpr hx

set_option maxHeartbeats 800000 in
theorem almost_sure_lower (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (n : ℕ) :
    let e := Fintype.equivFin (Fin n × Fin n)
    ∀ᵐ x ∂draws μ (Fintype.card (Fin n × Fin n)),
      ∀ (C : List (Gate n)) (out : Fin n → Wire n),
        computes C out (fun i j => x (e (i,j))) → n*n ≤ 2*C.length := by
  dsimp only
  filter_upwards [independent_draws μ (Fintype.card (Fin n × Fin n))] with x hx
  intro C out hc
  let e := Fintype.equivFin (Fin n × Fin n)
  let M : Mat n := fun i j => x (e (i,j))
  have hM : independentEntries M := hx.comp e e.injective
  exact KalmanCircuit.gate_lower M C out hM hc

end KalmanGeneric

#print axioms KalmanGeneric.polynomial_nonzero
#print axioms KalmanGeneric.independent_draws
#print axioms KalmanGeneric.almost_sure_lower
