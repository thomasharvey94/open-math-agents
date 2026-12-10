import OMAStatements.S_mo_215710

/-! Every pair of coordinates of an arbitrary multivariate Gaussian has a
joint Gaussian law in two dimensions. Passing to each pair and counting
the distinct pairs reduces the full problem to the rank-two inequality
and the concentration estimate for rows with Gaussian marginals. -/

open OMA.S_mo_215710 MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace OMA.R_mo_215710_R1

theorem pair_count (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, (if i < j then 1 else 0 : ℝ)) = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ (n := n) (f := fun j => if _ < j then (1 : ℝ) else 0)]
    simpa [Nat.choose_succ_succ, add_comm] using congrArg (fun s : ℝ => n+s) ih

theorem select_normal {n m : ℕ} (g : Fin m → Fin n) (R : Matrix (Fin n) (Fin n) ℝ)
    (hR : R.PosSemidef) :
    MeasurePreserving (fun x : Row n => WithLp.toLp 2 (fun i => x (g i)))
      (multivariateGaussian 0 R) (multivariateGaussian 0 (R.submatrix g g)) := by
  let L : Row n →L[ℝ] Row m := {
    toFun := fun x => WithLp.toLp 2 (fun i => x (g i))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  change MeasurePreserving L _ _
  refine ⟨L.continuous.measurable, ?_⟩
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    rw [ContinuousLinearMap.integral_id_map, integral_id_multivariateGaussian, map_zero]
    exact IsGaussian.integrable_id
  rw [← ContinuousLinearMap.toBilinForm_inj]
  refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin m) ℝ).toBasis fun i j => ?_
  rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
    covarianceBilin_apply_eq_cov, covariance_map]
  · have inner_sel (k : Fin m) : (fun u => inner ℝ ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis k) u) ∘ L =
        fun u => u (g k) := by ext; simp [PiLp.inner_apply]; rfl
    simp_rw [inner_sel, covariance_eval_multivariateGaussian hR,
      covarianceBilin_multivariateGaussian (hR.submatrix _)]
    simp
  any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
  · fun_prop
  · exact IsGaussian.memLp_two_id

theorem one_pair {n T : ℕ} (rankTwo : rankTwoBound) (hT : 3 ≤ T)
    (R : Matrix (Fin n) (Fin n) ℝ) (hR : R.PosSemidef) (diag : ∀ i, R i i = 1)
    (t : ℝ) (ht : 0 < t) (ht' : t < 2) (i j : Fin n) :
    (Measure.pi (fun _ : Fin T => multivariateGaussian 0 R)).real
      {x : Table n T | t ≤ |pearson x i j - R i j|} ≤
      ((1 - t^2 / 4) / (1 + t^2 / 4)) ^ (T - 2) := by
  let g : Fin 2 → Fin n := ![i,j]
  let S := R.submatrix g g
  let f (x : Row n) : Row 2 := WithLp.toLp 2 (fun k => x (g k))
  let F (x : Table n T) : Table 2 T := fun k => f (x k)
  let Q := Measure.pi (fun _ : Fin T => multivariateGaussian 0 R)
  let Q' := Measure.pi (fun _ : Fin T => multivariateGaussian 0 S)
  have mp : MeasurePreserving f (multivariateGaussian 0 R) (multivariateGaussian 0 S) :=
    select_normal g R hR
  have mp' : MeasurePreserving F Q Q' := by
    refine ⟨measurable_pi_lambda _ (fun k => mp.measurable.comp (measurable_pi_apply k)), ?_⟩
    change (Measure.pi _).map (fun x k => f (x k)) = _
    rw [Measure.pi_map_pi (fun _ => mp.measurable.aemeasurable)]
    simp [Q',mp.map_eq]
  let A : Set (Table 2 T) := {x | t ≤ |pearson x 0 1 - S 0 1|}
  have meas_A : MeasurableSet A := by
    apply measurableSet_le measurable_const
    dsimp [pearson,crossSum,empiricalMean]
    fun_prop
  have pre : {x : Table n T | t ≤ |pearson x i j - R i j|} = F ⁻¹' A := by
    rfl
  have subset : A ⊆ bad S t := fun _ hx => ⟨0,1,by decide,hx⟩
  rw [pre]
  change Q.real (F ⁻¹' A) ≤ _
  rw [Measure.real,mp'.measure_preimage meas_A.nullMeasurableSet]
  change Q'.real A ≤ _
  have : IsProbabilityMeasure Q' := by dsimp [Q']; infer_instance
  exact (measureReal_mono subset (measure_ne_top Q' _)).trans
    (rankTwo 2 T hT S (hR.submatrix _) (fun k => diag (g k)) S.rank_le_width t ht ht')

def H1 : Prop := OMA.S_mo_215710.rankTwoBound

def H2 : Prop := OMA.S_mo_215710.marginalNormalBound

theorem main : H1 → H2 → type_of% @OMA.S_mo_215710.main := by
  rintro rankTwo marg
  refine ⟨?_, rankTwo, marg⟩
  intro n T hT R hR diag t ht ht'
  classical
  let Q := Measure.pi (fun _ : Fin T => multivariateGaussian 0 R)
  have : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  let E (p : Fin n × Fin n) : Set (Table n T) := {x | t ≤ |pearson x p.1 p.2-R p.1 p.2|}
  let pairs := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
  have incl : bad R t ⊆ ⋃ p ∈ pairs, E p := by
    rintro x ⟨i,j,hij,hx⟩
    exact Set.mem_iUnion.mpr ⟨(i,j),Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨by simp,hij⟩,hx⟩⟩
  have count : (pairs.card : ℝ) = n.choose 2 := by
    calc
      _ = ∑ p ∈ pairs, (1 : ℝ) := by simp
      _ = ∑ p : Fin n × Fin n, (if p.1 < p.2 then 1 else 0 : ℝ) := by rw [Finset.sum_filter]
      _ = _ := (Fintype.sum_prod_type _).trans (pair_count n)
  change Q.real (bad R t) ≤ _
  apply (measureReal_mono incl (measure_ne_top Q _)).trans ((measureReal_biUnion_finset_le pairs E).trans _)
  apply (Finset.sum_le_sum (fun p (hp : p ∈ pairs) =>
    one_pair rankTwo hT R hR diag t ht ht' p.1 p.2)).trans
  simp [count]

end OMA.R_mo_215710_R1
