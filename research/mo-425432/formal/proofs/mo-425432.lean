import OMAStatements.S_mo_425432
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.Tactic

namespace KalmanCircuit

open OMA.S_mo_425432 MeasureTheory ProbabilityTheory
open scoped Matrix Cardinal IntermediateField.algebraAdjoinAdjoin

variable {n : ℕ}

theorem realization (M : Mat n) :
    ∃ P H R : Mat n, P.PosDef ∧ R.PosDef ∧ gaussianCov P ∧ gaussianCov R ∧
      H * P * Hᵀ + R = 1 ∧ gain P H R = M := by
  let P : Mat n := 1 + M * Mᵀ
  let S : Mat n := 1 + Mᵀ * M
  let R : Mat n := S⁻¹
  let H : Mat n := R * Mᵀ
  have hP : P.PosDef := Matrix.PosDef.one.add_posSemidef
    (by simpa using Matrix.posSemidef_self_mul_conjTranspose M)
  have hS : S.PosDef := Matrix.PosDef.one.add_posSemidef
    (by simpa using Matrix.posSemidef_conjTranspose_mul_self M)
  have hR : R.PosDef := hS.inv
  let := hS.isUnit.invertible
  have hcomm : Mᵀ * P = S * Mᵀ := by simp [P, S, mul_add, add_mul, mul_assoc]
  have hHP : H * P = Mᵀ := by
    rw [show H = S⁻¹ * Mᵀ from rfl, mul_assoc, hcomm, ← mul_assoc,
      Matrix.inv_mul_of_invertible, one_mul]
  have hPt : Pᵀ = P := by simpa using hP.isHermitian.eq
  have hRt : Rᵀ = R := by simpa using hR.isHermitian.eq
  have hPH : P * Hᵀ = M := by simpa [Matrix.transpose_mul, hPt] using congrArg Matrix.transpose hHP
  have hInnov : H * P * Hᵀ + R = 1 := by
    rw [hHP, show H = R * Mᵀ from rfl, Matrix.transpose_mul, Matrix.transpose_transpose,
      hRt, ← mul_assoc]
    calc
      _ = (1 + Mᵀ * M) * R := by rw [add_mul, one_mul, add_comm]
      _ = 1 := Matrix.mul_inv_of_invertible S
  exact ⟨P, H, R, hP, hR, covariance_eval_multivariateGaussian hP.posSemidef,
    covariance_eval_multivariateGaussian hR.posSemidef, hInnov, by simp [gain, hPH, hInnov]⟩

private def literals : Wire n → List ℝ
  | .lit c => [c]
  | _ => []

private def constants : List (Gate n) → List ℝ
  | [] => []
  | g :: gs => literals g.lhs ++ literals g.rhs ++ constants gs

private theorem constants_length (C : List (Gate n)) : (constants C).length ≤ 2 * C.length := by
  have h (v : Wire n) : (literals v).length ≤ 1 := by cases v <;> simp [literals]
  induction C with
  | nil => simp [constants]
  | cons g gs ih =>
    simp only [constants, List.length_append, List.length_cons]
    have := h g.lhs
    have := h g.rhs
    omega

private theorem read_mem (F : IntermediateField ℚ ℝ) (x : Vec n) (r : ℕ → ℝ)
    (hx : ∀ i, x i ∈ F) (hr : ∀ i, r i ∈ F) (v : Wire n)
    (hc : ∀ c ∈ literals v, c ∈ F) : readWire x r v ∈ F := by
  cases v with
  | input i => exact hx i
  | reg i => exact hr i
  | lit c => exact hc c (by simp [literals])

private theorem run_mem (F : IntermediateField ℚ ℝ) (x : Vec n) (hx : ∀ i, x i ∈ F)
    (C : List (Gate n)) (hc : ∀ c ∈ constants C, c ∈ F)
    (r : ℕ → ℝ) (hr : ∀ i, r i ∈ F) : ∀ i, run x C r i ∈ F := by
  induction C generalizing r with
  | nil => exact hr
  | cons g gs ih =>
    apply ih (fun c h => hc c (by simp [constants, h]))
    intro i
    by_cases hi : i = g.dest
    · subst i
      rw [Function.update_self]
      have hl := read_mem F x r hx hr g.lhs (fun c h => hc c (by simp [constants, h]))
      have hr' := read_mem F x r hx hr g.rhs (fun c h => hc c (by simp [constants, h]))
      cases g.op with
      | add => exact F.add_mem hl hr'
      | sub => exact F.sub_mem hl hr'
      | mul => exact F.mul_mem hl hr'
      | div => exact F.div_mem hl hr'
      | relu =>
        change max 0 _ ∈ F
        rcases le_total 0 (readWire x r g.lhs) with hh | hh
        · simpa [max_eq_right hh] using hl
        · simp [max_eq_left hh]
    · rw [Function.update_of_ne hi]
      exact hr i

private theorem field_rank (cs : Finset ℝ) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (cs : Set ℝ)) ≤ cs.card := by
  let A := Algebra.adjoin ℚ (cs : Set ℝ)
  let F := IntermediateField.adjoin ℚ (cs : Set ℝ)
  have hA : Algebra.trdeg ℚ A ≤ cs.card := by
    let f : MvPolynomial (↥cs) ℚ →ₐ[ℚ] ℝ := MvPolynomial.aeval Subtype.val
    let e : A ≃ₐ[ℚ] f.range := Subalgebra.equivOfEq _ _ (Algebra.adjoin_eq_range _ _)
    have h := trdeg_le_of_surjective f.rangeRestrict f.rangeRestrict_surjective
    exact e.trdeg_eq.le.trans (by simpa using h)
  have halg : Algebra.IsAlgebraic A F := inferInstanceAs
    (Algebra.IsAlgebraic (Algebra.adjoin ℚ (cs : Set ℝ)) (IntermediateField.adjoin ℚ (cs : Set ℝ)))
  have he := trdeg_add_eq ℚ A (A := F)
  rw [trdeg_eq_zero_iff.mpr halg, add_zero] at he
  exact he ▸ hA

theorem gate_lower (M : Mat n) (C : List (Gate n)) (out : Fin n → Wire n)
    (hind : independentEntries M) (hc : computes C out M) : n * n ≤ 2 * C.length := by
  classical
  let cs := (constants C).toFinset
  let F := IntermediateField.adjoin ℚ (cs : Set ℝ)
  have hcF (c : ℝ) (h : c ∈ constants C) : c ∈ F :=
    IntermediateField.subset_adjoin ℚ _ (List.mem_toFinset.mpr h)
  have hm (i j : Fin n) : M i j ∈ F := by
    let e : Vec n := fun t => if j = t then 1 else 0
    have he (t) : e t ∈ F := by dsimp [e]; split <;> simp
    have h0 (t : Fin n) : (0 : Vec n) t ∈ F := F.zero_mem
    have memE := run_mem F e he C hcF 0 (fun _ => F.zero_mem)
    have mem0 := run_mem F 0 h0 C hcF 0 (fun _ => F.zero_mem)
    have hd : readWire e (run e C 0) (out i) - readWire 0 (run 0 C 0) (out i) ∈ F := by
      cases out i with
      | lit c => simp [readWire]
      | input t => exact F.sub_mem (he t) (h0 t)
      | reg t => exact F.sub_mem (memE t) (mem0 t)
    rw [hc, hc] at hd
    simpa [Matrix.mulVec, dotProduct, e, mul_ite] using hd
  let x (ij : Fin n × Fin n) : F := ⟨M ij.1 ij.2, hm ij.1 ij.2⟩
  have hi : AlgebraicIndependent ℚ x := AlgebraicIndependent.of_comp F.val hind
  have hle := hi.cardinalMk_le_trdeg.trans (field_rank cs)
  have hcast : ((n * n : ℕ) : Cardinal) ≤ cs.card := by simpa using hle
  have hnum : n * n ≤ cs.card := by exact_mod_cast hcast
  exact hnum.trans ((List.toFinset_card_le _).trans (constants_length C))

theorem hard_exists (n : ℕ) : ∃ M : Mat n, independentEntries M := by
  classical
  obtain ⟨ι, x, h⟩ := exists_isTranscendenceBasis' ℚ ℝ
  have hι : ¬ Countable ι := by
    intro hi
    have : Countable (MvPolynomial ι ℚ) := Cardinal.mk_le_aleph0_iff.mp
      ((MvPolynomial.cardinalMk_le_max (σ := ι) (R := ℚ)).trans
        (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
    let f : MvPolynomial ι ℚ →ₐ[ℚ] ℝ := MvPolynomial.aeval x
    have hc : Countable (Algebra.adjoin ℚ (Set.range x)) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact f.rangeRestrict_surjective.countable
    let := h.isAlgebraic
    have hle := Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin ℚ (Set.range x)) ℝ
    have hz : Cardinal.mk ℝ ≤ Cardinal.aleph0 := hle.trans (max_le
      (Cardinal.mk_le_aleph0_iff.mpr hc) le_rfl)
    exact Cardinal.aleph0_lt_continuum.not_ge (Cardinal.mk_real ▸ hz)
  have : Infinite ι := by
    refine not_finite_iff_infinite.mp fun hfin => ?_
    exact hι inferInstance
  let e := (Fintype.equivFin (Fin n × Fin n)).toEmbedding.trans
    (Fin.valEmbedding.trans (Infinite.natEmbedding ι))
  exact ⟨fun i j => x (e (i,j)), h.1.comp e e.injective⟩

private def denseSteps (M : Mat n) : List (Fin n × Fin n) → List (Gate n)
  | [] => []
  | (i,j) :: ts => ⟨n, .mul, .lit (M i j), .input j⟩ ::
      ⟨i.val, .add, .reg i.val, .reg n⟩ :: denseSteps M ts

private theorem dense_count (M : Mat n) (ts : List (Fin n × Fin n)) :
    (denseSteps M ts).length = 2 * ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [denseSteps, ih]; omega

private theorem dense_value (M : Mat n) (x : Vec n) (ts : List (Fin n × Fin n))
    (r : ℕ → ℝ) (i : Fin n) :
    run x (denseSteps M ts) r i.val =
      r i.val + (ts.map fun q => if q.1 = i then M q.1 q.2 * x q.2 else 0).sum := by
  induction ts generalizing r with
  | nil => simp [denseSteps, run]
  | cons q ts ih =>
    obtain ⟨a,b⟩ := q
    simp only [denseSteps, run, readWire, operate, Function.update_self,
      Function.update_of_ne a.isLt.ne, ih, List.map_cons, List.sum_cons]
    by_cases h : a = i
    · subst a
      simp [add_assoc]
    · have h' : i.val ≠ a.val := fun hh => h (Fin.ext hh.symm)
      simp [h, Function.update_of_ne h', Function.update_of_ne i.isLt.ne]

theorem dense_upper (M : Mat n) : ∃ (C : List (Gate n)) (out : Fin n → Wire n),
    computes C out M ∧ C.length ≤ 2 * n * n := by
  classical
  let ts := (Finset.univ : Finset (Fin n × Fin n)).toList
  refine ⟨denseSteps M ts, fun i => .reg i.val, ?_, ?_⟩
  · intro x i
    change run x (denseSteps M ts) 0 i.val = _
    rw [dense_value, Finset.sum_map_toList]
    simp [Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
  · simp [dense_count, ts, Nat.mul_assoc]

private def diagonalSteps (v : Vec n) (ts : List (Fin n)) : List (Gate n) :=
  ts.map fun i => ⟨i.val, .mul, .lit (v i), .input i⟩

private theorem diagonal_value (v x : Vec n) (ts : List (Fin n)) (r : ℕ → ℝ) (i : Fin n) :
    run x (diagonalSteps v ts) r i.val = if i ∈ ts then v i * x i else r i.val := by
  induction ts generalizing r with
  | nil => simp [diagonalSteps, run]
  | cons a ts ih =>
    change run x (diagonalSteps v ts) (Function.update r a.val (v a * x a)) i.val = _
    rw [ih]
    by_cases h : i = a
    · subst a; simp
    · have h' : i.val ≠ a.val := fun hh => h (Fin.ext hh)
      simp [h, Function.update_of_ne h']

theorem diagonal_upper (v : Vec n) : ∃ (C : List (Gate n)) (out : Fin n → Wire n),
    computes C out (Matrix.diagonal v) ∧ C.length ≤ n := by
  classical
  let ts := (Finset.univ : Finset (Fin n)).toList
  refine ⟨diagonalSteps v ts, fun i => .reg i.val, ?_, ?_⟩
  · intro x i
    change run x (diagonalSteps v ts) 0 i.val = _
    simp [diagonal_value, ts, Matrix.mulVec_diagonal]
  · simp [diagonalSteps, ts]

end KalmanCircuit

theorem OMA.solution : type_of% @OMA.S_mo_425432.main := by
  intro n
  exact ⟨KalmanCircuit.realization, KalmanCircuit.gate_lower, KalmanCircuit.hard_exists n,
    KalmanCircuit.dense_upper, KalmanCircuit.diagonal_upper⟩
