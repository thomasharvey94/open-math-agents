import Mathlib

/-!
Milstein and Itô–Stratonovich corrections for two finite-dimensional noise
models in https://mathoverflow.net/questions/448123.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

namespace OMA.S_mo_448123

abbrev State (n : ℕ) := Fin n → ℝ
abbrev NoiseMap (n m : ℕ) := Fin n → Fin m → ℝ

/-- The site's proposed pointwise scaling of a correlated additive driver. -/
noncomputable def localField {n m : ℕ} (A : NoiseMap n m) (x : State n)
    (e : Fin m) (i : Fin n) : ℝ := A i e * Real.sqrt (x i)

noncomputable def driverCov {n m : ℕ} (A : NoiseMap n m) (i j : Fin n) : ℝ :=
  ∑ e, A i e * A j e

noncomputable def driverStep {n m : ℕ} (A : NoiseMap n m) (z : State m)
    (i : Fin n) : ℝ := ∑ e, A i e * z e

noncomputable def localMixed {n m : ℕ} (A : NoiseMap n m) (e f : Fin m)
    (i : Fin n) : ℝ := A i e * A i f / 2

/-- The symmetric second-order increment, valid for commuting fields. -/
noncomputable def localMilstein {n m : ℕ} (A : NoiseMap n m) (dt : ℝ)
    (z : State m) (i : Fin n) : ℝ :=
  (∑ e, ∑ f, localMixed A e f i * (z e * z f - if e = f then dt else 0)) / 2

/-- Positive values enter the head cell and leave the tail cell. -/
def incidence {n m : ℕ} (tail head : Fin m → Fin n) (i : Fin n) (e : Fin m) : ℝ :=
  (if i = head e then 1 else 0) - (if i = tail e then 1 else 0)

/-- The face variance is twice the arithmetic mean times the face weight. -/
def faceVariance {n m : ℕ} (tail head : Fin m → Fin n) (w : State m)
    (x : State n) (e : Fin m) : ℝ := w e * (x (tail e) + x (head e))

noncomputable def faceField {n m : ℕ} (tail head : Fin m → Fin n) (w : State m)
    (x : State n) (e : Fin m) (i : Fin n) : ℝ :=
  incidence tail head i e * Real.sqrt (faceVariance tail head w x e)

noncomputable def faceMixed {n m : ℕ} (tail head : Fin m → Fin n) (w : State m)
    (x : State n) (e f : Fin m) (i : Fin n) : ℝ :=
  incidence tail head i e * (w e / (2 * Real.sqrt (faceVariance tail head w x e))) *
    (faceField tail head w x f (tail e) + faceField tail head w x f (head e))

noncomputable def faceCov {n m : ℕ} (tail head : Fin m → Fin n) (w : State m)
    (x : State n) (i j : Fin n) : ℝ :=
  ∑ e, incidence tail head i e * incidence tail head j e * faceVariance tail head w x e

noncomputable def faceStep {n m : ℕ} (tail head : Fin m → Fin n) (w : State m)
    (x : State n) (z : State m) (i : Fin n) : ℝ :=
  ∑ e, faceField tail head w x e i * z e

noncomputable def faceSecondOrder {n m : ℕ} (tail head : Fin m → Fin n) (w : State m)
    (x : State n) (J : Fin m → Fin m → ℝ) (i : Fin n) : ℝ :=
  ∑ e, ∑ f, faceMixed tail head w x e f i * J f e

theorem local_directional {n m : ℕ} (A : NoiseMap n m) (x : State n)
    (hx : ∀ i, 0 < x i) (e f : Fin m) (i : Fin n) :
    HasDerivAt (fun t : ℝ => localField A (fun j => x j + t * localField A x f j) e i)
      (localMixed A e f i) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => x i + t * localField A x f i)
      (localField A x f i) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (localField A x f i)).const_add (x i))
  have hs : x i + (0 : ℝ) * localField A x f i ≠ 0 := by simpa using (hx i).ne'
  have h := ((Real.hasDerivAt_sqrt hs).comp 0 hlin).const_mul (A i e)
  have hsqrt : Real.sqrt (x i) ≠ 0 := (Real.sqrt_pos.2 (hx i)).ne'
  convert h using 1 <;> try rfl
  dsimp [localMixed, localField]
  simp only [zero_mul, add_zero]
  field_simp [hsqrt]

private theorem sum_centered_products {m : ℕ} (a z : State m) (dt : ℝ) :
    (∑ e, ∑ f, (a e * a f) * (z e * z f - if e = f then dt else 0)) =
      (∑ e, a e * z e) ^ 2 - dt * ∑ e, a e * a e := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e he
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f hf
    ring
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    rw [show (∑ f, (a e * a f) * (if e = f then dt else 0)) = a e * a e * dt by
      simp_rw [mul_ite, mul_zero, eq_comm (a := e)]
      simp]
    ring

theorem local_milstein_formula {n m : ℕ} (A : NoiseMap n m) (dt : ℝ)
    (z : State m) (i : Fin n) :
    localMilstein A dt z i = (driverStep A z i ^ 2 - dt * driverCov A i i) / 4 := by
  unfold localMilstein localMixed driverStep driverCov
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [sum_centered_products]
  ring

theorem local_stratonovich_shift {n m : ℕ} (A : NoiseMap n m) (i : Fin n) :
    (∑ e, localMixed A e e i) / 2 = driverCov A i i / 4 := by
  simp only [localMixed, Finset.sum_div, driverCov]
  ring

theorem pointwise_square_identity (x r s : ℝ) (hx : 0 ≤ x) :
    x + Real.sqrt x * r + (r ^ 2 - s) / 4 = (Real.sqrt x + r / 2) ^ 2 - s / 4 := by
  nlinarith [Real.sq_sqrt hx]

theorem raw_covariance_symmetry {n m : ℕ} (A : NoiseMap n m) (x : State n)
    (i j : Fin n) :
    x i * driverCov A i j = x j * driverCov A j i ↔
      (x i - x j) * driverCov A i j = 0 := by
  have hs : driverCov A j i = driverCov A i j := by
    unfold driverCov
    apply Finset.sum_congr rfl
    intro e _
    exact mul_comm _ _
  rw [hs, sub_mul, sub_eq_zero]

theorem incidence_sum {n m : ℕ} (tail head : Fin m → Fin n) (e : Fin m) :
    (∑ i, incidence tail head i e) = 0 := by
  simp [incidence, Finset.sum_sub_distrib]

theorem face_directional {n m : ℕ} (tail head : Fin m → Fin n) (w : State m)
    (x : State n) (e f : Fin m) (i : Fin n) (he : 0 < faceVariance tail head w x e) :
    HasDerivAt
      (fun t : ℝ => faceField tail head w (fun j => x j + t * faceField tail head w x f j) e i)
      (faceMixed tail head w x e f i) 0 := by
  have hlin (j : Fin n) : HasDerivAt (fun t : ℝ => x j + t * faceField tail head w x f j)
      (faceField tail head w x f j) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (faceField tail head w x f j)).const_add (x j))
  have hlin' := ((hlin (tail e)).add (hlin (head e))).const_mul (w e)
  have hne : w e * ((x (tail e) + (0 : ℝ) * faceField tail head w x f (tail e)) +
      (x (head e) + (0 : ℝ) * faceField tail head w x f (head e))) ≠ 0 := by
    simpa [faceVariance] using he.ne'
  have h := ((Real.hasDerivAt_sqrt hne).comp 0 hlin').const_mul (incidence tail head i e)
  convert h using 1 <;> try rfl
  dsimp [faceMixed, faceVariance]
  simp only [zero_mul, add_zero, div_eq_mul_inv, one_mul]
  ring

theorem face_mixed_diagonal {n m : ℕ} (tail head : Fin m → Fin n) (w : State m)
    (x : State n) (e : Fin m) (i : Fin n) : faceMixed tail head w x e e i = 0 := by
  have h : faceField tail head w x e (tail e) + faceField tail head w x e (head e) = 0 := by
    by_cases hsame : tail e = head e
    · simp [faceField, incidence, hsame]
    · simp [faceField, incidence, hsame, Ne.symm hsame]
  simp [faceMixed, h]

theorem face_step_conserves {n m : ℕ} (tail head : Fin m → Fin n) (w : State m)
    (x : State n) (z : State m) : (∑ i, faceStep tail head w x z i) = 0 := by
  unfold faceStep
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  simp only [faceField, ← Finset.sum_mul, incidence_sum, zero_mul]

theorem face_second_order_conserves {n m : ℕ} (tail head : Fin m → Fin n) (w : State m)
    (x : State n) (J : Fin m → Fin m → ℝ) : (∑ i, faceSecondOrder tail head w x J i) = 0 := by
  unfold faceSecondOrder
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro f _
  simp only [faceMixed, ← Finset.sum_mul, incidence_sum, zero_mul]

theorem face_stratonovich_shift {n m : ℕ} (tail head : Fin m → Fin n) (w : State m)
    (x : State n) (i : Fin n) : (∑ e, faceMixed tail head w x e e i) / 2 = 0 := by
  simp [face_mixed_diagonal]

private theorem mean_linear {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} (a : State m) (Z : Fin m → Ω → ℝ)
    (hZ : ∀ e, Integrable (Z e) μ) (hm : ∀ e, ∫ ω, Z e ω ∂μ = 0) :
    (∫ ω, (∑ e, a e * Z e ω) ∂μ) = 0 := by
  rw [integral_finsetSum _ (fun e _ => (hZ e).const_mul (a e))]
  simp only [integral_const_mul, hm, mul_zero, Finset.sum_const_zero]

private theorem second_moment_linear {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} (a b : State m) (Z : Fin m → Ω → ℝ) (dt : ℝ)
    (hI : ∀ e f, Integrable (fun ω => Z e ω * Z f ω) μ)
    (hCov : ∀ e f, ∫ ω, Z e ω * Z f ω ∂μ = if e = f then dt else 0) :
    (∫ ω, (∑ e, a e * Z e ω) * (∑ f, b f * Z f ω) ∂μ) = dt * ∑ e, a e * b e := by
  have hTerm (e f) : Integrable (fun ω => (a e * b f) * (Z e ω * Z f ω)) μ :=
    (hI e f).const_mul (a e * b f)
  simp_rw [Finset.sum_mul, Finset.mul_sum,
    show ∀ e f ω, (a e * Z e ω) * (b f * Z f ω) = (a e * b f) * (Z e ω * Z f ω) from
      fun e f ω => by ring]
  rw [integral_finsetSum _ (fun e _ => integrable_finsetSum _ (fun f _ => hTerm e f))]
  apply Finset.sum_congr rfl
  intro e _
  rw [integral_finsetSum _ (fun f _ => hTerm e f)]
  simp_rw [integral_const_mul, hCov, mul_ite, mul_zero, eq_comm (a := e)]
  simp [mul_comm]

theorem local_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n m : ℕ}
    (A : NoiseMap n m) (x : State n) (Z : Fin m → Ω → ℝ) (dt : ℝ)
    (hZ : ∀ e, Integrable (Z e) μ) (hI : ∀ e f, Integrable (fun ω => Z e ω * Z f ω) μ)
    (hm : ∀ e, ∫ ω, Z e ω ∂μ = 0)
    (hCov : ∀ e f, ∫ ω, Z e ω * Z f ω ∂μ = if e = f then dt else 0) :
    (∀ i, ∫ ω, Real.sqrt (x i) * driverStep A (fun e => Z e ω) i ∂μ = 0) ∧
      (∀ i j, ∫ ω, (Real.sqrt (x i) * driverStep A (fun e => Z e ω) i) *
          (Real.sqrt (x j) * driverStep A (fun e => Z e ω) j) ∂μ =
        (dt * driverCov A i j) * Real.sqrt (x i) * Real.sqrt (x j)) := by
  constructor
  · intro i
    unfold driverStep
    rw [integral_const_mul, mean_linear (A i) Z hZ hm, mul_zero]
  · intro i j
    unfold driverStep
    simp_rw [show ∀ a b c d : ℝ, (a * c) * (b * d) = (a * b) * (c * d) from
      fun a b c d => by ring]
    rw [integral_const_mul, second_moment_linear (A i) (A j) Z dt hI hCov]
    unfold driverCov
    ring

theorem face_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n m : ℕ}
    (tail head : Fin m → Fin n) (w : State m) (x : State n) (Z : Fin m → Ω → ℝ) (dt : ℝ)
    (hV : ∀ e, 0 ≤ faceVariance tail head w x e) (hZ : ∀ e, Integrable (Z e) μ)
    (hI : ∀ e f, Integrable (fun ω => Z e ω * Z f ω) μ)
    (hm : ∀ e, ∫ ω, Z e ω ∂μ = 0)
    (hCov : ∀ e f, ∫ ω, Z e ω * Z f ω ∂μ = if e = f then dt else 0) :
    (∀ i, ∫ ω, faceStep tail head w x (fun e => Z e ω) i ∂μ = 0) ∧
      (∀ i j, ∫ ω, faceStep tail head w x (fun e => Z e ω) i *
          faceStep tail head w x (fun e => Z e ω) j ∂μ = dt * faceCov tail head w x i j) := by
  constructor
  · intro i
    exact mean_linear (fun e => faceField tail head w x e i) Z hZ hm
  · intro i j
    unfold faceStep
    let a : State m := fun e => faceField tail head w x e i
    let b : State m := fun e => faceField tail head w x e j
    rw [second_moment_linear a b Z dt hI hCov]
    congr 1
    unfold faceCov
    apply Finset.sum_congr rfl
    intro e _
    dsimp [a, b, faceField]
    rw [show ∀ a b r : ℝ, a * r * (b * r) = a * b * r ^ 2 from fun a b r => by ring,
      Real.sq_sqrt (hV e)]

theorem adjacent_faces_do_not_commute :
    faceMixed (fun e : Fin 2 => e.castSucc) (fun e => e.succ) (fun _ => 1) (fun _ => 1/2)
        0 1 0 ≠
      faceMixed (fun e : Fin 2 => e.castSucc) (fun e => e.succ) (fun _ => 1) (fun _ => 1/2)
        1 0 0 := by
  norm_num [faceMixed, faceField, faceVariance, incidence, Fin.ext_iff]

theorem single_face_step (u v z : ℝ) :
    faceStep (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => 1) (fun _ => 1)
      (![u, v] : State 2) (fun _ => z) 0 = -Real.sqrt (u + v) * z := by
  simp [faceStep, faceField, faceVariance, incidence]

theorem single_face_negative_probability (u v drift : ℝ) (hu : 0 < u) (hv : 0 < v)
    (dt : ℝ≥0) (hdt : dt ≠ 0) :
    0 < gaussianReal 0 dt {z | u + drift +
      faceStep (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => 1) (fun _ => 1)
        (![u, v] : State 2) (fun _ => z) 0 < 0} := by
  have hroot : 0 < Real.sqrt (u + v) := Real.sqrt_pos.2 (add_pos hu hv)
  have hset : {z | u + drift + faceStep (fun _ : Fin 1 => (0 : Fin 2))
      (fun _ => 1) (fun _ => 1) (![u, v] : State 2) (fun _ => z) 0 < 0} =
      Set.Ioi ((u + drift) / Real.sqrt (u + v)) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, single_face_step, div_lt_iff₀ hroot, neg_mul]
    constructor <;> intro h <;> nlinarith
  rw [hset]
  apply pos_iff_ne_zero.2
  intro heq
  have hnull := (gaussianReal_absolutelyContinuous' 0 hdt) heq
  rw [Real.volume_Ioi] at hnull
  exact ENNReal.top_ne_zero hnull

/-- The pointwise correlated approximation has a centered, diagonal-variance
Milstein term. The conservative finite-volume version has zero Stratonovich
drift shift, with ordered cross-face terms in general. Positive initial density
alone gives no positivity guarantee for a Gaussian timestep. -/
theorem main :
    (∀ (n m : ℕ) (A : NoiseMap n m) (x : State n), (∀ i, 0 < x i) →
      (∀ e f i, HasDerivAt
        (fun t : ℝ => localField A (fun j => x j + t * localField A x f j) e i)
        (localMixed A e f i) 0 ∧ localMixed A e f i = localMixed A f e i) ∧
      (∀ dt z i, localMilstein A dt z i = (driverStep A z i ^ 2 - dt * driverCov A i i) / 4) ∧
      (∀ i, (∑ e, localMixed A e e i) / 2 = driverCov A i i / 4) ∧
      (∀ i j, x i * driverCov A i j = x j * driverCov A j i ↔
        (x i - x j) * driverCov A i j = 0)) ∧
    (∀ (x r s : ℝ), 0 ≤ x →
      x + Real.sqrt x * r + (r ^ 2 - s) / 4 = (Real.sqrt x + r / 2) ^ 2 - s / 4) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (n m : ℕ)
      (A : NoiseMap n m) (x : State n) (Z : Fin m → Ω → ℝ) (dt : ℝ),
      (∀ e, Integrable (Z e) μ) →
      (∀ e f, Integrable (fun ω => Z e ω * Z f ω) μ) →
      (∀ e, ∫ ω, Z e ω ∂μ = 0) →
      (∀ e f, ∫ ω, Z e ω * Z f ω ∂μ = if e = f then dt else 0) →
        (∀ i, ∫ ω, Real.sqrt (x i) * driverStep A (fun e => Z e ω) i ∂μ = 0) ∧
        (∀ i j, ∫ ω, (Real.sqrt (x i) * driverStep A (fun e => Z e ω) i) *
            (Real.sqrt (x j) * driverStep A (fun e => Z e ω) j) ∂μ =
          (dt * driverCov A i j) * Real.sqrt (x i) * Real.sqrt (x j))) ∧
    (∀ (n m : ℕ) (tail head : Fin m → Fin n) (w : State m) (x : State n),
      (∀ e f i, 0 < faceVariance tail head w x e → HasDerivAt
        (fun t : ℝ => faceField tail head w (fun j => x j + t * faceField tail head w x f j) e i)
        (faceMixed tail head w x e f i) 0) ∧
      (∀ i, (∑ e, faceMixed tail head w x e e i) / 2 = 0) ∧
      (∀ z, (∑ i, faceStep tail head w x z i) = 0) ∧
      (∀ J, (∑ i, faceSecondOrder tail head w x J i) = 0)) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (n m : ℕ)
      (tail head : Fin m → Fin n) (w : State m) (x : State n) (Z : Fin m → Ω → ℝ) (dt : ℝ),
      (∀ e, 0 ≤ faceVariance tail head w x e) → (∀ e, Integrable (Z e) μ) →
      (∀ e f, Integrable (fun ω => Z e ω * Z f ω) μ) →
      (∀ e, ∫ ω, Z e ω ∂μ = 0) →
      (∀ e f, ∫ ω, Z e ω * Z f ω ∂μ = if e = f then dt else 0) →
        (∀ i, ∫ ω, faceStep tail head w x (fun e => Z e ω) i ∂μ = 0) ∧
        (∀ i j, ∫ ω, faceStep tail head w x (fun e => Z e ω) i *
            faceStep tail head w x (fun e => Z e ω) j ∂μ = dt * faceCov tail head w x i j)) ∧
    (faceMixed (fun e : Fin 2 => e.castSucc) (fun e => e.succ) (fun _ => 1) (fun _ => 1/2)
        0 1 0 ≠
      faceMixed (fun e : Fin 2 => e.castSucc) (fun e => e.succ) (fun _ => 1) (fun _ => 1/2)
        1 0 0) ∧
    (∀ (u v drift : ℝ), 0 < u → 0 < v → ∀ (dt : ℝ≥0), dt ≠ 0 →
      0 < gaussianReal 0 dt {z | u + drift +
        faceStep (fun _ : Fin 1 => (0 : Fin 2)) (fun _ => 1) (fun _ => 1)
          (![u, v] : State 2) (fun _ => z) 0 < 0}) := by
  refine ⟨?_, pointwise_square_identity, ?_, ?_, ?_, adjacent_faces_do_not_commute,
    single_face_negative_probability⟩
  · intro n m A x hx
    refine ⟨fun e f i => ⟨local_directional A x hx e f i, ?_⟩,
      local_milstein_formula A, local_stratonovich_shift A, raw_covariance_symmetry A x⟩
    rw [localMixed, localMixed, mul_comm (A i e)]
  · intro Ω _ μ n m A x Z dt hZ hI hm hCov
    exact local_moments A x Z dt hZ hI hm hCov
  · intro n m tail head w x
    exact ⟨face_directional tail head w x, face_stratonovich_shift tail head w x,
      face_step_conserves tail head w x, face_second_order_conserves tail head w x⟩
  · intro Ω _ μ n m tail head w x Z dt hV hZ hI hm hCov
    exact face_moments tail head w x Z dt hV hZ hI hm hCov

#print axioms main

end OMA.S_mo_448123
