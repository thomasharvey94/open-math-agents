import OMAReductions.R_mo_215710_R1_H1_R1

/-! Rank-two arrays inherit their correlation distortion from the same latent Gaussian plane. -/

/-! Algebraic implications used in the proof of the Pearson matrix bounds. -/

namespace PearsonBounds

private theorem normalized_mono_nonneg {a b k : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hk : 0 < k) :
    a / Real.sqrt (a^2+k) ≤ b / Real.sqrt (b^2+k) := by
  have hb : 0 ≤ b := ha.trans hab
  have ha' : 0 < a^2+k := by positivity
  have hb' : 0 < b^2+k := by positivity
  apply (div_le_div_iff₀ (Real.sqrt_pos.mpr ha') (Real.sqrt_pos.mpr hb')).mpr
  have he : (a * Real.sqrt (b^2+k))^2 ≤ (b * Real.sqrt (a^2+k))^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt ha'.le, Real.sq_sqrt hb'.le]
    nlinarith [mul_nonneg hk.le (show 0 ≤ b^2-a^2 by nlinarith [sq_le_sq' (by linarith) hab])]
  exact le_of_sq_le_sq he (by positivity)

private theorem normalized_mono {k : ℝ} (hk : 0 < k) :
    Monotone (fun z : ℝ => z / Real.sqrt (z^2+k)) := by
  intro a b hab
  by_cases ha : 0 ≤ a
  · exact normalized_mono_nonneg ha hab hk
  by_cases hb : 0 ≤ b
  · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) (Real.sqrt_nonneg _)).trans
      (div_nonneg hb (Real.sqrt_nonneg _))
  have h := normalized_mono_nonneg (neg_nonneg.mpr (le_of_not_ge hb)) (neg_le_neg hab) hk
  simpa only [neg_sq, neg_div, neg_le_neg_iff] using h

/-- The cosine of the transformed angle, written using its signed dot product
and its positive area, lies between its two principal-axis extremizers. -/
theorem gram_angle_interval {ρ e c : ℝ} (hρ : |ρ| < 1) (he : 0 ≤ e) (he1 : e < 1)
    (hc : |c| ≤ 1) :
    let k := (1-e^2)*(1-ρ^2)
    let r := (ρ+e*c)/Real.sqrt ((ρ+e*c)^2+k)
    (ρ-e)/(1-e*ρ) ≤ r ∧ r ≤ (ρ+e)/(1+e*ρ) := by
  dsimp only
  have hρ' := abs_lt.mp hρ
  have hk : 0 < (1-e^2)*(1-ρ^2) := by
    apply mul_pos <;> nlinarith [mul_pos (sub_pos.mpr he1) (show 0 < 1+e by linarith),
      mul_pos (sub_pos.mpr hρ'.2) (show 0 < 1+ρ by linarith [hρ'.1])]
  have hprod : |e*ρ| < 1 := by
    rw [abs_mul, abs_of_nonneg he]
    exact (mul_le_of_le_one_right he hρ.le).trans_lt he1
  have hlo : 0 ≤ 1-e*ρ := by linarith [(abs_lt.mp hprod).2]
  have hhi : 0 ≤ 1+e*ρ := by linarith [(abs_lt.mp hprod).1]
  have hmin := normalized_mono hk (show ρ-e ≤ ρ+e*c by
    nlinarith [mul_nonneg he (show 0 ≤ 1+c by linarith [(abs_le.mp hc).1])])
  have hmax := normalized_mono hk (show ρ+e*c ≤ ρ+e by
    nlinarith [mul_nonneg he (sub_nonneg.mpr (abs_le.mp hc).2)])
  dsimp only at hmin hmax
  rw [show (ρ-e)^2 + (1-e^2)*(1-ρ^2) = (1-e*ρ)^2 by ring, Real.sqrt_sq hlo] at hmin
  rw [show (ρ+e)^2 + (1-e^2)*(1-ρ^2) = (1+e*ρ)^2 by ring, Real.sqrt_sq hhi] at hmax
  exact ⟨hmin, hmax⟩

/-- An angle-distortion interval turns into an additive correlation bound. -/
theorem distortion {r ρ e : ℝ} (hρ : |ρ| ≤ 1) (he : 0 ≤ e) (he1 : e < 1)
    (lower : (ρ-e)/(1-e*ρ) ≤ r) (upper : r ≤ (ρ+e)/(1+e*ρ)) :
    |r-ρ| * (1-e*|ρ|) ≤ e*(1-ρ^2) := by
  have hp : |e*ρ| < 1 := by
    rw [abs_mul, abs_of_nonneg he]
    exact (mul_le_of_le_one_right he hρ).trans_lt he1
  have hleft : 0 < 1-e*ρ := by linarith [(abs_lt.mp hp).2]
  have hright : 0 < 1+e*ρ := by linarith [(abs_lt.mp hp).1]
  have hl := (div_le_iff₀ hleft).mp lower
  have hu := (le_div_iff₀ hright).mp upper
  by_cases hs : ρ ≤ r
  · rw [abs_of_nonneg (sub_nonneg.mpr hs)]
    have horder : 1-e*|ρ| ≤ 1+e*ρ := by
      nlinarith [mul_nonneg he (show 0 ≤ |ρ| + ρ by linarith [neg_le_abs ρ])]
    calc
      _ ≤ (r-ρ)*(1+e*ρ) := mul_le_mul_of_nonneg_left horder (sub_nonneg.mpr hs)
      _ ≤ _ := by nlinarith
  · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hs))]
    have horder : 1-e*|ρ| ≤ 1-e*ρ := by
      nlinarith [mul_nonneg he (sub_nonneg.mpr (le_abs_self ρ))]
    calc
      _ ≤ (ρ-r)*(1-e*ρ) := by
        rw [neg_sub]
        exact mul_le_mul_of_nonneg_left horder (sub_nonneg.mpr (le_of_not_ge hs))
      _ ≤ _ := by nlinarith

/-- The uniform threshold is obtained by completing a square in |ρ|. -/
theorem necessary_eccentricity {r ρ e t : ℝ} (ht1 : t ≤ |r-ρ|)
    (hρ : |ρ| ≤ 1) (he : 0 ≤ e) (he1 : e < 1)
    (lower : (ρ-e)/(1-e*ρ) ≤ r) (upper : r ≤ (ρ+e)/(1+e*ρ)) :
    t / (1 + t^2/4) ≤ e := by
  have hd := distortion hρ he he1 lower upper
  have hpos : 0 ≤ 1-e*|ρ| :=
    sub_nonneg.mpr ((mul_le_of_le_one_right he hρ).trans he1.le)
  have hh := (mul_le_mul_of_nonneg_right ht1 hpos).trans hd
  have hsq := sq_nonneg (|ρ| - t/2)
  rw [sub_sq, sq_abs] at hsq
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [mul_nonneg he hsq]

/-- Pair events may be assigned to a common latent plane. Only the number of
distinct planes enters the union bound, regardless of dependence. -/
theorem simultaneous_from_planes {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure μ]
    (assign : ι → κ) (r : ι → Ω → ℝ) (ρ : ι → ℝ) (e : κ → Ω → ℝ)
    (t : ℝ) (B : ℝ) (hρ : ∀ i, |ρ i| ≤ 1)
    (he : ∀ k ω, 0 ≤ e k ω ∧ e k ω < 1)
    (interval : ∀ i ω, let η := e (assign i) ω
      (ρ i-η)/(1-η*ρ i) ≤ r i ω ∧ r i ω ≤ (ρ i+η)/(1+η*ρ i))
    (tail : ∀ k, μ.real {ω | t/(1+t^2/4) ≤ e k ω} ≤ B) :
    μ.real {ω | ∃ i, t ≤ |r i ω - ρ i|} ≤ Fintype.card κ * B := by
  classical
  let E : κ → Set Ω := fun k => {ω | t/(1+t^2/4) ≤ e k ω}
  have incl : {ω | ∃ i, t ≤ |r i ω - ρ i|} ⊆ ⋃ k, E k := by
    rintro ω ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨assign i, necessary_eccentricity hi (hρ i)
      (he _ _).1 (he _ _).2 (interval i ω).1 (interval i ω).2⟩
  calc
    _ ≤ μ.real (⋃ k, E k) := MeasureTheory.measureReal_mono incl
    _ ≤ ∑ k, μ.real (E k) := MeasureTheory.measureReal_iUnion_fintype_le E
    _ ≤ ∑ _k : κ, B := Finset.sum_le_sum fun k _ => tail k
    _ = _ := by simp

end PearsonBounds

namespace PearsonPlaneAngle

/-- The additive correlation error forces a bound on the relative determinant. -/
private theorem normalized {ρ z e t : ℝ} (hρ : |ρ| ≤ 1) (hz : |z| ≤ e)
    (he : 0 ≤ e) (he1 : e < 1) (ht : 0 < t)
    (bad : t ≤ |(ρ+z)/Real.sqrt ((ρ+z)^2+(1-e^2)*(1-ρ^2)) - ρ|) :
    1-e^2 ≤ ((1-t^2/4)/(1+t^2/4))^2 := by
  by_cases hstrict : |ρ| < 1
  · let c := z/e
    have hc : |c| ≤ 1 := by
      dsimp [c]
      by_cases he0 : e = 0
      · simp [he0]
      · rw [abs_div, abs_of_nonneg he, div_le_one (lt_of_le_of_ne he (Ne.symm he0))]
        exact hz
    have hzc : e*c = z := by
      dsimp [c]
      by_cases he0 : e = 0
      · have := abs_le.mp hz
        simp_all
      · field_simp
    obtain ⟨hlo,hhi⟩ := PearsonBounds.gram_angle_interval hstrict he he1 hc
    rw [hzc] at hlo hhi
    have hemin := PearsonBounds.necessary_eccentricity bad hρ he he1 hlo hhi
    have hden : 0 < 1+t^2/4 := by positivity
    have hs := sq_le_sq' ((neg_nonpos.mpr he).trans (div_nonneg ht.le hden.le)) hemin
    rw [div_pow] at hs ⊢
    apply (le_div_iff₀ (sq_pos_of_pos hden)).mpr
    have hs' := (div_le_iff₀ (sq_pos_of_pos hden)).mp hs
    nlinarith
  · have habs : |ρ| = 1 := le_antisymm hρ (le_of_not_gt hstrict)
    have hr : ρ = 1 ∨ ρ = -1 := by
      by_cases h : 0 ≤ ρ
      · exact Or.inl (by simpa [abs_of_nonneg h] using habs)
      · exact Or.inr (by rw [abs_of_neg (lt_of_not_ge h)] at habs; linarith)
    obtain ⟨hzn,hzp⟩ := abs_le.mp hz
    rcases hr with h | h
    · subst ρ
      have hpos : 0 < 1+z := by linarith
      simp [Real.sqrt_sq hpos.le, hpos.ne'] at bad
      linarith
    · subst ρ
      have hneg : -1+z < 0 := by linarith
      have heq : (-1+z)/Real.sqrt ((-1+z)^2) = -1 := by
        rw [Real.sqrt_sq_eq_abs,abs_of_neg hneg]
        apply (div_eq_iff (neg_ne_zero.mpr hneg.ne)).mpr
        ring
      norm_num [heq] at bad
      linarith

def dot (A C D x y u v : ℝ) : ℝ := A*x*u+C*(x*v+y*u)+D*y*v

noncomputable def ratio (A C D x y u v : ℝ) : ℝ :=
  dot A C D x y u v / Real.sqrt (dot A C D x y x y * dot A C D u v u v)

noncomputable def relativeDet (A C D : ℝ) : ℝ := 4*(A*D-C^2)/(A+D)^2

/-- A deterministic bad pair forces a small determinant/trace ratio of the common
two-dimensional sample Gram matrix. The zero Gram and parallel loadings are included. -/
theorem bound {A C D x y u v t : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hx : x^2+y^2=1) (hu : u^2+v^2=1) (ht : 0<t)
    (bad : t ≤ |ratio A C D x y u v - (x*u+y*v)|) :
    relativeDet A C D ≤ ((1-t^2/4)/(1+t^2/4))^2 := by
  let W := relativeDet A C D
  change W ≤ _
  by_cases hW : 0 < W
  · have htr : 0 < A+D := by
      by_contra! hf
      have hzero : A+D = 0 := by linarith
      simp [W, relativeDet,hzero] at hW
    let ρ := x*u+y*v
    let a := (A-D)/(A+D)
    let b := 2*C/(A+D)
    let f := x*u-y*v
    let g := x*v+y*u
    let z := a*f+b*g
    let e := Real.sqrt (a^2+b^2)
    have hab : a^2+b^2 = 1-W := by
      dsimp [a,b,W,relativeDet]
      field_simp
      ring
    have he : 0 ≤ e := Real.sqrt_nonneg _
    have heq : e^2 = a^2+b^2 := Real.sq_sqrt (by positivity)
    have he1 : e<1 := by nlinarith [sq_nonneg (e-1)]
    have hfg : f^2+g^2=1 := by
      calc
        _ = (x^2+y^2)*(u^2+v^2) := by dsimp [f,g]; ring
        _ = _ := by rw [hx,hu]; norm_num
    have hcross : (x*v-y*u)^2 = 1-ρ^2 := by
      have h : ρ^2+(x*v-y*u)^2=(x^2+y^2)*(u^2+v^2) := by dsimp [ρ]; ring
      nlinarith [show (x^2+y^2)*(u^2+v^2)=1 by rw [hx,hu]; norm_num]
    have hρ : |ρ| ≤ 1 := by rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by nlinarith [sq_nonneg (x*v-y*u)]⟩
    have hz : |z| ≤ e := by
      have hg : z^2+(a*g-b*f)^2 = (a^2+b^2)*(f^2+g^2) := by dsimp [z]; ring
      rw [hfg,mul_one,← heq] at hg
      rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_iff).mpr ⟨he, by nlinarith [sq_nonneg (a*g-b*f)]⟩
    have hdot : dot A C D x y u v = (A+D)/2*(ρ+z) := by
      dsimp [dot,ρ,z,a,b,f,g]
      field_simp
      ring
    have hdet : A*D-C^2 = ((A+D)/2)^2*(1-e^2) := by
      rw [heq, hab]
      dsimp [W, relativeDet]
      field_simp
      ring
    have hprod : dot A C D x y x y * dot A C D u v u v =
        ((A+D)/2)^2*((ρ+z)^2+(1-e^2)*(1-ρ^2)) := by
      calc
        _ = (dot A C D x y u v)^2+(A*D-C^2)*(x*v-y*u)^2 := by unfold dot; ring
        _ = _ := by rw [hdot,hdet,hcross]; ring
    have hratio : ratio A C D x y u v =
        (ρ+z)/Real.sqrt ((ρ+z)^2+(1-e^2)*(1-ρ^2)) := by
      rw [ratio, hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ (A+D)/2), hdot]
      exact mul_div_mul_left _ _ (by positivity : (A+D)/2 ≠ 0)
    rw [hratio] at bad
    have h := normalized hρ hz he he1 ht bad
    linarith
  · exact (le_of_not_gt hW).trans (sq_nonneg _)

end PearsonPlaneAngle

open Matrix
open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate

namespace PlaneFactor

/-- A real positive semidefinite matrix of rank at most two is the Gram
matrix of a two-coordinate real layout, including singular layouts. -/
theorem exists_factor {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosSemidef) (hrank : R.rank ≤ 2) :
    ∃ B : Matrix (Fin n) (Fin 2) ℝ, R = B * Bᵀ := by
  classical
  let lam := hR.isHermitian.eigenvalues
  let S := {i : Fin n // lam i ≠ 0}
  have hc : Fintype.card S ≤ 2 :=
    hR.isHermitian.rank_eq_card_non_zero_eigs ▸ hrank
  let ix (p : S) : Fin 2 := (Fintype.equivFin S p).castLE hc
  have hinj : Function.Injective ix := by
    intro a b h
    apply (Fintype.equivFin S).injective
    exact Fin.ext (congrArg (fun p : Fin 2 => p.val) h)
  let D : Matrix (Fin n) (Fin 2) ℝ := fun i t =>
    if h : lam i ≠ 0 then if t = ix ⟨i,h⟩ then Real.sqrt (lam i) else 0 else 0
  have hdiag : D * Dᵀ = diagonal lam := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    by_cases hi : lam i = 0
    · by_cases hij : i = j
      · subst j
        simp [D, hi]
      · simp [D, hi, hij, diagonal]
    by_cases hj : lam j = 0
    · have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp [D, hj, hij, diagonal]
    by_cases hij : i = j
    · subst j
      simp [D, hi, Real.mul_self_sqrt (show 0 ≤ lam i from hR.eigenvalues_nonneg i)]
    · rw [diagonal_apply_ne _ hij]
      apply Finset.sum_eq_zero
      intro t _
      have hne : ix ⟨i,hi⟩ ≠ ix ⟨j,hj⟩ :=
        fun h => hij (congrArg Subtype.val (hinj h))
      by_cases ht : t = ix ⟨i,hi⟩ <;> simp [D, hi, hj, ht, hne]
  let U : Matrix (Fin n) (Fin n) ℝ := hR.isHermitian.eigenvectorUnitary
  refine ⟨U * D, ?_⟩
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc D, hdiag, ← Matrix.mul_assoc]
  simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
    hR.isHermitian.spectral_theorem

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Each output channel is its specified linear combination of the two latent channels. -/
noncomputable def layout {n : ℕ} (B : Matrix (Fin n) (Fin 2) ℝ) : Vec 2 →L[ℝ] Vec n :=
  B.toEuclideanLin.toContinuousLinearMap

theorem layout_apply {n : ℕ} (B : Matrix (Fin n) (Fin 2) ℝ) (x : Vec 2) (i : Fin n) :
    layout B x i = ∑ j, B i j * x j := rfl

theorem map_gaussian {n : ℕ} (B : Matrix (Fin n) (Fin 2) ℝ) :
    MeasurePreserving (layout B) (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (multivariateGaussian 0 (B * Bᵀ)) := by
  let L := layout B
  change MeasurePreserving L _ _
  refine ⟨L.continuous.measurable, ?_⟩
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    rw [ContinuousLinearMap.integral_id_map, integral_id_multivariateGaussian, map_zero]
    exact IsGaussian.integrable_id
  rw [← ContinuousLinearMap.toBilinForm_inj]
  refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis fun i j => ?_
  rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
    covarianceBilin_apply_eq_cov, covariance_map]
  · let row (p : Fin n) : Vec 2 := WithLp.toLp 2 (B p)
    have sel (p : Fin n) : (fun u => inner ℝ ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis p) u) ∘ L =
        fun u => inner ℝ (row p) u := by
      ext u
      simp [PiLp.inner_apply, row, L, layout_apply, mul_comm]
    rw [sel, sel, ← covarianceBilin_apply_eq_cov,
      covarianceBilin_multivariateGaussian (Matrix.PosSemidef.one),
      covarianceBilin_multivariateGaussian (by simpa using Matrix.posSemidef_self_mul_conjTranspose B)]
    · simp [row, Matrix.mul_apply, dotProduct]
    · exact IsGaussian.memLp_two_id
  any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
  · fun_prop
  · exact IsGaussian.memLp_two_id

end PlaneFactor

open OMA.S_mo_215710 MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators

namespace PlaneFactor

noncomputable def liftTable {n T : ℕ} (B : Matrix (Fin n) (Fin 2) ℝ) (x : Table 2 T) :
    Table n T := fun a => layout B (x a)

theorem lift_law {n T : ℕ} (B : Matrix (Fin n) (Fin 2) ℝ) :
    MeasurePreserving (liftTable (T := T) B)
      (Measure.pi (fun _ : Fin T => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)))
      (Measure.pi (fun _ : Fin T => multivariateGaussian 0 (B * Bᵀ))) := by
  have mp := map_gaussian B
  refine ⟨measurable_pi_lambda _ (fun k => mp.measurable.comp (measurable_pi_apply k)), ?_⟩
  change (Measure.pi _).map (fun x k => layout B (x k)) = _
  rw [Measure.pi_map_pi (fun _ => mp.measurable.aemeasurable)]
  exact congrArg Measure.pi (funext (fun _ => mp.map_eq))

theorem mean_lift {n T : ℕ} (B : Matrix (Fin n) (Fin 2) ℝ) (x : Table 2 T) (i : Fin n) :
    empiricalMean (liftTable B x) i = B i 0 * empiricalMean x 0 + B i 1 * empiricalMean x 1 := by
  simp only [empiricalMean, liftTable, layout_apply, Fin.sum_univ_two, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

def form (a c d u v p q : ℝ) : ℝ := u*p*a + (u*q+v*p)*c + v*q*d

theorem cross_lift {n T : ℕ} (B : Matrix (Fin n) (Fin 2) ℝ) (x : Table 2 T) (i j : Fin n) :
    crossSum (liftTable B x) i j = form (crossSum x 0 0) (crossSum x 0 1) (crossSum x 1 1)
      (B i 0) (B i 1) (B j 0) (B j 1) := by
  let y (k : Fin T) (p : Fin 2) := x k p - empiricalMean x p
  have h (k : Fin T) (p : Fin n) :
      liftTable B x k p - empiricalMean (liftTable B x) p = B p 0 * y k 0 + B p 1 * y k 1 := by
    rw [mean_lift]
    simp only [liftTable, layout_apply, Fin.sum_univ_two, y]
    ring
  unfold crossSum
  simp only [h]
  unfold form
  change _ = _ * (∑ k, y k 0 * y k 0) + _ * (∑ k, y k 0 * y k 1) + _ * (∑ k, y k 1 * y k 1)
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => by ring)

theorem measurable_bad {n T : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    MeasurableSet (bad (T := T) R t) := by
  classical
  simp only [bad, Set.setOf_exists]
  refine MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun j => ?_))
  by_cases h : i < j
  · simp only [h,true_and]
    apply measurableSet_le measurable_const
    dsimp [pearson,crossSum,empiricalMean]
    fun_prop
  · simp [h]

end PlaneFactor

open OMA.S_mo_215710 MeasureTheory ProbabilityTheory Matrix Set

namespace PlaneFactor

/-- Every error in a rank-two layout is witnessed by the same latent
two-channel centered Gram. The right hand side is independent of the layout. -/
theorem simultaneous_comparison : OMA.R_mo_215710_R1_H1_R1.H2 := by
  intro n T hT R hR diag hr t ht ht'
  obtain ⟨B,rfl⟩ := exists_factor hR hr
  let P := Measure.pi (fun _ : Fin T => multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
  let Q := Measure.pi (fun _ : Fin T => multivariateGaussian 0 (B * Bᵀ))
  have meas := measurable_bad (T := T) (B * Bᵀ) t
  have mp : MeasurePreserving (liftTable B) P Q := lift_law B
  have hrow (i j : Fin n) : (B * Bᵀ) i j = B i 0 * B j 0 + B i 1 * B j 1 := by
    simp [Matrix.mul_apply,Fin.sum_univ_two]
  have unit (i : Fin n) : B i 0 ^ 2 + B i 1 ^ 2 = 1 := by
    simpa [hrow,pow_two] using diag i
  change Q.real (bad (B * Bᵀ) t) ≤ P.real _
  rw [Measure.real, ← mp.map_eq, Measure.map_apply mp.measurable meas]
  apply ENNReal.toReal_mono (measure_ne_top P _)
  apply measure_mono
  rintro x ⟨i,j,hij,err⟩
  have pos (k : Fin 2) : 0 ≤ crossSum x k k :=
    Finset.sum_nonneg (fun a _ => mul_self_nonneg _)
  let A := crossSum x 0 0
  let C := crossSum x 0 1
  let D := crossSum x 1 1
  have bil (p q : Fin n) : crossSum (liftTable B x) p q =
      PearsonPlaneAngle.dot A C D (B p 0) (B p 1) (B q 0) (B q 1) := by
    rw [cross_lift]
    dsimp [form,PearsonPlaneAngle.dot,A,C,D]
    ring
  have hh : t ≤ |PearsonPlaneAngle.ratio A C D (B i 0) (B i 1) (B j 0) (B j 1) -
      (B i 0 * B j 0 + B i 1 * B j 1)| := by
    change t ≤ |pearson (liftTable B x) i j - _| at err
    simpa only [pearson, bil, hrow, PearsonPlaneAngle.ratio] using err
  exact PearsonPlaneAngle.bound (pos 0) (pos 1) (unit i) (unit j) ht hh

end PlaneFactor

theorem OMA.solution : OMA.R_mo_215710_R1_H1_R1.H2 := PlaneFactor.simultaneous_comparison
