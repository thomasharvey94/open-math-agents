import Mathlib

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ProbabilityTheory

namespace GaussianField

variable {I J U V Ω : Type*} [Fintype I] [Fintype J] [Fintype U] [Fintype V]
    [MeasurableSpace Ω] {P : Measure Ω}

/-- Spatial filtering, with the same coefficients on each channel. -/
noncomputable def spatial (A : Matrix U I ℝ) : (I → J → ℝ) →L[ℝ] (U → J → ℝ) where
  toFun x u j := ∑ i, A u i * x i j
  map_add' x y := by ext; simp [mul_add,Finset.sum_add_distrib]
  map_smul' r x := by ext; simp [Finset.mul_sum,mul_left_comm]

theorem spatial_apply (A : Matrix U I ℝ) (x : I → J → ℝ) (u : U) (j : J) :
    spatial A x u j = ∑ i, A u i * x i j := rfl

variable {X : Ω → I → J → ℝ} (hX : HasGaussianLaw X P) {K : Matrix I I ℝ} {S : Matrix J J ℝ}
    (hcov : ∀ i j a b, cov[fun ω => X ω i a, fun ω => X ω j b; P] = K i j * S a b)

include hX hcov

theorem cross_raw (A : Matrix U I ℝ) (u : U) (j : I) (a b : J) :
    cov[fun ω => spatial A (X ω) u a, fun ω => X ω j b; P] = (A*K) u j * S a b := by
  letI := hX.isProbabilityMeasure
  simp only [spatial_apply]
  rw [covariance_fun_sum_left (fun i => ((hX.eval i).eval a).memLp_two.const_mul (A u i))
    ((hX.eval j).eval b).memLp_two]
  simp only [covariance_const_mul_left,hcov,Matrix.mul_apply,Finset.sum_mul,mul_assoc]

theorem cross (A : Matrix U I ℝ) (B : Matrix V I ℝ) (u : U) (v : V) (a b : J) :
    cov[fun ω => spatial A (X ω) u a, fun ω => spatial B (X ω) v b; P] =
      (A*K*Bᵀ) u v * S a b := by
  letI := hX.isProbabilityMeasure
  have hm : MemLp (fun ω => spatial A (X ω) u a) 2 P :=
    (((hX.map (spatial A)).eval u).eval a).memLp_two
  change cov[fun ω => spatial A (X ω) u a, fun ω => ∑ i, B v i * X ω i b; P] = _
  rw [covariance_fun_sum_right (fun i => ((hX.eval i).eval b).memLp_two.const_mul (B v i)) hm]
  simp only [covariance_const_mul_right, cross_raw hX hcov]
  rw [show (A*K*Bᵀ) u v = ∑ i, (A*K) u i * B v i from rfl, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Diagonal filtered spatial covariance makes entire multichannel rows independent. -/
theorem rows_independent (A : Matrix U I ℝ) (hoff : ∀ u v, u ≠ v → (A*K*Aᵀ) u v = 0) :
    iIndepFun (fun u ω a => spatial A (X ω) u a) P := by
  apply (hX.map (spatial A)).iIndepFun_of_covariance_eval
  intro u v huv a b
  simp only [Function.comp_apply]
  rw [cross hX hcov A A u v a b, hoff u v huv, zero_mul]

omit hX hcov in
noncomputable def flat (A : Matrix U I ℝ) : (I → J → ℝ) →L[ℝ] (U × J → ℝ) where
  toFun x z := spatial A x z.1 z.2
  map_add' x y := by ext; simp
  map_smul' r x := by ext; simp

/-- Zero cross-covariance makes the whole residual array independent of the
observations used to select its nuisance columns. -/
theorem groups_independent (A : Matrix U I ℝ) (B : Matrix V I ℝ) (hz : A*K*Bᵀ = 0) :
    IndepFun (fun ω (p : U × J) => spatial A (X ω) p.1 p.2)
      (fun ω (p : V × J) => spatial B (X ω) p.1 p.2) P := by
  have law := hX.map ((flat (J := J) A).prod (flat B))
  apply law.indepFun_of_covariance_eval
  rintro ⟨u,a⟩ ⟨v,b⟩
  change cov[fun ω => spatial A (X ω) u a, fun ω => spatial B (X ω) v b; P] = 0
  rw [cross hX hcov, hz]
  simp

section Precision
variable [DecidableEq I]

omit hX hcov in
private theorem inverse_rows (Q K : Matrix I I ℝ) (h : Q*K=1) (f : U → I) :
    Q.submatrix f id * K = (1 : Matrix I I ℝ).submatrix f id := by
  ext u i
  exact congrArg (fun M : Matrix I I ℝ => M (f u) i) h

omit hX hcov in
private theorem select_rows (B : Matrix V I ℝ) (f : U → I) (u : U) (v : V) :
    ((1 : Matrix I I ℝ).submatrix f id * Bᵀ) u v = B v (f u) := by
  classical
  simp [Matrix.mul_apply,Matrix.one_apply,Matrix.submatrix,ite_mul]

/-- Rows of the precision matrix indexed by an independent set yield
independent multichannel Gaussians, with explicit covariance. The entire
array is independent of all readings on the specified complementary sites. -/
theorem precision_rows (Q : Matrix I I ℝ) (inv : Q*K = 1)
    (f : U → I) (g : V → I) (disjoint : ∀ u v, f u ≠ g v)
    (no_edge : ∀ u v, u ≠ v → Q (f v) (f u) = 0) :
    let A := Q.submatrix f id
    iIndepFun (fun u ω a => spatial A (X ω) u a) P ∧
    IndepFun (fun ω (p : U × J) => spatial A (X ω) p.1 p.2)
      (fun ω (p : V × J) => X ω (g p.1) p.2) P ∧
    ∀ u v a b, cov[fun ω => spatial A (X ω) u a, fun ω => spatial A (X ω) v b; P] =
      Q (f v) (f u) * S a b := by
  classical
  dsimp only
  constructor
  · apply rows_independent hX hcov
    intro u v huv
    rw [inverse_rows Q K inv, select_rows]
    exact no_edge u v huv
  constructor
  · let B := (1 : Matrix I I ℝ).submatrix g id
    have zero : Q.submatrix f id * K * Bᵀ = 0 := by
      rw [inverse_rows Q K inv]
      ext u v
      rw [select_rows]
      simp [B,Matrix.one_apply,Ne.symm (disjoint u v)]
    have hh := groups_independent hX hcov (Q.submatrix f id) B zero
    simpa [spatial_apply,B,Matrix.one_apply,ite_mul] using hh
  · intro u v a b
    rw [cross hX hcov, inverse_rows Q K inv, select_rows]
    rfl
end Precision

end GaussianField
