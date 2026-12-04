import OMAStatements.S_mo_26152

/-!
Question by arataj, https://mathoverflow.net/questions/26152 (CC BY-SA 2.5).
Proof by @thomasharvey94. The bilinear identity below is the two-column
case of Cauchy-Binet. It avoids dividing by a possibly zero pair determinant.
-/
open OMA.S_mo_26152
open scoped BigOperators Matrix
noncomputable section
namespace MeasurementFit

private theorem bilinear {m : ℕ} (a b u v : Fin m → ℝ) :
    (∑ i, ∑ j, wedge a b i j * wedge u v i j) =
      2 * (dot a u * dot b v - dot a v * dot b u) := by
  have term (i j : Fin m) : wedge a b i j * wedge u v i j =
      (a i*u i)*(b j*v j) - (a i*v i)*(b j*u j) -
      (b i*u i)*(a j*v j) + (b i*v i)*(a j*u j) := by unfold wedge; ring
  simp_rw [term, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp_rw [← Finset.sum_mul]
  unfold dot
  ring

private theorem masses {m : ℕ} (a b : Fin m → ℝ) : mass a b =
    2 * (dot a a * dot b b - dot a b * dot b a) := by
  simpa only [mass, pow_two] using bilinear a b a b

private theorem average_eq {m : ℕ} (a b u v : Fin m → ℝ) : average a b u v =
    2 * (dot a u * dot b v - dot a v * dot b u) / mass a b := by
  have term (s t : ℝ) : s^2 * (t/s) = s*t := by
    by_cases h : s = 0
    · simp [h]
    · field_simp
  simp only [average, term, bilinear]

private theorem sum_diff {m : ℕ} (p y z : Fin m → ℝ) :
    loss (fun i => p i + z i) y =
    loss p y + dot z z + 2 * dot (fun i => p i-y i) z := by
  have term (i : Fin m) : (p i+z i-y i)^2 =
    (p i-y i)^2 + z i*z i + 2*((p i-y i)*z i) := by ring
  simp [loss, dot, term, Finset.sum_add_distrib, Finset.mul_sum]

private theorem coord {m : ℕ} (a b y c : Fin m → ℝ) (x t : ℝ) :
    dot (fun i => a i*x+b i*t-y i) c = dot a c*x + dot b c*t - dot y c := by
  unfold dot
  simp_rw [sub_mul, add_mul, mul_right_comm (a _) x, mul_right_comm (b _) t]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul]

private theorem symmetry {m : ℕ} (a b : Fin m → ℝ) : dot a b = dot b a := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

private theorem planar {m : ℕ} (a b y : Fin m → ℝ) (hm : 0 < mass a b) (s t : ℝ) :
    loss (fun i => a i*average a b y b+b i*average a b a y) y ≤
      loss (fun i => a i*s+b i*t) y := by
  let x := average a b y b
  let w := average a b a y
  let p := fun i => a i*x+b i*w
  let r := fun i => p i-y i
  let z := fun i => a i*(s-x)+b i*(t-w)
  have solve : dot r a = 0 ∧ dot r b = 0 := by
    change dot (fun i => a i*x+b i*w-y i) a = 0 ∧ dot (fun i => a i*x+b i*w-y i) b = 0
    simp only [coord, x, w, average_eq, symmetry b a, symmetry y a, symmetry y b]
    constructor <;> field_simp [ne_of_gt hm] <;> rw [masses, symmetry b a] <;> ring
  have ortho : dot r z = 0 := by
    change (∑ i, r i*(a i*(s-x)+b i*(t-w))) = 0
    simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul]
    change dot r a * _ + dot r b * _ = 0
    rw [solve.1, solve.2]
    ring
  have split (i : Fin m) : a i*s+b i*t = p i + z i := by dsimp [p,z]; ring
  have pos : 0 ≤ dot z z := Finset.sum_nonneg (fun i _ => mul_self_nonneg (z i))
  change loss p y ≤ _
  simp_rw [split]
  rw [sum_diff p y z]
  change _ ≤ _ + _ + 2*dot r z
  linarith

private theorem general_fit {m d : ℕ} (A : Fin m → Fin d → ℝ) (x : Fin d → ℝ)
    (y : Fin m → ℝ) (normal : ∀ j, (∑ i, (prediction A x i-y i)*A i j) = 0)
    (h : Fin d → ℝ) : loss (prediction A (x+h)) y =
      loss (prediction A x) y + dot (prediction A h) (prediction A h) := by
  have linear : prediction A (x+h) = fun i => prediction A x i + prediction A h i := by
    funext i
    simp [prediction, dot, mul_add, Finset.sum_add_distrib]
  have orth : dot (fun i => prediction A x i - y i) (prediction A h) = 0 := by
    change (∑ i, (prediction A x i-y i)*(∑ j, A i j*h j)) = 0
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, normal]
    simp
  rw [linear, sum_diff, orth]
  ring

end MeasurementFit

namespace MeasurementVolume
variable {m d : ℕ}
abbrev Design (m d : ℕ) := Matrix (Fin m) (Fin d) ℝ
abbrev block (A : Design m d) (f : Fin d → Fin m) := A.submatrix f id
abbrev permCount (d : ℕ) : ℝ := Fintype.card (Equiv.Perm (Fin d))

private theorem mixed (A B : Design m d) :
    (Aᵀ * B).det = ∑ f : Fin d → Fin m, (block A f).det * ∏ i, B (f i) i := by
  have expand : (Aᵀ * B).det = ∑ f : Fin d → Fin m, ∑ s : Equiv.Perm (Fin d),
      ((s.sign : ℤ) : ℝ) * ∏ i, A (f i) (s i) * B (f i) i := by
    simp only [Matrix.det_apply', Matrix.mul_apply, Matrix.transpose_apply, Finset.prod_univ_sum,
      Finset.mul_sum, Fintype.piFinset_univ]
    rw [Finset.sum_comm]
  rw [expand]
  apply Finset.sum_congr rfl
  intro f _
  rw [← Matrix.det_transpose (block A f), Matrix.det_apply', Finset.sum_mul]
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Finset.prod_mul_distrib,
    mul_assoc]

theorem ordered_binet (A B : Design m d) :
    (∑ f : Fin d → Fin m, (block A f).det * (block B f).det) =
    permCount d * (Aᵀ * B).det := by
  classical
  have one (s : Equiv.Perm (Fin d)) :
      (∑ f : Fin d → Fin m, (block A f).det * (((s.sign : ℤ) : ℝ) * ∏ i, B (f (s i)) i)) =
       (Aᵀ * B).det := by
    rw [mixed]
    apply Fintype.sum_equiv (s.symm.arrowCongr (Equiv.refl (Fin m)))
    intro f
    change _ = (block A (f ∘ s)).det * ∏ i, B (f (s i)) i
    have permuted : (block A (f ∘ s)).det = ((s.sign : ℤ) : ℝ) * (block A f).det :=
      Matrix.det_permute s (block A f)
    rw [permuted]
    ring
  calc
    _ = ∑ s : Equiv.Perm (Fin d), ∑ f : Fin d → Fin m,
        (block A f).det * (((s.sign : ℤ) : ℝ) * ∏ i, B (f (s i)) i) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro f _
          rw [Matrix.det_apply' (block B f), Finset.mul_sum]
          rfl
    _ = _ := by simp [one, permCount]

theorem fit_identity (A : Design m d) (y : Fin m → ℝ)
    (full : (Aᵀ*A).det ≠ 0) (j : Fin d) :
    ((Aᵀ*A)⁻¹ *ᵥ (Aᵀ *ᵥ y)) j =
      (∑ f : Fin d → Fin m, (block A f).det^2 *
        ((block A f)⁻¹ *ᵥ (y ∘ f)) j) / (∑ f : Fin d → Fin m, (block A f).det^2) := by
  classical
  have replace (f : Fin d → Fin m) : block (A.updateCol j y) f =
      (block A f).updateCol j (y ∘ f) := by
    ext i k
    by_cases hk : k = j <;> simp [block, hk]
  have term (f : Fin d → Fin m) : (block A f).det^2 * ((block A f)⁻¹ *ᵥ (y ∘ f)) j =
      (block A f).det * (block (A.updateCol j y) f).det := by
    by_cases h : (block A f).det = 0
    · simp [h]
    · have cr := congrFun ((block A f).det_smul_inv_mulVec_eq_cramer (y ∘ f) (isUnit_iff_ne_zero.mpr h)) j
      change (block A f).det * ((block A f)⁻¹ *ᵥ (y ∘ f)) j = _ at cr
      rw [Matrix.cramer_apply, ← replace] at cr
      rw [pow_two, mul_assoc, cr]
  have denom : (∑ f : Fin d → Fin m, (block A f).det^2) = permCount d * (Aᵀ*A).det := by
    simpa only [pow_two] using ordered_binet A A
  have cr := congrFun ((Aᵀ*A).det_smul_inv_mulVec_eq_cramer (Aᵀ *ᵥ y) (isUnit_iff_ne_zero.mpr full)) j
  change (Aᵀ*A).det * ((Aᵀ*A)⁻¹ *ᵥ (Aᵀ *ᵥ y)) j = _ at cr
  rw [Matrix.cramer_apply] at cr
  have count : permCount d ≠ 0 := by unfold permCount; positivity
  simp_rw [term]
  rw [ordered_binet, denom, Matrix.mul_updateCol, ← cr]
  field_simp

end MeasurementVolume

open MeasurementFit in
theorem OMA.solution : type_of% @OMA.S_mo_26152.main := by
  constructor
  · intro m a b y hm
    dsimp only
    intro s t
    exact planar a b y hm s t
  · refine ⟨fun _ _ A y full j => MeasurementVolume.fit_identity A y full j, ?_⟩
    intro m d A x y hn h
    have ident := general_fit A x y hn h
    refine ⟨ident, ?_⟩
    intro k E hk lower upper
    apply (le_div_iff₀ hk).mpr
    linarith [mul_comm k (dot h h)]
