import OMAStatements.S_mo_163537

open OMA.S_mo_163537
open scoped RealInnerProductSpace

namespace RitzUpdate

private theorem dimension (n : ℕ) : Module.finrank ℝ (Space n) = n := by simp [Space]

private noncomputable def basis {n : ℕ} {T : Op n} (h : T.IsSymmetric) :=
  h.eigenvectorBasis (dimension n)

private theorem norm_coords {n : ℕ} {T : Op n} (h : T.IsSymmetric) (x : Space n) :
    ∑ i, ((basis h).repr x i)^2 = ‖x‖^2 := by
  simpa [OrthonormalBasis.repr_apply_apply] using (basis h).sum_sq_inner_right x

private theorem form_coords {n : ℕ} {T : Op n} (h : T.IsSymmetric) (x : Space n) :
    inner ℝ x (T x) = ∑ i, eig h i * ((basis h).repr x i)^2 := by
  rw [← (basis h).sum_inner_mul_inner x (T x)]
  apply Finset.sum_congr rfl; intro i _
  rw [real_inner_comm ((basis h) i) x, ← (basis h).repr_apply_apply x i,
    ← (basis h).repr_apply_apply (T x) i]
  change _ * (h.eigenvectorBasis (dimension n)).repr (T x) i = _
  rw [h.eigenvectorBasis_apply_self_apply (dimension n)]
  simp only [basis, eig, RCLike.ofReal_real_eq_id, id_eq]
  ring

private def pad {n : ℕ} (j : Fin n) : (Fin (j.val+1) → ℝ) →ₗ[ℝ] Space n where
  toFun c := WithLp.toLp 2 (fun i : Fin n =>
    if h : i ≤ j then c ⟨i.val,by omega⟩ else 0)
  map_add' c d := by ext i; by_cases h : i ≤ j <;> simp [h]
  map_smul' t c := by ext i; by_cases h : i ≤ j <;> simp [h]

private theorem crossing {n : ℕ} (U V : OrthonormalBasis (Fin n) ℝ (Space n)) (j : Fin n) :
    ∃ x : Space n, x ≠ 0 ∧ (∀ i, j < i → U.repr x i = 0) ∧
      (∀ i, i < j → V.repr x i = 0) := by
  let embed := U.repr.symm.toLinearEquiv.toLinearMap.comp (pad j)
  let test : (Fin (j.val+1) → ℝ) →ₗ[ℝ] (Fin j.val → ℝ) :=
    { toFun := fun c i => V.repr (embed c) ⟨i.val,lt_trans i.isLt j.isLt⟩
      map_add' := by intro c d; ext i; simp
      map_smul' := by intro t c; ext i; simp }
  have hnon : ¬ Function.Injective test := by
    intro hinj
    have := test.finrank_le_finrank_of_injective hinj
    simp at this
  obtain ⟨c,d,hcd,hn⟩ := Function.not_injective_iff.mp hnon
  let w := c-d
  have hw : w ≠ 0 := sub_ne_zero.mpr hn
  have h0 : test w = 0 := by simp [w,hcd]
  have he (i : Fin n) : U.repr (embed w) i =
      if h : i ≤ j then w ⟨i.val,by omega⟩ else 0 := by
    simp [embed, pad]
  refine ⟨embed w, ?_, ?_, ?_⟩
  · intro hz
    apply hw; funext q
    have hq := he ⟨q.val,by omega⟩
    simpa [hz,show (⟨q.val,by omega⟩ : Fin n) ≤ j by exact Nat.le_of_lt_succ q.isLt] using hq.symm
  · intro i hi; rw [he,dif_neg (by omega)]
  · intro i hi
    have h := congrFun h0 (⟨i.val,hi⟩ : Fin j.val)
    exact h

/-- Quadratic-form order implies coordinatewise order of the whole descending spectrum. -/
theorem eig_mono {n : ℕ} {A B : Op n} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (h : below A B) (j : Fin n) : eig hA j ≤ eig hB j := by
  obtain ⟨x,hx,ha,hb⟩ := crossing (basis hA) (basis hB) j
  have lo : eig hA j * ‖x‖^2 ≤ inner ℝ x (A x) := by
    rw [← norm_coords hA, Finset.mul_sum, form_coords hA]
    apply Finset.sum_le_sum; intro i _
    by_cases hi : i ≤ j
    · exact mul_le_mul_of_nonneg_right (hA.eigenvalues_antitone (dimension n) hi) (sq_nonneg _)
    · simp [ha i (lt_of_not_ge hi)]
  have up : inner ℝ x (B x) ≤ eig hB j * ‖x‖^2 := by
    rw [← norm_coords hB, Finset.mul_sum, form_coords hB]
    apply Finset.sum_le_sum; intro i _
    by_cases hi : j ≤ i
    · exact mul_le_mul_of_nonneg_right (hB.eigenvalues_antitone (dimension n) hi) (sq_nonneg _)
    · simp [hb i (lt_of_not_ge hi)]
  exact le_of_mul_le_mul_right (lo.trans ((h x).trans up)) (sq_pos_of_pos (norm_pos_iff.mpr hx))

private theorem add_same {n : ℕ} {A B : Op n} (h : below A B) (C : Op n) :
    below (C+A) (C+B) := by
  intro x; simpa only [LinearMap.add_apply, inner_add_right] using add_le_add (le_refl (inner ℝ x (C x))) (h x)

private theorem add_edit {n : ℕ} {A B : Op n} (h : below A B) (D : Op n) :
    below (A+D) (B+D) := by simpa only [add_comm D] using add_same h D

end RitzUpdate

theorem OMA.solution : type_of% @OMA.S_mo_163537.main := by
  intro n P C D a b hsP hPP hsC hPCP hsD hab
  have hP (x : Space n) : 0 ≤ inner ℝ x (P x) := by
    have hx : P (P x) = P x := DFunLike.congr_fun hPP x
    rw [← hx, ← hsP]; exact real_inner_self_nonneg
  have habP : below (a • P) (b • P) := by
    intro x; simpa [real_inner_smul_right] using mul_le_mul_of_nonneg_right hab (hP x)
  have scalar (t : ℝ) : P*(C+t • P)*P=t • P := by
    rw [mul_add, add_mul, hPCP, zero_add, mul_smul_comm, smul_mul_assoc, hPP, hPP]
  have endpoint (t : ℝ) (h1 : below (a • P) (t • P)) (h2 : below (t • P) (b • P)) :
      admissible P C a b (C+t • P) := by
    exact ⟨hsC.add (LinearMap.IsSymmetric.smul (by simp) hsP),
      by rw [scalar, add_sub_cancel_right], by rwa [scalar], by rwa [scalar]⟩
  refine ⟨endpoint a (fun _ => le_rfl) habP, endpoint b habP (fun _ => le_rfl), ?_⟩
  intro A hA hL hU hN j
  have eq : C+P*A*P=A := by rw [← hA.2.1, sub_add_cancel]
  have hlo := RitzUpdate.add_same hA.2.2.1 C
  have hup := RitzUpdate.add_same hA.2.2.2 C
  rw [eq] at hlo hup
  exact ⟨RitzUpdate.eig_mono hL hN (RitzUpdate.add_edit hlo D) j,
    RitzUpdate.eig_mono hN hU (RitzUpdate.add_edit hup D) j⟩
