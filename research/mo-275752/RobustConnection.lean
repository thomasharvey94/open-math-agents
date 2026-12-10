import OMAStatements.S_mo_275752
import MaskRobust

open Matrix Finset Filter OMA.S_mo_275752
open scoped Matrix Topology

namespace RobustConnection
noncomputable section

variable {n : ℕ}

def blockRows (m : Missing n) : Matrix (Observed m ⊕ Unit) (Fin n) ℝ :=
  fun a i => Sum.elim (fun j : Observed m => if i=j.1 then 1 else 0)
    (fun _ => if i ∈ m then 1 else 0) a

private lemma gram (C : Covariance n) (hc : C.PosSemidef) (m : Missing n) :
    maskLMI C m 0 = blockRows m * C * (blockRows m)ᴴ := by
  have symm (i j) : C j i = C i j := by simpa using congrFun (congrFun hc.isHermitian i) j
  ext a b
  cases a with
  | inl i =>
    cases b with
    | inl j => simp [maskLMI,observedBlock,blockRows,Matrix.mul_apply]
    | inr j => simp [maskLMI,crossColumn,blockRows,Matrix.mul_apply,
        mul_ite,ite_mul]
  | inr i =>
    cases b with
    | inl j =>
      simp [maskLMI,crossColumn,blockRows,Matrix.mul_apply,mul_ite,ite_mul]
      apply sum_congr rfl
      intro k hk
      exact symm _ _
    | inr j =>
      cases i; cases j
      simp [maskLMI,missingTotal,blockRows,Matrix.mul_apply,mul_ite,ite_mul]
      exact Finset.sum_comm

/-- The Schur-complement step follows Kay0k1's upstream proof of MO 275752. -/
private lemma hypograph (C : Covariance n) (hc : C.PosDef) (m : Missing n) (t : ℝ) :
    (maskLMI C m t).PosSemidef ↔ t ≤ maskRisk C m := by
  have hA : (observedBlock C m).PosDef := hc.submatrix Subtype.val_injective
  let _ : Invertible (observedBlock C m) := hA.isUnit.invertible
  rw [maskLMI, PosDef.fromBlocks₁₁ _ _ hA]
  have heq : diagonal (fun _ : Unit => missingTotal C m - t) -
      (crossColumn C m)ᴴ * (observedBlock C m)⁻¹ * crossColumn C m =
      diagonal (fun _ : Unit => maskRisk C m - t) := by
    ext i j; cases i; cases j; simp [maskRisk]; ring
  rw [heq, posSemidef_diagonal_iff]
  simp [sub_nonneg]

theorem mask_nonneg (C : Covariance n) (hc : C.PosDef) (m : Missing n) :
    0 ≤ maskRisk C m := by
  apply (hypograph C hc m 0).mp
  rw [gram C hc.posSemidef m]
  exact hc.posSemidef.mul_mul_conjTranspose_same _

def total (C : Covariance n) : ℝ := ∑ i, ∑ j, C i j
def rowSum (C : Covariance n) (i : Fin n) : ℝ := ∑ j, C i j

private lemma shift_lmi (C : Covariance n) (m : Missing n) (t : ℝ) :
    maskLMI C m t = maskLMI C m 0 - t • Matrix.single (Sum.inr ()) (Sum.inr ()) 1 := by
  ext a b
  rcases a with a|⟨⟩ <;> rcases b with b|⟨⟩ <;> simp [maskLMI]

theorem predictor_bound (C : Covariance n) (hc : C.PosDef) (m : Missing n)
    (x : Fin n → ℝ) (hx : ∀ i ∈ m, x i = 1) :
    maskRisk C m ≤ x ⬝ᵥ C *ᵥ x := by
  let z : Observed m ⊕ Unit → ℝ := Sum.elim (fun i => x i.val) (fun _ => 1)
  have hvec : (blockRows m)ᵀ *ᵥ z = x := by
    funext i
    by_cases hi : i ∈ m
    · have no (j : Observed m) : i ≠ j.1 := fun h => j.2 (h ▸ hi)
      simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,blockRows,z,hi,no,hx _ hi]
    · let k : Observed m := ⟨i,hi⟩
      have eq (j : Observed m) : i = j.val ↔ j = k := by
        constructor
        · intro h; apply Subtype.ext; exact h.symm
        · rintro rfl; rfl
      simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,blockRows,z,hi,eq,ite_mul,k]
  have hp := ((hypograph C hc m _).mpr le_rfl).dotProduct_mulVec_nonneg z
  rw [shift_lmi,gram C hc.posSemidef m,Matrix.sub_mulVec,dotProduct_sub] at hp
  have hgram : z ⬝ᵥ ((blockRows m*C*(blockRows m)ᴴ) *ᵥ z) = x ⬝ᵥ C *ᵥ x := by
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial,← Matrix.mulVec_mulVec,hvec]
    rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,hvec]
  change 0 ≤ z ⬝ᵥ ((blockRows m*C*(blockRows m)ᴴ) *ᵥ z) -
    z ⬝ᵥ ((maskRisk C m • Matrix.single (Sum.inr ()) (Sum.inr ()) 1) *ᵥ z) at hp
  rw [hgram] at hp
  have hz : z ⬝ᵥ Pi.single (Sum.inr ()) (maskRisk C m) = maskRisk C m := by
    rw [dotProduct_single]; simp [z]
  have hh : z ⬝ᵥ Pi.single (Sum.inr ()) (maskRisk C m) ≤ x ⬝ᵥ C *ᵥ x := by
    simpa [z,Matrix.single_mulVec,dotProduct_smul,Pi.single] using sub_nonneg.mp hp
  exact hz ▸ hh

private lemma one_quad (C : Covariance n) : (1 : Fin n → ℝ) ⬝ᵥ C *ᵥ 1 = total C := by
  simp [Matrix.mulVec,dotProduct,total]

theorem always (C : Covariance n) (hc : C.PosDef) (m : Missing n) :
    maskRisk C m ≤ total C := by
  simpa only [one_quad] using predictor_bound C hc m 1 (fun _ _ => rfl)

theorem one_observed (C : Covariance n) (hc : C.PosDef) (hd : isCorrelation C)
    (m : Missing n) (i : Fin n) (hi : i ∉ m) :
    maskRisk C m ≤ total C - (rowSum C i)^2 := by
  let e : Fin n → ℝ := Pi.single i 1
  let c := rowSum C i
  have hm (j) (hj : j ∈ m) : ((1 : Fin n → ℝ) - c • e) j = 1 := by
    have ne : j ≠ i := fun h => hi (h ▸ hj)
    simp [e,ne]
  apply (predictor_bound C hc m _ hm).trans_eq
  have symm (j) : C j i = C i j := by
    simpa using congrFun (congrFun hc.isHermitian i) j
  have a : (1 : Fin n → ℝ) ⬝ᵥ C *ᵥ e = c := by
    simp [e,c,rowSum,Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite,symm]
  have b : e ⬝ᵥ C *ᵥ (1 : Fin n → ℝ) = c := by
    simp only [e,single_dotProduct,one_mul]
    simp [c,rowSum,Matrix.mulVec,dotProduct]
  have d : e ⬝ᵥ C *ᵥ e = 1 := by simp [e,hd i]
  simp only [Matrix.mulVec_sub,sub_dotProduct,dotProduct_sub,Matrix.mulVec_smul,
    dotProduct_smul,smul_dotProduct,smul_eq_mul,one_quad,a,b,d]
  change _ = total C - c^2
  ring

theorem actual_grid_risk {W : Type*} [Fintype W] (m : W → Missing 100)
    (p : W → ℝ) (hp : ∀ w, 0 ≤ p w) (mass : ∑ w, p w = 1)
    (hm : ∀ i, ∑ w, (if i ∉ m w then p w else 0) = MaskRobust.response i)
    (C : Covariance 100) (hc : C.PosDef) (hd : isCorrelation C) :
    ∑ w, p w * maskRisk C (m w) ≤ 5000 - (10000-total C)^2/20000 := by
  apply MaskRobust.weighted_grid_risk (fun w => (m w)ᶜ) p hp mass
    (fun i => by simpa using hm i) (rowSum C) (total C) rfl
    (fun w => maskRisk C (m w)) (fun w => always C hc (m w))
  intro w i hi
  exact one_observed C hc hd _ i (by simpa using hi)

def cutoff (i : Fin 100) : Fin 990 := ⟨99+4*i.val,by omega⟩

def nested (w : Fin 990) : Missing 100 := Finset.univ.filter (fun i => cutoff i ≤ w)

private lemma indicator_sum {A : Type*} [Fintype A] [DecidableEq A] (s : Finset A) (a : ℝ) :
    (∑ w, if w ∈ s then a else 0) = (s.card : ℝ)*a := by
  rw [← sum_filter]
  simp

theorem nested_marginal (i : Fin 100) :
    (∑ w : Fin 990, if i ∉ nested w then (1/990 : ℝ) else 0) = MaskRobust.response i := by
  have he (w : Fin 990) : i ∉ nested w ↔ w ∈ Finset.Iio (cutoff i) := by simp [nested]
  simp_rw [he]
  rw [indicator_sum,Fin.card_Iio]
  simp only [cutoff,MaskRobust.response,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

def equi (ε : ℝ) : Covariance 100 :=
  (1-ε) • Matrix.vecMulVec (1 : Fin 100 → ℝ) 1 + ε • (1 : Covariance 100)

theorem equi_pos {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) : (equi ε).PosDef := by
  have h : (Matrix.vecMulVec (1 : Fin 100 → ℝ) 1).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (1 : Fin 100 → ℝ)
  exact Matrix.PosDef.posSemidef_add (h.smul (sub_nonneg.mpr he1)) (Matrix.PosDef.one.smul he)

theorem equi_diag (ε : ℝ) : isCorrelation (equi ε) := by
  intro i
  simp [equi,Matrix.vecMulVec,smul_eq_mul]

theorem equi_total (ε : ℝ) : total (equi ε) = 10000-9900*ε := by
  simp [total,equi,Matrix.vecMulVec,smul_eq_mul,Matrix.one_apply,mul_ite,sum_add_distrib]
  ring

theorem none_observed (C : Covariance n) : maskRisk C univ = total C := by
  let _ : IsEmpty (Observed (univ : Missing n)) := ⟨fun i => i.2 (mem_univ _)⟩
  simp [maskRisk,missingTotal,total,Matrix.mul_apply]

private lemma total_on_last_half (w : Fin 990) (h : (495 : Fin 990) ≤ w) : nested w = univ := by
  apply Finset.eq_univ_of_forall
  intro i
  simp only [nested,mem_filter,mem_univ,true_and]
  apply le_trans _ h
  change 99+4*i.val ≤ 495
  omega

theorem nested_lower {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    5000-4950*ε ≤ ∑ w : Fin 990, (1/990 : ℝ)*maskRisk (equi ε) (nested w) := by
  have hp := equi_pos he he1
  have count :
      (∑ w : Fin 990, if w ∈ Finset.Ici (495 : Fin 990) then (1/990 : ℝ)*total (equi ε) else 0)
        = 5000-4950*ε := by
    rw [indicator_sum,Fin.card_Ici,equi_total]
    change (495:ℝ)*((1/990)*(10000-9900*ε))=5000-4950*ε
    ring
  rw [← count]
  apply sum_le_sum
  intro w _
  by_cases h : (495 : Fin 990) ≤ w
  · simp [h,total_on_last_half w h,none_observed]
  · simp [h,mask_nonneg _ hp _]

/-- All attainable sum risks under the marginal response profile. Finite auxiliary
outcomes cover arbitrary joint mask laws because the set of masks is finite. -/
def attainable : Set ℝ := {v | ∃ (k : ℕ) (m : Fin k → Missing 100) (p : Fin k → ℝ)
    (C : Covariance 100), (∀ w, 0 ≤ p w) ∧ (∑ w, p w = 1) ∧
    (∀ i, ∑ w, (if i ∉ m w then p w else 0) = MaskRobust.response i) ∧
    C.PosDef ∧ isCorrelation C ∧ v = ∑ w, p w*maskRisk C (m w)}

set_option maxRecDepth 8192 in
theorem sharp : IsLUB attainable 5000 := by
  constructor
  · rintro _ ⟨_,m,p,C,hp,hm,hg,hc,hd,rfl⟩
    have h := actual_grid_risk m p hp hm hg C hc hd
    nlinarith [sq_nonneg (10000-total C)]
  · intro U hU
    by_contra! h
    let ε := min (1 : ℝ) ((5000-U)/9900)
    have he : 0 < ε := lt_min zero_lt_one (by linarith)
    have h1 : ε ≤ 1 := min_le_left _ _
    have heU : ε ≤ (5000-U)/9900 := min_le_right _ _
    have hval : (∑ w : Fin 990, (1/990 : ℝ)*maskRisk (equi ε) (nested w)) ∈ attainable :=
      ⟨990,nested,fun _ => 1/990,equi ε,fun _ => by norm_num,by rw [sum_const,card_univ,Fintype.card_fin]; norm_num,nested_marginal,
        equi_pos he h1,equi_diag ε,rfl⟩
    have hb := hU hval
    have hl := nested_lower he h1
    linarith

#print axioms predictor_bound
#print axioms one_observed
#print axioms sharp

end
end RobustConnection
