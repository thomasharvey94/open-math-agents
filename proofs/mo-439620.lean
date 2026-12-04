import OMAStatements.S_mo_439620

/-! Proof for kaisong's symmetric update question, https://mathoverflow.net/questions/439620
(CC BY-SA 4.0). Credit: @thomasharvey94. -/
open Matrix Finset OMA.S_mo_439620
open scoped Matrix.Norms.Frobenius Matrix
noncomputable section
namespace SymQRProof

theorem lift_eq {n} (Q R : Mat n) : lifted Q R = symmetricPart (Q*R) := by
  simp [lifted,stack,exchange,symmetricPart,Matrix.fromBlocks_mul_fromRows,
    Matrix.fromCols_mul_fromRows,Matrix.transpose_fromRows,Matrix.transpose_mul]

theorem symm_id {n} (A : Mat n) : (symmetricPart A)ᵀ = symmetricPart A := by
  simp [symmetricPart,add_comm]

theorem symm_of_symm {n} {A : Mat n} (h : Aᵀ=A) : symmetricPart A=A := by
  ext i j
  simp only [symmetricPart,h,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  ring

theorem symm_add {n} (A B : Mat n) : symmetricPart (A+B) = symmetricPart A + symmetricPart B := by
  unfold symmetricPart; rw [Matrix.transpose_add]; module

theorem symm_sub {n} (A B : Mat n) : symmetricPart (A-B) = symmetricPart A - symmetricPart B := by
  unfold symmetricPart; rw [Matrix.transpose_sub]; module

theorem rank_symm {n} (c : ℝ) (v : Fin n → ℝ) : (rankStep c v)ᵀ = rankStep c v := by
  ext i j; simp [rankStep,vecMulVec,mul_comm]

theorem contraction {n} (E : Mat n) : ‖symmetricPart E‖ ≤ ‖E‖ := by
  rw [symmetricPart,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  have h := norm_add_le E Eᵀ
  rw [Matrix.frobenius_norm_transpose] at h
  linarith

theorem one_step {n} (A B : Mat n) (c : ℝ) (v : Fin n → ℝ) :
    ‖symmetricPart B-(symmetricPart A+rankStep c v)‖ ≤ ‖B-(A+rankStep c v)‖ := by
  have h := contraction (B - (A+rankStep c v))
  simpa only [symm_sub,symm_add,symm_of_symm (rank_symm c v)] using h

theorem accumulated {n} (A Q R : ℕ → Mat n) (v : ℕ → Fin n → ℝ) (c δ : ℕ → ℝ)
    (ha : ∀ i, A (i+1) = A i + rankStep (c i) (v i))
    (he : ∀ i, ‖Q (i+1)*R (i+1) - (Q i*R i+rankStep (c i) (v i))‖ ≤ δ i) (t : ℕ) :
    ‖lifted (Q t) (R t)-A t‖ ≤ ‖lifted (Q 0) (R 0)-A 0‖ + ∑ i ∈ range t, δ i := by
  simp only [lift_eq] at *
  induction t with
  | zero => simp
  | succ t ih =>
    have h := (one_step (Q t*R t) (Q (t+1)*R (t+1)) (c t) (v t)).trans (he t)
    have hh : symmetricPart (Q (t+1)*R (t+1))-A (t+1) =
       (symmetricPart (Q (t+1)*R (t+1))-(symmetricPart (Q t*R t)+rankStep (c t) (v t)))+
       (symmetricPart (Q t*R t)-A t) := by rw [ha t]; abel
    rw [hh,sum_range_succ]
    exact (norm_add_le _ _).trans (by linarith)

private theorem innerF_smul {n} (A B : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) :
    innerF (a • A) B = a*innerF A B := by
  simp [innerF,mul_sum,mul_assoc]
private theorem innerF_add {n} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    innerF (A+B) C = innerF A C + innerF B C := by simp [innerF,add_mul,sum_add_distrib]
private theorem innerF_sub {n} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    innerF (A-B) C = innerF A C - innerF B C := by simp [innerF,sub_mul,sum_sub_distrib]
private theorem innerF_comm {n} (A B : Matrix (Fin n) (Fin n) ℝ) : innerF A B = innerF B A := by
  simp [innerF,mul_comm]
private theorem outerF {n} (u v w z : Fin n → ℝ) :
    innerF (vecMulVec u v) (vecMulVec w z) = (u ⬝ᵥ w)*(v ⬝ᵥ z) := by
  unfold innerF dotProduct
  rw [sum_mul]; apply sum_congr rfl; intro i _
  rw [mul_sum]; apply sum_congr rfl; intro j _
  simp [vecMulVec]; ring

theorem repair_symm {n} (x r : Fin n → ℝ) : (repair x r)ᵀ = repair x r := by
  ext i j
  simp [repair,vecMulVec]; ring

theorem repair_action {n} (x r : Fin n → ℝ) (hs : x ⬝ᵥ x ≠ 0) : repair x r *ᵥ x = r := by
  simp only [repair,Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  ext i
  simp [Pi.smul_apply,smul_eq_mul, dotProduct_comm r x]
  field_simp; ring

theorem repair_energy {n} (x r : Fin n → ℝ) (hs : x ⬝ᵥ x ≠ 0) :
    innerF (repair x r) (repair x r) = 2*(r ⬝ᵥ r)/(x ⬝ᵥ x) - ((x ⬝ᵥ r)/(x ⬝ᵥ x))^2 := by
  have hn (A : Matrix (Fin n) (Fin n) ℝ) :
    innerF A (repair x r) = (1/(x ⬝ᵥ x))*(innerF A (vecMulVec r x)+innerF A (vecMulVec x r))-
      ((x ⬝ᵥ r)/(x ⬝ᵥ x)^2)*innerF A (vecMulVec x x) := by
    rw [innerF_comm A,repair,innerF_sub,innerF_smul,innerF_add,innerF_smul]
    simp only [innerF_comm A]
  rw [hn]
  simp only [repair,innerF_sub,innerF_smul,innerF_add,outerF,dotProduct_comm r x]
  field_simp; ring

private theorem transposeS {n} (A : Mat n) (u v : Fin n → ℝ) :
    u ⬝ᵥ (Aᵀ *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  simp only [Matrix.mulVec,dotProduct,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  simp [Matrix.transpose_apply]; ring

theorem spectral_transfer {n} (E : Mat n) (κ : ℝ)
    (h : ∀ x y : Fin n → ℝ, |x ⬝ᵥ (E *ᵥ y)| ≤ κ * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y)) :
    ∀ x y : Fin n → ℝ, |x ⬝ᵥ (symmetricPart E *ᵥ y)| ≤ κ * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
  intro x y
  simp only [symmetricPart,Matrix.smul_mulVec,Matrix.add_mulVec,dotProduct_smul,dotProduct_add,
    smul_eq_mul,transposeS,abs_mul]
  rw [abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  have ha := h x y; have hb := h y x
  have hc := abs_add_le (x ⬝ᵥ (E *ᵥ y)) (y ⬝ᵥ (E *ᵥ x))
  nlinarith

theorem solve_certificate {n} (Q R : Mat n) (x y : Fin n → ℝ) (hx : x ⬝ᵥ x ≠ 0) :
    let S := lifted Q R
    let r := y-S *ᵥ x
    let H := repair x r
    (S+H)ᵀ = S+H ∧ (S+H) *ᵥ x = y ∧
      innerF H H = 2*(r ⬝ᵥ r)/(x ⬝ᵥ x)-((x ⬝ᵥ r)/(x ⬝ᵥ x))^2 := by
  dsimp only
  refine ⟨?_, ?_, repair_energy _ _ hx⟩
  · rw [Matrix.transpose_add,repair_symm,lift_eq,symm_id]
  · rw [Matrix.add_mulVec,repair_action _ _ hx]; abel

private theorem fouter {n} (A : Mat n) (u v : Fin n → ℝ) :
    innerF (vecMulVec u v) A = u ⬝ᵥ (A *ᵥ v) := by
  simp only [innerF,Matrix.mulVec,dotProduct,mul_sum]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  simp [vecMulVec]; ring

private theorem repair_orth {n} (A : Mat n) (x r : Fin n → ℝ) (ha : Aᵀ=A) (hz : A *ᵥ x=0) :
    innerF (repair x r) A=0 := by
  have hxr : x ⬝ᵥ (A *ᵥ r)=0 := by rw [← ha,transposeS,hz]; simp
  have hrx : innerF (vecMulVec r x) A=0 := by rw [fouter,hz]; simp
  have hxx : innerF (vecMulVec x x) A=0 := by rw [fouter,hz]; simp
  have hxrr : innerF (vecMulVec x r) A=0 := by rw [fouter,hxr]
  have distrib (G H : Mat n) (s t : ℝ) : innerF (s • G-t • H) A=s*innerF G A-t*innerF H A := by
    simp [innerF,sub_mul,mul_sum,sum_sub_distrib,mul_assoc]
  rw [repair,distrib]
  have hsum : innerF (vecMulVec r x+vecMulVec x r) A = innerF (vecMulVec r x) A+innerF (vecMulVec x r) A := by
    simp [innerF,add_mul,sum_add_distrib]
  simp [hsum,hrx,hxx,hxrr]

theorem least_repair {n} (x r : Fin n → ℝ) (hx : x ⬝ᵥ x ≠ 0) (A : Mat n) (ha : Aᵀ=A) (hr : A *ᵥ x=r) :
    innerF (repair x r) (repair x r) ≤ innerF A A := by
  let H := repair x r
  let D := A-H
  have hd : Dᵀ=D := by simp [D,H,Matrix.transpose_sub,ha,repair_symm]
  have hz : D *ᵥ x=0 := by simp [D,H,Matrix.sub_mulVec,hr,repair_action _ _ hx]
  have ho : innerF H D=0 := repair_orth _ _ _ hd hz
  have hn : 0 ≤ innerF D D := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_self_nonneg _))
  have hadd : A = H+D := by dsimp [D]; abel
  have e : innerF A A = innerF H H + 2*innerF H D + innerF D D := by
    rw [hadd]; simp only [innerF,Matrix.add_apply,add_mul,mul_add,sum_add_distrib]
    have hswap : (∑ i, ∑ j, D i j * H i j) = ∑ i, ∑ j, H i j*D i j := by simp only [mul_comm]
    rw [hswap]; ring
  change innerF H H ≤ innerF A A
  linarith

end SymQRProof

open SymQRProof in
theorem OMA.solution : type_of% @OMA.S_mo_439620.main := by
  refine ⟨?_, fun _ => one_step, fun _ => spectral_transfer, fun _ => accumulated,
    fun _ => solve_certificate, fun _ => least_repair⟩
  intro n Q R
  exact ⟨lift_eq Q R, by rw [lift_eq,symm_id], fun h => (lift_eq Q R).trans (symm_of_symm h)⟩
