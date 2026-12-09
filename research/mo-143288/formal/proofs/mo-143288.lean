import OMAStatements.S_mo_143288

open OMA.S_mo_143288 Set
open scoped BigOperators Matrix

private lemma norm_sq_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ normSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma quad_shift {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (x : Fin n → ℝ) :
    quad (shift L c) x = quad L x + c*normSq x := by
  have hdot : x ⬝ᵥ x = normSq x := by simp only [dotProduct, normSq, pow_two]
  simp only [quad, shift, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, hdot]

private lemma shift_compare {n : ℕ} (L P : Matrix (Fin n) (Fin n) ℝ) (α β c : ℝ)
    (hc : 0 ≤ c) (hL : ∀ x, 0 ≤ quad L x)
    (hP : ∀ x, α * quad L x ≤ quad P x ∧ quad P x ≤ β * quad L x) (x : Fin n → ℝ) :
    min α 1 * quad (shift L c) x ≤ quad (shift P c) x ∧
      quad (shift P c) x ≤ max β 1 * quad (shift L c) x := by
  have hp := hP x
  have hx := hL x
  have hc' := mul_nonneg hc (norm_sq_nonneg x)
  have hlo := mul_le_mul_of_nonneg_right (min_le_left α 1) hx
  have hlo' := mul_le_mul_of_nonneg_right (min_le_right α 1) hc'
  have hup := mul_le_mul_of_nonneg_right (le_max_left β 1) hx
  have hup' := mul_le_mul_of_nonneg_right (le_max_right β 1) hc'
  rw [quad_shift, quad_shift]
  constructor <;> linarith [hp.1, hp.2]

private lemma fiedler_shift {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (x : Fin n → ℝ) :
    FiedlerMin (shift L c) x ↔ FiedlerMin L x := by
  constructor <;> rintro ⟨hzero, hnorm, hmin⟩ <;> refine ⟨hzero, hnorm, fun y hy hyn => ?_⟩
  · have hh := hmin y hy hyn
    rw [quad_shift, quad_shift, hnorm, hyn] at hh
    linarith
  · rw [quad_shift, quad_shift, hnorm, hyn]
    exact add_le_add (hmin y hy hyn) le_rfl

private lemma inverse_action {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (lam c : ℝ) (x : Fin n → ℝ)
    (hlam : 0 ≤ lam) (hc : 0 < c) (h : L *ᵥ x = lam • x) :
    shift L c *ᵥ ((lam+c)⁻¹ • x) = x := by
  rw [Matrix.mulVec_smul, shift, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h,
    ← add_smul, smul_smul, inv_mul_cancel₀ (by positivity : lam+c ≠ 0), one_smul]

private lemma cauchy_real {n : ℕ} (x y : Fin n → ℝ) :
    |x ⬝ᵥ y| ≤ Real.sqrt (normSq x) * Real.sqrt (normSq y) := by
  have hsq : (x ⬝ᵥ y)^2 ≤ normSq x * normSq y := by
    unfold dotProduct normSq
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have hr : (Real.sqrt (normSq x) * Real.sqrt (normSq y))^2 = normSq x * normSq y := by
    rw [mul_pow, Real.sq_sqrt (norm_sq_nonneg x), Real.sq_sqrt (norm_sq_nonneg y)]
  rw [← hr] at hsq
  simpa only [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] using sq_le_sq.mp hsq

private lemma residual_bound {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (hc : 0 < c) (hL : ∀ x, 0 ≤ quad L x) (rhs exactSol approxSol : Fin n → ℝ)
    (hsol : shift L c *ᵥ exactSol = rhs) :
    Real.sqrt (normSq (exactSol-approxSol)) ≤
      Real.sqrt (normSq (rhs-shift L c *ᵥ approxSol))/c := by
  let e := exactSol-approxSol
  let r := rhs-shift L c *ᵥ approxSol
  have hEq : shift L c *ᵥ e = r := by rw [show e = exactSol-approxSol from rfl, Matrix.mulVec_sub, hsol]
  have hlow : c*normSq e ≤ e ⬝ᵥ r := by
    rw [← hEq, ← quad, quad_shift]
    exact le_add_of_nonneg_left (hL e)
  have htop := hlow.trans ((le_abs_self _).trans (cauchy_real e r))
  have h0 := Real.sqrt_nonneg (normSq e)
  rcases h0.eq_or_lt with he | he
  · change Real.sqrt (normSq e) ≤ Real.sqrt (normSq r)/c
    rw [← he]
    positivity
  · have hsq := Real.sq_sqrt (norm_sq_nonneg e)
    have hh : (Real.sqrt (normSq e)*c)*Real.sqrt (normSq e) ≤
        Real.sqrt (normSq r)*Real.sqrt (normSq e) := by
      rw [mul_comm (Real.sqrt (normSq e)) c, mul_assoc, ← pow_two, hsq,
        mul_comm (Real.sqrt (normSq r)) _]
      exact htop
    exact (le_div_iff₀ hc).mpr (le_of_mul_le_mul_right hh he)

private lemma symmetry_sum {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : ∀ i j, W i j = W j i) (T : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, W i j*T j i) = ∑ i, ∑ j, W i j*T i j := by
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hW j i]

private lemma sum_degree {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    (∑ i, ∑ j, W i j*(x i)^2) = ∑ i, (∑ j, W i j)*(x i)^2 := by
  simp only [Finset.sum_mul]

private lemma edge_eq_quad {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (hW : ∀ i j, W i j = W j i) (x : Fin n → ℝ) : quad (laplace W) x = edgeEnergy W x := by
  have hWq : quad W x = ∑ i, ∑ j, W i j*x i*x j := by
    simp only [quad, Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hdiag : quad (Matrix.diagonal (fun i => ∑ j, W i j)) x =
      ∑ i, (∑ j, W i j)*(x i)^2 := by
    simp only [quad, Matrix.mulVec_diagonal, dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsplit : quad (laplace W) x = quad (Matrix.diagonal (fun i => ∑ j, W i j)) x-quad W x := by
    simp only [laplace, quad, Matrix.sub_mulVec, dotProduct_sub]
  have hp (i j : Fin n) : W i j*(x i-x j)^2 =
      W i j*(x i)^2+W i j*(x j)^2-2*(W i j*x i*x j) := by ring
  have hswap := symmetry_sum W hW (fun i _ => (x i)^2)
  have hexp : (∑ i, ∑ j, W i j*(x i-x j)^2) =
      2*(∑ i, (∑ j, W i j)*(x i)^2)-2*quad W x := by
    simp_rw [hp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hswap, sum_degree, hWq]
    ring
  unfold edgeEnergy
  rw [hsplit,hdiag,hexp]
  ring

private lemma graph_bound {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (hpos : ∀ i j, 0 ≤ W i j) (hW : ∀ i j, W i j = W j i) (d : ℝ)
    (hd : ∀ i, (∑ j, W i j) ≤ d) (x : Fin n → ℝ) :
    quad (laplace W) x = edgeEnergy W x ∧ quad (laplace W) x ≤ 2*d*normSq x := by
  refine ⟨edge_eq_quad W hW x, ?_⟩
  rw [edge_eq_quad _ hW, edgeEnergy, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  have hbound : (∑ i, (∑ j, W i j)*(x i)^2) ≤ d*normSq x := by
    rw [normSq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)
  have ht : (∑ i, ∑ j, W i j*(x i-x j)^2) ≤
      ∑ i, ∑ j, 2*(W i j*(x i)^2+W i j*(x j)^2) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    have h := mul_le_mul_of_nonneg_left (show (x i-x j)^2 ≤ 2*((x i)^2+(x j)^2) by
      nlinarith [sq_nonneg (x i+x j)]) (hpos i j)
    linarith only [h]
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib] at ht
  rw [show (∑ i, ∑ j, W i j*(x j)^2) = ∑ i, ∑ j, W i j*(x i)^2 from
    symmetry_sum W hW (fun i _ => (x i)^2), sum_degree] at ht
  linarith only [ht,hbound]

section Factors

variable {n m : ℕ}
variable (S : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin m) (Fin m) ℝ)

private def moment (x : Fin n → ℝ) (a : Fin m) : ℝ := ∑ i, S i a*x i

private def second (x : Fin n → ℝ) (a : Fin m) : ℝ := ∑ i, S i a*(x i)^2

private def pairEnergy (x : Fin n → ℝ) (a b : Fin m) : ℝ :=
  ∑ i, ∑ j, (S i a*S j b)*(x i-x j)^2

private noncomputable def factorEnergy (x : Fin n → ℝ) : ℝ := (∑ a, ∑ b, B a b*pairEnergy S x a b)/2

private def variancePair (x : Fin n → ℝ) (y : Fin m → ℝ) (a b : Fin m) : ℝ :=
  mass S b*varianceAt S x a (y a) + mass S a*varianceAt S x b (y b) +
    mass S a*mass S b*(y a-y b)^2

private lemma pair_expand (x : Fin n → ℝ) (a b : Fin m) :
    pairEnergy S x a b = second S x a*mass S b+mass S a*second S x b-
      2*(moment S x a*moment S x b) := by
  have h (i j : Fin n) : (S i a*S j b)*(x i-x j)^2 =
      (S i a*(x i)^2)*S j b+S i a*(S j b*(x j)^2)-2*((S i a*x i)*(S j b*x j)) := by ring
  simp only [pairEnergy,h,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.sum_mul,second,mass,moment]

private lemma variance_expand (x : Fin n → ℝ) (a : Fin m) (y : ℝ) :
    varianceAt S x a y = second S x a-2*y*moment S x a+y^2*mass S a := by
  have h (i : Fin n) : S i a*(x i-y)^2 =
      S i a*(x i)^2-2*y*(S i a*x i)+y^2*S i a := by ring
  simp only [varianceAt,h,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,second,moment,mass]

private lemma mean_identity (hS : ∀ i a, 0 ≤ S i a) (x : Fin n → ℝ) (a : Fin m) :
    moment S x a = mass S a*mean S x a := by
  by_cases hm : mass S a = 0
  · have hz (i : Fin n) : S i a = 0 := by
      have hi : S i a ≤ mass S a := Finset.single_le_sum
        (f := fun j => S j a) (fun j _ => hS j a) (Finset.mem_univ i)
      exact le_antisymm (hi.trans_eq hm) (hS i a)
    simp [moment,hm,hz]
  · unfold mean moment
    field_simp

private lemma pair_at_mean (hS : ∀ i a, 0 ≤ S i a) (x : Fin n → ℝ) (a b : Fin m) :
    pairEnergy S x a b = variancePair S x (mean S x) a b := by
  rw [pair_expand,variancePair,variance_expand,variance_expand,
    mean_identity S hS x a,mean_identity S hS x b]
  ring

private lemma paired_lift (hB : ∀ a b, B a b = B b a) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    (∑ a, ∑ b, B a b*variancePair S x y a b)/2 = liftEnergy S B x y := by
  have hrow : (∑ a, ∑ b, B a b*(mass S b*varianceAt S x a (y a))) =
      ∑ a, degree S B a*varianceAt S x a (y a) := by
    simp only [degree,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hcol : (∑ a, ∑ b, B a b*(mass S a*varianceAt S x b (y b))) =
      ∑ a, ∑ b, B a b*(mass S b*varianceAt S x a (y a)) :=
    symmetry_sum B hB (fun a b => mass S b*varianceAt S x a (y a))
  have hlast : (∑ a, ∑ b, B a b*(mass S a*mass S b*(y a-y b)^2)) =
      ∑ a, ∑ b, B a b*mass S a*mass S b*(y a-y b)^2 := by
    simp only [mul_assoc]
  simp only [variancePair, mul_add, Finset.sum_add_distrib, hcol, hrow, hlast, liftEnergy]
  ring

private lemma pair_lower (hS : ∀ i a, 0 ≤ S i a) (x : Fin n → ℝ) (y : Fin m → ℝ) (a b : Fin m) :
    pairEnergy S x a b ≤ 3*variancePair S x y a b := by
  calc
    _ ≤ ∑ i, ∑ j, 3*((S i a*(x i-y a)^2)*S j b+S i a*S j b*(y a-y b)^2+
        S i a*(S j b*(y b-x j)^2)) := by
      unfold pairEnergy
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have hd : (x i-x j)^2 ≤ 3*((x i-y a)^2+(y a-y b)^2+(y b-x j)^2) := by
        nlinarith only [sq_nonneg ((x i-y a)-(y a-y b)), sq_nonneg ((x i-y a)-(y b-x j)),
          sq_nonneg ((y a-y b)-(y b-x j))]
      have hh := mul_le_mul_of_nonneg_left hd (mul_nonneg (hS i a) (hS j b))
      linarith only [hh]
    _ = _ := by
      have hs (j : Fin n) : (y b-x j)^2 = (x j-y b)^2 := by ring
      simp only [hs,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
      unfold variancePair varianceAt mass
      ring

private lemma factor_lower (hS : ∀ i a, 0 ≤ S i a) (hpos : ∀ a b, 0 ≤ B a b)
    (hB : ∀ a b, B a b = B b a) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    factorEnergy S B x ≤ 3*liftEnergy S B x y := by
  rw [← paired_lift S B hB, factorEnergy]
  have h : (∑ a, ∑ b, B a b*pairEnergy S x a b) ≤ 3*(∑ a, ∑ b, B a b*variancePair S x y a b) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
      have hh := mul_le_mul_of_nonneg_left (pair_lower S hS x y a b) (hpos a b)
      linarith only [hh]
  linarith only [h]

private lemma factor_at_mean (hS : ∀ i a, 0 ≤ S i a) (hB : ∀ a b, B a b = B b a) (x : Fin n → ℝ) :
    liftEnergy S B x (mean S x) = factorEnergy S B x := by
  rw [← paired_lift S B hB]
  simp only [factorEnergy, ← pair_at_mean S hS]

private lemma factor_entry (i j : Fin n) :
    adjacency S B i j = ∑ a, ∑ b, B a b*(S i a*S j b) := by
  simp only [adjacency,Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

private lemma adjacency_symm (hB : ∀ a b, B a b = B b a) (i j : Fin n) :
    adjacency S B i j = adjacency S B j i := by
  simp only [factor_entry]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [hB b a, mul_comm (S j b) (S i a)]

private lemma factor_edge (x : Fin n → ℝ) : edgeEnergy (adjacency S B) x = factorEnergy S B x := by
  unfold edgeEnergy factorEnergy
  congr 1
  simp only [factor_entry,pairEnergy,Finset.sum_mul,Finset.mul_sum]
  calc
    (∑ i, ∑ j, ∑ a, ∑ b, B a b*(S i a*S j b)*(x i-x j)^2) =
        ∑ ij : Fin n × Fin n, ∑ ab : Fin m × Fin m, B ab.1 ab.2*(S ij.1 ab.1*S ij.2 ab.2)*
          (x ij.1-x ij.2)^2 := by simp only [Fintype.sum_prod_type]
    _ = ∑ ab : Fin m × Fin m, ∑ ij : Fin n × Fin n, B ab.1 ab.2*(S ij.1 ab.1*S ij.2 ab.2)*
          (x ij.1-x ij.2)^2 := Finset.sum_comm
    _ = _ := by
      simp only [Fintype.sum_prod_type, mul_assoc]

private lemma mass_nonneg (hS : ∀ i a, 0 ≤ S i a) (a : Fin m) : 0 ≤ mass S a :=
  Finset.sum_nonneg (fun i _ => hS i a)

private lemma degree_nonneg (hS : ∀ i a, 0 ≤ S i a) (hB : ∀ a b, 0 ≤ B a b) (a : Fin m) :
    0 ≤ degree S B a := Finset.sum_nonneg fun b _ => mul_nonneg (hB a b) (mass_nonneg S hS b)

private lemma minimum_lift (hS : ∀ i a, 0 ≤ S i a) (hB : ∀ a b, 0 ≤ B a b) (x : Fin n → ℝ) :
    ∃ y : Fin m → ℝ, ∀ z, liftEnergy S B x y ≤ liftEnergy S B x z := by
  let R := ∑ i, |x i|
  have hR : 0 ≤ R := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  let clamp (r : ℝ) := max (-R) (min r R)
  have hfix (i : Fin n) : clamp (x i) = x i := by
    have hi : |x i| ≤ R := Finset.single_le_sum (f := fun j => |x j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    rw [abs_le] at hi
    unfold clamp
    rw [min_eq_left hi.2, max_eq_right hi.1]
  have hLip : LipschitzWith 1 clamp := (LipschitzWith.id.min_const R).const_max (-R)
  have hd (u v : ℝ) : (clamp u-clamp v)^2 ≤ (u-v)^2 := by
    apply sq_le_sq.mpr
    simpa [Real.dist_eq] using hLip.dist_le_mul u v
  have hbnd (z : Fin m → ℝ) : (fun a => clamp (z a)) ∈
      Icc (fun _ : Fin m => -R) (fun _ : Fin m => R) := by
    refine ⟨fun a => le_max_left _ _, fun a => ?_⟩
    exact max_le (by linarith) (min_le_right _ _)
  have hmono (z : Fin m → ℝ) : liftEnergy S B x (fun a => clamp (z a)) ≤ liftEnergy S B x z := by
    unfold liftEnergy
    apply add_le_add
    · apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ (degree_nonneg S B hS hB a)
      unfold varianceAt
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (by simpa only [hfix i] using hd (x i) (z a)) (hS i a)
    · apply div_le_div_of_nonneg_right _ (by norm_num)
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      exact mul_le_mul_of_nonneg_left (hd (z a) (z b))
        (mul_nonneg (mul_nonneg (hB a b) (mass_nonneg S hS a)) (mass_nonneg S hS b))
  have hcontinuous : Continuous (liftEnergy S B x) := by
    unfold liftEnergy varianceAt
    fun_prop
  obtain ⟨y, _, hy⟩ := isCompact_Icc.exists_isMinOn ⟨_,hbnd (fun _ => 0)⟩ hcontinuous.continuousOn
  exact ⟨y, fun z => (hy (hbnd z)).trans (hmono z)⟩

private lemma diagonal_minimum (hS : ∀ i a, 0 ≤ S i a) (hB : ∀ a b, 0 ≤ B a b)
    (hdiag : ∀ a b, a ≠ b → B a b = 0) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    liftEnergy S B x (mean S x) ≤ liftEnergy S B x y := by
  have hg (z : Fin m → ℝ) : (∑ a, ∑ b, B a b*mass S a*mass S b*(z a-z b)^2) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    by_cases hh : a = b
    · simp [hh]
    · simp [hdiag a b hh]
  have hv (a : Fin m) : varianceAt S x a (y a) =
      varianceAt S x a (mean S x a) + mass S a*(y a-mean S x a)^2 := by
    rw [variance_expand,variance_expand,mean_identity S hS]
    ring
  simp only [liftEnergy,hg,zero_div,add_zero]
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (degree_nonneg S B hS hB a)
  rw [hv]
  exact le_add_of_nonneg_right (mul_nonneg (mass_nonneg S hS a) (sq_nonneg _))

private lemma factor_solution (hS : ∀ i a, 0 ≤ S i a) (hB : ∀ a b, 0 ≤ B a b)
    (hSym : ∀ a b, B a b = B b a) (x : Fin n → ℝ) :
    let E := quad (laplace (adjacency S B)) x
    liftEnergy S B x (mean S x) = E ∧ (∀ y, E ≤ 3*liftEnergy S B x y) ∧
    (∃ y, (∀ z, liftEnergy S B x y ≤ liftEnergy S B x z) ∧
      ∀ c, 0 ≤ c →
        (E+c*normSq x)/3 ≤ liftEnergy S B x y+c*normSq x ∧
        liftEnergy S B x y+c*normSq x ≤ E+c*normSq x) ∧
    ((∀ a b, a ≠ b → B a b = 0) → ∀ y, liftEnergy S B x (mean S x) ≤ liftEnergy S B x y) := by
  dsimp only
  rw [edge_eq_quad _ (adjacency_symm S B hSym), factor_edge]
  have hmean := factor_at_mean S B hS hSym x
  have hlo (y : Fin m → ℝ) := factor_lower S B hS hB hSym x y
  obtain ⟨y,hy⟩ := minimum_lift S B hS hB x
  refine ⟨hmean, hlo, ⟨y,hy,fun c hc => ?_⟩, fun hd y => diagonal_minimum S B hS hB hd x y⟩
  constructor
  · linarith [hlo y, mul_nonneg hc (norm_sq_nonneg x)]
  · rw [← hmean]
    exact add_le_add (hy _) le_rfl

end Factors

private lemma sharp_example :
    ((quad (laplace (adjacency (1 : Matrix (Fin 2) (Fin 2) ℝ) exampleB)) ![1, -1] = 4) ∧
      (liftEnergy (1 : Matrix (Fin 2) (Fin 2) ℝ) exampleB ![1,-1] ![1/3,-1/3] = 4/3)) := by
  constructor
  · have hs (i j : Fin 2) : exampleB i j = exampleB j i := by
      fin_cases i <;> fin_cases j <;> simp [exampleB]
    rw [edge_eq_quad _ (adjacency_symm _ _ hs)]
    norm_num [edgeEnergy,adjacency,exampleB,Fin.sum_univ_two]
  · norm_num [liftEnergy,degree,varianceAt,mass,exampleB,Fin.sum_univ_two,Matrix.one_apply]

theorem OMA.solution : type_of% @OMA.S_mo_143288.main := by
  exact ⟨shift_compare, fiedler_shift, inverse_action, residual_bound, graph_bound,
    factor_solution, sharp_example⟩
