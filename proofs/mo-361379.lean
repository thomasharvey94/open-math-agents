import OMAStatements.S_mo_361379

/-! A proof of the proposed statement in PR #137310 by @thomasharvey94.
The separation of distinct solutions gives disjoint open ℓ¹ balls. Their total
volume is bounded by that of the rectangle obtained by enlarging each side.
-/
section
open Set MeasureTheory Finset
open scoped BigOperators
noncomputable section
namespace Oblong

def cross {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : Set (Fin n → ℝ) :=
  {y | ∑ i, |y i-x i| < t}

lemma cross_meas {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : MeasurableSet (cross x t) := by
  apply isOpen_lt _ continuous_const |>.measurableSet
  fun_prop

lemma cross_volume {n : ℕ} [NeZero n] (x : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (cross x t) = (2*t)^n / n.factorial := by
  let S := {y : Fin n → ℝ | ∑ i, |y i| < t}
  have hS : MeasurableSet S := by
    apply isOpen_lt _ continuous_const |>.measurableSet
    fun_prop
  have shift : volume (cross x t) = volume S :=
    (measurePreserving_sub_right volume x).measure_preimage hS.nullMeasurableSet
  have v := volume_sum_rpow_lt (Fin n) (p := 1) (le_refl _) t
  have g : Real.Gamma (1 + 1) = 1 := by
    simpa using Real.Gamma_nat_eq_factorial 1
  rw [measureReal_def, shift]
  simp only [div_one, Real.rpow_one, Fintype.card_fin] at v
  rw [show volume S = _ from v, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal ht, g, Real.Gamma_nat_eq_factorial,
    ENNReal.toReal_ofReal (by positivity)]
  ring

lemma packing {n : ℕ} [NeZero n] (P : Finset (Fin n → ℝ)) (N : Fin n → ℝ)
    {t : ℝ} (ht : 0<t) (hN : ∀ i, 0 ≤ N i)
    (box : ∀ x ∈ P, ∀ i, N i ≤ x i ∧ x i ≤ 2*N i)
    (sep : ∀ x ∈ P, ∀ y ∈ P, x≠y → 2*t ≤ ∑ i, |x i-y i|) :
    P.card * ((2*t)^n / (n.factorial:ℝ)) ≤ ∏ i, (N i+2*t) := by
  classical
  have disj : (P:Set (Fin n → ℝ)).PairwiseDisjoint (fun x => cross x t) := by
    intro x hx y hy hne
    apply Set.disjoint_left.mpr
    intro z hz hz'
    change (∑ i, |z i-x i|) < t at hz
    change (∑ i, |z i-y i|) < t at hz'
    have H : (∑ i, |x i-y i|) ≤ (∑ i, |z i-x i|) + ∑ i, |z i-y i| := by
      rw [←sum_add_distrib]
      apply sum_le_sum
      intro i _
      simpa only [abs_sub_comm (x i) (z i)] using abs_sub_le (x i) (z i) (y i)
    linarith [sep x hx y hy hne]
  let lo := fun i => N i-t
  let hi := fun i => 2*N i+t
  have incl : (⋃ x ∈ P, cross x t) ⊆ Icc lo hi := by
    intro z hz
    obtain ⟨x,hx,hz⟩ := mem_iUnion₂.mp hz
    change (∑ i, |z i-x i|) < t at hz
    have localB (i) : |z i-x i|<t :=
      (single_le_sum (f:=fun j => |z j-x j|) (fun j _ => abs_nonneg _) (mem_univ i)).trans_lt hz
    constructor
    · intro i
      dsimp [lo]
      linarith [(box x hx i).1, (abs_lt.mp (localB i)).1]
    · intro i
      dsimp [hi]
      linarith [(box x hx i).2, (abs_lt.mp (localB i)).2]
  have h := measureReal_mono (μ:=volume) incl measure_Icc_lt_top.ne
  rw [measureReal_biUnion_finset disj (fun x _ => cross_meas x t)
      (fun x hx => ((measure_mono (s:=cross x t) (t:=Icc lo hi)
        (fun z hz => incl (mem_iUnion₂.mpr ⟨x,hx,hz⟩))).trans_lt measure_Icc_lt_top).ne),
    measureReal_def,Real.volume_Icc_pi_toReal (show lo ≤ hi by intro i; dsimp [lo,hi]; linarith [hN i])] at h
  simpa only [cross_volume _ ht.le, sum_const, nsmul_eq_mul,
    show (fun i => hi i-lo i)=(fun i => N i+2*t) by ext i; dsimp [hi,lo]; ring] using h

end Oblong
end

section
open Set Finset
open scoped BigOperators Matrix
namespace Oblong
noncomputable section

def pts {n : ℕ} (N : Fin n → ℝ) (r : Fin n → ℤ)
    (A : Matrix (Fin n) (Fin n) ℤ) (b : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {v | (∀ i, N i < v i ∧ v i ≤ 2*N i) ∧
    ∀ i, ∃ z : ℤ, ((A.map (Int.cast : ℤ → ℝ)).mulVec v + b) i = r i * z}

lemma entry_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) {C:ℝ}
    (hC : ∀ i j, (|A i j|:ℝ) ≤ C) (detA : A.det≠0) : 1≤n → 1≤C := by
  intro hn
  have hn' : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have someEntry : ∃ i j, A i j≠0 := by
    by_contra! h
    have eq : A=0 := by ext i j; exact h i j
    exact detA (by simp [eq])
  obtain ⟨i,j,hij⟩ := someEntry
  have one : (1:ℝ)≤|(A i j:ℝ)| := by exact_mod_cast Int.one_le_abs hij
  exact one.trans (hC i j)

lemma separation {n : ℕ} {N : Fin n → ℝ} {r : Fin n → ℤ}
    {A : Matrix (Fin n) (Fin n) ℤ} {b : Fin n → ℝ} {M C:ℝ}
    (hM : 1≤M) (hr : ∀ i, M≤r i) (hC : ∀ i j, (|A i j|:ℝ)≤C)
    (detA : A.det≠0) {x y} (hx : x∈pts N r A b) (hy : y∈pts N r A b) (hne : x≠y) :
    M ≤ C * ∑ i, |x i-y i| := by
  let B := A.map (Int.cast : ℤ → ℝ)
  have detB : B.det≠0 := by
    have hh := (Int.castRingHom ℝ).map_det A
    change (A.det:ℝ) = B.det at hh
    rw [←hh]
    exact_mod_cast detA
  have hdiff : ∃ i, (B.mulVec x) i ≠ (B.mulVec y) i := by
    by_contra! he
    exact hne (Matrix.mulVec_injective_of_det_ne_zero detB (funext he))
  obtain ⟨i,hi⟩ := hdiff
  obtain ⟨u,hu⟩ := hx.2 i
  obtain ⟨v,hv⟩ := hy.2 i
  change (B.mulVec x) i + b i = (r i:ℝ)*u at hu
  change (B.mulVec y) i + b i = (r i:ℝ)*v at hv
  have huv : u-v ≠ 0 := by intro e; have uu := sub_eq_zero.mp e; subst v; exact hi (by linarith)
  have hu1 : (1:ℝ) ≤ |(u:ℝ)-(v:ℝ)| := by exact_mod_cast Int.one_le_abs huv
  have ident : (B.mulVec (x-y)) i = (r i:ℝ)*((u:ℝ)-v) := by
    rw [Matrix.mulVec_sub,Pi.sub_apply]; linarith
  calc
    M ≤ (r i:ℝ) := hr _
    _ ≤ (r i:ℝ)*|(u:ℝ)-v| := by nlinarith [mul_nonneg (show 0≤(r i:ℝ) by linarith [hr i]) (sub_nonneg.mpr hu1)]
    _ = |(B.mulVec (x-y)) i| := by rw [ident, abs_mul, abs_of_nonneg (show 0≤(r i:ℝ) by linarith [hr i])]
    _ ≤ ∑ j, |B i j*(x j-y j)| := by
      change |∑ j, B i j*(x j-y j)| ≤ _
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, C*|x j-y j| := by
      apply sum_le_sum
      intro j _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      simpa [B,Int.cast_abs] using hC i j
    _ = C * ∑ i, |x i-y i| := (mul_sum ..).symm

end
end Oblong
end

section
open Set MeasureTheory Finset
open scoped BigOperators Matrix
namespace Oblong
noncomputable section

theorem box_count {n : ℕ} (hn : 1≤n) {N : Fin n → ℝ} {r : Fin n → ℤ}
    {A : Matrix (Fin n) (Fin n) ℤ} {b : Fin n → ℝ} {M C : ℝ}
    (hM : 1≤M) (hN : ∀ i, M≤N i) (hr : ∀ i, M≤r i)
    (hC : ∀ i j, (|A i j|:ℝ)≤C) (detA : A.det≠0) :
    (pts N r A b).Finite ∧ ((pts N r A b).ncard:ℝ) ≤
      2^n*n.factorial*C^n*∏ i, (N i/M) := by
  classical
  have : NeZero n := ⟨by omega⟩
  have posM : 0<M := by linarith
  have c1 := entry_bound A hC detA hn
  have posC : 0<C := by linarith
  let t := M/(2*C)
  have ht : 0<t := by dsimp [t]; positivity
  have eqt : 2*t=M/C := by dsimp [t]; field_simp
  have dM : M/C ≤ M := (div_le_self posM.le c1)
  let S := pts N r A b
  let bound := 2^n*(n.factorial:ℝ)*C^n*∏ i, (N i/M)
  have finite_bound (P : Finset (Fin n → ℝ)) (hP : (P:Set _) ⊆ S) : (P.card:ℝ) ≤ bound := by
    have h := packing P N ht (fun i => by linarith [hN i])
      (fun x hx i => ⟨((hP hx).1 i).1.le,((hP hx).1 i).2⟩)
      (fun x hx y hy hne => by
        rw [eqt,div_le_iff₀ posC,mul_comm]
        exact separation hM hr hC detA (hP hx) (hP hy) hne)
    rw [eqt] at h
    have ub : (∏ i, (N i+M/C)) ≤ ∏ i, (2*N i) :=
      prod_le_prod (fun i _ => by linarith [hN i, div_pos posM posC])
        (fun i _ => by linarith [hN i])
    have ht' := h.trans ub
    rw [prod_mul_distrib] at ht'
    simp only [prod_const,card_univ,Fintype.card_fin] at ht'
    dsimp [bound]
    rw [Finset.prod_div_distrib]
    simp only [prod_const,card_univ,Fintype.card_fin]
    have pf : 0<(n.factorial:ℝ) := by positivity
    have A1 : (P.card:ℝ) * M^n ≤ ((2:ℝ)^n*∏ i, N i) * ((C^n)*(n.factorial:ℝ)) := by
      rw [div_pow] at ht'
      field_simp at ht'
      nlinarith only [ht']
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (pow_pos posM n)).mpr
    exact A1.trans_eq (by ring)
  obtain ⟨K,hK⟩ := exists_nat_gt bound
  have hfin : S.Finite := by
    by_contra hs
    have inf : S.Infinite := hs
    obtain ⟨P,hP,card⟩ := inf.exists_subset_card_eq K
    have lower := finite_bound P hP
    rw [card] at lower
    linarith
  refine ⟨hfin,?_⟩
  have h := finite_bound hfin.toFinset (by simp)
  change (S.ncard:ℝ) ≤ bound
  rwa [←Set.ncard_coe_finset hfin.toFinset, hfin.coe_toFinset] at h

end
end Oblong
end

theorem OMA.solution : type_of% @OMA.S_mo_361379.main := by
  intro n M C N r A b hn hM hN hr hC hA
  exact (Oblong.box_count (b:=b) hn hM hN hr hC hA).2
