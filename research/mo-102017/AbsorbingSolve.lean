import Mathlib

open Matrix Finset Filter
open scoped BigOperators Topology

namespace OMA.S_mo_102017

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Vec (n : ℕ) := Fin n → ℝ

noncomputable def mass {n : ℕ} (v : Vec n) : ℝ := ∑ i, v i
noncomputable def l1 {n : ℕ} (v : Vec n) : ℝ := ∑ i, |v i|
noncomputable def colMass {n : ℕ} (R : Mat n) (j : Fin n) : ℝ := ∑ i, R i j
noncomputable def visits {n : ℕ} (R : Mat n) (x : Vec n) (m : ℕ) : Vec n :=
  ∑ k ∈ Finset.range m, R ^ k *ᵥ x

/-- Every state can follow positive-weight off-diagonal edges to a state
with positive diagonal absorption. A positive entry of `R^k` witnesses the path. -/
def ReachesAbsorption {n : ℕ} (d : Vec n) (R : Mat n) : Prop :=
  ∀ j, ∃ (k : ℕ) (i : Fin n), 0 < d i * (R ^ k) i j

private theorem mass_mulVec {n : ℕ} (R : Mat n) (v : Vec n) :
    mass (R *ᵥ v) = ∑ j, colMass R j * v j := by
  simp only [mass, Matrix.mulVec, dotProduct, colMass, Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem power_nonneg {n : ℕ} {R : Mat n} (hR : ∀ i j, 0 ≤ R i j) :
    ∀ k : ℕ, ∀ i j, 0 ≤ (R ^ k) i j := by
  intro k
  induction k with
  | zero => intro i j; simp [Matrix.one_apply]; split <;> norm_num
  | succ k ih =>
    intro i j
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (hR i l) (ih l j)

private theorem mulVec_monotone {n : ℕ} {R : Mat n} (hR : ∀ i j, 0 ≤ R i j)
    {x y : Vec n} (hxy : ∀ i, x i ≤ y i) : ∀ i, (R *ᵥ x) i ≤ (R *ᵥ y) i := by
  intro i
  change (∑ j, R i j * x j) ≤ ∑ j, R i j * y j
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxy j) (hR i j)

private theorem mulVec_nonneg_of_entries {n : ℕ} {R : Mat n} (hR : ∀ i j, 0 ≤ R i j)
    {x : Vec n} (hx : ∀ i, 0 ≤ x i) : ∀ i, 0 ≤ (R *ᵥ x) i := by
  intro i
  change 0 ≤ ∑ j, R i j * x j
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hR i j) (hx j)

private theorem mass_partition {n : ℕ} {d : Vec n} {R : Mat n}
    (hcol : ∀ j, d j + colMass R j = 1) (v : Vec n) :
    mass (Matrix.diagonal d *ᵥ v) + mass (R *ᵥ v) = mass v := by
  rw [mass_mulVec R]
  simp only [mass, Matrix.mulVec_diagonal, ← Finset.sum_add_distrib, ← add_mul, hcol, one_mul]

private theorem colMass_power_step {n : ℕ} {d : Vec n} {R : Mat n}
    (hcol : ∀ j, d j + colMass R j = 1) (k : ℕ) (j : Fin n) :
    (∑ i, d i * (R ^ k) i j) + colMass (R ^ (k + 1)) j = colMass (R ^ k) j := by
  have h := mass_partition hcol (fun i => (R ^ k) i j)
  simp only [mass, Matrix.mulVec_diagonal] at h
  simpa only [colMass, pow_succ', Matrix.mul_apply,
    Matrix.mulVec, dotProduct] using h

/-- Reachability gives a positive common block length whose surviving mass
is strictly less than one starting from every vertex. -/
theorem exists_contracting_block {n : ℕ} {d : Vec n} {R : Mat n}
    (hd : ∀ i, 0 ≤ d i) (hR : ∀ i j, 0 ≤ R i j)
    (hcol : ∀ j, d j + colMass R j = 1) (hreaches : ReachesAbsorption d R) :
    ∃ L : ℕ, 0 < L ∧ ∀ j, colMass (R ^ L) j < 1 := by
  classical
  choose k i hi using hreaches
  let L := Finset.univ.sup k + 1
  have mono (j : Fin n) : Antitone (fun t : ℕ => colMass (R ^ t) j) := by
    apply antitone_nat_of_succ_le
    intro t
    have hstep := colMass_power_step hcol t j
    have hnonneg : 0 ≤ ∑ r, d r * (R ^ t) r j :=
      Finset.sum_nonneg fun r _ => mul_nonneg (hd r) (power_nonneg hR t r j)
    linarith
  refine ⟨L, Nat.succ_pos _, fun j => ?_⟩
  have hkle : k j + 1 ≤ L := Nat.succ_le_succ (Finset.le_sup (Finset.mem_univ j))
  have hmass : 0 < ∑ r, d r * (R ^ k j) r j := (hi j).trans_le
    (Finset.single_le_sum (fun r _ => mul_nonneg (hd r) (power_nonneg hR (k j) r j))
      (Finset.mem_univ (i j)))
  calc
    colMass (R ^ L) j ≤ colMass (R ^ (k j + 1)) j := mono j hkle
    _ < colMass (R ^ k j) j := by have := colMass_power_step hcol (k j) j; linarith
    _ ≤ colMass (R ^ (0 : ℕ)) j := mono j (Nat.zero_le _)
    _ = 1 := by simp [colMass, Matrix.one_apply]

private theorem solution_nonneg_of_block {n : ℕ} {R : Mat n}
    (hR : ∀ i j, 0 ≤ R i j) (L : ℕ) (hcut : ∀ j, colMass (R ^ L) j < 1)
    {b y : Vec n} (hb : ∀ i, 0 ≤ b i) (hy : (1 - R) *ᵥ y = b) : ∀ i, 0 ≤ y i := by
  let v : Vec n := fun i => max 0 (-y i)
  have hv (i : Fin n) : 0 ≤ v i := le_max_left _ _
  have hsv (i : Fin n) : v i ≤ (R *ᵥ v) i := by
    have hyi := congrFun hy i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hyi
    have hm := mulVec_monotone hR (x := -y) (y := v) (fun j => le_max_right 0 (-y j)) i
    rw [Matrix.mulVec_neg] at hm
    apply max_le (mulVec_nonneg_of_entries hR hv i)
    change -y i ≤ _
    have hb' := hb i
    change y i - (R *ᵥ y) i = b i at hyi
    change -(R *ᵥ y) i ≤ _ at hm
    linarith
  have iter (m : ℕ) : ∀ i, v i ≤ (R ^ m *ᵥ v) i := by
    induction m with
    | zero => simp
    | succ m ih =>
      intro i
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact (hsv i).trans (mulVec_monotone hR ih i)
  intro j
  by_contra hn
  have hvj : 0 < v j := lt_of_lt_of_le (neg_pos.mpr (lt_of_not_ge hn)) (le_max_right _ _)
  have hnot : mass (R ^ L *ᵥ v) < mass v := by
    rw [mass_mulVec]
    unfold mass
    apply Finset.sum_lt_sum
    · intro i _
      simpa using mul_le_mul_of_nonneg_right (hcut i).le (hv i)
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      simpa using mul_lt_mul_of_pos_right (hcut j) hvj
  exact (not_lt_of_ge (Finset.sum_le_sum fun i _ => iter L i)) hnot

private theorem system_det_ne_zero {n : ℕ} {R : Mat n} (hR : ∀ i j, 0 ≤ R i j)
    (L : ℕ) (hcut : ∀ j, colMass (R ^ L) j < 1) : (1 - R).det ≠ 0 := by
  intro hz
  obtain ⟨y, hy0, hy⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := 1 - R)).2 hz
  have hypos := solution_nonneg_of_block hR L hcut (fun _ => le_rfl) hy
  have hneg : (1 - R) *ᵥ (-y) = 0 := by rw [Matrix.mulVec_neg, hy, neg_zero]
  have hyneg := solution_nonneg_of_block hR L hcut (fun _ => le_rfl) hneg
  apply hy0
  funext i
  have h₁ := hypos i
  have h₂ := hyneg i
  change y i = 0
  change 0 ≤ -y i at h₂
  linarith

private theorem l1_mulVec_le {n : ℕ} {K : Mat n} (hK : ∀ i j, 0 ≤ K i j)
    {ρ : ℝ} (hcol : ∀ j, colMass K j ≤ ρ) (x : Vec n) : l1 (K *ᵥ x) ≤ ρ * l1 x := by
  calc
    l1 (K *ᵥ x) ≤ mass (K *ᵥ fun i => |x i|) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [Matrix.mulVec, dotProduct, abs_mul, abs_of_nonneg (hK i _)] using
        (Finset.abs_sum_le_sum_abs (fun j => K i j * x j) Finset.univ)
    _ ≤ ρ * l1 x := by
      rw [mass_mulVec, l1, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (abs_nonneg _)

/-- The absorbed-mass map sends each vertex's unit mass to a probability vector.
The residual bounds the error of every candidate solve, with equality for a
nonnegative residual. -/
theorem absorbed_resolvent {n : ℕ} (d : Vec n) (R : Mat n)
    (hd : ∀ i, 0 ≤ d i) (hR : ∀ i j, 0 ≤ R i j)
    (hcol : ∀ j, d j + colMass R j = 1) (hreaches : ReachesAbsorption d R) :
    let D := Matrix.diagonal d
    let K := D * (1 - R)⁻¹
    (1 - R).det ≠ 0 ∧ (∀ i j, 0 ≤ K i j) ∧ (∀ j, colMass K j = 1) ∧
      ∀ x z : Vec n,
        let res := x - (1 - R) *ᵥ z
        l1 (K *ᵥ x - D *ᵥ z) ≤ l1 res ∧
          ((∀ i, 0 ≤ res i) → l1 (K *ᵥ x - D *ᵥ z) = mass res) := by
  obtain ⟨L, _, hcut⟩ := exists_contracting_block hd hR hcol hreaches
  let D := Matrix.diagonal d
  let A : Mat n := 1 - R
  let K := D * A⁻¹
  have hz : A.det ≠ 0 := system_det_ne_zero hR L hcut
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hz
  have solve (x : Vec n) : A *ᵥ (A⁻¹ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have massK (x : Vec n) : mass (K *ᵥ x) = mass x := by
    have h := mass_partition hcol (A⁻¹ *ᵥ x)
    have hy := solve x
    change (1 - R) *ᵥ (A⁻¹ *ᵥ x) = x at hy
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hy
    have hsum := congrArg mass hy
    simp only [mass, Pi.sub_apply, Finset.sum_sub_distrib] at hsum
    change mass (D *ᵥ (A⁻¹ *ᵥ x)) + mass (R *ᵥ (A⁻¹ *ᵥ x)) = _ at h
    change mass ((D * A⁻¹) *ᵥ x) = _
    rw [← Matrix.mulVec_mulVec]
    unfold mass at h ⊢
    linarith
  have Kpos (x : Vec n) (hx : ∀ i, 0 ≤ x i) (i : Fin n) : 0 ≤ (K *ᵥ x) i := by
    have h := solution_nonneg_of_block hR L hcut hx (solve x) i
    change 0 ≤ ((D * A⁻¹) *ᵥ x) i
    rw [← Matrix.mulVec_mulVec, show D = Matrix.diagonal d by rfl, Matrix.mulVec_diagonal]
    exact mul_nonneg (hd i) h
  have hK (i j : Fin n) : 0 ≤ K i j := by
    simpa only [Matrix.mulVec_single_one, Matrix.col, Matrix.transpose_apply] using Kpos (Pi.single j 1) (by
      intro l; by_cases h : l = j <;> simp [h]) i
  have hcK (j : Fin n) : colMass K j = 1 := by
    simpa [mass, colMass] using massK (Pi.single j 1)
  change A.det ≠ 0 ∧ _
  refine ⟨hz, hK, hcK, fun x z => ?_⟩
  let res := x - A *ᵥ z
  have herr : K *ᵥ x - D *ᵥ z = K *ᵥ res := by
    have hi : A⁻¹ *ᵥ (A *ᵥ z) = z := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
    simp only [res, K, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec, hi]
  change l1 (K *ᵥ x - D *ᵥ z) ≤ l1 res ∧ ((∀ i, 0 ≤ res i) → _)
  rw [herr]
  refine ⟨by simpa only [one_mul] using l1_mulVec_le hK (fun j => (hcK j).le) res,
    fun hr => ?_⟩
  rw [show l1 (K *ᵥ res) = mass (K *ᵥ res) by
    exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (Kpos res hr i), massK]

/-- A sparse push processes only one column. It preserves the residual
invariant, positivity, and records the exact mass removed by the push. -/
theorem local_push {n : ℕ} (d : Vec n) (R : Mat n) (hR : ∀ i j, 0 ≤ R i j)
    (hcol : ∀ j, d j + colMass R j = 1) (x z : Vec n) (j : Fin n) (t : ℝ)
    (ht : 0 ≤ t) (hr : ∀ i, 0 ≤ x i - ((1 - R) *ᵥ z) i)
    (hle : t ≤ x j - ((1 - R) *ᵥ z) j) :
    let r := x - (1 - R) *ᵥ z
    let e : Vec n := Pi.single j t
    let s : Vec n := r - e + fun i => t * R i j
    x - (1 - R) *ᵥ (z + e) = s ∧ (∀ i, 0 ≤ s i) ∧ mass r - mass s = t * d j := by
  dsimp only
  let r := x - (1 - R) *ᵥ z
  let e : Vec n := Pi.single j t
  let s : Vec n := r - e + fun i => t * R i j
  change x - (1 - R) *ᵥ (z + e) = s ∧ (∀ i, 0 ≤ s i) ∧ mass r - mass s = t * d j
  have he (i : Fin n) : (R *ᵥ e) i = t * R i j := by
    simp [e, Matrix.mulVec_single, mul_comm]
  constructor
  · simp only [Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.one_mulVec]
    ext i
    have h := he i
    simp only [s, r, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply]
    linarith
  constructor
  · intro i
    have h := mul_nonneg ht (hR i j)
    change 0 ≤ r i - e i + t * R i j
    by_cases hij : i = j
    · subst i
      simp only [e, Pi.single_eq_same]
      change 0 ≤ x j - ((1 - R) *ᵥ z) j - t + t * R j j
      linarith
    · have he0 : e i = 0 := by simp [e, hij]
      rw [he0, sub_zero]
      exact add_nonneg (hr i) h
  · have hc := hcol j
    have hs : mass s = mass r - t + t * colMass R j := by
      simp only [s, mass, Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, colMass, Finset.mul_sum]
      simp [e]
    rw [hs]
    nlinarith

/-- This identity is the residual of the ordinary sparse Neumann iteration. -/
theorem visits_residual {n : ℕ} (R : Mat n) (x : Vec n) (m : ℕ) :
    x - (1 - R) *ᵥ visits R x m = R ^ m *ᵥ x := by
  induction m with
  | zero => simp [visits]
  | succ m ih =>
    have hsum : visits R x (m + 1) = visits R x m + R ^ m *ᵥ x := by
      simp only [visits, Finset.sum_range_succ]
    rw [hsum, Matrix.mulVec_add, sub_add_eq_sub_sub, ih, Matrix.sub_mulVec,
      Matrix.one_mulVec, pow_succ', ← Matrix.mulVec_mulVec]
    abel

private theorem geometric_residual {n : ℕ} (hn : 0 < n) {d : Vec n} {R : Mat n}
    (hd : ∀ i, 0 ≤ d i) (hR : ∀ i j, 0 ≤ R i j)
    (hcol : ∀ j, d j + colMass R j = 1) (hreaches : ReachesAbsorption d R) :
    ∃ (L : ℕ) (ρ : ℝ), 0 < L ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (x : Vec n) (m : ℕ), l1 (R ^ (L * m) *ᵥ x) ≤ ρ ^ m * l1 x := by
  classical
  obtain ⟨L, hL, hcut⟩ := exists_contracting_block hd hR hcol hreaches
  let b (j : Fin n) := colMass (R ^ L) j
  let S : Finset ℝ := Finset.univ.image b
  have hS : S.Nonempty := ⟨b ⟨0, hn⟩, Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩
  let ρ := S.max' hS
  have hmax (j : Fin n) : b j ≤ ρ := Finset.le_max' _ _
    (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  have hρ₀ : 0 ≤ ρ := (Finset.sum_nonneg fun i _ => power_nonneg hR L i ⟨0, hn⟩).trans
    (hmax ⟨0, hn⟩)
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.max'_mem S hS)
  have hρ₁ : ρ < 1 := by
    change S.max' hS < 1
    rw [← hj]
    exact hcut j
  refine ⟨L, ρ, hL, hρ₀, hρ₁, fun x m => ?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, add_comm (L*m) L, pow_add, ← Matrix.mulVec_mulVec, pow_succ']
    exact (l1_mulVec_le (power_nonneg hR L) hmax (R ^ (L * m) *ᵥ x)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih hρ₀)

/-- A column-stochastic input matrix admits an inverse-free, certifiably accurate
sparse solve whenever each vertex can reach positive diagonal absorption. -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ M : Mat n,
    (∀ i j, 0 ≤ M i j) → (∀ j, colMass M j = 1) →
    let d : Vec n := fun i => M i i
    let D := Matrix.diagonal d
    let R := M - D
    let K := D * (1 - R)⁻¹
    ReachesAbsorption d R →
      (1 - R).det ≠ 0 ∧ (∀ i j, 0 ≤ K i j) ∧ (∀ j, colMass K j = 1) ∧
      (∀ x z : Vec n,
        let res := x - (1 - R) *ᵥ z
        l1 (K *ᵥ x - D *ᵥ z) ≤ l1 res ∧
          ((∀ i, 0 ≤ res i) → l1 (K *ᵥ x - D *ᵥ z) = mass res)) ∧
      ∃ (L : ℕ) (ρ : ℝ), 0 < L ∧ 0 ≤ ρ ∧ ρ < 1 ∧
        ∀ (x : Vec n) (m : ℕ),
          l1 (K *ᵥ x - D *ᵥ visits R x (L * m)) ≤ ρ ^ m * l1 x := by
  intro n hn M hM hst d D R K hreaches
  have hd (i : Fin n) : 0 ≤ d i := hM i i
  have hR (i j : Fin n) : 0 ≤ R i j := by
    dsimp [R, D, d]
    by_cases h : i = j
    · subst i; simp
    · simp [h, hM i j]
  have hcol (j : Fin n) : d j + colMass R j = 1 := by
    change d j + colMass (M - Matrix.diagonal d) j = 1
    simp only [colMass, Matrix.sub_apply, Finset.sum_sub_distrib]
    have h := hst j
    simp [colMass, Matrix.diagonal_apply] at h ⊢
    linarith
  obtain ⟨hnz, hKn, hKc, herror⟩ := absorbed_resolvent d R hd hR hcol hreaches
  refine ⟨hnz, hKn, hKc, herror, ?_⟩
  obtain ⟨L, ρ, hL, hρ₀, hρ₁, hpow⟩ := geometric_residual hn hd hR hcol hreaches
  refine ⟨L, ρ, hL, hρ₀, hρ₁, fun x m => ?_⟩
  refine (herror x (visits R x (L*m))).1.trans ?_
  rw [visits_residual]
  exact hpow x m

end OMA.S_mo_102017

#print axioms OMA.S_mo_102017.main
#print axioms OMA.S_mo_102017.absorbed_resolvent
#print axioms OMA.S_mo_102017.local_push
