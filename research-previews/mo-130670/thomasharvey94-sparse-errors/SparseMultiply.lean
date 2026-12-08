import Mathlib

open scoped BigOperators Matrix

namespace SparseMultiply

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The mask is a set of editable columns for each row. -/
def Admissible (A B : Matrix ι κ ℝ) (mask : ι → Finset κ) : Prop :=
  ∀ i j, if j ∈ mask i then
    B i j = 0 ∨ B i j = -A i j ∨ B i j = 2 * A i j
  else B i j = A i j

def rowUpper (A : Matrix ι κ ℝ) (p : κ → ℝ) (mask : ι → Finset κ) (i : ι) : ℝ :=
  ∑ j ∈ mask i, max (A i j * p j) (-2 * (A i j * p j))

def rowLower (A : Matrix ι κ ℝ) (p : κ → ℝ) (mask : ι → Finset κ) (i : ι) : ℝ :=
  ∑ j ∈ mask i, min (A i j * p j) (-2 * (A i j * p j))

def rowBound (A : Matrix ι κ ℝ) (p : κ → ℝ) (mask : ι → Finset κ) : ℝ :=
  ∑ i, max (rowUpper A p mask i ^ 2) (rowLower A p mask i ^ 2)

private theorem midpoint_mem (x : ℝ) :
    min x (-2 * x) ≤ -x ∧ -x ≤ max x (-2 * x) := by
  rcases le_total 0 x with hx | hx
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    constructor <;> linarith
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    constructor <;> linarith

private theorem changed_range (a b p : ℝ) (h : b = 0 ∨ b = -a ∨ b = 2 * a) :
    min (a * p) (-2 * (a * p)) ≤ (b - a) * p ∧
      (b - a) * p ≤ max (a * p) (-2 * (a * p)) := by
  rcases h with rfl | rfl | rfl
  · simpa only [zero_sub, neg_mul] using midpoint_mem (a * p)
  · rw [show (-a - a) * p = -2 * (a * p) by ring]
    exact ⟨min_le_right .., le_max_right ..⟩
  · rw [show (2 * a - a) * p = a * p by ring]
    exact ⟨min_le_left .., le_max_left ..⟩

omit [Fintype ι] in
private theorem error_eq_sum (A B : Matrix ι κ ℝ) (p : κ → ℝ)
    (mask : ι → Finset κ) (h : Admissible A B mask) (i : ι) :
    ((B - A) *ᵥ p) i = ∑ j ∈ mask i, (B i j - A i j) * p j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  simp [show B i j = A i j by simpa [hj] using h i j]

omit [Fintype ι] in
theorem row_error_mem (A B : Matrix ι κ ℝ) (p : κ → ℝ)
    (mask : ι → Finset κ) (h : Admissible A B mask) (i : ι) :
    rowLower A p mask i ≤ ((B - A) *ᵥ p) i ∧
      ((B - A) *ᵥ p) i ≤ rowUpper A p mask i := by
  rw [error_eq_sum A B p mask h i]
  have cell (j : κ) (hj : j ∈ mask i) := changed_range (A i j) (B i j) (p j)
    (by simpa [hj] using h i j)
  exact ⟨Finset.sum_le_sum (fun j hj => (cell j hj).1),
    Finset.sum_le_sum (fun j hj => (cell j hj).2)⟩

private theorem sq_le_max_sq {l x u : ℝ} (hl : l ≤ x) (hu : x ≤ u) :
    x ^ 2 ≤ max (u ^ 2) (l ^ 2) := by
  rcases le_total 0 x with hx | hx
  · exact le_max_of_le_left (by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ u + x by linarith)])
  · exact le_max_of_le_right (by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ -(x + l) by linarith)])

theorem squared_error_le (A B : Matrix ι κ ℝ) (p : κ → ℝ)
    (mask : ι → Finset κ) (h : Admissible A B mask) :
    (∑ i, ((B - A) *ᵥ p) i ^ 2) ≤ rowBound A p mask := by
  exact Finset.sum_le_sum fun i _ =>
    sq_le_max_sq (row_error_mem A B p mask h i).1 (row_error_mem A B p mask h i).2

noncomputable def extremal (A : Matrix ι κ ℝ) (p : κ → ℝ)
    (mask : ι → Finset κ) : Matrix ι κ ℝ := fun i j =>
  if j ∈ mask i then
    if rowLower A p mask i ^ 2 ≤ rowUpper A p mask i ^ 2 then
      if 0 ≤ A i j * p j then 2 * A i j else -A i j
    else
      if 0 ≤ A i j * p j then -A i j else 2 * A i j
  else A i j

omit [Fintype ι] [Fintype κ] in
theorem extremal_admissible (A : Matrix ι κ ℝ) (p : κ → ℝ) (mask : ι → Finset κ) :
    Admissible A (extremal A p mask) mask := by
  intro i j
  by_cases hj : j ∈ mask i
  · simp only [if_pos hj, extremal]
    split <;> split <;> simp
  · simp [extremal, hj]

private theorem upper_cell (a p : ℝ) :
    ((if 0 ≤ a * p then 2 * a else -a) - a) * p = max (a * p) (-2 * (a * p)) := by
  split_ifs with h
  · rw [max_eq_left (by linarith)]
    ring
  · rw [max_eq_right (by linarith [le_of_not_ge h])]
    ring

private theorem lower_cell (a p : ℝ) :
    ((if 0 ≤ a * p then -a else 2 * a) - a) * p = min (a * p) (-2 * (a * p)) := by
  split_ifs with h
  · rw [min_eq_right (by linarith)]
    ring
  · rw [min_eq_left (by linarith [le_of_not_ge h])]
    ring

theorem extremal_attains (A : Matrix ι κ ℝ) (p : κ → ℝ) (mask : ι → Finset κ) :
    (∑ i, ((extremal A p mask - A) *ᵥ p) i ^ 2) = rowBound A p mask := by
  unfold rowBound
  apply Finset.sum_congr rfl
  intro i _
  rw [error_eq_sum A _ p mask (extremal_admissible A p mask) i]
  by_cases h : rowLower A p mask i ^ 2 ≤ rowUpper A p mask i ^ 2
  · rw [max_eq_left h]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    simpa only [extremal, if_pos hj, if_pos h] using upper_cell (A i j) (p j)
  · rw [max_eq_right (le_of_not_ge h)]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    simpa only [extremal, if_pos hj, if_neg h] using lower_cell (A i j) (p j)

theorem sharp_relative_squared (A : Matrix ι κ ℝ) (p : κ → ℝ) (mask : ι → Finset κ) :
    (∀ B, Admissible A B mask →
      (∑ i, ((B - A) *ᵥ p) i ^ 2) / (∑ i, (A *ᵥ p) i ^ 2) ≤
        rowBound A p mask / (∑ i, (A *ᵥ p) i ^ 2)) ∧
    (∃ B, Admissible A B mask ∧
      (∑ i, ((B - A) *ᵥ p) i ^ 2) / (∑ i, (A *ᵥ p) i ^ 2) =
        rowBound A p mask / (∑ i, (A *ᵥ p) i ^ 2)) := by
  constructor
  · intro B h
    apply div_le_div_of_nonneg_right (squared_error_le A B p mask h)
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact ⟨extremal A p mask, extremal_admissible A p mask,
      congrArg (fun x => x / (∑ i, (A *ᵥ p) i ^ 2)) (extremal_attains A p mask)⟩

/-- Any set of the largest nonnegative scores is optimal for its cardinality budget. -/
theorem sum_le_top_scores {α : Type*} [DecidableEq α] (w : α → ℝ)
    (S T : Finset α) (hcard : T.card ≤ S.card) (hw : ∀ a, 0 ≤ w a)
    (htop : ∀ a ∈ S, ∀ b ∉ S, w b ≤ w a) :
    (∑ a ∈ T, w a) ≤ ∑ a ∈ S, w a := by
  by_cases h0 : (T \ S).card = 0
  · apply Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0))
    exact fun a _ _ => hw a
  have hm : 0 < ((T \ S).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  have hmn : ((T \ S).card : ℝ) ≤ ((S \ T).card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_le_card_sdiff_iff.mpr hcard
  have hnonneg : 0 ≤ ∑ b ∈ T \ S, w b := Finset.sum_nonneg fun b _ => hw b
  have hmul : ((S \ T).card : ℝ) * (∑ b ∈ T \ S, w b) ≤
      ((T \ S).card : ℝ) * (∑ a ∈ S \ T, w a) := by
    calc
      _ = ∑ _a ∈ S \ T, (∑ b ∈ T \ S, w b) := by simp [nsmul_eq_mul]
      _ ≤ ∑ a ∈ S \ T, ((T \ S).card : ℝ) * w a := by
        apply Finset.sum_le_sum
        intro a ha
        simpa only [Finset.sum_const, nsmul_eq_mul] using
          (Finset.sum_le_sum fun b (hb : b ∈ T \ S) =>
            htop a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp hb).2)
      _ = _ := by rw [Finset.mul_sum]
  have hdiff : (∑ b ∈ T \ S, w b) ≤ ∑ a ∈ S \ T, w a := by
    exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right hmn hnonneg).trans hmul) hm
  have hT := Finset.sum_sdiff (f := w) (s₁ := T ∩ S) (s₂ := T) Finset.inter_subset_left
  have hS := Finset.sum_sdiff (f := w) (s₁ := S ∩ T) (s₂ := S) Finset.inter_subset_left
  have hST : T \ (T ∩ S) = T \ S := by ext a; simp
  have hTS : S \ (S ∩ T) = S \ T := by ext a; simp
  rw [hST] at hT
  rw [hTS, Finset.inter_comm S T] at hS
  linarith

private theorem upper_nonneg (x : ℝ) : 0 ≤ max x (-2 * x) := by
  rcases le_total 0 x with hx | hx
  · exact hx.trans (le_max_left ..)
  · exact (show 0 ≤ -2 * x by linarith).trans (le_max_right ..)

private theorem neg_lower_eq (x : ℝ) : -min x (-2 * x) = max (-x) (2 * x) := by
  rcases le_total 0 x with hx | hx
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · rw [min_eq_left (by linarith), max_eq_left (by linarith)]

omit [Fintype κ] in
/-- Two top-score sets bound every row mask of the same budget. -/
theorem row_top_scores (w : κ → ℝ) (U L T : Finset κ)
    (hUcard : T.card ≤ U.card) (hLcard : T.card ≤ L.card)
    (hU : ∀ a ∈ U, ∀ b ∉ U, max (w b) (-2 * w b) ≤ max (w a) (-2 * w a))
    (hL : ∀ a ∈ L, ∀ b ∉ L, max (-w b) (2 * w b) ≤ max (-w a) (2 * w a)) :
    max ((∑ j ∈ T, max (w j) (-2 * w j)) ^ 2)
        ((∑ j ∈ T, min (w j) (-2 * w j)) ^ 2) ≤
      max ((∑ j ∈ U, max (w j) (-2 * w j)) ^ 2)
        ((∑ j ∈ L, max (-w j) (2 * w j)) ^ 2) := by
  have hup := sum_le_top_scores (fun j => max (w j) (-2 * w j)) U T hUcard
    (fun j => upper_nonneg (w j)) hU
  have hlo := sum_le_top_scores (fun j => max (-w j) (2 * w j)) L T hLcard
    (fun j => by simpa only [mul_neg, neg_mul, neg_neg] using upper_nonneg (-w j)) hL
  have heq : -(∑ j ∈ T, min (w j) (-2 * w j)) = ∑ j ∈ T, max (-w j) (2 * w j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => neg_lower_eq (w j)
  have hupnonneg : 0 ≤ ∑ j ∈ T, max (w j) (-2 * w j) :=
    Finset.sum_nonneg fun j _ => upper_nonneg (w j)
  have hlononneg : 0 ≤ ∑ j ∈ T, max (-w j) (2 * w j) := by
    apply Finset.sum_nonneg
    intro j _
    simpa only [mul_neg, neg_mul, neg_neg] using upper_nonneg (-w j)
  rw [← neg_sq (∑ j ∈ T, min (w j) (-2 * w j)), heq]
  exact max_le_max (pow_le_pow_left₀ hupnonneg hup _) (pow_le_pow_left₀ hlononneg hlo _)

/-- A total is feasible if each row consumes part of the remaining budget. -/
inductive AllocationValue : List (ℕ → ℝ) → ℕ → ℝ → Prop
  | nil (budget : ℕ) : AllocationValue [] budget 0
  | cons {row : ℕ → ℝ} {rows : List (ℕ → ℝ)} {budget spend : ℕ} {value : ℝ}
      (within : spend ≤ budget) (rest : AllocationValue rows (budget - spend) value) :
      AllocationValue (row :: rows) budget (row spend + value)

private noncomputable def allocationStep (row rest : ℕ → ℝ) (budget : ℕ) : ℝ := by
  classical
  exact ((Finset.range (budget + 1)).image (fun k => row k + rest (budget - k))).max'
    ⟨row 0 + rest budget, Finset.mem_image.mpr ⟨0, by simp, by simp⟩⟩

/-- The best total payoff when each row's payoff depends on its budget allocation. -/
noncomputable def allocationOptimum : List (ℕ → ℝ) → ℕ → ℝ
  | [] => fun _ => 0
  | row :: rows => allocationStep row (allocationOptimum rows)

theorem allocationOptimum_correct (rows : List (ℕ → ℝ)) (budget : ℕ) :
    IsGreatest {value | AllocationValue rows budget value} (allocationOptimum rows budget) := by
  classical
  induction rows generalizing budget with
  | nil =>
    constructor
    · exact AllocationValue.nil budget
    · intro value hv
      cases hv
      rfl
  | cons row rows ih =>
    constructor
    · change AllocationValue (row :: rows) budget (allocationStep row (allocationOptimum rows) budget)
      let candidates := (Finset.range (budget + 1)).image
        (fun k => row k + allocationOptimum rows (budget - k))
      have hnonempty : candidates.Nonempty :=
        ⟨row 0 + allocationOptimum rows budget, Finset.mem_image.mpr ⟨0, by simp, by simp⟩⟩
      change AllocationValue (row :: rows) budget (candidates.max' hnonempty)
      have hm := Finset.max'_mem candidates hnonempty
      obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hm
      rw [← heq]
      exact AllocationValue.cons (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        (ih (budget - k)).1
    · intro value hv
      change AllocationValue (row :: rows) budget value at hv
      cases hv with
      | @cons _ _ _ spend rest hspend hrest =>
        change row spend + rest ≤ allocationStep row (allocationOptimum rows) budget
        apply (add_le_add_right ((ih (budget - spend)).2 hrest) (row spend)).trans
        unfold allocationStep
        have hmem : row spend + allocationOptimum rows (budget - spend) ∈
            (Finset.range (budget + 1)).image
              (fun k => row k + allocationOptimum rows (budget - k)) :=
          Finset.mem_image.mpr ⟨spend, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hspend), rfl⟩
        exact Finset.le_max' _ _ hmem

end SparseMultiply

#print axioms SparseMultiply.sharp_relative_squared
#print axioms SparseMultiply.row_top_scores
#print axioms SparseMultiply.allocationOptimum_correct
