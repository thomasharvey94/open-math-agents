import PhaseWords

open PhaseWords

namespace TwoStripDP

/-- Number of length-k suffixes with l left-half labels that hit n when
s right-half labels have already passed their phase. -/
def f (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, l, s => if l = 0 ∧ s = n then 1 else 0
  | k+1, l, s => if s+l = n then (k+1).choose l
      else (if 0 < l then f n k (l-1) s else 0) + f n k l (s+1)

theorem f_zero (n l s : ℕ) : f n 0 l s = if l = 0 ∧ s = n then 1 else 0 := rfl

theorem f_succ (n k l s : ℕ) : f n (k+1) l s =
    if s+l = n then (k+1).choose l
    else (if 0 < l then f n k (l-1) s else 0) + f n k l (s+1) := rfl

theorem f_eq_zero_of_lt (n k l s : ℕ) (h : n < s) : f n k l s = 0 := by
  induction k generalizing l s with
  | zero => simp [f, h.ne']
  | succ k ih =>
    have hn : s+l ≠ n := by omega
    simp [f, hn, ih _ _ h, ih _ _ (by omega : n < s+1)]

theorem f_eq_zero_of_gt (n k l s : ℕ) (h : k < l) : f n k l s = 0 := by
  induction k generalizing l s with
  | zero => simp [f, h.ne']
  | succ k ih =>
    have h₀ : 0 < l := by omega
    have h₁ : k < l-1 := by omega
    have h₂ : k < l := by omega
    simp [f, h₀, Nat.choose_eq_zero_of_lt h, ih _ _ h₁, ih _ _ h₂]

private def hasLeft (l : ℕ) (w : List Bool) : Bool := decide (w.count false = l)

private theorem left_count (k l : ℕ) :
    (words k).countP (hasLeft l) = k.choose l := by
  induction k generalizing l with
  | zero => cases l <;> simp [words, hasLeft]
  | succ k ih =>
    rw [words, List.countP_append, List.countP_map, List.countP_map]
    cases l with
    | zero =>
      have h₀ : hasLeft 0 ∘ (false :: ·) = fun _ => false := by
        funext w
        simp [hasLeft]
      have h₁ : hasLeft 0 ∘ (true :: ·) = hasLeft 0 := by
        funext w
        simp [hasLeft]
      simp [h₀, h₁, ih]
    | succ l =>
      have h₀ : hasLeft (l+1) ∘ (false :: ·) = hasLeft l := by
        funext w
        simp [hasLeft]
      have h₁ : hasLeft (l+1) ∘ (true :: ·) = hasLeft (l+1) := by
        funext w
        simp [hasLeft]
      rw [h₀, h₁, ih, ih, Nat.choose_succ_succ]

private def bucket (n l s : ℕ) (w : List Bool) : Bool := hasLeft l w && hits n s w

private theorem hits_at_start (n s : ℕ) (w : List Bool) (h : s + w.count false = n) :
    hits n s w = true := by
  cases w <;> simp_all [hits]

/-- The recurrence counts precisely the words satisfying both conditions. -/
theorem f_counts (n k l s : ℕ) : f n k l s =
    ((words k).filter (fun w => decide (w.count false = l) && hits n s w)).length := by
  change f n k l s = ((words k).filter (bucket n l s)).length
  rw [← List.countP_eq_length_filter]
  induction k generalizing l s with
  | zero =>
    by_cases hl : l = 0 <;> by_cases hs : s = n <;>
      simp [words, f, bucket, hasLeft, hits, hl, hs, Ne.symm] at *
  | succ k ih =>
    by_cases hn : s + l = n
    · rw [f_succ, if_pos hn, ← left_count]
      apply List.countP_congr
      intro w _
      by_cases hw : w.count false = l
      · simp [bucket, hasLeft, hw, hits_at_start n s w (by omega)]
      · simp [bucket, hasLeft, hw]
    · rw [f_succ, if_neg hn, words, List.countP_append, List.countP_map, List.countP_map]
      have h₁ : bucket n l s ∘ (true :: ·) = bucket n l (s+1) := by
        funext w
        by_cases hw : w.count false = l <;> simp [bucket, hasLeft, hits, hw, hn]
      rw [h₁, ih l (s+1)]
      cases l with
      | zero =>
        have h₀ : bucket n 0 s ∘ (false :: ·) = fun _ => false := by
          funext w
          simp [bucket, hasLeft]
        simp [h₀]
      | succ l =>
        have h₀ : bucket n (l+1) s ∘ (false :: ·) = bucket n l s := by
          funext w
          by_cases hw : w.count false = l <;> simp [bucket, hasLeft, hits, hw, hn]
        simp [h₀, ih]

private theorem partition (ws : List (List Bool)) (k n s : ℕ)
    (h : ∀ w ∈ ws, w.count false ≤ k) :
    (∑ l ∈ Finset.range (k+1), ws.countP (bucket n l s)) = ws.countP (hits n s) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.countP_cons, Finset.sum_add_distrib]
    rw [ih (fun u hu => h u (by simp [hu]))]
    have mem : w.count false ∈ Finset.range (k+1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (h w (by simp)))
    cases hh : hits n s w <;> simp [bucket, hasLeft, hh, mem]

theorem total_eq (n k s : ℕ) :
    (∑ l ∈ Finset.range (k+1), f n k l s) = ((words k).filter (hits n s)).length := by
  simp_rw [f_counts, ← List.countP_eq_length_filter]
  apply partition
  intro w hw
  exact (List.count_le_length (a := false) (l := w)).trans (mem_words w k |>.mp hw).le

#print axioms total_eq

end TwoStripDP
