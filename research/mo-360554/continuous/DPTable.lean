import TwoStripWords
import TwoStripDP

namespace OMA.S_mo_360554.DPTable

/-- Read a rectangular row, extending it by zero outside the stored entries. -/
def entry (r : List (List ℕ)) (l s : ℕ) : ℕ :=
  ((r[l]?).getD [])[s]?.getD 0

/-- Compute the row for suffix length \(k+1\) from the row for suffix length \(k\). -/
def step (n k : ℕ) (r : List (List ℕ)) : List (List ℕ) :=
  List.ofFn (fun l : Fin (k + 2) => List.ofFn (fun s : Fin (n + 1) =>
    if s.val + l.val = n then Nat.fast_choose (k + 1) l.val
    else (if 0 < l.val then entry r (l.val - 1) s.val else 0) +
      entry r l.val (s.val + 1)))

/-- Store only the previous row while advancing the two-strip recurrence. -/
def table (n : ℕ) : ℕ → List (List ℕ)
  | 0 => List.ofFn (fun _ : Fin 1 => List.ofFn (fun s : Fin (n + 1) =>
      if s.val = n then 1 else 0))
  | k + 1 => step n k (table n k)

theorem table_succ (n k : ℕ) : table n (k + 1) = step n k (table n k) := rfl

private theorem entry_ofFn {m p : ℕ} (f : Fin m → Fin p → ℕ) (l s : ℕ) :
    entry (List.ofFn (fun i => List.ofFn (f i))) l s =
      if hl : l < m then if hs : s < p then f ⟨l, hl⟩ ⟨s, hs⟩ else 0 else 0 := by
  by_cases hl : l < m <;> by_cases hs : s < p <;> simp [entry, hl, hs]

theorem entry_table (n k l s : ℕ) : entry (table n k) l s = TwoStripDP.f n k l s := by
  induction k generalizing l s with
  | zero =>
    rw [table, entry_ofFn, TwoStripDP.f_zero]
    by_cases hl : l < 1
    · have hl0 : l = 0 := by omega
      by_cases hs : s < n + 1
      · simp [hl0, hs]
      · have hsn : s ≠ n := by omega
        simp [hl0, hs, hsn]
    · have hl0 : l ≠ 0 := by omega
      simp [hl, hl0]
  | succ k ih =>
    rw [table_succ, step, entry_ofFn]
    by_cases hl : l < k + 2
    · by_cases hs : s < n + 1
      · simp only [dif_pos hl, dif_pos hs, ih, ← Nat.choose_eq_fast_choose]
        exact (TwoStripDP.f_succ n k l s).symm
      · simp only [dif_pos hl, dif_neg hs]
        exact (TwoStripDP.f_eq_zero_of_lt n (k + 1) l s (by omega)).symm
    · simp only [dif_neg hl]
      exact (TwoStripDP.f_eq_zero_of_gt n (k + 1) l s (by omega)).symm

/-- Sum the buckets for every possible initial number of left-strip arrivals. -/
def rowTotal (k : ℕ) (r : List (List ℕ)) : ℕ :=
  ∑ l ∈ Finset.range (k + 1), entry r l 0

theorem good_eq_rowTotal (n k : ℕ) : IntegerScan.good 2 1 n k = rowTotal k (table n k) := by
  rw [TwoStripWords.good_eq_hits, ← TwoStripDP.total_eq n k 0, rowTotal]
  simp only [entry_table]

#print axioms good_eq_rowTotal

end OMA.S_mo_360554.DPTable
