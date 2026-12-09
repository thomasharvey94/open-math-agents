import Scan

namespace OMA.S_mo_360554.IntegerScan

theorem scale_window (T W d : ℝ) (hd : 0 < d) (n k : ℕ) (x : Fin k → ℝ) :
    window (T*d) (W*d) n k (fun i => x i*d) ↔ window T W n k x := by
  constructor
  · rintro ⟨s, hs, hend, hn⟩
    refine ⟨s/d, div_nonneg hs hd.le, ?_, ?_⟩
    · have h : s/d ≤ T-W := (div_le_iff₀ hd).2 (by nlinarith)
      linarith
    · rw [← hn]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [div_lt_iff₀ hd]
      constructor
      · rintro ⟨hl, hr⟩
        refine ⟨hl, ?_⟩
        have h := mul_le_mul_of_nonneg_right hr hd.le
        rwa [add_mul, div_mul_cancel₀ _ hd.ne'] at h
      · rintro ⟨hl, hr⟩
        refine ⟨hl, (mul_le_mul_iff_left₀ hd).mp ?_⟩
        rwa [add_mul, div_mul_cancel₀ _ hd.ne']
  · rintro ⟨s, hs, hend, hn⟩
    refine ⟨s*d, mul_nonneg hs hd.le, ?_, ?_⟩
    · rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hend hd.le
    · simpa only [← add_mul, mul_lt_mul_iff_left₀ hd, mul_le_mul_iff_left₀ hd] using hn

def cut {k : ℕ} (W : ℤ) (x : Fin k → ℤ) : Option (Fin k ⊕ Fin k) → ℤ
  | none => 0
  | some (.inl i) => x i
  | some (.inr i) => x i - W

def hits (T W : ℤ) (n k : ℕ) (x : Fin k → ℤ) : Bool :=
  decide (∃ j : Option (Fin k ⊕ Fin k),
    let s := cut W x j
    0 ≤ s ∧ s + W ≤ T ∧
      (Finset.univ.filter fun i => s < x i ∧ x i ≤ s + W).card = n)

theorem cast_iff (T W : ℤ) (n k : ℕ) (x : Fin k → ℤ) :
    window (T : ℝ) (W : ℝ) n k (fun i => (x i : ℝ)) ↔ hits T W n k x = true := by
  rw [window_iff_candidate]
  have hcut (j : Option (Fin k ⊕ Fin k)) :
      candidate (W : ℝ) (fun i => (x i : ℝ)) j = (cut W x j : ℝ) := by
    cases j with
    | none => simp [cut, candidate]
    | some a => cases a <;> simp [cut, candidate]
  simp [hits, hcut, ← Int.cast_add]

def position {H k : ℕ} (c : Fin k → Fin H) (i : Fin k) : ℤ :=
  (c i).val * ((k : ℤ) + 1) + (i.val : ℤ) + 1

def wordHit (H W n k : ℕ) (c : Fin k → Fin H) : Bool :=
  hits ((H : ℤ)*(k+1)) ((W : ℤ)*(k+1)) n k (position c)

theorem wordHit_iff (H W n k : ℕ) (c : Fin k → Fin H) :
    wordHit H W n k c = true ↔ window (H : ℝ) (W : ℝ) n k
      (fun i => ((c i).val : ℝ) + ((i.val : ℝ)+1)/((k : ℝ)+1)) := by
  let d : ℝ := (k : ℝ) + 1
  have hd : 0 < d := by dsimp [d]; positivity
  rw [← scale_window _ _ d hd, wordHit, ← cast_iff]
  push_cast
  have he (i : Fin k) : (position c i : ℝ) =
      (((c i).val : ℝ) + ((i.val : ℝ)+1)/((k : ℝ)+1))*d := by
    dsimp [position, d]
    push_cast
    field_simp
    ring
  simp_rw [he]
  rfl

def good (H W n k : ℕ) : ℕ :=
  (Finset.univ.filter (fun c : Fin k → Fin H => wordHit H W n k c = true)).card

theorem three_cells : good 3 1 2 2 = 5 := by decide +kernel

end OMA.S_mo_360554.IntegerScan

#print axioms OMA.S_mo_360554.IntegerScan.wordHit_iff
