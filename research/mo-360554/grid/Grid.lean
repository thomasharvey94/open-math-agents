import Scan

namespace OMA.S_mo_360554

private theorem cell_phase_le (a b : ℤ) (u v : ℝ)
    (hu : 0 ≤ u ∧ u < 1) (hv : 0 ≤ v ∧ v < 1) :
    (a : ℝ) + u ≤ (b : ℝ) + v ↔ a < b ∨ a = b ∧ u ≤ v := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hab' : (a : ℝ) + 1 ≤ (b : ℝ) := by
      exact_mod_cast (show a + 1 ≤ b by omega)
    simp [hab, show (a : ℝ) + u ≤ (b : ℝ) + v by linarith [hu.2, hv.1]]
  · simp
  · have hba' : (b : ℝ) + 1 ≤ (a : ℝ) := by
      exact_mod_cast (show b + 1 ≤ a by omega)
    simp [not_lt.mpr hba.le, hba.ne.symm,
      show ¬ (a : ℝ) + u ≤ (b : ℝ) + v by linarith [hu.1, hv.2]]

private abbrev Cut (k : ℕ) := Option (Fin k ⊕ Fin k) ⊕ Unit

private def cutValue {k : ℕ} (T τ : ℝ) (x : Fin k → ℝ) : Cut k → ℝ
  | .inl j => candidate τ x j
  | .inr _ => T - τ

private def cutCell {k : ℕ} (T τ : ℤ) (cell : Fin k → ℤ) : Cut k → ℤ
  | .inl none => 0
  | .inl (some (.inl i)) => cell i
  | .inl (some (.inr i)) => cell i - τ
  | .inr _ => T - τ

private def cutArrival {k : ℕ} : Cut k → Option (Fin k)
  | .inl (some (.inl i)) | .inl (some (.inr i)) => some i
  | _ => none

private def cutPhase {k : ℕ} (u : Fin k → ℝ) (a : Cut k) : ℝ :=
  (cutArrival a).elim 0 u

private theorem cut_value_eq {k : ℕ} (T τ : ℤ) (cell : Fin k → ℤ)
    (u : Fin k → ℝ) (a : Cut k) :
    cutValue T τ (fun i => (cell i : ℝ) + u i) a =
      (cutCell T τ cell a : ℝ) + cutPhase u a := by
  rcases a with (j | a)
  · rcases j with (_ | i)
    · simp [cutValue, candidate, cutCell, cutPhase, cutArrival]
    · cases i with
      | inl i => rfl
      | inr i =>
        simp [cutValue, candidate, cutCell, cutPhase, cutArrival, Int.cast_sub]
        ring
  · simp [cutValue, cutCell, cutPhase, cutArrival, Int.cast_sub]

/-- Replacing phases inside integer cells preserves all scan hit events when it
preserves their weak order. The windows may start at arbitrary real times. -/
theorem window_iff_of_phase_order (T τ : ℤ) (n k : ℕ)
    (cell : Fin k → ℤ) (u v : Fin k → ℝ)
    (hu : ∀ i, 0 < u i ∧ u i < 1) (hv : ∀ i, 0 < v i ∧ v i < 1)
    (horder : ∀ i j, u i ≤ u j ↔ v i ≤ v j) :
    window T τ n k (fun i => (cell i : ℝ) + u i) ↔
      window T τ n k (fun i => (cell i : ℝ) + v i) := by
  classical
  let x : Fin k → ℝ := fun i => (cell i : ℝ) + u i
  let y : Fin k → ℝ := fun i => (cell i : ℝ) + v i
  change window T τ n k x ↔ window T τ n k y
  have hphase (w : Fin k → ℝ) (hw : ∀ i, 0 < w i ∧ w i < 1) (a : Cut k) :
      0 ≤ cutPhase w a ∧ cutPhase w a < 1 := by
    cases h : cutArrival a with
    | none => simp [cutPhase, h]
    | some i => simpa [cutPhase, h] using And.intro (hw i).1.le (hw i).2
  have hweak (a b : Cut k) : cutPhase u a ≤ cutPhase u b ↔ cutPhase v a ≤ cutPhase v b := by
    cases ha : cutArrival a with
    | none =>
      cases hb : cutArrival b with
      | none => simp [cutPhase, ha, hb]
      | some j => simp [cutPhase, ha, hb, (hu j).1.le, (hv j).1.le]
    | some i =>
      cases hb : cutArrival b with
      | none => simp [cutPhase, ha, hb, not_le.mpr (hu i).1, not_le.mpr (hv i).1]
      | some j => simpa [cutPhase, ha, hb] using horder i j
  have hcompare (a b : Cut k) : cutValue T τ x a ≤ cutValue T τ x b ↔
      cutValue T τ y a ≤ cutValue T τ y b := by
    change cutValue T τ (fun i => (cell i : ℝ) + u i) a ≤
      cutValue T τ (fun i => (cell i : ℝ) + u i) b ↔
      cutValue T τ (fun i => (cell i : ℝ) + v i) a ≤
      cutValue T τ (fun i => (cell i : ℝ) + v i) b
    simp only [cut_value_eq]
    rw [cell_phase_le _ _ _ _ (hphase u hu a) (hphase u hu b),
      cell_phase_le _ _ _ _ (hphase v hv a) (hphase v hv b), hweak a b]
  rw [window_iff_candidate, window_iff_candidate]
  apply exists_congr
  intro j
  dsimp only
  have hleft : 0 ≤ candidate τ x j ↔ 0 ≤ candidate τ y j :=
    hcompare (.inl none) (.inl j)
  have hright : candidate τ x j + (τ : ℝ) ≤ T ↔ candidate τ y j + (τ : ℝ) ≤ T := by
    simp only [← le_sub_iff_add_le]
    exact hcompare (.inl j) (.inr ())
  have hcount :
      Finset.univ.filter (fun i => candidate τ x j < x i ∧ x i ≤ candidate τ x j + τ) =
      Finset.univ.filter (fun i => candidate τ y j < y i ∧ y i ≤ candidate τ y j + τ) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_iff_not_ge,
      ← sub_le_iff_le_add]
    exact and_congr (not_congr (hcompare (.inl (some (.inl i))) (.inl j)))
      (hcompare (.inl (some (.inr i))) (.inl j))
  rw [hleft, hright, hcount]

#print axioms window_iff_of_phase_order

end OMA.S_mo_360554
