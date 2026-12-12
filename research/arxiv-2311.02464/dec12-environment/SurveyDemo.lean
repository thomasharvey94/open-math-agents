import PeakBound

/-!
A seven-reading survey on [0,12]. All quantities are synthetic.
The first and last readings are fixed at the route endpoints and successive
movements are between 3/2 and 5/2. The intermediate location windows are
[1,3], [3,5], [5,7], [7,9], [9,11]. The certificate uses the closed matrix
below in half-distance units, with index 0 reserved for the origin.
-/

namespace Transect.Demo
open Survey
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def D : Fin 8 → Fin 8 → ℤ :=
  ![![0, 0, 5, 10, 14, 18, 21, 24],
    ![0, 0, 5, 10, 14, 18, 21, 24],
    ![-3, -3, 0, 5, 10, 15, 18, 21],
    ![-6, -6, -3, 0, 5, 10, 15, 18],
    ![-10, -10, -6, -3, 0, 5, 10, 14],
    ![-14, -14, -9, -6, -3, 0, 5, 10],
    ![-19, -19, -14, -9, -6, -3, 0, 5],
    ![-24, -24, -19, -14, -10, -6, -3, 0]]

def U : Fin 8 → ℤ := ![0, 6, 6, 6, 7, 6, 6, 6]

theorem tri : ∀ i j k, D i k ≤ D i j + D j k := by decide +kernel

noncomputable def q : Survey (Fin 8) where
  origin := 0
  length := 12
  length_nonneg := by norm_num
  K := 1
  Kpos := by norm_num
  d i j := (D i j : ℝ) / 2
  diag := by
    have hh : ∀ i, D i i = 0 := by decide
    intro i
    simp [hh]
  triangle := by
    intro i j k
    have hh : (D i k : ℝ) ≤ D i j + (D j k : ℝ) := by exact_mod_cast tri i j k
    linarith
  lower := by
    have hh : ∀ i, D i 0 ≤ 0 := by decide
    intro i
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hh i) (by norm_num)
  upper := by
    have hh : ∀ i, D 0 i ≤ 24 := by decide
    intro i
    have h : (D 0 i : ℝ) ≤ 24 := by exact_mod_cast hh i
    linarith
  cap i := (U i : ℝ) / 2
  cap_nonneg := by
    have hh : ∀ i, 0 ≤ U i := by decide
    intro i
    exact div_nonneg (by exact_mod_cast hh i) (by norm_num)

theorem seq : q.Sequential := by
  have hh : ∀ i j, i ≤ j → D j i ≤ 0 := by decide
  intro i j hij
  exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hh i j hij) (by norm_num)

def pairs : Fin 9 → Fin 2 → Fin 8 × Fin 8 :=
  ![![(1,1),(2,2)], ![(1,1),(2,2)], ![(2,2),(1,3)],
    ![(1,3),(2,4)], ![(2,4),(3,5)], ![(3,5),(4,6)],
    ![(4,6),(5,7)], ![(6,6),(5,7)], ![(6,6),(7,7)]]

theorem barriers : ∀ k a,
    q.Barrier (initial k) (23/4) (pairs k a).1 (pairs k a).2 := by
  have z : ∀ k a,
      let i := (pairs k a).1
      let j := (pairs k a).2
      i ≠ 0 ∧ j ≠ 0 ∧
      ((i = j ∧ ((i.val < k.val ∧ 2*(U i + 24 + D i 0) ≤ 23) ∨
        (¬i.val < k.val ∧ 2*(U i + D 0 i) ≤ 23))) ∨
        (i.val < k.val ∧ ¬j.val < k.val ∧ U i + U j + D i j ≤ 23)) := by decide
  intro k a
  generalize hi : (pairs k a).1 = i
  generalize hj : (pairs k a).2 = j
  have h := z k a
  dsimp only at h
  rw [hi,hj] at h
  refine ⟨h.1, h.2.1, ?_⟩
  rcases h.2.2 with ⟨he, (⟨hl, hh⟩ | ⟨hr, hh⟩)⟩ | ⟨hl, hr, hh⟩
  · refine Or.inl ⟨he, Or.inl ⟨hl, ?_⟩⟩
    have hz : 2*((U i : ℝ) + 24 + (D i 0 : ℝ)) ≤ 23 := by exact_mod_cast hh
    dsimp only [q]
    linarith
  · refine Or.inl ⟨he, Or.inr ⟨hr, ?_⟩⟩
    have hz : 2*((U i : ℝ) + (D 0 i : ℝ)) ≤ 23 := by exact_mod_cast hh
    dsimp only [q]
    linarith
  · refine Or.inr ⟨hl, hr, ?_⟩
    have hz : (U i : ℝ) + (U j : ℝ) + (D i j : ℝ) ≤ 23 := by exact_mod_cast hh
    dsimp only [q]
    linarith

theorem fit : q.Fits {3} (initial 4) (23/4) := by
  refine ⟨?_, ?_, ?_⟩
  · have z : ∀ i : Fin 8, i ≠ 0 → i ∉ ({3} : Finset (Fin 8)) → i.val < 4 →
        23 ≤ 2*(U i + 24 + D i 0) := by decide
    intro i hi hl
    have hz : 23 ≤ 2*((U i : ℝ) + 24 + (D i 0 : ℝ)) := by
      exact_mod_cast z i hi.1 hi.2 hl
    dsimp only [q]
    linarith
  · have z : ∀ i : Fin 8, i ≠ 0 → i ∉ ({3} : Finset (Fin 8)) → ¬i.val < 4 →
        23 ≤ 2*(U i + D 0 i) := by decide
    intro i hi hr
    have hz : 23 ≤ 2*((U i : ℝ) + (D 0 i : ℝ)) := by
      exact_mod_cast z i hi.1 hi.2 hr
    dsimp only [q]
    linarith
  · have z : ∀ i j : Fin 8, i ≠ 0 → i ∉ ({3} : Finset (Fin 8)) →
        j ≠ 0 → j ∉ ({3} : Finset (Fin 8)) → i.val < 4 → ¬j.val < 4 →
        23 ≤ U i + U j + D i j := by decide
    intro i j hi hj hl hr
    have hz : 23 ≤ (U i : ℝ) + (U j : ℝ) + (D i j : ℝ) := by
      exact_mod_cast z i j hi.1 hi.2 hj.1 hj.2 hl hr
    dsimp only [q]
    linarith

/-- The largest peak still compatible with one faulty reading is exactly 5.75. -/
theorem result : IsGreatest
    {t | ∃ b : Finset (Fin 8), b.card ≤ 1 ∧ q.Possible b t} (23/4) := by
  exact q.exact_peak seq pairs barriers (by decide) (by decide) fit

#print axioms result

end Transect.Demo
