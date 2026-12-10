import OMAStatements.S_mo_382931

open OMA.S_mo_382931

open Finset

private theorem jump_formula (C Cx Cxx : Coefficients) (z : Jumps)
    (ha : 0 < C.a) (h0 : ∀ j, z 0 j = 0) (h1 : ∀ j, z 1 j = 0)
    (h21 : z 2 1 = 0) (h22 : z 2 2 = 0)
    (p0 : traceOp C z 0 = 0)
    (p1 : traceOp C z 1 + traceOp Cx z 0 = -1)
    (p2 : traceOp C z 2 + 2 * traceOp Cx z 1 + traceOp Cxx z 0 = 0) :
    z 2 0 = 0 ∧ z 3 0 = -1 / C.a ∧
      z 4 0 = -((2 * Cx.a + C.d) * z 3 0 + 2 * C.b * z 3 1) / C.a := by
  have h20 : z 2 0 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left ha.ne'
    simpa [traceOp, h0, h1] using p0
  refine ⟨h20, (eq_div_iff ha.ne').2 ?_, (eq_div_iff ha.ne').2 ?_⟩
  · simpa [traceOp, h0, h1, h20, h21, mul_comm] using p1
  · simp [traceOp, h0, h1, h20, h21, h22] at p2
    linarith only [p2]

private theorem aligned_lift (j3 j4 h : ℝ) (hh : 0 < h) :
    secondDifference h (lift j3 j4) 0 = j3 * h / 6 + j4 * h ^ 2 / 24 := by
  simp [secondDifference, lift, hingePower, max_eq_left hh.le,
    max_eq_right (neg_nonpos.mpr hh.le)]
  field_simp

private theorem row_bound {ι : Type} [Fintype ι] (d b u : ι → ℝ)
    (w : ι → ι → ℝ) (ε : ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hb : ∀ i, 0 < b i) (hbar : ∀ i, 0 < applyRow d w b i)
    (hres : ∀ i, |applyRow d w u i| ≤ ε * applyRow d w b i) (i : ι) :
    |u i| ≤ ε * b i := by
  classical
  let v : ι → ℝ := fun j => |u j| / b j
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_max_image (Finset.univ : Finset ι) v ⟨i, mem_univ i⟩
  have hpeak (j : ι) : |u j| ≤ v k * b j :=
    (div_le_iff₀ (hb j)).mp (hk j (mem_univ j))
  have hpeak_eq : |u k| = v k * b k := by
    exact (div_eq_iff (hb k).ne').mp (show |u k| / b k = v k from rfl)
  have sum_bound :
      |∑ j, w k j * u j| ≤ v k * ∑ j, w k j * b j := calc
    _ ≤ ∑ j, |w k j * u j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, v k * (w k j * b j) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (hw k j)]
      exact (mul_le_mul_of_nonneg_left (hpeak j) (hw k j)).trans_eq (by ring)
    _ = _ := by rw [Finset.mul_sum]
  have hd : 0 ≤ d k := by
    have hs : 0 ≤ ∑ j, w k j * b j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hw k j) (hb j).le
    have hp : 0 < d k * b k := by
      have := hbar k
      unfold applyRow at this
      linarith
    exact nonneg_of_mul_nonneg_left hp.le (hb k)
  have hl : v k * applyRow d w b k ≤ |applyRow d w u k| := by
    have htriangle := abs_sub_abs_le_abs_sub (d k * u k) (∑ j, w k j * u j)
    rw [abs_mul, abs_of_nonneg hd, hpeak_eq] at htriangle
    unfold applyRow
    nlinarith only [htriangle, sum_bound]
  have hv : v k ≤ ε :=
    le_of_mul_le_mul_right (hl.trans (hres k)) (hbar k)
  exact (hpeak i).trans (mul_le_mul_of_nonneg_right hv (hb i).le)

theorem OMA.solution : type_of% @OMA.S_mo_382931.main := by
  exact ⟨jump_formula, aligned_lift, @row_bound⟩

