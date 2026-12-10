import OMAStatements.S_mo_70986

open Finset OMA.S_mo_70986

private theorem row_sub {ι : Type*} [Fintype ι] (d : ι → ℝ) (w : ι → ι → ℝ)
    (u v : ι → ℝ) (i : ι) :
    row d w (fun j => u j - v j) i = row d w u i - row d w v i := by
  simp only [row, mul_sub, Finset.sum_sub_distrib]
  ring

private theorem weighted_bound {ι : Type*} [Fintype ι] (S : Finset ι) (d b e : ι → ℝ)
    (w : ι → ι → ℝ) (ε : ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hbar : ∀ i ∈ S, 0 < b i ∧ 0 < row d w b i)
    (hout : ∀ i ∉ S, b i = 0 ∧ e i = 0)
    (hres : ∀ i ∈ S, |row d w e i| ≤ ε * row d w b i) (i : ι) :
    |e i| ≤ ε * b i := by
  classical
  by_cases hi : i ∈ S
  · let v : ι → ℝ := fun j => |e j| / b j
    obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image S v ⟨i, hi⟩
    have hpeak (j : ι) : |e j| ≤ v k * b j := by
      by_cases hj : j ∈ S
      · exact (div_le_iff₀ ((hbar j hj).1)).mp (hmax j hj)
      · simp [(hout j hj).1, (hout j hj).2]
    have hpeak_eq : |e k| = v k * b k :=
      (div_eq_iff ((hbar k hk).1.ne')).mp (show |e k| / b k = v k from rfl)
    have sum_bound :
        |∑ j, w k j * e j| ≤ v k * ∑ j, w k j * b j := calc
      _ ≤ ∑ j, |w k j * e j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, v k * (w k j * b j) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_of_nonneg (hw k j)]
        exact (mul_le_mul_of_nonneg_left (hpeak j) (hw k j)).trans_eq (by ring)
      _ = _ := by rw [Finset.mul_sum]
    have hd : 0 ≤ d k := by
      have hb (j : ι) : 0 ≤ b j := by
        by_cases hj : j ∈ S
        · exact (hbar j hj).1.le
        · rw [(hout j hj).1]
      have hs : 0 ≤ ∑ j, w k j * b j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hw k j) (hb j)
      have hp : 0 < d k * b k := by
        have h := (hbar k hk).2
        unfold row at h
        linarith
      exact nonneg_of_mul_nonneg_left hp.le (hbar k hk).1
    have hl : v k * row d w b k ≤ |row d w e k| := by
      have htriangle := abs_sub_abs_le_abs_sub (d k * e k) (∑ j, w k j * e j)
      rw [abs_mul, abs_of_nonneg hd, hpeak_eq] at htriangle
      unfold row
      nlinarith only [htriangle, sum_bound]
    have hv : v k ≤ ε :=
      le_of_mul_le_mul_right (hl.trans (hres k hk)) (hbar k hk).2
    exact (hpeak i).trans (mul_le_mul_of_nonneg_right hv (hbar i hi).1.le)
  · simp [(hout i hi).1, (hout i hi).2]

private theorem certify {ι : Type} [Fintype ι] (S : Finset ι) (d f b v u : ι → ℝ)
    (w : ι → ι → ℝ) (ε : ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hbar : ∀ i ∈ S, 0 < b i ∧ 0 < row d w b i)
    (hout : ∀ i ∉ S, b i = 0 ∧ v i = 0 ∧ u i = 0)
    (hsolve : ∀ i ∈ S, row d w u i = f i)
    (hres : ∀ i ∈ S, |row d w v i - f i| ≤ ε * row d w b i)
    (hactive : ∀ i ∈ S, ε * b i < v i)
    (hinactive : ∀ i ∉ S, f i + ε * (∑ j, w i j * b j) ≤ row d w v i) :
    (∀ i, |u i - v i| ≤ ε * b i) ∧ Obstacle d f w u ∧
      (∀ i, 0 < u i ↔ i ∈ S) := by
  classical
  have hb : ∀ i, |u i - v i| ≤ ε * b i := by
    apply weighted_bound S d b (fun j => u j - v j) w ε hw hbar
    · intro i hi
      obtain ⟨hbi, hvi, hui⟩ := hout i hi
      simp [hbi, hui, hvi]
    · intro i hi
      rw [row_sub, hsolve i hi, abs_sub_comm]
      exact hres i hi
  have hp (i : ι) (hi : i ∈ S) : 0 < u i := by
    linarith [(abs_le.mp (hb i)).1, hactive i hi]
  refine ⟨hb, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ S
    · rw [hsolve i hi]
      exact ⟨(hp i hi).le, le_rfl, by simp⟩
    · obtain ⟨_, hvi, hui⟩ := hout i hi
      refine ⟨hui.ge, ?_, by simp [hui]⟩
      have hs : (∑ j, w i j * (u j - v j)) ≤ ε * (∑ j, w i j * b j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j _
        calc
          w i j * (u j - v j) ≤ w i j * (ε * b j) :=
            mul_le_mul_of_nonneg_left (abs_le.mp (hb j)).2 (hw i j)
          _ = _ := by ring
      have hdiff : -(∑ j, w i j * (u j - v j)) = row d w u i - row d w v i := by
        calc
          _ = row d w (fun j => u j - v j) i := by simp [row, hui, hvi]
          _ = _ := row_sub d w u v i
      linarith only [hdiff, hs, hinactive i hi]
  · intro i
    constructor
    · intro h
      by_contra hi
      simp [(hout i hi).2.2] at h
    · exact hp i

private theorem unique_solution {ι : Type} [Fintype ι] (d f : ι → ℝ)
    (w : ι → ι → ℝ) (hpd : ∀ z : ι → ℝ, z ≠ 0 → 0 < ∑ i, z i * row d w z i)
    (u v : ι → ℝ) (hu : Obstacle d f w u) (hv : Obstacle d f w v) : u = v := by
  classical
  by_contra h
  have hz : (fun i => u i - v i) ≠ 0 := by
    intro he
    apply h
    funext i
    exact sub_eq_zero.mp (congrFun he i)
  have ht := hpd _ hz
  have hsum : (∑ i, (u i - v i) * row d w (fun j => u j - v j) i) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    rw [row_sub]
    obtain ⟨hu0, huf, huc⟩ := hu i
    obtain ⟨hv0, hvf, hvc⟩ := hv i
    have huv := mul_nonneg hu0 (sub_nonneg.mpr hvf)
    have hvu := mul_nonneg hv0 (sub_nonneg.mpr huf)
    nlinarith only [huc, hvc, huv, hvu]
  exact (not_lt_of_ge hsum) ht

theorem OMA.solution : type_of% @OMA.S_mo_70986.main := by
  exact ⟨@certify, @unique_solution⟩
