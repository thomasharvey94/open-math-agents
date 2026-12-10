import OMAStatements.S_mo_98655

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OMA.S_mo_98655

private theorem log_sum_bound {α : Type*} (s : Finset α) (h : s.Nonempty)
    (a b : α → ℝ) (B : ℝ) (ha : ∀ i ∈ s, 0 < a i)
    (hb : ∀ i ∈ s, 0 < b i) (hB : (∑ i ∈ s, b i) ≤ B) :
    (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i)/B) ≤
      ∑ i ∈ s, a i*Real.log (a i/b i) := by
  let A := ∑ i ∈ s, a i
  have hA : 0 < A := Finset.sum_pos ha h
  have hBp : 0 < B := (Finset.sum_pos hb h).trans_le hB
  have hstep : ∀ i ∈ s, a i*Real.log (A/B) - a i*Real.log (a i/b i) ≤
      (A/B)*b i - a i := by
    intro i hi
    have hiA := ha i hi
    have hiB := hb i hi
    have hr : (A/B)/(a i/b i) = A*b i/(B*a i) := by field_simp
    have hl := Real.log_le_sub_one_of_pos (show 0 < A*b i/(B*a i) by positivity)
    rw [← hr, Real.log_div (by positivity : A/B ≠ 0) (by positivity : a i/b i ≠ 0)] at hl
    have hm := mul_le_mul_of_nonneg_left hl hiA.le
    calc
      _ = a i*(Real.log (A/B) - Real.log (a i/b i)) := by ring
      _ ≤ a i*(A*b i/(B*a i)-1) := by simpa only [hr] using hm
      _ = _ := by field_simp
  have hsum := Finset.sum_le_sum hstep
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum
  have he : A/B * (∑ i ∈ s, b i) ≤ A := by
    calc
      _ ≤ A/B*B := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = A := div_mul_cancel₀ _ hBp.ne'
  linarith only [hsum,he]

private theorem frequency_pos {α : Type*} [DecidableEq α] {n : ℕ}
    (x : Fin n → α) {a : α} (ha : a ∈ used x) : 0 < frequency x a := by
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp ha
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩

theorem pooled_le_full {α : Type*} [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ]
    {n : ℕ} (F : Finset α) (x : Fin n → α) (hμ : ∀ a, 0 < μ.real {a}) :
    pooled μ F x ≤ full μ x := by
  classical
  unfold pooled full
  rw [← Finset.sum_filter_add_sum_filter_not (used x) (fun a => a ∈ F)]
  apply add_le_add_right
  change term (∑ i ∈ discarded F x, frequency x i) (μ.real (↑F : Set α)ᶜ) ≤
    ∑ i ∈ discarded F x, term (frequency x i) (μ.real {i})
  by_cases h : (discarded F x).Nonempty
  · have hB : (∑ i ∈ discarded F x, μ.real {i}) ≤ μ.real (↑F : Set α)ᶜ := by
      rw [sum_measureReal_singleton]
      exact measureReal_mono (fun i hi => (Finset.mem_filter.mp hi).2) (by finiteness)
    have ha : ∀ i ∈ discarded F x, 0 < (frequency x i : ℝ) := fun i hi =>
      Nat.cast_pos.mpr (frequency_pos x (Finset.mem_filter.mp hi).1)
    simpa only [term, Nat.cast_sum] using
      log_sum_bound (discarded F x) h (fun i => (frequency x i : ℝ))
        (fun i => μ.real {i}) (μ.real (↑F : Set α)ᶜ) ha (fun i _ => hμ i) hB
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp [term]

theorem pooled_eq_full {α : Type*} [DecidableEq α] [MeasurableSpace α]
    (μ : Measure α) {n : ℕ} (F : Finset α) (x : Fin n → α) (hx : x ∉ outside n F) :
    pooled μ F x = full μ x := by
  classical
  have hπ : x ∈ Set.pi Set.univ (fun _ => (↑F : Set α)) := by simpa [outside] using hx
  have hall : ∀ a ∈ used x, a ∈ F := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    exact hπ i (Set.mem_univ _)
  have hempty : discarded F x = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun a ha => (Finset.mem_filter.mp ha).2 (hall a (Finset.mem_filter.mp ha).1)
  simp [pooled, full, hempty, Finset.filter_eq_self.mpr hall, term]

theorem outside_mass {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] (n : ℕ) (F : Finset α) :
    Measure.pi (fun _ : Fin n => μ) (outside n F) = 1-μ (↑F : Set α)^n := by
  have hm : MeasurableSet (Set.pi Set.univ (fun _ : Fin n => (↑F : Set α))) :=
    MeasurableSet.pi (Set.to_countable Set.univ) (fun _ _ => F.finite_toSet.measurableSet)
  unfold outside
  rw [measure_compl hm (by finiteness), measure_univ, Measure.pi_pi]
  simp

end OMA.S_mo_98655

open OMA.S_mo_98655

theorem OMA.solution : type_of% @OMA.S_mo_98655.main := by
  classical
  intro α _ _ _ _ μ _ F n z hμ
  dsimp only
  let P := Measure.pi (fun _ : Fin n => μ)
  let L := {x : Fin n → α | z ≤ pooled μ F x}
  let E := {x : Fin n → α | z ≤ full μ x}
  let U := outside n F \ L
  change P L ≤ P E ∧ P E ≤ P L + P U ∧ P U ≤ 1-μ (↑F : Set α)^n
  have hL : L ⊆ E := fun x hx => le_trans hx (pooled_le_full μ F x hμ)
  have hE : E ⊆ L ∪ U := by
    intro x hx
    by_cases h : x ∈ L
    · exact Or.inl h
    · refine Or.inr ⟨?_,h⟩
      by_contra hout
      apply h
      change z ≤ pooled μ F x
      rw [pooled_eq_full μ F x hout]
      exact hx
  exact ⟨measure_mono hL, (measure_mono hE).trans (measure_union_le L U),
    (measure_mono (sdiff_subset : U ⊆ outside n F)).trans_eq (outside_mass μ n F)⟩
