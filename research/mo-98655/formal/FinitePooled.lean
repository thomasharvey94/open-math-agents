import OMAStatements.S_mo_98655

open Set MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_98655

abbrev Label {α : Type*} (F : Finset α) := Option {a // a ∈ F}

def label {α : Type*} [DecidableEq α] (F : Finset α) (a : α) : Label F :=
  if ha : a ∈ F then some ⟨a,ha⟩ else none

def labelCell {α : Type*} (F : Finset α) : Label F → Set α
  | none => (↑F : Set α)ᶜ
  | some a => {(a : α)}

private theorem mem_labelCell {α : Type*} [DecidableEq α] (F : Finset α)
    (a : α) (b : Label F) : a ∈ labelCell F b ↔ label F a = b := by
  cases b with
  | none => simp [labelCell, label]
  | some b =>
    by_cases h : a ∈ F
    · simp [labelCell, label, h, Subtype.ext_iff]
    · have hne : a ≠ b.val := fun ha => h (ha.symm ▸ b.property)
      simp [labelCell, label, h, hne]

private theorem measurable_labelCell {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (F : Finset α) (b : Label F) :
    MeasurableSet (labelCell F b) := by
  cases b with
  | none => exact F.finite_toSet.measurableSet.compl
  | some a => exact measurableSet_singleton a.val

def pooledWord {α : Type*} [DecidableEq α] {n : ℕ} (F : Finset α) (x : Fin n → α) :
    Fin n → Label F := fun i => label F (x i)

theorem pooled_word_mass {α : Type*} [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] (F : Finset α)
    (n : ℕ) (A : Finset (Fin n → Label F)) :
    Measure.pi (fun _ : Fin n => μ) (pooledWord F ⁻¹' (↑A : Set (Fin n → Label F))) =
      ∑ w ∈ A, ∏ i : Fin n, μ (labelCell F (w i)) := by
  have hf (w : Fin n → Label F) : pooledWord F ⁻¹' {w} =
      Set.pi Set.univ (fun i => labelCell F (w i)) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_pi, mem_univ, true_implies, mem_labelCell]
    exact ⟨fun h i => congrFun h i, fun h => funext h⟩
  have hm (w : Fin n → Label F) : MeasurableSet (pooledWord F ⁻¹' {w}) := by
    rw [hf w]
    exact MeasurableSet.pi (Set.to_countable Set.univ) (fun i _ => measurable_labelCell F (w i))
  rw [← sum_measure_preimage_singleton A (fun w _ => hm w)]
  simp only [hf, Measure.pi_pi]

noncomputable def finiteScore {α : Type*} [DecidableEq α] [MeasurableSpace α]
    {n : ℕ} (μ : Measure α) (F : Finset α) (w : Fin n → Label F) : ℝ :=
  (∑ a ∈ F, term (frequency w (label F a)) (μ.real {a})) +
  term (frequency w none) (μ.real (↑F : Set α)ᶜ)

theorem finiteScore_pooledWord {α : Type*} [DecidableEq α] [MeasurableSpace α]
    {n : ℕ} (μ : Measure α) (F : Finset α) (x : Fin n → α) :
    finiteScore μ F (pooledWord F x) = pooled μ F x := by
  have hret (a : α) (ha : a ∈ F) :
      frequency (pooledWord F x) (label F a) = frequency x a := by
    unfold frequency
    congr 1
    apply Finset.filter_congr
    intro i _
    change label F (x i) = label F a ↔ x i = a
    have he : label F a = some ⟨a,ha⟩ := by simp [label, ha]
    rw [he, ← mem_labelCell]
    simp [labelCell]
  have htail : frequency (pooledWord F x) none =
      ∑ a ∈ discarded F x, frequency x a := by
    unfold frequency
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    congr 1
    apply Finset.filter_congr
    intro i _
    change label F (x i) = none ↔ x i ∈ discarded F x
    rw [← mem_labelCell]
    have hx : x i ∈ used x := Finset.mem_image_of_mem x (Finset.mem_univ i)
    simp [labelCell, discarded, hx]
  unfold finiteScore pooled
  rw [htail]
  congr 1
  calc
    _ = ∑ a ∈ F, term (frequency x a) (μ.real {a}) :=
      Finset.sum_congr rfl (fun a ha => by rw [hret a ha])
    _ = _ := by
      symm
      refine Finset.sum_subset (fun a ha => (Finset.mem_filter.mp ha).2) ?_
      intro a ha hmissing
      have hzero : frequency x a = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have h := Finset.mem_filter.mp hi
        exact hmissing (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,h.1,h.2⟩,ha⟩)
      simp [hzero,term]

theorem pooled_lower_sum {α : Type*} [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] (F : Finset α)
    (n : ℕ) (z : ℝ) :
    Measure.pi (fun _ : Fin n => μ) {x | z ≤ pooled μ F x} =
      ∑ w ∈ (Finset.univ : Finset (Fin n → Label F)).filter (fun w => z ≤ finiteScore μ F w),
        ∏ i : Fin n, μ (labelCell F (w i)) := by
  classical
  rw [← pooled_word_mass μ F n]
  congr 1
  ext x
  simp [finiteScore_pooledWord]

theorem pooled_ambiguous_sum {α : Type*} [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] (F : Finset α)
    (n : ℕ) (z : ℝ) :
    Measure.pi (fun _ : Fin n => μ) (outside n F \ {x | z ≤ pooled μ F x}) =
      ∑ w ∈ (Finset.univ : Finset (Fin n → Label F)).filter
        (fun w => (∃ i, w i = none) ∧ finiteScore μ F w < z),
        ∏ i : Fin n, μ (labelCell F (w i)) := by
  classical
  rw [← pooled_word_mass μ F n]
  congr 1
  ext x
  simp [outside, pooledWord, ← mem_labelCell, labelCell, finiteScore_pooledWord]

#print axioms pooled_lower_sum
#print axioms pooled_ambiguous_sum

end OMA.S_mo_98655
