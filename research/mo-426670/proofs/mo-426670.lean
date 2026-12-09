import OMAStatements.S_mo_426670

open OMA.S_mo_426670

namespace LocalRegression

variable {n d : ℕ} {r : ℝ} {s : Graph n}

private theorem den (hr : 0 < r) (hr₁ : r < 1) (d : ℕ) :
    0 < 1-r+d*r := add_pos_of_pos_of_nonneg (sub_pos.mpr hr₁) (by positivity)

private theorem varFormula (hr : 0 < r) (hr₁ : r < 1) (d : ℕ) :
    variance r d = (1-r)*(1+d*r)/(1-r+d*r) := by
  unfold variance beta
  field_simp [(den hr hr₁ d).ne']; ring

private theorem fit (hr : 0 < r) (hr₁ : r < 1) {t : Finset (Fin n)}
    (ht : t.card = d) (b : V n) :
    loss t r (fun _ => beta r d) = variance r d ∧ variance r d ≤ loss t r b := by
  have hb : beta r d * (1-r+d*r) = r := by
    exact div_mul_cancel₀ _ (den hr hr₁ d).ne'
  have hsq : (∑ j ∈ t, (b j-beta r d)^2) =
      (∑ j ∈ t, (b j)^2) - 2*beta r d*(∑ j ∈ t, b j) + d*(beta r d)^2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp [← Finset.sum_mul, ht]
    rw [← Finset.mul_sum]
    ring
  constructor
  · simp [loss, ht, variance]
    linear_combination ((d:ℝ)*beta r d)*hb
  · have hzero : loss t r b - variance r d =
        (1-r)*(∑ j ∈ t, (b j-beta r d)^2) + r*((∑ j ∈ t, b j)-d*beta r d)^2 := by
      rw [hsq]; unfold loss variance
      linear_combination (2*(∑ j ∈ t, b j)-(d:ℝ)*beta r d)*hb
    have hnon := Finset.sum_nonneg (s:=t) (fun j _ => sq_nonneg (b j - beta r d))
    linarith [mul_nonneg (sub_nonneg.mpr hr₁.le) hnon,
      mul_nonneg hr.le (sq_nonneg ((∑ j ∈ t, b j)-d*beta r d))]

private theorem err_formula (hr : 0 < r) (hr₁ : r < 1) (hs : ∀ i, (s i).card = d)
    (x : V n) (i : Fin n) :
    err s r d x i = coef r d * (x i + (∑ j ∈ s i, x j) - ∑ j, x j) := by
  have h₁ := (den hr hr₁ d).ne'
  have h₂ : (1+(d:ℝ)*r) ≠ 0 := by positivity
  have hv : 0 < variance r d := by
    rw [varFormula hr hr₁]; exact div_pos (mul_pos (sub_pos.mpr hr₁) (by positivity)) (den hr hr₁ d)
  have hbc : coef r d * variance r d = beta r d*(1-r) := by
    rw [varFormula hr hr₁]; unfold coef beta; field_simp [h₁,h₂]
  have hb : beta r d*(1-r+d*r) = r := div_mul_cancel₀ _ h₁
  unfold err precond gram
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, hs, nsmul_eq_mul]
  rw [sub_eq_iff_eq_add, add_comm (coef r d * _) _, ← sub_eq_iff_eq_add, eq_div_iff hv.ne']
  rw [sub_mul, mul_right_comm (coef r d) _ (variance r d), hbc]
  unfold variance
  linear_combination ((∑ j, x j)-x i)*hb

private theorem complement_sum (hloop : ∀ i, i ∉ s i) (x : V n) (i : Fin n) :
    (∑ j ∈ Finset.univ \ insert i (s i), x j) + (x i + ∑ j ∈ s i, x j) =
      ∑ j, x j := by
  rw [← Finset.sum_insert (hloop i)]
  exact Finset.sum_sdiff (Finset.subset_univ _) 

private theorem sum_bound {x : V n} {B : ℝ} (hx : bounded x B) (t : Finset (Fin n)) :
    |∑ j ∈ t, x j| ≤ t.card*B := by
  calc
    _ ≤ ∑ j ∈ t, |x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ t, B := Finset.sum_le_sum fun j _ => hx j
    _ = _ := by simp

private theorem sum_neighbors (hs : ∀ i, (s i).card = d)
    (hsym : ∀ i j, j ∈ s i ↔ i ∈ s j) (x : V n) :
    (∑ i, ∑ j ∈ s i, x j) = d*∑ j, x j := by
  classical
  calc
    _ = ∑ i, ∑ j, if j ∈ s i then x j else 0 := by simp
    _ = ∑ j, ∑ i, if i ∈ s j then x j else 0 := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro i _; simp only [hsym i j]
    _ = _ := by simp [hs, Finset.mul_sum]

theorem complete : type_of% @OMA.S_mo_426670.main := by
  intro n d r s hn hr hr₁ hs hloop hsym
  have hc : 0 < coef r d := by unfold coef; positivity
  have hex (x : V n) (i : Fin n) : err s r d x i =
      -coef r d * (∑ j ∈ Finset.univ \ insert i (s i), x j) := by
    rw [err_formula hr hr₁ hs]
    linear_combination (coef r d)*(complement_sum hloop x i)
  have hcard (i : Fin n) : ((Finset.univ \ insert i (s i)).card : ℝ) = (n:ℝ)-1-d := by
    have hi := Finset.card_le_card (Finset.subset_univ (insert i (s i)))
    rw [Finset.card_insert_of_notMem (hloop i), hs, Finset.card_univ, Fintype.card_fin] at hi
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem (hloop i), hs, Nat.cast_sub hi]
    push_cast; ring
  have hcq : coef r d*(1+d) < 1 := by
    unfold coef
    have hden : 0 < 1+(d:ℝ)*r := by positivity
    rw [div_mul_eq_mul_div, div_lt_one hden]; linarith
  refine ⟨fun i b => fit hr hr₁ (hs i) b, hex, ?_, ⟨hcq, ?_⟩, ?_⟩
  · let i : Fin n := ⟨0, hn⟩
    constructor
    · rintro ⟨q, _, hq, h⟩
      have hb : bounded (fun _ : Fin n => (1:ℝ)) 1 := by intro j; simp
      have h' := h _ _ hb i
      rw [hex] at h'
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, abs_mul, abs_neg,
        abs_of_pos hc] at h'
      rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ ((Finset.univ \ insert i (s i)).card : ℝ)),
        hcard] at h'; linarith
    · intro hq
      refine ⟨coef r d*((n:ℝ)-1-d), ?_, hq, ?_⟩
      · rw [← hcard i]; positivity
      · intro x B hx j
        rw [hex, abs_mul, abs_neg, abs_of_pos hc, mul_assoc, ← hcard j]
        exact mul_le_mul_of_nonneg_left (sum_bound hx _) hc.le
  · intro x B hx hB
    have hact (i : Fin n) : err s r d x i = coef r d*(x i+∑ j ∈ s i, x j) := by
      rw [err_formula hr hr₁ hs, hx, sub_zero]
    constructor
    · simp_rw [hact]; rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_neighbors hs hsym, hx]
      ring
    · intro i
      rw [hact, abs_mul, abs_of_pos hc, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hc.le
      have h := sum_bound hB (s i)
      rw [hs] at h
      linarith [abs_add_le (x i) (∑ j ∈ s i, x j), hB i]
  · intro x l hx hv i; rw [err_formula hr hr₁ hs, hx, hv]; ring

end LocalRegression

theorem OMA.solution : type_of% @OMA.S_mo_426670.main := LocalRegression.complete
