import Mathlib

/-!
Arbitrary independent, identically distributed inspection batches; each purchased visit
has a nonnegative charge that may depend on the visit. The exhaustion comparison adapts
ECqwq's fixed-size proof for MO 235585 (PR 177107). In particular, the residual-quota
operators commute; unlike fixed-size comparisons, the mean costs need not be ordered.
Source: https://github.com/lefttosolve2/open-math-agents/pull/177107
-/

noncomputable section
open scoped ENNReal NNReal Classical
open Finset

namespace InspectionQuota

abbrev Batch (n : ℕ) := Finset (Fin n)
abbrev Quota (n : ℕ) := Fin n → ℕ

structure Law (n : ℕ) where
  mass : Batch n → ℝ≥0
  total : ∑ s, mass s = 1
  charge : Batch n → ℝ≥0

def meanCost {n : ℕ} (L : Law n) : ℝ≥0 := ∑ s, L.mass s * L.charge s

def cover {n : ℕ} (L : Law n) (D : Batch n) : ℝ≥0 :=
  ∑ s, if D ⊆ s then L.mass s else 0

def remaining {n : ℕ} (m : Quota n) (s : Batch n) : Quota n :=
  fun i => m i - if i ∈ s then 1 else 0

private theorem remaining_comm {n : ℕ} (m : Quota n) (s t : Batch n) :
    remaining (remaining m s) t = remaining (remaining m t) s := by
  ext i
  simp only [remaining]
  split_ifs <;> omega

def unpaid {n : ℕ} (m : Quota n) : ℝ≥0∞ := if m = 0 then 0 else 1

def nextMean {n : ℕ} (L : Law n) (f : Quota n → ℝ≥0∞) (m : Quota n) : ℝ≥0∞ :=
  ∑ s, (L.mass s : ℝ≥0∞) * f (remaining m s)

private theorem mean_mono {n : ℕ} (L : Law n) {f g : Quota n → ℝ≥0∞}
    (h : ∀ x, f x ≤ g x) (m : Quota n) : nextMean L f m ≤ nextMean L g m :=
  Finset.sum_le_sum fun _ _ => mul_le_mul_right (h _) _

private theorem mean_add {n : ℕ} (L : Law n) (f g : Quota n → ℝ≥0∞) (m : Quota n) :
    nextMean L (fun v => f v + g v) m = nextMean L f m + nextMean L g m := by
  simp only [nextMean, mul_add, sum_add_distrib]

private theorem mean_scale {n : ℕ} (L : Law n) (a : ℝ≥0∞) (f : Quota n → ℝ≥0∞)
    (m : Quota n) : nextMean L (fun v => a * f v) m = a * nextMean L f m := by
  simp only [nextMean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ac_rfl

private theorem mean_comm {n : ℕ} (A B : Law n) (f : Quota n → ℝ≥0∞) (m : Quota n) :
    nextMean A (nextMean B f) m = nextMean B (nextMean A f) m := by
  simp only [nextMean, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro t _
  apply Finset.sum_congr rfl; intro s _
  rw [remaining_comm]
  ac_rfl

private theorem mean_tsum {n : ℕ} (L : Law n) (f : ℕ → Quota n → ℝ≥0∞) (m : Quota n) :
    nextMean L (fun v => ∑' t, f t v) m = ∑' t, nextMean L (f t) m := by
  unfold nextMean
  induction (Finset.univ : Finset (Batch n)) using Finset.induction_on with
  | empty => simp
  | insert s S hs ih => simp [hs, ih, ENNReal.tsum_add, ENNReal.tsum_mul_left]

private def success {n : ℕ} (L : Law n) (m : Quota n) : ℝ≥0 :=
  ∑ s, if remaining m s = 0 then L.mass s else 0

private def failure {n : ℕ} (L : Law n) (m : Quota n) : ℝ≥0 :=
  ∑ s, if remaining m s = 0 then 0 else L.mass s

private theorem failure_success {n : ℕ} (L : Law n) (m : Quota n) :
    failure L m + success L m = 1 := by
  rw [failure, success, ← Finset.sum_add_distrib, ← L.total]
  apply Finset.sum_congr rfl; intro s _
  split_ifs <;> simp

private theorem mean_unpaid {n : ℕ} (L : Law n) (m : Quota n) :
    nextMean L unpaid m = (failure L m : ℝ≥0∞) := by
  simp only [nextMean, unpaid, failure, ENNReal.ofNNReal_finsetSum]
  apply Finset.sum_congr rfl; intro s _
  split_ifs <;> simp

private theorem success_cmp {n : ℕ} (A B : Law n)
    (rates : ∀ D : Batch n, D.Nonempty → meanCost B * cover A D ≤ meanCost A * cover B D)
    (m : Quota n) (hm : m ≠ 0) :
    meanCost B * success A m ≤ meanCost A * success B m := by
  by_cases large : ∃ i, 2 ≤ m i
  · obtain ⟨i, hi⟩ := large
    have hn (s : Batch n) : remaining m s ≠ 0 := by
      intro h
      have hu := congrFun h i
      simp only [remaining, Pi.zero_apply] at hu
      split_ifs at hu <;> omega
    simp [success,hn]
  · let D : Batch n := univ.filter fun i => m i ≠ 0
    have hd : D.Nonempty := by
      by_contra! he
      apply hm
      ext i
      by_contra! hi
      have hmem : i ∈ D := mem_filter.mpr ⟨mem_univ _,hi⟩
      simp [he] at hmem
    have doneS (s : Batch n) : remaining m s = 0 ↔ D ⊆ s := by
      constructor
      · intro h i hi
        have hp := (mem_filter.mp hi).2
        have hr := congrFun h i
        by_contra hni
        simp [remaining,hni,hp] at hr
      · intro h
        ext i
        by_cases hi : m i = 0
        · simp [remaining,hi]
        · have hs := h (mem_filter.mpr ⟨mem_univ i,hi⟩)
          have hb : ¬ 2 ≤ m i := fun hmi => large ⟨i,hmi⟩
          simp [remaining,hs]; omega
    simpa only [success, doneS, cover] using rates D hd

private theorem one_step {n : ℕ} (A B : Law n)
    (rates : ∀ D : Batch n, D.Nonempty → meanCost B * cover A D ≤ meanCost A * cover B D)
    (m : Quota n) :
    meanCost B * unpaid m + meanCost A * nextMean B unpaid m ≤
      meanCost A * unpaid m + meanCost B * nextMean A unpaid m := by
  by_cases hz : m = 0
  · subst m
    have hrem (s : Batch n) : remaining (0 : Quota n) s = 0 := by
      ext i; simp [remaining]
    simp [nextMean, unpaid, hrem]
  · rw [mean_unpaid,mean_unpaid,unpaid,if_neg hz,mul_one,mul_one]
    have ha := failure_success A m
    have hb := failure_success B m
    have h := success_cmp A B rates m hz
    have h' : meanCost B + meanCost A * failure B m ≤
        meanCost A + meanCost B * failure A m := by
      have ea := congrArg (fun v => meanCost B * v) ha
      have eb := congrArg (fun v => meanCost A * v) hb
      simp only [mul_add,mul_one] at ea eb
      exact (le_of_add_le_add_right (a := meanCost A * success B m) (by
        calc
          _ = meanCost B + meanCost A := by rw [add_assoc,eb]
          _ = meanCost A + (meanCost B * failure A m + meanCost B * success A m) := by
            rw [ea,add_comm]
          _ ≤ _ := by simpa only [add_assoc] using add_le_add le_rfl (add_le_add le_rfl h)))
    exact_mod_cast h'

/-- Probability that at least one station quota is unmet after t independent visits. -/
def tail {n : ℕ} (L : Law n) : ℕ → Quota n → ℝ≥0∞
  | 0 => unpaid
  | t+1 => nextMean L (tail L t)

/-- Number of visits in expectation, possibly infinite. -/
def visits {n : ℕ} (L : Law n) (m : Quota n) : ℝ≥0∞ := ∑' t, tail L t m

private theorem visits_rec {n : ℕ} (L : Law n) (m : Quota n) :
    visits L m = unpaid m + nextMean L (visits L) m := by
  unfold visits
  rw [mean_tsum]
  exact tsum_eq_zero_add' ENNReal.summable

private theorem step_cmp {n : ℕ} (A B : Law n)
    (rates : ∀ D : Batch n, D.Nonempty → meanCost B * cover A D ≤ meanCost A * cover B D)
    (t : ℕ) (m : Quota n) :
    meanCost B * tail A t m + meanCost A * nextMean B (tail A t) m ≤
      meanCost A * tail A t m + meanCost B * nextMean A (tail A t) m := by
  induction t generalizing m with
  | zero => exact one_step A B rates m
  | succ t ih =>
    have h := mean_mono A ih m
    simp only [mean_add,mean_scale] at h
    simpa only [tail,mean_comm B A (tail A t)] using h

private theorem summed_cmp {n : ℕ} (A B : Law n)
    (rates : ∀ D : Batch n, D.Nonempty → meanCost B * cover A D ≤ meanCost A * cover B D)
    (m : Quota n) :
    meanCost B * visits A m + meanCost A * nextMean B (visits A) m ≤
      meanCost A * visits A m + meanCost B * nextMean A (visits A) m := by
  have h := ENNReal.tsum_le_tsum fun t => step_cmp A B rates t m
  unfold visits
  rw [mean_tsum,mean_tsum]
  simpa only [ENNReal.tsum_add,ENNReal.tsum_mul_left] using h

private theorem potential {n : ℕ} (A B : Law n) (ha : 0 < meanCost A)
    (rates : ∀ D : Batch n, D.Nonempty → meanCost B * cover A D ≤ meanCost A * cover B D)
    (m : Quota n) :
    meanCost B * unpaid m + meanCost A * nextMean B (visits A) m ≤
      meanCost A * visits A m := by
  by_cases hv : visits A m = ∞
  · simp [hv, ENNReal.mul_top, ha.ne']
  apply ENNReal.le_of_add_le_add_left (a := (meanCost B : ℝ≥0∞) * visits A m)
    (ENNReal.mul_ne_top (by simp) hv)
  calc
    _ = meanCost B * unpaid m + (meanCost B * visits A m + meanCost A * nextMean B (visits A) m) := by ac_rfl
    _ ≤ meanCost B * unpaid m + (meanCost A * visits A m + meanCost B * nextMean A (visits A) m) :=
      add_le_add le_rfl (summed_cmp A B rates m)
    _ = ((meanCost B : ℝ≥0∞) * (unpaid m + nextMean A (visits A) m)) + meanCost A * visits A m := by
      rw [mul_add]; ac_rfl
    _ = _ := by rw [← visits_rec]

/-- Expected amount actually charged up to the earlier of completion and T visits.
The whole current visit is charged before moving to the reduced quota. -/
def paid {n : ℕ} (L : Law n) : ℕ → Quota n → ℝ≥0∞
  | 0, _ => 0
  | t+1, m => (∑ s, (L.mass s : ℝ≥0∞) * (if m = 0 then 0 else (L.charge s : ℝ≥0∞))) +
      nextMean L (paid L t) m

private theorem paid_step {n : ℕ} (L : Law n) (t : ℕ) (m : Quota n) :
    paid L (t+1) m = meanCost L * unpaid m + nextMean L (paid L t) m := by
  by_cases hm : m = 0
  · simp [paid, unpaid, hm]
  · simp [paid, unpaid, hm, meanCost, ENNReal.ofNNReal_finsetSum]

private theorem mean_sum {n : ℕ} (L : Law n) (f : ℕ → Quota n → ℝ≥0∞) (t : ℕ) (m : Quota n) :
    nextMean L (fun v => ∑ j ∈ range t, f j v) m = ∑ j ∈ range t, nextMean L (f j) m := by
  simp only [nextMean, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem paid_eq {n : ℕ} (L : Law n) (t : ℕ) (m : Quota n) :
    paid L t m = ∑ j ∈ range t, (meanCost L : ℝ≥0∞) * tail L j m := by
  induction t generalizing m with
  | zero => simp [paid]
  | succ t ih =>
    rw [paid_step]
    rw [funext ih]
    rw [mean_sum,Finset.sum_range_succ']
    simp only [mean_scale,tail,add_comm]

/-- Expected whole-visit cost through completion, defined by monotone exhaustion. -/
def totalCost {n : ℕ} (L : Law n) (m : Quota n) : ℝ≥0∞ := ⨆ t, paid L t m

theorem totalCost_eq {n : ℕ} (L : Law n) (m : Quota n) :
    totalCost L m = meanCost L * visits L m := by
  unfold visits totalCost
  rw [← ENNReal.tsum_mul_left, ENNReal.tsum_eq_iSup_nat]
  simp only [paid_eq]

/-- Coverage per unit mean cost compares total expenditure for any vector of integer quotas. -/
theorem compare {n : ℕ} (A B : Law n) (ha : 0 < meanCost A)
    (rates : ∀ D : Batch n, D.Nonempty → meanCost B * cover A D ≤ meanCost A * cover B D)
    (m : Quota n) : totalCost B m ≤ totalCost A m := by
  rw [totalCost_eq A]
  apply iSup_le
  intro t
  induction t generalizing m with
  | zero => simp [paid]
  | succ t ih =>
    rw [paid_step]
    have h := mean_mono B ih m
    rw [mean_scale] at h
    exact (add_le_add le_rfl h).trans (potential A B ha rates m)

/-- Probability of a particular length-t word under independent draws from L. -/
def wordMass {n t : ℕ} (L : Law n) (w : Fin t → Batch n) : ℝ≥0∞ :=
  ∏ i, (L.mass (w i) : ℝ≥0∞)

/-- Cost actually paid on a word, including the entire visit that first meets all quotas. -/
def chargeOnWord {n : ℕ} (L : Law n) : (t : ℕ) → Quota n → (Fin t → Batch n) → ℝ≥0∞
  | 0, _, _ => 0
  | t+1, m, w => (if m = 0 then 0 else (L.charge (w 0) : ℝ≥0∞)) +
      chargeOnWord L t (remaining m (w 0)) (fun j => w j.succ)

private theorem sum_words {n t : ℕ} (f : (Fin (t+1) → Batch n) → ℝ≥0∞) :
    ∑ w, f w = ∑ s : Batch n, ∑ y : Fin t → Batch n, f (Fin.cons s y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (t+1) => Batch n)).sum_comp f]
  exact Fintype.sum_prod_type _

private theorem wordMass_cons {n t : ℕ} (L : Law n) (s : Batch n) (y : Fin t → Batch n) :
    wordMass L (Fin.cons s y) = L.mass s * wordMass L y := by
  simp only [wordMass, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem wordMass_total {n : ℕ} (L : Law n) (t : ℕ) :
    ∑ w : Fin t → Batch n, wordMass L w = 1 := by
  induction t with
  | zero => simp [wordMass]
  | succ t ih =>
    rw [sum_words]
    simp only [wordMass_cons, ← Finset.mul_sum, ih, mul_one]
    exact_mod_cast L.total

theorem expected_charge_on_words {n : ℕ} (L : Law n) (t : ℕ) (m : Quota n) :
    ∑ w : Fin t → Batch n, wordMass L w * chargeOnWord L t m w = paid L t m := by
  induction t generalizing m with
  | zero => simp [chargeOnWord,paid]
  | succ t ih =>
    rw [sum_words]
    have step (s : Batch n) :
        (∑ y : Fin t → Batch n, wordMass L (Fin.cons s y) *
          chargeOnWord L (t+1) m (Fin.cons s y)) =
        (L.mass s : ℝ≥0∞) * (if m = 0 then 0 else (L.charge s : ℝ≥0∞)) +
          L.mass s * paid L t (remaining m s) := by
      simp only [wordMass_cons, chargeOnWord, Fin.cons_zero, Fin.cons_succ,
        mul_assoc, mul_add, sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        wordMass_total, one_mul, ih]
    simp_rw [step]
    simp only [Finset.sum_add_distrib,paid,nextMean]

/-- Comparison with each policy's costs expressed directly on iid finite histories. -/
theorem compare_word_exhaustions {n : ℕ} (A B : Law n) (ha : 0 < meanCost A)
    (rates : ∀ D : Batch n, D.Nonempty → meanCost B * cover A D ≤ meanCost A * cover B D)
    (m : Quota n) :
    (⨆ t, ∑ w : Fin t → Batch n, wordMass B w * chargeOnWord B t m w) ≤
      ⨆ t, ∑ w : Fin t → Batch n, wordMass A w * chargeOnWord A t m w := by
  simpa only [expected_charge_on_words, totalCost] using compare A B ha rates m

end InspectionQuota
