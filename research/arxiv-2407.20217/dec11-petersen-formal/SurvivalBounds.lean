import Pivotal

namespace OMA.S_arxiv_2407_20217.LinkImportance

/-- Moving any collection of independent link probabilities upward cannot
reduce availability. The network-wide change is at most the total increase. -/
theorem availability_bounds {n m} (G : MultiGraph n m) (p q : Fin m → ℝ)
    (bounds : ∀ j, 0 ≤ p j ∧ p j ≤ q j ∧ q j ≤ 1) :
    availability G p ≤ availability G q ∧
      availability G q - availability G p ≤ ∑ j, (q j - p j) := by
  classical
  let mix (S : Finset (Fin m)) (j : Fin m) := if j ∈ S then q j else p j
  have claim (S : Finset (Fin m)) : 0 ≤ availability G (mix S) - availability G p ∧
      availability G (mix S) - availability G p ≤ ∑ j ∈ S, (q j - p j) := by
    induction S using Finset.induction_on with
    | empty =>
      have he : mix ∅ = p := by funext j; simp [mix]
      simp [he]
    | @insert i S hi ih =>
      let old := mix S
      have valid (j) : 0 ≤ old j ∧ old j ≤ 1 := by
        have h := bounds j
        dsimp [old,mix]
        split_ifs <;> constructor <;> linarith
      have step : mix (insert i S) = Function.update old i (q i) := by
        funext j
        by_cases eq : j = i
        · subst j; simp [mix]
        · simp [old,mix,eq]
      have unchanged : Function.update old i (p i) = old := by
        funext j
        by_cases eq : j = i
        · subst j; simp [old,mix,hi]
        · simp [eq]
      have delta := upgrade_gain G old i (p i) (q i)
      rw [unchanged,← step] at delta
      have d := sub_nonneg.mpr (bounds i).2.1
      have gain := mul_nonneg d (sensitivity_nonneg G old i valid)
      have limit := mul_le_mul_of_nonneg_left (sensitivity_le_one G old i valid) d
      change 0 ≤ availability G old - availability G p ∧ _ at ih
      rw [Finset.sum_insert hi]
      constructor <;> linarith [ih.1,ih.2]
  have all : mix Finset.univ = q := by funext j; simp [mix]
  have h := claim Finset.univ
  rw [all] at h
  exact ⟨sub_nonneg.mp h.1,h.2⟩

/-- A common link survival rating is a guaranteed lower bound for a fixed
network when every independent physical link meets or exceeds that rating. -/
theorem guaranteed_by_rating {n m} (G : MultiGraph n m) (r : ℝ) (p : Fin m → ℝ)
    (hr : 0 ≤ r) (hp : ∀ i, r ≤ p i ∧ p i ≤ 1) :
    reliability G r ≤ availability G p := by
  rw [← constant_eq]
  exact (availability_bounds G (fun _ => r) p (fun i => ⟨hr,hp i⟩)).1

/-- For arbitrary signs of the individual errors, the total absolute error in
link probabilities bounds the absolute error in modeled all-site availability. -/
theorem uncertainty_bound {n m} (G : MultiGraph n m) (p q : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    |availability G q - availability G p| ≤ ∑ j, |q j - p j| := by
  let lo (i : Fin m) := min (p i) (q i)
  let hi (i : Fin m) := max (p i) (q i)
  have lower (i) : 0 ≤ lo i := le_min (hp i).1 (hq i).1
  have upper (i) : hi i ≤ 1 := max_le (hp i).2 (hq i).2
  have pLo := (availability_bounds G lo p (fun i => ⟨lower i,min_le_left ..,(hp i).2⟩)).1
  have qLo := (availability_bounds G lo q (fun i => ⟨lower i,min_le_right ..,(hq i).2⟩)).1
  have pHi := (availability_bounds G p hi (fun i => ⟨(hp i).1,le_max_left ..,upper i⟩)).1
  have qHi := (availability_bounds G q hi (fun i => ⟨(hq i).1,le_max_right ..,upper i⟩)).1
  have widest := (availability_bounds G lo hi
    (fun i => ⟨lower i,(min_le_left ..).trans (le_max_left ..),upper i⟩)).2
  have widths : ∀ j, hi j - lo j = |q j - p j| := by
    intro j
    rcases le_total (p j) (q j) with h|h
    · simp [hi,lo,max_eq_right h,min_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
    · simp [hi,lo,max_eq_left h,min_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
  simp_rw [widths] at widest
  apply abs_le.mpr
  constructor <;> linarith

end OMA.S_arxiv_2407_20217.LinkImportance

#print axioms OMA.S_arxiv_2407_20217.LinkImportance.guaranteed_by_rating
