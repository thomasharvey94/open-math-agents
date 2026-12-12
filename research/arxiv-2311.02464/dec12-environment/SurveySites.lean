import Conflicts

/-!
A location-specific version. At a fixed test point the endpoint conflicts
use distances to that point. The cross-pair conflicts are unchanged.
Trusted follow-up caps exclude open neighborhoods of their locations.
-/

namespace Transect.Survey
open scoped Classical
variable {I : Type*} (q : Survey I)

def FitsBetween (bad : Finset I) (left : Set I) (H a b : ℝ) : Prop :=
  (∀ i, q.Good bad i → i ∈ left → H ≤ q.cap i + q.K * (b + q.d i q.origin)) ∧
  (∀ j, q.Good bad j → j ∉ left → H ≤ q.cap j + q.K * (q.d q.origin j - a)) ∧
  ∀ i j, q.Good bad i → q.Good bad j → i ∈ left → j ∉ left →
    2 * H ≤ q.cap i + q.cap j + q.K * q.d i j

def Witness (bad : Finset I) (H : ℝ) (p : I → ℝ) (x : ℝ) (f : ℝ → ℝ) : Prop :=
  q.Path p ∧ q.Regular f ∧ (∀ i, q.Good bad i → f (p i) ≤ q.cap i) ∧ H ≤ f x

theorem fit_of_witness {bad : Finset I} {H a b x : ℝ} {p : I → ℝ} {f : ℝ → ℝ}
    (hx : x ∈ Set.Icc a b) (w : q.Witness bad H p x f) :
    ∃ left, q.Ordered left ∧ q.FitsBetween bad left H a b := by
  let left := {i | p i ≤ x}
  obtain ⟨hp, hf, hc, hh⟩ := w
  have cone (i : I) (hi : q.Good bad i) : H - q.cap i ≤ q.K * |x - p i| := by
    linarith [hc i hi, hf.2 x (p i), le_abs_self (f x - f (p i))]
  have inc (i : I) (hi : q.Good bad i) (hl : i ∈ left) :
      H - q.cap i ≤ q.K * (x - p i) := by
    have h : p i ≤ x := hl
    simpa [abs_of_nonneg (sub_nonneg.mpr h)] using cone i hi
  have dec (j : I) (hj : q.Good bad j) (hr : j ∉ left) :
      H - q.cap j ≤ q.K * (p j - x) := by
    have h : ¬p j ≤ x := hr
    simpa [abs_sub_comm x (p j), abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
      using cone j hj
  refine ⟨left, ?_, ?_, ?_, ?_⟩
  · intro i j hd hj
    change p j ≤ x at hj
    change p i ≤ x
    linarith [hp.2 j i]
  · intro i hi hl
    have h : x - p i ≤ b + q.d i q.origin := by linarith [hp.2 i q.origin, hp.1, hx.2]
    linarith [inc i hi hl, mul_le_mul_of_nonneg_left h q.Kpos.le]
  · intro j hj hr
    have h : p j - x ≤ q.d q.origin j - a := by linarith [hp.2 q.origin j, hp.1, hx.1]
    linarith [dec j hj hr, mul_le_mul_of_nonneg_left h q.Kpos.le]
  · intro i j hi hj hl hr
    linarith [inc i hi hl, dec j hj hr, mul_le_mul_of_nonneg_left (hp.2 i j) q.Kpos.le]

variable [Fintype I]

theorem witness_of_fit {bad : Finset I} {H a b : ℝ} {left : Set I}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ q.length)
    (h : q.FitsBetween bad left H a b) :
    ∃ p x, x ∈ Set.Icc a b ∧ q.Witness bad H p x (q.tent x H) := by
  let u (i : I) := if i = q.origin then q.K*a else q.A bad left H i
  let v (i : I) := if i = q.origin then -(q.K*b) else q.B bad left H i
  obtain ⟨hl,hr,hpair⟩ := h
  have hK := q.Kpos
  have check (i j : I) : u i + v j ≤ q.K * q.d i j := by
    have h₁ := mul_le_mul_of_nonneg_left (q.triangle i j q.origin) hK.le
    have h₂ := mul_le_mul_of_nonneg_left (q.triangle q.origin i j) hK.le
    have h₃ := mul_le_mul_of_nonneg_left (q.lower j) hK.le
    have h₄ := mul_le_mul_of_nonneg_left (q.upper i) hK.le
    have h₅ := mul_le_mul_of_nonneg_left (q.triangle q.origin j q.origin) hK.le
    rw [q.diag] at h₅
    have h₆ := mul_nonneg hK.le ha
    have h₇ := mul_le_mul_of_nonneg_left hab hK.le
    have h₈ := mul_le_mul_of_nonneg_left hb hK.le
    by_cases hil : q.Good bad i ∧ i ∈ left
    · have hu : u i = H - q.cap i := by simp [u,A,hil.1.1,hil]
      rw [hu]
      by_cases hjr : q.Good bad j ∧ j ∉ left
      · have hv : v j = H - q.cap j := by simp [v,B,hjr.1.1,hjr]
        rw [hv]
        linarith [hpair i j hil.1 hjr.1 hil.2 hjr.2]
      · have hv : v j ≤ -(q.K*b) := by
          simp only [v,B,if_neg hjr]
          split <;> linarith
        linarith [hl i hil.1 hil.2]
    · by_cases hjr : q.Good bad j ∧ j ∉ left
      · have hv : v j = H - q.cap j := by simp [v,B,hjr.1.1,hjr]
        rw [hv]
        by_cases hi : i = q.origin
        · subst i
          simp only [u, if_pos rfl]
          linarith [hr j hjr.1 hjr.2]
        · have hu : u i = -(q.K*q.length) := by simp [u,A,hi,hil]
          rw [hu]
          linarith [hr j hjr.1 hjr.2]
      · by_cases hi : i = q.origin
        · subst i
          simp only [u,if_pos rfl,v,B,if_neg hjr]
          split <;> linarith
        · have hu : u i = -(q.K*q.length) := by simp [u,A,hi,hil]
          rw [hu]
          simp only [v,B,if_neg hjr]
          split <;> linarith
  obtain ⟨s, hs₁, hs₂, hs⟩ := (q.offsets u v).mp check
  have ho₁ : q.K*a ≤ -s q.origin := by simpa [u] using hs₁ q.origin
  have ho₂ : -(q.K*b) ≤ s q.origin := by simpa [v] using hs₂ q.origin
  let p (i : I) := (s i - s q.origin) / q.K
  let x := -s q.origin / q.K
  have hx : x ∈ Set.Icc a b := by
    constructor
    · rw [show x = -s q.origin / q.K from rfl, le_div_iff₀ hK]
      linarith
    · rw [show x = -s q.origin / q.K from rfl, div_le_iff₀ hK]
      linarith
  refine ⟨p, x, hx, ⟨by simp [p], ?_⟩, q.tent_regular x H, ?_, by simp [tent]⟩
  · intro i j
    unfold p
    rw [← sub_div, div_le_iff₀ hK]
    linarith [hs i j]
  · intro i hi
    refine max_le (q.cap_nonneg i) ?_
    have eq : q.K * (x - p i) = -s i := by
      unfold p x
      rw [← sub_div, mul_div_cancel₀ _ hK.ne']
      ring
    by_cases hil : i ∈ left
    · have hu : u i = H - q.cap i := by simp [u,A,hi.1,hi,hil]
      linarith [hs₁ i, mul_le_mul_of_nonneg_left (le_abs_self (x - p i)) hK.le]
    · have hv : v i = H - q.cap i := by simp [v,B,hi.1,hi,hil]
      linarith [hs₂ i, mul_le_mul_of_nonneg_left (neg_le_abs (x - p i)) hK.le]

theorem band_iff {bad : Finset I} {H a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ q.length) :
    (∃ p x f, x ∈ Set.Icc a b ∧ q.Witness bad H p x f) ↔
    ∃ left, q.Ordered left ∧ q.FitsBetween bad left H a b := by
  constructor
  · rintro ⟨p, x, f, hx, w⟩
    exact q.fit_of_witness hx w
  · rintro ⟨left, _, h⟩
    obtain ⟨p, x, hx, hw⟩ := q.witness_of_fit ha hab hb h
    exact ⟨p, x, _, hx, hw⟩

/-- Trusted caps exclude an open interval about each confirmed position.
There is a simultaneous counterexample exactly when some compatible peak
site remains outside all those intervals. -/
theorem followup_iff {J : Type*} (site cap : J → ℝ) (hn : ∀ j, 0 ≤ cap j)
    (bad : Finset I) (H : ℝ) :
    (∃ p x f, x ∈ Set.Icc 0 q.length ∧ q.Witness bad H p x f ∧
      ∀ j, f (site j) ≤ cap j) ↔
    ∃ x, x ∈ Set.Icc 0 q.length ∧
      (∃ left, q.Ordered left ∧ q.FitsBetween bad left H x x) ∧
      ∀ j, H ≤ cap j + q.K * |x - site j| := by
  constructor
  · rintro ⟨p, x, f, hx, w, h⟩
    refine ⟨x, hx, q.fit_of_witness (Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩) w, ?_⟩
    intro j
    linarith [w.2.2.2, h j, w.2.1.2 x (site j), le_abs_self (f x - f (site j))]
  · rintro ⟨x, hx, ⟨left, _, h⟩, hc⟩
    obtain ⟨p, y, hy, hw⟩ := q.witness_of_fit hx.1 le_rfl hx.2 h
    have eq := le_antisymm hy.2 hy.1
    subst y
    refine ⟨p, x, _, hx, hw, fun j => max_le (hn j) ?_⟩
    linarith [hc j]

#print axioms band_iff
#print axioms followup_iff

end Transect.Survey
