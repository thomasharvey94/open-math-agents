import Mathlib

/-!
A transect model for mobile sensors with uncertain, correlated locations.

The special index `origin` is the fixed start of the transect. The matrix `d`
bounds oriented differences of true coordinates. It need not be symmetric,
and negative entries are allowed. Its triangle property describes closure of
the location constraints under addition.

We first eliminate the unobserved coordinates, retaining a finite system of
pairwise inequalities. We then reconstruct a nonnegative Lipschitz profile.
-/

noncomputable section
namespace Transect

open scoped Classical
open Finset

variable {I : Type*} [Fintype I]

structure Survey (I : Type*) where
  origin : I
  length : ℝ
  length_nonneg : 0 ≤ length
  K : ℝ
  Kpos : 0 < K
  d : I → I → ℝ
  diag : ∀ i, d i i = 0
  triangle : ∀ i j k, d i k ≤ d i j + d j k
  lower : ∀ i, d i origin ≤ 0
  upper : ∀ i, d origin i ≤ length
  cap : I → ℝ
  cap_nonneg : ∀ i, 0 ≤ cap i

namespace Survey
variable (q : Survey I)

/-- A simultaneous realization of the uncertain locations. -/
def Path (p : I → ℝ) : Prop :=
  p q.origin = 0 ∧ ∀ i j, p j - p i ≤ q.d i j

/-- A genuine reading, after removing the anchor and the hypothesized failures. -/
def Good (bad : Finset I) (i : I) : Prop := i ≠ q.origin ∧ i ∉ bad

def Regular (f : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ f t) ∧ ∀ s t, |f s - f t| ≤ q.K * |s - t|

/-- A spike at height at least H somewhere along the transect, consistent
with the remaining measurement caps. -/
def Possible (bad : Finset I) (H : ℝ) : Prop :=
  ∃ (p : I → ℝ) (x : ℝ) (f : ℝ → ℝ),
    q.Path p ∧ x ∈ Set.Icc 0 q.length ∧ q.Regular f ∧
    (∀ i, q.Good bad i → f (p i) ≤ q.cap i) ∧ H ≤ f x

/-- Only cuts consistent with all guaranteed order relations are needed. -/
def Ordered (left : Set I) : Prop :=
  ∀ i j, q.d j i ≤ 0 → j ∈ left → i ∈ left

def A (bad : Finset I) (left : Set I) (H : ℝ) (i : I) : ℝ :=
  if i = q.origin then 0 else
  if q.Good bad i ∧ i ∈ left then H - q.cap i else -(q.K * q.length)

def B (bad : Finset I) (left : Set I) (H : ℝ) (i : I) : ℝ :=
  if q.Good bad i ∧ i ∉ left then H - q.cap i else -(q.K * q.length)

def Checks (bad : Finset I) (left : Set I) (H : ℝ) : Prop :=
  ∀ i j, q.A bad left H i + q.B bad left H j ≤ q.K * q.d i j

omit [Fintype I] in
theorem in_route {p : I → ℝ} (hp : q.Path p) (i : I) :
    p i ∈ Set.Icc 0 q.length := by
  constructor
  · linarith [hp.2 i q.origin, hp.1, q.lower i]
  · linarith [hp.2 q.origin i, hp.1, q.upper i]

/-- A feasible system of offset inequalities has an explicit least solution.
The offset is K times the unknown signed distance from the peak. -/
theorem offsets (a b : I → ℝ) :
    (∀ i j, a i + b j ≤ q.K * q.d i j) ↔
    ∃ s : I → ℝ, (∀ i, a i ≤ -s i) ∧ (∀ i, b i ≤ s i) ∧
      ∀ i j, s j - s i ≤ q.K * q.d i j := by
  constructor
  · intro h
    let r (i j : I) := b j - q.K * q.d i j
    have pick (i : I) : ∃ k, ∀ j, r i j ≤ r i k := by
      obtain ⟨k, _, hk⟩ := Finset.exists_max_image univ (r i)
        ⟨q.origin, mem_univ _⟩
      exact ⟨k, fun j => hk j (mem_univ _)⟩
    choose k hk using pick
    refine ⟨fun i => r i (k i), ?_, ?_, ?_⟩
    · intro i
      dsimp [r]
      linarith [h i (k i)]
    · intro i
      simpa [r, q.diag] using hk i i
    · intro i j
      have h₁ := hk i (k j)
      have h₂ := mul_le_mul_of_nonneg_left (q.triangle i j (k j)) q.Kpos.le
      unfold r at *
      linarith
  · rintro ⟨s, ha, hb, hs⟩ i j
    linarith [ha i, hb j, hs i j]

/-- Recover coordinates and a peak site by translating the offsets at the anchor. -/
theorem localize (bad : Finset I) (left : Set I) (H : ℝ) :
    q.Checks bad left H ↔
    ∃ (p : I → ℝ) (x : ℝ), q.Path p ∧ x ∈ Set.Icc 0 q.length ∧
      (∀ i, q.A bad left H i ≤ q.K * (x - p i)) ∧
      (∀ i, q.B bad left H i ≤ q.K * (p i - x)) := by
  have hK := q.Kpos
  constructor
  · intro h
    obtain ⟨s, ha, hb, hs⟩ := (q.offsets _ _).mp h
    have ha₀ : 0 ≤ -s q.origin := by simpa [A] using ha q.origin
    have hb₀ : -(q.K * q.length) ≤ s q.origin := by
      simpa [B, Good] using hb q.origin
    refine ⟨fun i => (s i - s q.origin) / q.K, -s q.origin / q.K,
      ⟨by simp, ?_⟩, ⟨div_nonneg ha₀ hK.le, ?_⟩, ?_, ?_⟩
    · intro i j
      rw [← sub_div, div_le_iff₀ hK]
      linarith [hs i j]
    · rw [div_le_iff₀ hK]
      linarith
    · intro i
      rw [← sub_div, mul_div_cancel₀ _ hK.ne']
      linarith [ha i]
    · intro i
      rw [← sub_div, mul_div_cancel₀ _ hK.ne']
      linarith [hb i]
  · rintro ⟨p, x, hp, _, ha, hb⟩ i j
    linarith [ha i, hb j, mul_le_mul_of_nonneg_left (hp.2 i j) hK.le]

omit [Fintype I] in
/-- The signed inequalities imply the two-sided cone constraint needed by a peak. -/
theorem cone_le {bad : Finset I} {left : Set I} {H x : ℝ} {p : I → ℝ}
    (ha : ∀ i, q.A bad left H i ≤ q.K * (x - p i))
    (hb : ∀ i, q.B bad left H i ≤ q.K * (p i - x))
    (i : I) (hi : q.Good bad i) : H - q.K * |x - p i| ≤ q.cap i := by
  by_cases h : i ∈ left
  · have a := ha i
    simp [A, hi.1, hi, h] at a
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (x - p i)) q.Kpos.le]
  · have b := hb i
    simp [B, hi, h] at b
    linarith [mul_le_mul_of_nonneg_left (neg_le_abs (x - p i)) q.Kpos.le]

def tent (x H t : ℝ) : ℝ := max 0 (H - q.K * |x - t|)

omit [Fintype I] in
theorem tent_regular (x H : ℝ) : q.Regular (q.tent x H) := by
  have one_side (s t : ℝ) : q.tent x H s ≤ q.tent x H t + q.K * |s - t| := by
    have hm := mul_le_mul_of_nonneg_left (abs_sub_le x s t) q.Kpos.le
    have hn := mul_nonneg q.Kpos.le (abs_nonneg (s - t))
    unfold tent
    refine max_le ?_ ?_
    · exact add_nonneg (le_max_left _ _) hn
    · linarith [le_max_right (0 : ℝ) (H - q.K * |x - t|)]
  refine ⟨fun t => le_max_left _ _, fun s t => abs_le.mpr ⟨?_, ?_⟩⟩
  · have h := one_side t s
    rw [abs_sub_comm t s] at h
    linarith
  · linarith [one_side s t]

/-- Necessity of the cut checks for any Lipschitz field and feasible path. -/
theorem checks_of_witness {bad : Finset I} {H x : ℝ} {p : I → ℝ} {f : ℝ → ℝ}
    (hp : q.Path p) (hx : x ∈ Set.Icc 0 q.length) (hf : q.Regular f)
    (readings : ∀ i, q.Good bad i → f (p i) ≤ q.cap i) (peak : H ≤ f x) :
    ∃ left, q.Ordered left ∧ q.Checks bad left H := by
  let left := {i | p i ≤ x}
  have cone (i : I) (hi : q.Good bad i) : H - q.cap i ≤ q.K * |x - p i| := by
    linarith [readings i hi, hf.2 x (p i), le_abs_self (f x - f (p i))]
  refine ⟨left, ?_, (q.localize bad left H).mpr ⟨p, x, hp, hx, ?_, ?_⟩⟩
  · intro i j hd hj
    change p j ≤ x at hj
    change p i ≤ x
    linarith [hp.2 j i]
  · intro i
    unfold A
    split
    · next h =>
        rw [h, hp.1, sub_zero]
        exact mul_nonneg q.Kpos.le hx.1
    · split
      · next h =>
          have hi : p i ≤ x := h.2
          simpa [abs_of_nonneg (sub_nonneg.mpr hi)] using cone i h.1
      · rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (by linarith [hx.1, (q.in_route hp i).2]) q.Kpos.le
  · intro i
    unfold B
    split
    · next h =>
        have hi : ¬p i ≤ x := h.2
        simpa [abs_sub_comm x (p i), abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hi))]
          using cone i h.1
    · rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith [hx.2, (q.in_route hp i).1]) q.Kpos.le

/-- An exact finite test for an undetected excursion, including equality. -/
theorem possible_iff (bad : Finset I) (H : ℝ) :
    q.Possible bad H ↔ ∃ left, q.Ordered left ∧ q.Checks bad left H := by
  constructor
  · rintro ⟨p, x, f, hp, hx, hf, readings, peak⟩
    exact q.checks_of_witness hp hx hf readings peak
  · rintro ⟨left, _, h⟩
    obtain ⟨p, x, hp, hx, ha, hb⟩ := (q.localize bad left H).mp h
    refine ⟨p, x, q.tent x H, hp, hx, q.tent_regular x H, ?_, ?_⟩
    · intro i hi
      exact max_le (q.cap_nonneg i) (q.cone_le ha hb i hi)
    · simp [tent]

#print axioms possible_iff

end Survey
end Transect
