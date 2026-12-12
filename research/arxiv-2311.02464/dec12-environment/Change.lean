import Mathlib

/-! Reduce a time-varying survey with upper bounds only to one static profile.
Timestamps, spatial coordinates and exclusions may be fixed arbitrarily.
Coordinates may be quantified after applying this equivalence. -/

namespace Transect.Change

def Profile (K : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ ∀ x y, |f x - f y| ≤ K * |x-y|

def Field (K T : ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  (∀ t, Profile K (F t)) ∧ ∀ s t x, |F s x - F t x| ≤ T * |s-t|

noncomputable def extension (T ref : ℝ) (f : ℝ → ℝ) (t x : ℝ) :=
  max 0 (f x - T * |ref-t|)

theorem extend {K T : ℝ} (hk : 0 ≤ K) (ht : 0 ≤ T) (ref : ℝ)
    {f : ℝ → ℝ} (h : Profile K f) : Field K T (extension T ref f) := by
  have sx (t x y : ℝ) : extension T ref f t x ≤ extension T ref f t y + K*|x-y| := by
    unfold extension
    refine max_le ?_ ?_
    · exact add_nonneg (le_max_left _ _) (mul_nonneg hk (abs_nonneg _))
    · linarith [le_max_right 0 (f y-T*|ref-t|), le_abs_self (f x-f y), h.2 x y]
  have tx (s t x : ℝ) : extension T ref f s x ≤ extension T ref f t x + T*|s-t| := by
    unfold extension
    refine max_le ?_ ?_
    · exact add_nonneg (le_max_left _ _) (mul_nonneg ht (abs_nonneg _))
    · linarith [le_max_right 0 (f x-T*|ref-t|),
        mul_le_mul_of_nonneg_left (abs_sub_le ref s t) ht]
  constructor
  · intro t
    refine ⟨fun x => le_max_left _ _, fun x y => abs_le.mpr ⟨?_,?_⟩⟩
    · have r := sx t y x
      rw [abs_sub_comm y x] at r
      linarith
    · linarith [sx t x y]
  · intro s t x
    refine abs_le.mpr ⟨?_,?_⟩
    · have r := tx t s x
      rw [abs_sub_comm t s] at r
      linarith
    · linarith [tx s t x]

/-- The effective reference-time caps characterize all possible profiles,
including the profile between the sampled positions. -/
theorem reference_iff {J : Type*} {K T : ℝ} (hk : 0 ≤ K) (ht : 0 ≤ T)
    (ref : ℝ) (f : ℝ → ℝ) (time atSite cap : J → ℝ) (hn : ∀ j, 0 ≤ cap j) :
    (∃ F, Field K T F ∧ F ref = f ∧ ∀ j, F (time j) (atSite j) ≤ cap j) ↔
      Profile K f ∧ ∀ j, f (atSite j) ≤ cap j + T*|ref-time j| := by
  constructor
  · rintro ⟨F,h,rfl,hc⟩
    refine ⟨h.1 ref,?_⟩
    intro j
    linarith [h.2 ref (time j) (atSite j),hc j,
      le_abs_self (F ref (atSite j)-F (time j) (atSite j))]
  · rintro ⟨hf,hc⟩
    refine ⟨extension T ref f,extend hk ht ref hf,?_,?_⟩
    · funext x
      simp [extension,max_eq_right (hf.1 x)]
    · intro j
      exact max_le (hn j) (by linarith [hc j])

#print axioms reference_iff
end Transect.Change
