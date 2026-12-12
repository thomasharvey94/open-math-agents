import SurveyInputs
import SurveySites

/-!
Exact planning decision for the synthetic survey when the inter-reading log is lost.
These windows overlap only at endpoints, so all choices automatically respect travel
order. The symbol b names a single reading whose cap may fail. Index 0 means that
all seven readings are valid. Each trusted stop gives an upper cap of 3.
-/

namespace Transect.Plan
open Transect.Demo
set_option maxHeartbeats 1500000

def Windows (p : Fin 8 → ℝ) : Prop :=
  p 0 = 0 ∧ p 1 = 0 ∧ p 7 = 12 ∧
  1 ≤ p 2 ∧ p 2 ≤ 3 ∧ 3 ≤ p 3 ∧ p 3 ≤ 5 ∧ 5 ≤ p 4 ∧ p 4 ≤ 7 ∧
  7 ≤ p 5 ∧ p 5 ≤ 9 ∧ 9 ≤ p 6 ∧ p 6 ≤ 11

noncomputable def cap (i : Fin 8) : ℝ := if i.val = 4 then 7/2 else 3

def Fits (p : Fin 8 → ℝ) (f : ℝ → ℝ) (b : Fin 8) : Prop :=
  ∀ i : Fin 8, i.val ≠ 0 → i.val ≠ b.val → f (p i) ≤ cap i

def Heights (stops : Set ℝ) : Set ℝ := {h |
  ∃ (p : Fin 8 → ℝ) (f : ℝ → ℝ) (b : Fin 8) (x : ℝ),
    Windows p ∧ q.Regular f ∧ Fits p f b ∧ (∀ z ∈ stops, f z ≤ 3) ∧
    0 ≤ x ∧ x ≤ 12 ∧ h = f x}

theorem slope {f : ℝ → ℝ} (hf : q.Regular f) (x z : ℝ) :
    f x ≤ f z + |x - z| := by
  have h : |f x - f z| ≤ 1 * |x - z| := hf.2 x z
  linarith [le_abs_self (f x - f z)]

theorem two {p : Fin 8 → ℝ} {f : ℝ → ℝ} {b : Fin 8}
    (hf : q.Regular f) (hb : Fits p f b) (x h : ℝ)
    (i j : Fin 8) (hi : i.val ≠ 0) (hj : j.val ≠ 0) (hne : i.val ≠ j.val)
    (hli : cap i + |x - p i| ≤ h) (hlj : cap j + |x - p j| ≤ h) :
    f x ≤ h := by
  by_cases he : i.val = b.val
  · have hne' : j.val ≠ b.val := fun e => hne (he.trans e.symm)
    linarith [slope hf x (p j), hb j hj hne']
  · linarith [slope hf x (p i), hb i hi he]

theorem trusted {f : ℝ → ℝ} (hf : q.Regular f) {x h : ℝ} (z : ℝ)
    (hz : f z ≤ 3) (hr : |x-z| ≤ h-3) : f x ≤ h := by
  linarith [slope hf x z]

theorem bound0 (stops : Set ℝ) : (25/4 : ℝ) ∈ upperBounds (Heights stops) := by
  rintro _ ⟨p, f, b, x, hp, hf, hb, _, hx, hx', rfl⟩
  obtain ⟨_,h1,h7,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u⟩ := hp
  by_cases h₂ : x ≤ 13/4
  · apply two hf hb x _ 1 2 (by decide) (by decide) (by decide) <;>
      norm_num [cap] <;> rw [← le_sub_iff_add_le', abs_le] <;> constructor <;> linarith
  by_cases h₃ : x ≤ 17/4
  · apply two hf hb x _ 2 3 (by decide) (by decide) (by decide) <;>
      norm_num [cap] <;> rw [← le_sub_iff_add_le', abs_le] <;> constructor <;> linarith
  by_cases h₄ : x ≤ 25/4
  · apply two hf hb x _ 3 4 (by decide) (by decide) (by decide) <;>
      norm_num [cap] <;> rw [← le_sub_iff_add_le', abs_le] <;> constructor <;> linarith
  by_cases h₅ : x ≤ 31/4
  · apply two hf hb x _ 4 5 (by decide) (by decide) (by decide) <;>
      norm_num [cap] <;> rw [← le_sub_iff_add_le', abs_le] <;> constructor <;> linarith
  by_cases h₆ : x ≤ 35/4
  · apply two hf hb x _ 5 6 (by decide) (by decide) (by decide) <;>
      norm_num [cap] <;> rw [← le_sub_iff_add_le', abs_le] <;> constructor <;> linarith
  apply two hf hb x _ 6 7 (by decide) (by decide) (by decide) <;>
    norm_num [cap] <;> rw [← le_sub_iff_add_le', abs_le] <;> constructor <;> linarith

theorem bound6 {stops : Set ℝ} (h : 6 ∈ stops) : (6 : ℝ) ∈ upperBounds (Heights stops) := by
  rintro _ ⟨p, f, b, x, hp, hf, hb, hs, hx, hx', rfl⟩
  obtain ⟨_,h1,h7,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u⟩ := hp
  by_cases hl : x ≤ 3
  · apply two hf hb x _ 1 2 (by decide) (by decide) (by decide) <;>
      norm_num [cap] <;> rw [← le_sub_iff_add_le', abs_le] <;> constructor <;> linarith
  by_cases hr : 9 ≤ x
  · apply two hf hb x _ 6 7 (by decide) (by decide) (by decide) <;>
      norm_num [cap] <;> rw [← le_sub_iff_add_le', abs_le] <;> constructor <;> linarith
  exact trusted hf 6 (hs 6 h) (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem bound3 : (11/2 : ℝ) ∈ upperBounds (Heights {0,6,12}) := by
  rintro _ ⟨p, f, b, x, hp, hf, hb, hs, hx, hx', rfl⟩
  obtain ⟨_,h1,h7,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u⟩ := hp
  by_cases hl : x ≤ 5/2
  · exact trusted hf 0 (hs 0 (by simp)) (abs_le.mpr ⟨by linarith, by linarith⟩)
  by_cases hm : x ≤ 7/2
  · apply two hf hb x _ 2 3 (by decide) (by decide) (by decide) <;>
      norm_num [cap] <;> rw [← le_sub_iff_add_le', abs_le] <;> constructor <;> linarith
  by_cases hc : x ≤ 17/2
  · exact trusted hf 6 (hs 6 (by simp)) (abs_le.mpr ⟨by linarith, by linarith⟩)
  by_cases hr : x ≤ 19/2
  · apply two hf hb x _ 5 6 (by decide) (by decide) (by decide) <;>
      norm_num [cap] <;> rw [← le_sub_iff_add_le', abs_le] <;> constructor <;> linarith
  exact trusted hf 12 (hs 12 (by simp)) (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- A concrete worst-case profile can be supplied by listing its peak and
one admissible sequence of sample positions. -/
theorem witness {stops : Set ℝ} {h : ℝ} (p : Fin 8 → ℝ) (x : ℝ) (b : Fin 8)
    (hp : Windows p) (hx : 0 ≤ x ∧ x ≤ 12) (hh : 0 ≤ h)
    (hr : ∀ i : Fin 8, i.val ≠ 0 → i.val ≠ b.val → h ≤ cap i + |x - p i|)
    (hs : ∀ z ∈ stops, h ≤ 3 + |x - z|) : h ∈ Heights stops := by
  refine ⟨p, q.tent x h, b, x, hp, q.tent_regular x h, ?_, ?_, hx.1, hx.2, ?_⟩
  · intro i hi he
    change max 0 (h - 1 * |x - p i|) ≤ cap i
    have hc : 0 ≤ cap i := by unfold cap; split <;> norm_num
    exact max_le hc (by linarith [hr i hi he])
  · intro z hz
    change max 0 (h - 1 * |x - z|) ≤ 3
    exact max_le (by norm_num) (by linarith [hs z hz])
  · simp [Survey.tent, max_eq_right hh]

#print axioms bound0
#print axioms bound6
#print axioms bound3
#print axioms witness

end Transect.Plan
