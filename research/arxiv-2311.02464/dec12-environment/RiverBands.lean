import PlanCertificate

/-! Exactly which positions on the synthetic route permit a threshold spike?
The fault and weather assumptions are those of SurveyPlanDemo.lean. -/

namespace Transect.Plan
open Transect.Demo

set_option maxHeartbeats 1600000

def AtSite (x : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ 12 ∧ ∃ (p : Fin 8 → ℝ) (b : Fin 8),
    Windows p ∧ ∀ i : Fin 8, i.val ≠ 0 → i.val ≠ b.val → 6 ≤ cap i + |x - p i|

def Bands (x : ℝ) : Prop :=
  x = 0 ∨ (4 ≤ x ∧ x ≤ 9/2) ∨ x = 6 ∨ (15/2 ≤ x ∧ x ≤ 8) ∨ x = 12

theorem pair {p : Fin 8 → ℝ} {b : Fin 8} {x : ℝ}
    (h : ∀ i : Fin 8, i.val ≠ 0 → i.val ≠ b.val → 6 ≤ cap i + |x - p i|)
    (i j : Fin 8) (hi : i.val ≠ 0) (hj : j.val ≠ 0) (hne : i.val ≠ j.val)
    (hl : cap i + |x - p i| < 6) (hr : cap j + |x - p j| < 6) : False := by
  by_cases eq : i.val = b.val
  · exact (not_lt.mpr (h j hj (fun e => hne (eq.trans e.symm)))) hr
  · exact (not_lt.mpr (h i hi eq)) hl

theorem locate {x : ℝ} (hx : AtSite x) : Bands x := by
  obtain ⟨hl,hu,p,b,hp,h⟩ := hx
  obtain ⟨_,h1,h7,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u⟩ := hp
  unfold Bands
  by_cases e : x = 0
  · exact Or.inl e
  by_cases e' : x = 12
  · exact Or.inr (Or.inr (Or.inr (Or.inr e')))
  have lb : 0 < x := lt_of_le_of_ne hl (Ne.symm e)
  have ub : x < 12 := lt_of_le_of_ne hu e'
  by_cases ha : x < 3
  · exfalso
    apply pair h 1 2 (by decide) (by decide) (by decide) <;>
      norm_num [cap] <;> rw [← lt_sub_iff_add_lt', abs_lt] <;> constructor <;> linarith
  by_cases hb : x < 4
  · exfalso
    apply pair h 2 3 (by decide) (by decide) (by decide) <;>
      norm_num [cap] <;> rw [← lt_sub_iff_add_lt', abs_lt] <;> constructor <;> linarith
  by_cases hc : x ≤ 9/2
  · exact Or.inr (Or.inl ⟨le_of_not_gt hb,hc⟩)
  by_cases hd : x < 6
  · exfalso
    apply pair h 3 4 (by decide) (by decide) (by decide) <;>
      norm_num [cap] <;> rw [← lt_sub_iff_add_lt', abs_lt] <;> constructor <;> linarith
  by_cases he : x = 6
  · exact Or.inr (Or.inr (Or.inl he))
  have hg := lt_of_le_of_ne (le_of_not_gt hd) (Ne.symm he)
  by_cases hf : x < 15/2
  · exfalso
    apply pair h 4 5 (by decide) (by decide) (by decide) <;>
      norm_num [cap] <;> rw [← lt_sub_iff_add_lt', abs_lt] <;> constructor <;> linarith
  by_cases hh : x ≤ 8
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨le_of_not_gt hf,hh⟩)))
  exfalso
  by_cases ht : x ≤ 9
  · apply pair h 5 6 (by decide) (by decide) (by decide) <;>
      norm_num [cap] <;> rw [← lt_sub_iff_add_lt', abs_lt] <;> constructor <;> linarith
  apply pair h 6 7 (by decide) (by decide) (by decide) <;>
    norm_num [cap] <;> rw [← lt_sub_iff_add_lt', abs_lt] <;> constructor <;> linarith

theorem exists_at {x : ℝ} (hx : Bands x) : AtSite x := by
  rcases hx with rfl|⟨hl,hr⟩|rfl|⟨hl,hr⟩|rfl
  · refine ⟨by norm_num,by norm_num,position 3 3 5 9 9,1,by norm_num [Windows,position],?_⟩
    intro i
    fin_cases i <;> norm_num [cap,position]
  · refine ⟨by linarith,by linarith,position 1 3 7 9 9,3,by norm_num [Windows,position],?_⟩
    intro i
    fin_cases i <;> norm_num [cap,position] <;>
      rw [← sub_le_iff_le_add', le_abs] <;> first | left; linarith | right; linarith
  · refine ⟨by norm_num,by norm_num,position 3 3 5 9 9,4,by norm_num [Windows,position],?_⟩
    intro i
    fin_cases i <;> norm_num [cap,position]
  · refine ⟨by linarith,by linarith,position 3 3 5 9 11,5,by norm_num [Windows,position],?_⟩
    intro i
    fin_cases i <;> norm_num [cap,position] <;>
      rw [← sub_le_iff_le_add', le_abs] <;> first | left; linarith | right; linarith
  · refine ⟨by norm_num,by norm_num,position 3 3 5 9 9,7,by norm_num [Windows,position],?_⟩
    intro i
    fin_cases i <;> norm_num [cap,position]

theorem exactly (x : ℝ) : AtSite x ↔ Bands x := ⟨locate, exists_at⟩
#print axioms exactly
end Transect.Plan
