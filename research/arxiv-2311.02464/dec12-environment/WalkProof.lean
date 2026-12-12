import Dispatch
import PlanCertificate

/-! The missing-log survey in walk.json. Work in kilometres, fluorescence
units, and minutes of travel. The temporal bound is 0.08 FU per hour.
Each reading is capped at the target time using its listed time offset.
We use the site exclusion criterion from the dispatch theorem. -/

namespace Transect.Walk
open Transect.Plan

set_option maxHeartbeats 1800000

noncomputable def level (i : Fin 8) : ℝ :=
  match i.val with
  | 0 => 0
  | 1 => 332/100
  | 2 => 328/100
  | 3 => 324/100
  | 4 => 370/100
  | 5 => 316/100
  | 6 => 312/100
  | _ => 308/100

def AtSite (x : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ 12 ∧ ∃ (p : Fin 8 → ℝ) (b : Fin 8),
    Windows p ∧ ∀ i : Fin 8, i.val ≠ 0 → i.val ≠ b.val → 6 ≤ level i + |x - p i|

def Bands (x : ℝ) : Prop :=
  (0 ≤ x ∧ x ≤ 28/100) ∨ (372/100 ≤ x ∧ x ≤ 470/100) ∨
  (576/100 ≤ x ∧ x ≤ 616/100) ∨ (730/100 ≤ x ∧ x ≤ 812/100) ∨
  (1188/100 ≤ x ∧ x ≤ 12)

theorem pair {p : Fin 8 → ℝ} {b : Fin 8} {x : ℝ}
    (h : ∀ i : Fin 8, i.val ≠ 0 → i.val ≠ b.val → 6 ≤ level i + |x - p i|)
    (i j : Fin 8) (hi : i.val ≠ 0) (hj : j.val ≠ 0) (hne : i.val ≠ j.val)
    (hl : level i + |x - p i| < 6) (hr : level j + |x - p j| < 6) : False := by
  by_cases eq : i.val = b.val
  · exact (not_lt.mpr (h j hj (fun e => hne (eq.trans e.symm)))) hr
  · exact (not_lt.mpr (h i hi eq)) hl

theorem locate {x : ℝ} (hx : AtSite x) : Bands x := by
  obtain ⟨hl,hu,p,b,hp,h⟩ := hx
  obtain ⟨_,h1,h7,h2l,h2u,h3l,h3u,h4l,h4u,h5l,h5u,h6l,h6u⟩ := hp
  unfold Bands
  by_cases e : x ≤ 28/100
  · exact Or.inl ⟨hl,e⟩
  by_cases e' : 1188/100 ≤ x
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e',hu⟩)))
  by_cases ha : x < 5/2
  · exfalso
    apply pair h 1 2 (by decide) (by decide) (by decide) <;>
      norm_num [level] <;> rw [← lt_sub_iff_add_lt', abs_lt] <;> constructor <;> linarith
  by_cases hb : x < 372/100
  · exfalso
    apply pair h 2 3 (by decide) (by decide) (by decide) <;>
      norm_num [level] <;> rw [← lt_sub_iff_add_lt', abs_lt] <;> constructor <;> linarith
  by_cases hc : x ≤ 470/100
  · exact Or.inr (Or.inl ⟨le_of_not_gt hb,hc⟩)
  by_cases hd : x < 576/100
  · exfalso
    apply pair h 3 4 (by decide) (by decide) (by decide) <;>
      norm_num [level] <;> rw [← lt_sub_iff_add_lt', abs_lt] <;> constructor <;> linarith
  by_cases he : x ≤ 616/100
  · exact Or.inr (Or.inr (Or.inl ⟨le_of_not_gt hd,he⟩))
  by_cases hf : x < 730/100
  · exfalso
    apply pair h 4 5 (by decide) (by decide) (by decide) <;>
      norm_num [level] <;> rw [← lt_sub_iff_add_lt', abs_lt] <;> constructor <;> linarith
  by_cases hh : x ≤ 812/100
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨le_of_not_gt hf,hh⟩)))
  exfalso
  by_cases ht : x ≤ 19/2
  ·
    apply pair h 5 6 (by decide) (by decide) (by decide) <;>
      norm_num [level] <;> rw [← lt_sub_iff_add_lt', abs_lt] <;> constructor <;> linarith
  ·
    apply pair h 6 7 (by decide) (by decide) (by decide) <;>
      norm_num [level] <;> rw [← lt_sub_iff_add_lt', abs_lt] <;> constructor <;> linarith

theorem tight : AtSite (47/10) := by
  refine ⟨by norm_num,by norm_num,position 1 3 7 9 9,3,by norm_num [Windows,position],?_⟩
  intro i
  fin_cases i <;> norm_num [level,position]

inductive Stop
  | path | west | mid | bridge | landing | east
  deriving DecidableEq
open Stop

noncomputable def finish : Stop → ℝ
  | path => 66
  | west => 102
  | mid => 198
  | bridge => 234
  | landing => 285
  | east => 306

noncomputable def window : Stop → ℝ × ℝ
  | path => (18/10,22/10)
  | west => (0,2/10)
  | mid => (59/10,61/10)
  | bridge => (76/10,8)
  | landing => (107/10,111/10)
  | east => (119/10,12)

noncomputable def signal : Stop → ℝ
  | mid => 32/10
  | _ => 3

def block (elapsed : Stop → ℝ) (delay x : ℝ) (s : Stop) : Prop :=
  signal s + (delay+elapsed s)/750 +
    max (x - (window s).1) ((window s).2 - x) < 6

def Covered (elapsed : Stop → ℝ) (delay : ℝ) : Prop :=
  ∀ x, AtSite x → ∃ i j, i ≠ j ∧ block elapsed delay x i ∧ block elapsed delay x j

/-- Every possible threshold location has two blockers when launch is
strictly before the ninth minute and the listed route is followed. -/
theorem early (delay : ℝ) (hd : delay < 9) : Covered finish delay := by
  intro x hx
  rcases locate hx with ⟨hl,hu⟩|⟨hl,hu⟩|⟨hl,hu⟩|⟨hl,hu⟩|⟨hl,hu⟩
  · refine ⟨west,path,by decide,?_,?_⟩ <;>
      rw [block,← lt_sub_iff_add_lt',max_lt_iff] <;>
      norm_num [window,signal,finish] <;> constructor <;> linarith
  · refine ⟨path,mid,by decide,?_,?_⟩ <;>
      rw [block,← lt_sub_iff_add_lt',max_lt_iff] <;>
      norm_num [window,signal,finish] <;> constructor <;> linarith
  · refine ⟨mid,bridge,by decide,?_,?_⟩ <;>
      rw [block,← lt_sub_iff_add_lt',max_lt_iff] <;>
      norm_num [window,signal,finish] <;> constructor <;> linarith
  · refine ⟨mid,bridge,by decide,?_,?_⟩ <;>
      rw [block,← lt_sub_iff_add_lt',max_lt_iff] <;>
      norm_num [window,signal,finish] <;> constructor <;> linarith
  · refine ⟨landing,east,by decide,?_,?_⟩ <;>
      rw [block,← lt_sub_iff_add_lt',max_lt_iff] <;>
      norm_num [window,signal,finish] <;> constructor <;> linarith

/-- Every schedule needs at least 66 minutes from launch to completing
the West path check. With a delay of at least nine, only the Midpoint pier
can still block km 4.7, so a single lost check defeats the plan. -/
theorem late (elapsed : Stop → ℝ) (hn : ∀ i, 0 ≤ elapsed i)
    (time : 66 ≤ elapsed path) (delay : ℝ) (hd : 9 ≤ delay) : ¬ Covered elapsed delay := by
  have only (i : Stop) (hi : block elapsed delay (47/10) i) : i = mid := by
    have nn := hn i
    cases i <;> norm_num [block,window,signal,max_def] at hi ⊢ <;> linarith
  intro h
  obtain ⟨i,j,ne,hi,hj⟩ := h _ tight
  exact ne ((only i hi).trans (only j hj).symm)

theorem deadline (delay : ℝ) : Covered finish delay ↔ delay < 9 := by
  exact ⟨fun ok => lt_of_not_ge fun h => late finish
    (by intro i; cases i <;> norm_num [finish]) (by norm_num [finish]) delay h ok,
    early delay⟩

#print axioms late
#print axioms deadline
end Transect.Walk
