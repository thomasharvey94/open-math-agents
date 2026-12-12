import Mathlib

/-! A sufficient condition for moving replenishment outside the discharge
window without increasing a day's maximum measured import. -/
namespace Rebound
noncomputable section

/-- Each early command is nonnegative. Positive output requires an earlier
observation above the trigger. Removed energy is measured inside the battery. -/
inductive Day (trigger : ℝ) : ℝ → List (ℝ × ℝ × ℝ) → Prop
  | nil (last : ℝ) : Day trigger last []
  | step {last load p removed : ℝ} {tail : List (ℝ × ℝ × ℝ)}
      (positive : 0 ≤ p) (energy : 0 ≤ removed)
      (quiet : last ≤ trigger → removed = 0)
      (rest : Day trigger load tail) :
      Day trigger last ((load,p,removed)::tail)

def spent : List (ℝ × ℝ × ℝ) → ℝ
  | [] => 0
  | (_,_,v)::xs => v + spent xs

theorem no_trigger {t x : ℝ} {xs : List (ℝ × ℝ × ℝ)}
    (h : Day t x xs) (first : x ≤ t) (all : ∀ r ∈ xs, r.1 ≤ t) : spent xs = 0 := by
  induction h with
  | nil => rfl
  | @step last load p removed tail hp hv quiet rest ih =>
    have cur : load ≤ t := all _ List.mem_cons_self
    rw [spent,quiet first,ih cur (fun r hr => all r (List.mem_cons_of_mem _ hr)),zero_add]

theorem early {t x : ℝ} {xs : List (ℝ × ℝ × ℝ)} (h : Day t x xs) :
    ∀ r ∈ xs, r.1 - r.2.1 ≤ r.1 := by
  induction h with
  | nil => simp
  | step hp _ _ _ ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact sub_le_self _ hp
    exact ih r hr

/-- The same bound M that covered the raw loads covers the grid trace. -/
theorem no_rebound {trigger last M rateHours capacity upper : ℝ}
    {xs : List (ℝ × ℝ × ℝ)} {night : List ℝ}
    (day : Day trigger last xs) (first : last ≤ trigger)
    (earlyMax : ∀ r ∈ xs, r.1 ≤ M) (lateMax : ∀ d ∈ night, d ≤ M)
    (lateBound : ∀ d ∈ night, d ≤ upper)
    (limit : spent xs ≤ capacity) (pos : 0 < rateHours)
    (room : upper + capacity / rateHours ≤ trigger) :
    (∀ r ∈ xs, r.1 - r.2.1 ≤ M) ∧
    (∀ d ∈ night, d + spent xs / rateHours ≤ M) ∧
    spent xs / rateHours * rateHours = spent xs := by
  refine ⟨fun r hr => (early day r hr).trans (earlyMax r hr),?_,div_mul_cancel₀ _ pos.ne'⟩
  intro d hd
  rcases le_total trigger M with h|h
  · exact ((add_le_add (lateBound d hd) (div_le_div_of_nonneg_right limit pos.le)).trans room).trans h
  · rw [no_trigger day first (fun r hr => (earlyMax r hr).trans h),zero_div,add_zero]
    exact lateMax d hd

theorem warehouse {last M : ℝ} {xs : List (ℝ × ℝ × ℝ)} {night : List ℝ}
    (day : Day 90 last xs) (first : last ≤ 90)
    (earlyMax : ∀ r ∈ xs, r.1 ≤ M) (lateMax : ∀ d ∈ night, d ≤ M)
    (lateBound : ∀ d ∈ night, d ≤ 81.064) (limit : spent xs ≤ 15) :
    (∀ r ∈ xs, r.1 - r.2.1 ≤ M) ∧
    (∀ d ∈ night, d + spent xs / (4 * 0.9) ≤ M) ∧
    spent xs / (4 * 0.9) * (4 * 0.9) = spent xs :=
  no_rebound day first earlyMax lateMax lateBound limit (by norm_num) (by norm_num)

end
end Rebound
#print axioms Rebound.warehouse
