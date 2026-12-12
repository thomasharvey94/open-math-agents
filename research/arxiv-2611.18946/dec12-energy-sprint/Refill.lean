import Mathlib

/-! For a given sequence of actual demands, each step records the minimum
and maximum allowable change in stored energy and the required reserve
after the step. The common upper limit X equals the starting energy.
Keeping as much as possible at every step is an exact feasibility test. -/
namespace Refill

structure Step where
  a : ℝ
  b : ℝ
  floor : ℝ
  discharge : 0 ≤ b

noncomputable def keep (X x : ℝ) (s : Step) : ℝ :=
  max s.floor (max (x-s.b) (min X (x-s.a)))

def Good (X x : ℝ) (s : Step) (y : ℝ) : Prop :=
  s.floor ≤ y ∧ y ≤ X ∧ s.a ≤ x-y ∧ x-y ≤ s.b

def Possible (X : ℝ) : List Step → ℝ → Prop
  | [],x => x = X
  | s::ss,x => ∃ y, Good X x s y ∧ Possible X ss y

def Pass (X : ℝ) : List Step → ℝ → Prop
  | [],x => x = X
  | s::ss,x => Good X x s (keep X x s) ∧ Pass X ss (keep X x s)

theorem dominates {X z x w : ℝ} {s : Step}
    (hz : z ≤ x) (hx : x ≤ X) (good : Good X z s w) :
    Good X x s (keep X x s) ∧ w ≤ keep X x s := by
  obtain ⟨f,c,l,u⟩ := good
  have h : w ≤ min X (x-s.a) := le_min c (by linarith)
  have upper : x-s.b ≤ min X (x-s.a) := le_min (by linarith [s.discharge]) (by linarith)
  rw [keep,max_eq_right upper,max_eq_right (f.trans h)]
  exact ⟨⟨f.trans h,min_le_left _ _,by linarith [min_le_right X (x-s.a)],
    by linarith [upper.trans (min_le_right X (x-s.a)),upper]⟩,h⟩

theorem success {X z x : ℝ} {ss : List Step}
    (ok : Possible X ss z) (hz : z ≤ x) (hx : x ≤ X) : Pass X ss x := by
  induction ss generalizing z x with
  | nil =>
    rw [Possible] at ok
    rw [Pass]
    exact le_antisymm hx (ok ▸ hz)
  | cons s ss ih =>
    rw [Possible] at ok
    obtain ⟨w,h1,h2⟩ := ok
    obtain ⟨step,hw⟩ := dominates hz hx h1
    rw [Pass]
    exact ⟨step,ih h2 hw step.2.1⟩

theorem exact_test {X : ℝ} {ss : List Step} :
    Pass X ss X ↔ Possible X ss X := by
  constructor
  · have aux : ∀ (L : List Step) (x : ℝ), Pass X L x → Possible X L x := by
      intro L
      induction L with
      | nil => intro x h; simpa [Possible,Pass] using h
      | cons s tail ih =>
        intro x h
        rw [Pass] at h
        rw [Possible]
        exact ⟨_,h.1,ih _ h.2⟩
    exact aux ss X
  · intro h
    exact success h le_rfl le_rfl

end Refill
#print axioms Refill.exact_test
