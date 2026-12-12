import Storage

/-!
# Robust grid caps with observation before dispatch

Each slot has a demand interval. The controller observes this slot's demand,
then chooses output. Later demands may be any values in their own intervals.
The same final charge must be reached for every such sequence.
-/
namespace Storage.Robust
noncomputable section

structure Slot where
  lo : ℝ
  hi : ℝ
  ordered : lo ≤ hi
  floor : ℝ
  cap : ℝ

structure Interval where
  lo : ℝ
  hi : ℝ
  valid : Prop

def Interval.contains (w : Interval) (x : ℝ) := w.valid ∧ w.lo ≤ x ∧ x ≤ w.hi

/-- Energy output must respect both the grid band and the inverter. -/
def Allowed (s : Slot) (C D x d y : ℝ) :=
  -C ≤ x-y ∧ x-y ≤ D ∧ s.floor ≤ d-(x-y) ∧ d-(x-y) ≤ s.cap

/-- A causal strategy may use the current observation before choosing the next state. -/
def Viable (B C D target : ℝ) : List Slot → ℝ → Prop
  | [], x => 0 ≤ x ∧ x ≤ B ∧ x = target
  | s::ss, x => 0 ≤ x ∧ x ≤ B ∧
      ∀ d, s.lo ≤ d → d ≤ s.hi → ∃ y, Allowed s C D x d y ∧ Viable B C D target ss y

/-- Intersect the predecessor sets required by the two extremes of demand. -/
def back (B C D : ℝ) (s : Slot) (w : Interval) : Interval :=
  ⟨max 0 (w.lo + max (-C) (s.hi-s.cap)),
   min B (w.hi + min D (s.lo-s.floor)),
   w.valid ∧ w.lo ≤ w.hi ∧ -C ≤ D ∧ s.floor ≤ s.cap ∧
     s.hi-s.cap ≤ D ∧ -C ≤ s.lo-s.floor⟩

def plan (B C D target : ℝ) : List Slot → Interval
  | [] => ⟨target,target,0 ≤ target ∧ target ≤ B⟩
  | s::ss => back B C D s (plan B C D target ss)

/-- Pick the lowest next charge that satisfies the remaining horizon. -/
def dispatch (D : ℝ) (s : Slot) (w : Interval) (x d : ℝ) :=
  max w.lo (x - min D (d - s.floor))

variable {B C D target x d : ℝ} {s : Slot} {w : Interval} {ss : List Slot}

theorem back_dispatch (before : (back B C D s w).contains x)
    (l : s.lo ≤ d) (h : d ≤ s.hi) :
    let y := dispatch D s w x d
    Allowed s C D x d y ∧ w.contains y := by
  simp only [back,Interval.contains,max_le_iff,le_min_iff] at before
  obtain ⟨⟨ok,order,rate,band,high,low⟩,⟨_,left⟩,⟨_,right⟩⟩ := before
  have startL : w.lo + -C ≤ x := (add_le_add_right (le_max_left _ _) _).trans left
  have startH : w.lo + (s.hi-s.cap) ≤ x := (add_le_add_right (le_max_right _ _) _).trans left
  have stopL : x ≤ w.hi + D := right.trans (add_le_add_right (min_le_left _ _) _)
  have stopH : x ≤ w.hi + (s.lo-s.floor) := right.trans (add_le_add_right (min_le_right _ _) _)
  let y := dispatch D s w x d
  have yL : w.lo ≤ y := le_max_left _ _
  have yH : y ≤ w.hi := by
    apply max_le order
    rw [sub_le_comm,le_min_iff]
    constructor <;> linarith
  have base : x - min D (d - s.floor) ≤ y := le_max_right _ _
  have out : x-y ≤ min D (d-s.floor) := by linarith
  obtain ⟨upper,floor⟩ := le_min_iff.mp out
  have limit1 : y ≤ x - -C := by
    apply max_le (by linarith)
    exact sub_le_sub_left (le_min rate (by linarith)) x
  have limit2 : y ≤ x - (d - s.cap) := by
    apply max_le (by linarith)
    exact sub_le_sub_left (le_min (by linarith) (by linarith)) x
  change Allowed s C D x d y ∧ w.contains y
  exact ⟨⟨by linarith,upper,by linarith,by linarith⟩,ok,yL,yH⟩

theorem back_iff :
    (back B C D s w).contains x ↔
    0 ≤ x ∧ x ≤ B ∧ ∀ d, s.lo ≤ d → d ≤ s.hi →
      ∃ y, Allowed s C D x d y ∧ w.contains y := by
  constructor
  · intro h
    exact ⟨(le_max_left _ _).trans h.2.1,h.2.2.trans (min_le_left _ _),
      fun d l u => ⟨_,back_dispatch h l u⟩⟩
  · rintro ⟨xmin,xmax,all⟩
    obtain ⟨a,⟨a1,a2,a3,a4⟩,valid,al,ah⟩ := all s.lo le_rfl s.ordered
    obtain ⟨b,⟨b1,b2,b3,b4⟩,_,bl,bh⟩ := all s.hi s.ordered le_rfl
    refine ⟨⟨valid,al.trans ah,a1.trans a2,a3.trans a4,by linarith,by linarith⟩,
      max_le xmin ?_,le_min xmax ?_⟩
    · rw [← le_sub_iff_add_le',max_le_iff]
      constructor <;> linarith
    · rw [← sub_le_iff_le_add',le_min_iff]
      constructor <;> linarith

/-- The backward calculation is necessary and sufficient over the full continuum
of independent per-slot demand choices. -/
theorem plan_iff (B C D target : ℝ) (ss : List Slot) (x : ℝ) :
    (plan B C D target ss).contains x ↔ Viable B C D target ss x := by
  induction ss generalizing x with
  | nil =>
    simp only [plan,Interval.contains,Viable]
    constructor
    · rintro ⟨⟨ok,cap⟩,lo,hi⟩
      exact ⟨ok.trans lo,hi.trans cap,le_antisymm hi lo⟩
    · rintro ⟨ok,cap,rfl⟩
      exact ⟨⟨ok,cap⟩,le_rfl,le_rfl⟩
  | cons s ss ih =>
    rw [plan,back_iff,Viable]
    simp only [ih]

/-- Explicit feedback rule for a positive feasibility decision. -/
theorem policy (before : Viable B C D target (s::ss) x) (l : s.lo ≤ d) (h : d ≤ s.hi) :
    let y := dispatch D s (plan B C D target ss) x d
    Allowed s C D x d y ∧ Viable B C D target ss y := by
  have initial := (plan_iff _ _ _ _ _ _).mpr before
  rw [plan] at initial
  obtain ⟨ok,next⟩ := back_dispatch initial l h
  exact ⟨ok,(plan_iff _ _ _ _ _ _).mp next⟩

end
end Storage.Robust
#print axioms Storage.Robust.plan_iff
#print axioms Storage.Robust.policy

