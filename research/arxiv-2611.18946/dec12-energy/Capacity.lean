import Efficiency

/-!
# Capacity and initial stored energy for a fixed grid limit

The same backward pass handles every candidate capacity B and every starting
energy x. We express the viable set as three inequalities in B and x, plus
conditions independent of both. The grid floor must allow a nonnegative
discharge limit even on the lightest load.
-/
namespace Storage.Efficient
noncomputable section

structure Summary where
  rise : ℝ
  need : ℝ
  spend : ℝ
  reserve : ℝ
  room : ℝ
  swing : ℝ
  possible : Prop

def advance (e : Efficiency) (C D : ℝ) (s : Period) (r : Summary) : Summary :=
  let a := draw e s (lowerFlow s C s.hi)
  let b := draw e s (upperFlow s D s.lo)
  let rise := max 0 (r.rise + a)
  let need := r.need + a
  let spend := r.spend + b
  ⟨rise, need, spend, max r.reserve (rise - spend),
    max r.room need, max r.swing rise,
    r.possible ∧ -C ≤ D ∧ s.floor ≤ s.cap ∧ s.hi-s.cap ≤ D ∧ -C ≤ s.lo-s.floor ∧
      need ≤ spend⟩

def summary (e : Efficiency) (C D : ℝ) : List Period → Summary
  | [] => ⟨0,0,0,0,0,0,True⟩
  | s::ss => advance e C D s (summary e C D ss)

def Summary.start (r : Summary) := max r.reserve r.rise
def Summary.capacity (r : Summary) := max r.swing (r.start + r.room)
def Summary.canCycle (r : Summary) := r.possible ∧ r.need ≤ 0

def Nonnegative (e : Efficiency) (D : ℝ) (ss : List Period) :=
  ∀ s ∈ ss, 0 ≤ draw e s (upperFlow s D s.lo)

private theorem spend_nonneg {e : Efficiency} {D : ℝ} {ss : List Period}
    (h : Nonnegative e D ss) (C : ℝ) : 0 ≤ (summary e C D ss).spend := by
  induction ss with
  | nil => exact le_rfl
  | cons s ss ih =>
    have hs := h s (by simp)
    exact add_nonneg (ih (fun a ha => h a (by simp [ha]))) hs

private theorem endpoints {e : Efficiency} {B D x : ℝ} {ss : List Period}
    (h : Nonnegative e D ss) (low : 0 ≤ x) (high : x ≤ B) (C : ℝ) :
    (plan e B C D x ss).lo = max (summary e C D ss).rise (x + (summary e C D ss).need) ∧
    (plan e B C D x ss).hi = min B (x + (summary e C D ss).spend) := by
  induction ss with
  | nil => simp [plan,summary,max_eq_right low,min_eq_right high]
  | cons s ss ih =>
    obtain ⟨l,u⟩ := ih (fun a ha => h a (by simp [ha]))
    have hb := h s (by simp)
    simp only [plan,back,summary,advance,l,u]
    constructor
    · simp only [max_def]
      split_ifs <;> linarith
    · simp only [min_def]
      split_ifs <;> linarith

private def sound (w : Robust.Interval) := w.valid ∧ w.lo ≤ w.hi

private theorem valid_iff {e : Efficiency} {B D x : ℝ} {ss : List Period}
    (h : Nonnegative e D ss) (low : 0 ≤ x) (high : x ≤ B) (C : ℝ) :
    sound (plan e B C D x ss) ↔
      (summary e C D ss).possible ∧ (summary e C D ss).swing ≤ B ∧
      (summary e C D ss).reserve ≤ x ∧ x + (summary e C D ss).room ≤ B := by
  induction ss with
  | nil => simp [sound,plan,summary,low,high,low.trans high]
  | cons s ss ih =>
    have prev := ih (fun a ha => h a (by simp [ha]))
    have ends := endpoints h low high C
    rw [sound,ends.1,ends.2]
    have valid : (plan e B C D x (s::ss)).valid ↔ sound (plan e B C D x ss) ∧
        -C ≤ D ∧ s.floor ≤ s.cap ∧ s.hi-s.cap ≤ D ∧ -C ≤ s.lo-s.floor := by
      simp only [plan,back,sound,and_assoc]
    rw [valid,prev,summary]
    let r := summary e C D ss
    let t := advance e C D s r
    change ((r.possible ∧ r.swing ≤ B ∧ r.reserve ≤ x ∧ x+r.room ≤ B) ∧
        -C ≤ D ∧ s.floor ≤ s.cap ∧ s.hi-s.cap ≤ D ∧ -C ≤ s.lo-s.floor) ∧
        max t.rise (x+t.need) ≤ min B (x+t.spend) ↔
        (r.possible ∧ -C ≤ D ∧ s.floor ≤ s.cap ∧ s.hi-s.cap ≤ D ∧ -C ≤ s.lo-s.floor ∧
          t.need ≤ t.spend) ∧ max r.swing t.rise ≤ B ∧
          max r.reserve (t.rise-t.spend) ≤ x ∧ x+max r.room t.need ≤ B
    rw [add_comm x (max r.room t.need), ← le_sub_iff_add_le' (a := max r.room t.need)]
    simp only [max_le_iff,le_min_iff]
    grind

private theorem base_bounds (e : Efficiency) (C D : ℝ) (ss : List Period) :
    0 ≤ (summary e C D ss).reserve ∧ 0 ≤ (summary e C D ss).room := by
  induction ss with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons s ss ih =>
    exact ⟨ih.1.trans (le_max_left _ _),ih.2.trans (le_max_left _ _)⟩

theorem design_iff {e : Efficiency} {D : ℝ} {ss : List Period}
    (h : Nonnegative e D ss) (B C x : ℝ) :
    Viable e B C D x ss x ↔
      (summary e C D ss).canCycle ∧ (summary e C D ss).swing ≤ B ∧
      (summary e C D ss).start ≤ x ∧ x + (summary e C D ss).room ≤ B := by
  have within (lo : 0 ≤ x) (hi : x ≤ B) :
      Viable e B C D x ss x ↔
        (summary e C D ss).canCycle ∧ (summary e C D ss).swing ≤ B ∧
        (summary e C D ss).start ≤ x ∧ x + (summary e C D ss).room ≤ B := by
    have ok := valid_iff h lo hi C
    have ends := endpoints h lo hi C
    have spend := spend_nonneg h C
    rw [← plan_iff,Robust.Interval.contains]
    rw [sound] at ok
    rw [ends.1,ends.2] at ok ⊢
    simp only [Summary.canCycle, Summary.start, max_le_iff,le_min_iff] at ok ⊢
    grind
  constructor
  · intro v
    have bound : 0 ≤ x ∧ x ≤ B := by
      cases ss <;> simp only [Viable] at v <;> exact ⟨v.1,v.2.1⟩
    exact (within bound.1 bound.2).mp v
  · intro v
    obtain ⟨l,r⟩ := base_bounds e C D ss
    have lo := l.trans ((le_max_left _ _).trans v.2.2.1)
    have hi : x ≤ B := by linarith only [r,v.2.2.2]
    exact (within lo hi).mpr v

theorem sized_iff {e : Efficiency} {D : ℝ} {ss : List Period}
    (h : Nonnegative e D ss) (B C : ℝ) :
    (∃ x, Viable e B C D x ss x) ↔
      (summary e C D ss).canCycle ∧ (summary e C D ss).capacity ≤ B := by
  simp only [design_iff h,Summary.capacity,max_le_iff]
  constructor
  · rintro ⟨x,ok,space,lo,hi⟩
    exact ⟨ok,space,(add_le_add_left lo _).trans hi⟩
  · rintro ⟨ok,space,hi⟩
    exact ⟨_,ok,space,le_rfl,hi⟩

end
end Storage.Efficient

#print axioms Storage.Efficient.design_iff
#print axioms Storage.Efficient.sized_iff
