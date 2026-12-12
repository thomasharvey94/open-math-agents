import EfficiencyBound

/-!
# Exact cost of choosing a fixed power vector before observing demand

The import cap must now span each demand range above its grid floor. This
extra necessary condition and the original responsive test are sufficient.
-/
namespace Storage.Efficient.Notice
noncomputable section

def Fixed (e : Efficiency) (B C D target : ℝ) : List Period → ℝ → Prop
  | [],x => 0 ≤ x ∧ x ≤ B ∧ x = target
  | s::ss,x => 0 ≤ x ∧ x ≤ B ∧ ∃ p : ℝ, -C ≤ p ∧ p ≤ D ∧
    (∀ d : ℝ, s.lo ≤ d → d ≤ s.hi → s.floor ≤ d-p ∧ d-p ≤ s.cap) ∧
    Fixed e B C D target ss (x-draw e s p)

def width : List Period → ℝ
  | [] => 0
  | s::ss => max (s.hi-s.lo+s.floor) (width ss)

variable {e : Efficiency} {B C D target x P Q : ℝ} {s : Period} {ss : List Period}

theorem step (before : Viable e B C D target (s::ss) x)
    (span : s.hi-s.lo+s.floor ≤ s.cap) :
    ∃ p, -C ≤ p ∧ p ≤ D ∧
      (∀ d, s.lo ≤ d → d ≤ s.hi → s.floor ≤ d-p ∧ d-p ≤ s.cap) ∧
      Viable e B C D target ss (x-draw e s p) := by
  let w := plan e B C D target ss
  have ready := (plan_iff _ _ _ _ _ _ _).mpr before
  change (back e s B C D w).contains x at ready
  obtain ⟨⟨_,_,rate,_,high,low⟩,left,_⟩ := ready
  have lb : w.lo + draw e s (lowerFlow s C s.hi) ≤ x :=
    (le_max_right _ _).trans left
  have cross : lowerFlow s C s.hi ≤ upperFlow s D s.lo :=
    max_le (le_min rate low) (le_min high (by linarith only [span]))
  let y := dispatch e s D w x s.lo
  let p := power e s (x-y)
  have first := policy before le_rfl s.ordered
  change -C ≤ p ∧ p ≤ D ∧ s.floor ≤ s.lo-p ∧ s.lo-p ≤ s.cap ∧
    x-y = draw e s p ∧ Viable e B C D target ss y at first
  obtain ⟨a,b,f,_,eq,next⟩ := first
  have upper : y ≤ x-draw e s (lowerFlow s C s.hi) :=
    max_le (by linarith only [lb]) (sub_le_sub_left ((draw_strict e s).monotone cross) _)
  have reach : lowerFlow s C s.hi ≤ p :=
    (draw_strict e s).le_iff_le.mp (by linarith only [eq,upper])
  have hi : s.hi-s.cap ≤ p := (le_max_right _ _).trans reach
  refine ⟨p,a,b,fun d dl dh => ⟨by linarith,by linarith⟩,?_⟩
  rw [←eq,sub_sub_cancel]
  exact next

theorem fixed_iff (hp : 0 ≤ P) :
    Fixed e B C D target (setCap P ss) x ↔
      Viable e B C D target (setCap P ss) x ∧ width ss ≤ P := by
  induction ss generalizing x with
  | nil => simp [Fixed,Viable,width,setCap,hp]
  | cons s ss ih =>
    rw [width,max_le_iff]
    change Fixed e B C D target ({s with cap := P}::setCap P ss) x ↔
      Viable e B C D target ({s with cap := P}::setCap P ss) x ∧ _
    rw [Fixed]
    constructor
    · rintro ⟨l,u,p,a,b,band,tail⟩
      obtain ⟨next,w⟩ := ih.mp tail
      have lo : s.floor ≤ s.lo-p := (band _ le_rfl s.ordered).1
      have hi : s.hi-p ≤ P := (band _ s.ordered le_rfl).2
      refine ⟨?_,by linarith only [lo,hi],w⟩
      rw [Viable]
      refine ⟨l,u,fun d dl dh => ⟨_,⟨p,a,b,(band d dl dh).1,(band d dl dh).2,?_⟩,next⟩⟩
      ring
    · rintro ⟨v,h,w⟩
      obtain ⟨p,a,b,band,next⟩ := step v h
      rw [Viable] at v
      exact ⟨v.1,v.2.1,p,a,b,band,ih.mpr ⟨next,w⟩⟩

theorem relax (le : P ≤ Q) (ok : Viable e B C D target (setCap P ss) x) :
    Viable e B C D target (setCap Q ss) x := by
  induction ss generalizing x with
  | nil => exact ok
  | cons s ss ih =>
    rw [setCap,List.map_cons,Viable] at ok ⊢
    refine ⟨ok.1,ok.2.1,fun d dl dh => ?_⟩
    obtain ⟨y,⟨p,a,b,f,c,eq⟩,next⟩ := ok.2.2 d dl dh
    exact ⟨y,⟨p,a,b,f,le_trans c le,eq⟩,ih next⟩

theorem least_fixed
    (best : IsLeast {p : ℝ | 0 ≤ p ∧ Viable e B C D target (setCap p ss) x} P) :
    IsLeast {p : ℝ | 0 ≤ p ∧ Fixed e B C D target (setCap p ss) x} (max P (width ss)) := by
  constructor
  · have pos := best.1.1.trans (le_max_left P (width ss))
    exact ⟨pos,(fixed_iff pos).mpr ⟨relax (le_max_left _ _) best.1.2,le_max_right _ _⟩⟩
  · intro p h
    obtain ⟨v,w⟩ := (fixed_iff h.1).mp h.2
    exact max_le (best.2 ⟨h.1,v⟩) w

end
end Storage.Efficient.Notice

#print axioms Storage.Efficient.Notice.fixed_iff
#print axioms Storage.Efficient.Notice.least_fixed
