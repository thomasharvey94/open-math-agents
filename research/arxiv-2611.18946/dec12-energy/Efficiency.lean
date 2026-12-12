import Robust

/-!
# Grid-side power and stored energy with charging and discharging losses

Power and grid limits are in kW. Energy is in kWh. Each interval has its own
positive duration in hours. One signed power command rules out simultaneous
charging and discharging. There is no idle loss.
-/

namespace Storage.Efficient
noncomputable section
open Robust

structure Efficiency where
  charge : ℝ
  discharge : ℝ
  charge_pos : 0 < charge
  discharge_pos : 0 < discharge
  charge_le : charge ≤ 1
  discharge_le : discharge ≤ 1

structure Period extends Slot where
  hours : ℝ
  positive : 0 < hours

variable (e : Efficiency) (s : Period)

/-- Stored energy removed by a signed grid-side power command. -/
def draw (p : ℝ) :=
  if p ≤ 0 then p * (s.hours * e.charge) else p * (s.hours / e.discharge)

/-- Recover the signed power command from the desired stored-energy change. -/
def power (a : ℝ) :=
  if a ≤ 0 then a / (s.hours * e.charge) else a / (s.hours / e.discharge)

private theorem pos_charge : 0 < s.hours * e.charge := mul_pos s.positive e.charge_pos
private theorem pos_discharge : 0 < s.hours / e.discharge := div_pos s.positive e.discharge_pos

theorem draw_strict : StrictMono (draw e s) := by
  intro p q pq
  by_cases l : p ≤ 0
  · by_cases h : q ≤ 0
    · rw [draw,draw,if_pos l,if_pos h]
      exact mul_lt_mul_of_pos_right pq (pos_charge e s)
    · rw [draw,draw,if_pos l,if_neg h]
      exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg l (pos_charge e s).le)
        (mul_pos (lt_of_not_ge h) (pos_discharge e s))
  · rw [draw,draw,if_neg l,if_neg (show ¬ q ≤ 0 by linarith)]
    exact mul_lt_mul_of_pos_right pq (pos_discharge e s)

theorem draw_power (a : ℝ) : draw e s (power e s a) = a := by
  by_cases h : a ≤ 0
  · have l := div_nonpos_of_nonpos_of_nonneg h (pos_charge e s).le
    rw [power,if_pos h,draw,if_pos l,div_mul_cancel₀ _ (pos_charge e s).ne']
  · have l := div_pos (lt_of_not_ge h) (pos_discharge e s)
    rw [power,if_neg h,draw,if_neg l.not_ge,div_mul_cancel₀ _ (pos_discharge e s).ne']

theorem power_draw (p : ℝ) : power e s (draw e s p) = p :=
  (draw_strict e s).injective (draw_power e s _)

def lowerFlow (C d : ℝ) := max (-C) (d - s.cap)
def upperFlow (D d : ℝ) := min D (d - s.floor)

def Allowed (C D x d y : ℝ) :=
  ∃ p : ℝ, -C ≤ p ∧ p ≤ D ∧ s.floor ≤ d-p ∧ d-p ≤ s.cap ∧ x-y = draw e s p

theorem allowed_iff (C D x d y : ℝ) :
    Allowed e s C D x d y ↔
      draw e s (lowerFlow s C d) ≤ x-y ∧ x-y ≤ draw e s (upperFlow s D d) := by
  constructor
  · rintro ⟨p,l,h,f,c,eq⟩
    rw [eq]
    exact ⟨(draw_strict e s).monotone (max_le l (by linarith)),
      (draw_strict e s).monotone (le_min h (by linarith))⟩
  · rintro ⟨l,u⟩
    have eq := draw_power e s (x-y)
    have h1 : lowerFlow s C d ≤ power e s (x-y) := (draw_strict e s).le_iff_le.mp (l.trans_eq eq.symm)
    have h2 : power e s (x-y) ≤ upperFlow s D d := (draw_strict e s).le_iff_le.mp (eq.trans_le u)
    obtain ⟨a,b⟩ := max_le_iff.mp h1
    obtain ⟨g,h⟩ := le_min_iff.mp h2
    exact ⟨_,a,g,by linarith,by linarith,eq.symm⟩

/-- The controller observes current demand before choosing this slot's command. -/
def Viable (B C D target : ℝ) : List Period → ℝ → Prop
  | [], x => 0 ≤ x ∧ x ≤ B ∧ x = target
  | p::ps, x => 0 ≤ x ∧ x ≤ B ∧ ∀ d, p.lo ≤ d → d ≤ p.hi →
    ∃ y, Allowed e p C D x d y ∧ Viable B C D target ps y

def back (B C D : ℝ) (w : Interval) : Interval :=
  ⟨max 0 (w.lo + draw e s (lowerFlow s C s.hi)),
   min B (w.hi + draw e s (upperFlow s D s.lo)),
   w.valid ∧ w.lo ≤ w.hi ∧ -C ≤ D ∧ s.floor ≤ s.cap ∧
     s.hi-s.cap ≤ D ∧ -C ≤ s.lo-s.floor⟩

def plan (B C D target : ℝ) : List Period → Interval
  | [] => ⟨target,target,0 ≤ target ∧ target ≤ B⟩
  | p::ps => back e p B C D (plan B C D target ps)

def dispatch (D : ℝ) (w : Interval) (x d : ℝ) :=
  max w.lo (x - draw e s (upperFlow s D d))

variable {e s} {B C D target x d : ℝ} {w : Interval} {ss : List Period}

theorem back_dispatch (before : (back e s B C D w).contains x)
    (l : s.lo ≤ d) (h : d ≤ s.hi) :
    let y := dispatch e s D w x d
    Allowed e s C D x d y ∧ w.contains y := by
  simp only [back,Interval.contains,max_le_iff,le_min_iff] at before
  obtain ⟨⟨ok,order,rate,band,high,low⟩,⟨_,left⟩,⟨_,right⟩⟩ := before
  have mono := (draw_strict e s).monotone
  have lowAt : draw e s (lowerFlow s C d) ≤ draw e s (lowerFlow s C s.hi) :=
    mono (max_le_max le_rfl (sub_le_sub_right h _))
  have highAt : draw e s (upperFlow s D s.lo) ≤ draw e s (upperFlow s D d) :=
    mono (min_le_min le_rfl (sub_le_sub_right l _))
  have cross : draw e s (lowerFlow s C d) ≤ draw e s (upperFlow s D d) := by
    apply mono
    exact max_le (le_min rate (by linarith)) (le_min (by linarith) (by linarith))
  let y := dispatch e s D w x d
  have yL : w.lo ≤ y := le_max_left _ _
  have yH : y ≤ w.hi := max_le order (by linarith)
  have floor : y ≤ x - draw e s (lowerFlow s C d) :=
    max_le (by linarith) (sub_le_sub_left cross _)
  have ceil : x - draw e s (upperFlow s D d) ≤ y := le_max_right _ _
  change Allowed e s C D x d y ∧ w.contains y
  exact ⟨(allowed_iff _ _ _ _ _ _ _).mpr ⟨by linarith,by linarith⟩,ok,yL,yH⟩

theorem back_iff :
    (back e s B C D w).contains x ↔
    0 ≤ x ∧ x ≤ B ∧ ∀ d, s.lo ≤ d → d ≤ s.hi →
      ∃ y, Allowed e s C D x d y ∧ w.contains y := by
  constructor
  · intro h
    exact ⟨(le_max_left _ _).trans h.2.1,h.2.2.trans (min_le_left _ _),
      fun _ l u => ⟨_,back_dispatch h l u⟩⟩
  · rintro ⟨xmin,xmax,all⟩
    obtain ⟨a,pa,valid,al,ah⟩ := all s.lo le_rfl s.ordered
    obtain ⟨b,pb,_,bl,bh⟩ := all s.hi s.ordered le_rfl
    have ra := ((allowed_iff _ _ _ _ _ _ _).mp pa).2
    have rb := ((allowed_iff _ _ _ _ _ _ _).mp pb).1
    obtain ⟨u,h1,h2,h3,h4,_⟩ := pa
    obtain ⟨v,g1,g2,g3,g4,_⟩ := pb
    exact ⟨⟨valid,al.trans ah,h1.trans h2,h3.trans h4,by linarith,by linarith⟩,
      max_le xmin (by linarith),le_min xmax (by linarith)⟩

theorem plan_iff (e : Efficiency) (B C D target : ℝ) (ss : List Period) (x : ℝ) :
    (plan e B C D target ss).contains x ↔ Viable e B C D target ss x := by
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

theorem policy (before : Viable e B C D target (s::ss) x) (l : s.lo ≤ d) (h : d ≤ s.hi) :
    let y := dispatch e s D (plan e B C D target ss) x d
    let p := power e s (x-y);
    -C ≤ p ∧ p ≤ D ∧ s.floor ≤ d-p ∧ d-p ≤ s.cap ∧ x-y = draw e s p ∧
      Viable e B C D target ss y := by
  have initial := (plan_iff _ _ _ _ _ _ _).mpr before
  rw [plan] at initial
  obtain ⟨⟨u,a,b,f,c,eq⟩,next⟩ := back_dispatch initial l h
  dsimp only
  rw [eq,power_draw]
  exact ⟨a,b,f,c,rfl,(plan_iff _ _ _ _ _ _ _).mp next⟩

end
end Storage.Efficient

#print axioms Storage.Efficient.plan_iff
#print axioms Storage.Efficient.policy

