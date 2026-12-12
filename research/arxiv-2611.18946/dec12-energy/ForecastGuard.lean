import Efficiency

/-!
# Preserving the end charge when any upper forecast is exceeded

Plan with zero as the lower demand bound. Dispatch as if an unexpectedly
high load had hit the upper forecast. All equipment limits, the grid floor
and the final state are retained. Each slot's grid import exceeds its cap
by at most that slot's positive forecast error, even after earlier errors.
-/
namespace Storage.Efficient
noncomputable section

def ZeroLows (ss : List Period) := ∀ s ∈ ss, s.lo = 0

def Guarded (e : Efficiency) (B C D target : ℝ) : List Period → ℝ → Prop
  | [], x => 0 ≤ x ∧ x ≤ B ∧ x = target
  | s::ss, x => 0 ≤ x ∧ x ≤ B ∧ ∀ d : ℝ, 0 ≤ d →
    ∃ p, -C ≤ p ∧ p ≤ D ∧ s.floor ≤ d-p ∧ d-p ≤ s.cap + max 0 (d-s.hi) ∧
      Guarded e B C D target ss (x - draw e s p)

variable {e : Efficiency} {B C D target x d : ℝ} {s : Period} {ss : List Period}

/-- This applies to any controller satisfying the viability step at the
clipped observation, independently of the controller's secondary objective. -/
theorem guard_any {p : ℝ}
    (lo : -C ≤ p) (hi : p ≤ D)
    (floor : s.floor ≤ min d s.hi - p) (cap : min d s.hi - p ≤ s.cap)
    (next : Viable e B C D target ss (x-draw e s p)) :
    -C ≤ p ∧ p ≤ D ∧ s.floor ≤ d-p ∧ d-p ≤ s.cap + max 0 (d-s.hi) ∧
      Viable e B C D target ss (x-draw e s p) := by
  have loss : d - min d s.hi ≤ max 0 (d-s.hi) := by
    rw [min_def,max_def]
    split_ifs <;> linarith
  exact ⟨lo,hi,by linarith only [floor,min_le_left d s.hi],by linarith only [loss,cap],next⟩

theorem guard_policy (before : Viable e B C D target (s::ss) x)
    (zero : s.lo = 0) (nonneg : 0 ≤ d) :
    let y := dispatch e s D (plan e B C D target ss) x (min d s.hi)
    let p := power e s (x-y);
    -C ≤ p ∧ p ≤ D ∧ s.floor ≤ d-p ∧ d-p ≤ s.cap + max 0 (d-s.hi) ∧
      x-y = draw e s p ∧ Viable e B C D target ss y := by
  have ok := policy before (le_min (zero.trans_le nonneg) s.ordered) (min_le_right d s.hi)
  dsimp only at ok ⊢
  obtain ⟨a,b,c,f,g,h⟩ := ok
  refine ⟨a,b,?_,?_,g,h⟩
  · linarith only [c,min_le_left d s.hi]
  · have loss : d - min d s.hi ≤ max 0 (d-s.hi) := by
      rw [min_def,max_def]
      split_ifs <;> linarith
    linarith only [loss,f]

/-- Reduce avoidable discharge without changing the guarantee. A lower
grid bound of zero ensures that remaining at the same charge never puts
the battery above the next viable interval. -/
theorem spare_policy (before : Viable e B C D target (s::ss) x)
    (zero : s.lo = 0) (floor0 : s.floor = 0) (charging : 0 ≤ C) (nonneg : 0 ≤ d) :
    let y := dispatch e s D (plan e B C D target ss) x (min d s.hi)
    let p := min (power e s (x-y)) (max 0 (d-s.cap));
    -C ≤ p ∧ p ≤ D ∧ s.floor ≤ d-p ∧ d-p ≤ s.cap + max 0 (d-s.hi) ∧
      Viable e B C D target ss (x-draw e s p) := by
  let w := plan e B C D target ss
  let y := dispatch e s D w x (min d s.hi)
  let p := power e s (x-y)
  let q := min p (max 0 (d-s.cap))
  have base := guard_policy before zero nonneg
  change -C ≤ p ∧ p ≤ D ∧ s.floor ≤ d-p ∧ d-p ≤ s.cap + max 0 (d-s.hi) ∧
      x-y = draw e s p ∧ Viable e B C D target ss y at base
  obtain ⟨a,b,c,f,eq,tail⟩ := base
  have hq : q ≤ p := min_le_left _ _
  have budget : d-q ≤ s.cap + max 0 (d-s.hi) := by
    change d-min p (max 0 (d-s.cap)) ≤ _
    rw [min_def]
    split
    · exact f
    · linarith only [le_max_left 0 (d-s.hi),le_max_right 0 (d-s.cap)]
  have dz : draw e s 0 = 0 := by simp [draw]
  have vx := (plan_iff _ _ _ _ _ _ _).mpr before
  have xle : x ≤ w.hi := by
    have upper : x ≤ w.hi + draw e s (upperFlow s D s.lo) :=
      vx.2.2.trans (min_le_right _ _)
    have u : upperFlow s D s.lo ≤ 0 := by simp [upperFlow,zero,floor0]
    linarith only [upper,(draw_strict e s).monotone u,dz]
  have vy : w.contains y := (plan_iff _ _ _ _ _ _ _).mpr tail
  have left : w.lo ≤ x-draw e s q := by
    linarith only [vy.2.1,eq,(draw_strict e s).monotone hq]
  have right : x-draw e s q ≤ w.hi := by
    by_cases neg : p ≤ 0
    · have same : q = p := min_eq_left (neg.trans (le_max_left _ _))
      rw [same,←eq,sub_sub_cancel]
      exact vy.2.2
    · have pos : 0 ≤ q := le_min (lt_of_not_ge neg).le (le_max_left _ _)
      linarith only [(draw_strict e s).monotone pos,dz,xle]
  change -C ≤ q ∧ q ≤ D ∧ s.floor ≤ d-q ∧ d-q ≤ s.cap + max 0 (d-s.hi) ∧
    Viable e B C D target ss (x-draw e s q)
  exact ⟨le_min a ((neg_nonpos.mpr charging).trans (le_max_left _ _)),hq.trans b,
    c.trans (sub_le_sub_left hq _),budget,(plan_iff _ _ _ _ _ _ _).mp ⟨vy.1,left,right⟩⟩

theorem guarded_iff (zero : ZeroLows ss) :
    Guarded e B C D target ss x ↔ Viable e B C D target ss x := by
  induction ss generalizing x with
  | nil => rfl
  | cons s ss ih =>
    have z := zero s (by simp)
    have step : ∀ y, Guarded e B C D target ss y ↔ Viable e B C D target ss y :=
      fun _ => ih (fun t ht => zero t (by simp [ht]))
    constructor
    · intro ready
      rw [Guarded] at ready
      rw [Viable]
      refine ⟨ready.1,ready.2.1,fun d l h => ?_⟩
      obtain ⟨p,a,b,c,f,next⟩ := ready.2.2 d (z.symm.trans_le l)
      rw [max_eq_left (sub_nonpos.mpr h),add_zero] at f
      exact ⟨_,⟨p,a,b,c,f,by ring⟩,(step _).mp next⟩
    · intro v
      have only_now := v
      rw [Viable] at only_now
      rw [Guarded]
      refine ⟨only_now.1,only_now.2.1,fun d h => ?_⟩
      obtain ⟨a,b,c,f,eq,next⟩ := guard_policy v z h
      refine ⟨_,a,b,c,f,?_⟩
      rw [←eq,sub_sub_cancel]
      exact (step _).mpr next

end
end Storage.Efficient

#print axioms Storage.Efficient.guard_any
#print axioms Storage.Efficient.guard_policy
#print axioms Storage.Efficient.spare_policy
#print axioms Storage.Efficient.guarded_iff
