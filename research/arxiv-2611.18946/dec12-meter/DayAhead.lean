import Gentle

/-! All power commands are chosen before any demand is known. The same vector
of setpoints must satisfy every in-band load, including the grid floor. -/
namespace Storage.Efficient
noncomputable section

def FixedPlan (e : Efficiency) (B C D target : ℝ) : List Period → ℝ → Prop
  | [],x => 0 ≤ x ∧ x ≤ B ∧ x = target
  | s::ss,x => 0 ≤ x ∧ x ≤ B ∧ ∃ p : ℝ, -C ≤ p ∧ p ≤ D ∧
    (∀ d : ℝ, s.lo ≤ d → d ≤ s.hi → s.floor ≤ d-p ∧ d-p ≤ s.cap) ∧
    FixedPlan e B C D target ss (x-draw e s p)

/-- Test only the upper endpoint, raising its grid floor by the band width. -/
def locked (s : Period) : Period :=
  ⟨⟨s.hi,s.hi,le_rfl,s.floor + (s.hi-s.lo),s.cap⟩,s.hours,s.positive⟩

theorem fixed_iff (e : Efficiency) (B C D target : ℝ) (ss : List Period) (x : ℝ) :
    FixedPlan e B C D target ss x ↔ Viable e B C D target (ss.map locked) x := by
  induction ss generalizing x with
  | nil => simp [FixedPlan,Viable]
  | cons s ss ih =>
    rw [FixedPlan,List.map_cons,Viable]
    constructor
    · rintro ⟨a,b,p,l,h,band,tail⟩
      refine ⟨a,b,?_⟩
      intro d dl dh
      have eq : d = s.hi := le_antisymm dh dl
      subst d
      have floor := (band _ le_rfl s.ordered).1
      have cap := (band _ s.ordered le_rfl).2
      refine ⟨x-draw e s p,⟨p,l,h,?_,cap,?_⟩,(ih _).mp tail⟩
      · change s.floor + (s.hi-s.lo) ≤ s.hi-p
        linarith
      · change x - (x - draw e s p) = draw e s p
        ring
    · rintro ⟨a,b,k⟩
      obtain ⟨y,⟨p,l,h,fl,cp,mv⟩,tail⟩ := k s.hi le_rfl le_rfl
      change s.floor + (s.hi-s.lo) ≤ s.hi - p at fl
      change s.hi - p ≤ s.cap at cp
      change x-y = draw e s p at mv
      refine ⟨a,b,p,l,h,?_,(ih _).mpr ?_⟩
      · intro d dl dh
        constructor <;> linarith
      · rw [show x - draw e s p = y by linarith]
        exact tail

theorem fixed_test (e : Efficiency) (B C D target : ℝ) (ss : List Period) (x : ℝ) :
    FixedPlan e B C D target ss x ↔ (plan e B C D target (ss.map locked)).contains x :=
  (fixed_iff _ _ _ _ _ _ _).trans (plan_iff _ _ _ _ _ _ _).symm

/-- Every out-of-band error affects only the corresponding grid bound. -/
theorem excess (s : Period) (p d : ℝ)
    (ok : ∀ v : ℝ, s.lo ≤ v → v ≤ s.hi → s.floor ≤ v-p ∧ v-p ≤ s.cap) :
    s.floor - max 0 (s.lo-d) ≤ d-p ∧ d-p ≤ s.cap + max 0 (d-s.hi) := by
  have a := (ok _ le_rfl s.ordered).1
  have b := (ok _ s.ordered le_rfl).2
  constructor
  · linarith [le_max_right (0:ℝ) (s.lo-d)]
  · linarith [le_max_right (0:ℝ) (d-s.hi)]

end
end Storage.Efficient
#print axioms Storage.Efficient.fixed_test
#print axioms Storage.Efficient.excess
