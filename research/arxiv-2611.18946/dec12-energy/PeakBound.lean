import Robust

/-!
# Certificates for the least robust import cap

For a proposed common cap P, a lower line a - j P is an energy requirement
over a contiguous part of the forecast. Each slot either consumes at least
its high demand minus P from storage or can recharge at most C. At a horizon
boundary use the terminal charge, otherwise zero is always a lower bound.
-/
namespace Storage.Robust
noncomputable section

def setCap (P : ℝ) (ss : List Slot) : List Slot :=
  ss.map fun s => {s with cap := P}

inductive Line (C target : ℝ) : List Slot → ℝ → ℕ → Prop
  | stop (ss) : Line C target ss 0 0
  | terminal : Line C target [] target 0
  | recharge {ss a j} (s : Slot) : Line C target ss a j → Line C target (s::ss) (a-C) j
  | demand {ss a j} (s : Slot) : Line C target ss a j →
      Line C target (s::ss) (a+s.hi) (j+1)

variable {B C D target x P a : ℝ} {ss : List Slot} {j : ℕ}

/-- Every candidate cap must satisfy every such linear cut. -/
theorem Line.bound (cut : Line C target ss a j)
    (ok : Viable B C D target (setCap P ss) x) :
    a - (j : ℝ)*P ≤ x := by
  induction cut generalizing x with
  | stop ss =>
    cases ss <;> simp only [setCap,List.map_nil,List.map_cons,Viable] at ok <;> simpa using ok.1
  | terminal =>
    simp only [setCap,List.map_nil,Viable] at ok
    simp [ok.2.2]
  | recharge s _ ih =>
    rw [setCap,List.map_cons,Viable] at ok
    obtain ⟨y,⟨rate,_,_,_⟩,tail⟩ := ok.2.2 s.hi s.ordered le_rfl
    linarith [ih tail]
  | demand s _ ih =>
    rw [setCap,List.map_cons,Viable] at ok
    obtain ⟨y,⟨_,_,_,limit⟩,tail⟩ := ok.2.2 s.hi s.ordered le_rfl
    change s.hi - (x-y) ≤ P at limit
    rw [Nat.cast_succ]
    linarith [ih tail]

/-- The upper reachable charge depends on the grid floor and discharge limit.
It is independent of the proposed grid cap. -/
theorem upper_independent (B C D target P : ℝ) (ss : List Slot) :
    (plan B C D target (setCap P ss)).hi = (plan B C D target ss).hi := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [setCap,List.map_cons,plan,back] at ih ⊢
    rw [ih]

theorem suffix_viable {pre tail : List Slot}
    (ok : Viable B C D target (setCap P (pre ++ tail)) x) :
    ∃ y, Viable B C D target (setCap P tail) y ∧ (pre=[] → y=x) := by
  induction pre generalizing x with
  | nil => exact ⟨x,ok,fun _ => rfl⟩
  | cons s pre ih =>
    rw [List.cons_append,setCap,List.map_cons,Viable] at ok
    obtain ⟨y,_,h⟩ := ok.2.2 s.hi s.ordered le_rfl
    obtain ⟨z,hz,_⟩ := ih h
    exact ⟨z,hz,by simp⟩

/-- At time zero the available energy is prescribed. Later, even a full
battery may have to leave room to meet the terminal target on a low-load path. -/
def ceiling (B C D target x : ℝ) (pre tail : List Slot) :=
  if pre.isEmpty then x else (plan B C D target tail).hi

inductive LowerBound (B C D target x : ℝ) (ss : List Slot) (candidate : ℝ) : Prop
  | zero : candidate = 0 → LowerBound B C D target x ss candidate
  | inverter (pre : List Slot) (s : Slot) (tail : List Slot) :
      ss = pre ++ s::tail → candidate = s.hi-D → LowerBound B C D target x ss candidate
  | energy (pre tail : List Slot) (a : ℝ) (j : ℕ) :
      ss = pre ++ tail → Line C target tail a j → 0 < j →
      (j : ℝ)*candidate = a - ceiling B C D target x pre tail →
      LowerBound B C D target x ss candidate

theorem LowerBound.sound {candidate : ℝ} (lower : LowerBound B C D target x ss candidate)
    (nonneg : 0 ≤ P) (ok : Viable B C D target (setCap P ss) x) : candidate ≤ P := by
  cases lower with
  | zero eq => exact eq.trans_le nonneg
  | inverter pre s tail eq val =>
    subst ss
    obtain ⟨y,h,_⟩ := suffix_viable (pre:=pre) (tail:=s::tail) ok
    rw [setCap,List.map_cons,Viable] at h
    obtain ⟨z,⟨_,rate,_,limit⟩,_⟩ := h.2.2 s.hi s.ordered le_rfl
    change s.hi - (y-z) ≤ P at limit
    linarith
  | energy pre tail a j eq line pos val =>
    subst ss
    obtain ⟨y,h,first⟩ := suffix_viable (pre:=pre) (tail:=tail) ok
    have low := line.bound h
    have top := ((plan_iff _ _ _ _ _ _).mpr h).2.2
    rw [upper_independent] at top
    have high : y ≤ ceiling B C D target x pre tail := by
      cases pre with
      | nil => exact (first rfl).le
      | cons => exact top
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < j by positivity)
    linarith only [val,low,high]

theorem minimum {candidate : ℝ} (base : 0 ≤ candidate)
    (lower : LowerBound B C D target x ss candidate)
    (upper : (plan B C D target (setCap candidate ss)).contains x) :
    IsLeast {P : ℝ | 0 ≤ P ∧ Viable B C D target (setCap P ss) x} candidate :=
  ⟨⟨base,(plan_iff _ _ _ _ _ _).mp upper⟩,fun _ h => lower.sound h.1 h.2⟩

end
end Storage.Robust
#print axioms Storage.Robust.minimum

