import Efficiency

/-! Exact lower bounds for robust peak minimization with losses and variable durations. -/
namespace Storage.Efficient
noncomputable section

def setCap (P : ℝ) (ss : List Period) : List Period :=
  ss.map fun s => {s with cap := P}

theorem draw_supports (e : Efficiency) (s : Period) (p : ℝ) :
    p * (s.hours * e.charge) ≤ draw e s p ∧
    p * (s.hours / e.discharge) ≤ draw e s p := by
  have width : s.hours * e.charge ≤ s.hours / e.discharge := by
    apply (le_div_iff₀ e.discharge_pos).mpr
    calc
      _ ≤ s.hours * e.charge := mul_le_of_le_one_right
        (mul_pos s.positive e.charge_pos).le e.discharge_le
      _ ≤ _ := mul_le_of_le_one_right s.positive.le e.charge_le
  unfold draw
  split
  next h => exact ⟨le_rfl,mul_le_mul_of_nonpos_left width h⟩
  next h => exact ⟨mul_le_mul_of_nonneg_left width (lt_of_not_ge h).le,le_rfl⟩

/-- A valid affine lower bound a - j P on energy needed at a boundary.
Either efficiency branch supplies a global lower bound, even when the
actual command has the other sign. -/
inductive Line (e : Efficiency) (C target : ℝ) : List Period → ℝ → ℝ → Prop
  | stop (ss) : Line e C target ss 0 0
  | terminal : Line e C target [] target 0
  | recharge {ss a j} (s : Period) : Line e C target ss a j →
      Line e C target (s::ss) (a - C*(s.hours*e.charge)) j
  | charging {ss a j} (s : Period) : Line e C target ss a j →
      Line e C target (s::ss) (a + s.hi*(s.hours*e.charge)) (j+s.hours*e.charge)
  | delivering {ss a j} (s : Period) : Line e C target ss a j →
      Line e C target (s::ss) (a + s.hi*(s.hours/e.discharge)) (j+s.hours/e.discharge)

variable {e : Efficiency} {B C D target x P a j : ℝ} {ss : List Period}

theorem Line.bound (cut : Line e C target ss a j)
    (ok : Viable e B C D target (setCap P ss) x) : a - j*P ≤ x := by
  induction cut generalizing x with
  | stop ss =>
    cases ss <;> simp only [setCap,List.map_nil,List.map_cons,Viable] at ok <;> simpa using ok.1
  | terminal =>
    simp only [setCap,List.map_nil,Viable] at ok
    simp [ok.2.2]
  | recharge s _ ih =>
    rw [setCap,List.map_cons,Viable] at ok
    obtain ⟨y,⟨p,rate,_,_,_,eq⟩,tail⟩ := ok.2.2 s.hi s.ordered le_rfl
    change x-y = draw e s p at eq
    have h := mul_le_mul_of_nonneg_right rate (mul_pos s.positive e.charge_pos).le
    linarith only [eq,h,(draw_supports e s p).1,ih tail]
  | charging s _ ih =>
    rw [setCap,List.map_cons,Viable] at ok
    obtain ⟨y,⟨p,_,_,_,limit,eq⟩,tail⟩ := ok.2.2 s.hi s.ordered le_rfl
    change x-y = draw e s p at eq
    change s.hi-p ≤ P at limit
    have h := mul_le_mul_of_nonneg_right limit (mul_pos s.positive e.charge_pos).le
    linarith only [eq,h,(draw_supports e s p).1,ih tail]
  | delivering s _ ih =>
    rw [setCap,List.map_cons,Viable] at ok
    obtain ⟨y,⟨p,_,_,_,limit,eq⟩,tail⟩ := ok.2.2 s.hi s.ordered le_rfl
    change x-y = draw e s p at eq
    change s.hi-p ≤ P at limit
    have h := mul_le_mul_of_nonneg_right limit (div_pos s.positive e.discharge_pos).le
    linarith only [eq,h,(draw_supports e s p).2,ih tail]

theorem upper_independent (e : Efficiency) (B C D target P : ℝ) (ss : List Period) :
    (plan e B C D target (setCap P ss)).hi = (plan e B C D target ss).hi := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [setCap,List.map_cons,plan,back] at ih ⊢
    rw [ih]
    rfl

theorem suffix_viable {pre tail : List Period}
    (ok : Viable e B C D target (setCap P (pre ++ tail)) x) :
    ∃ y, Viable e B C D target (setCap P tail) y ∧ (pre=[] → y=x) := by
  induction pre generalizing x with
  | nil => exact ⟨x,ok,fun _ => rfl⟩
  | cons s pre ih =>
    rw [List.cons_append,setCap,List.map_cons,Viable] at ok
    obtain ⟨y,_,h⟩ := ok.2.2 s.hi s.ordered le_rfl
    obtain ⟨z,hz,_⟩ := ih h
    exact ⟨z,hz,by simp⟩

def ceiling (e : Efficiency) (B C D target x : ℝ) (pre tail : List Period) :=
  if pre.isEmpty then x else (plan e B C D target tail).hi

inductive LowerBound (e : Efficiency) (B C D target x : ℝ) (ss : List Period) (candidate : ℝ) : Prop
  | zero : candidate = 0 → LowerBound e B C D target x ss candidate
  | inverter (pre : List Period) (s : Period) (tail : List Period) :
      ss = pre ++ s::tail → candidate = s.hi-D → LowerBound e B C D target x ss candidate
  | energy (pre tail : List Period) (a j : ℝ) :
      ss = pre ++ tail → Line e C target tail a j → 0 < j →
      j*candidate = a - ceiling e B C D target x pre tail →
      LowerBound e B C D target x ss candidate

theorem LowerBound.sound {candidate : ℝ} (lower : LowerBound e B C D target x ss candidate)
    (nonneg : 0 ≤ P) (ok : Viable e B C D target (setCap P ss) x) : candidate ≤ P := by
  cases lower with
  | zero eq => exact eq.trans_le nonneg
  | inverter pre s tail eq val =>
    subst ss
    obtain ⟨y,h,_⟩ := suffix_viable (pre:=pre) (tail:=s::tail) ok
    rw [setCap,List.map_cons,Viable] at h
    obtain ⟨z,⟨p,_,rate,_,limit,_⟩,_⟩ := h.2.2 s.hi s.ordered le_rfl
    change s.hi - p ≤ P at limit
    linarith
  | energy pre tail a j eq line pos val =>
    subst ss
    obtain ⟨y,h,first⟩ := suffix_viable (pre:=pre) (tail:=tail) ok
    have low := line.bound h
    have top := ((plan_iff _ _ _ _ _ _ _).mpr h).2.2
    rw [upper_independent] at top
    have high : y ≤ ceiling e B C D target x pre tail := by
      cases pre with
      | nil => exact (first rfl).le
      | cons => exact top
    apply le_of_mul_le_mul_left _ pos
    linarith only [val,low,high]

theorem minimum {candidate : ℝ} (base : 0 ≤ candidate)
    (lower : LowerBound e B C D target x ss candidate)
    (upper : (plan e B C D target (setCap candidate ss)).contains x) :
    IsLeast {P : ℝ | 0 ≤ P ∧ Viable e B C D target (setCap P ss) x} candidate :=
  ⟨⟨base,(plan_iff _ _ _ _ _ _ _).mp upper⟩,fun _ h => lower.sound h.1 h.2⟩

end
end Storage.Efficient
#print axioms Storage.Efficient.minimum

