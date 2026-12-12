import Efficiency

/-! Minimum movement for robust storage control, path by path. Each step chooses
the nearest reachable charge that keeps every allowed continuation feasible. -/
namespace Storage.Efficient
noncomputable section

def near (L U a b x : ℝ) := max (max L (x-b)) (min x (min U (x-a)))

theorem near_ok {L U a b x y : ℝ}
    (w : L ≤ y) (v : y ≤ U) (l : a ≤ x-y) (u : x-y ≤ b) :
    let r := near L U a b x
    L ≤ r ∧ r ≤ U ∧ a ≤ x-r ∧ x-r ≤ b := by
  let low := max L (x-b)
  let high := min U (x-a)
  have le : low ≤ high := by
    exact (max_le w (by linarith : x-b ≤ y)).trans (le_min v (by linarith))
  have above : low ≤ near L U a b x := le_max_left _ _
  have below : near L U a b x ≤ high := max_le le (min_le_right _ _)
  obtain ⟨h1,h2⟩ := max_le_iff.mp above
  obtain ⟨h3,h4⟩ := le_min_iff.mp below
  exact ⟨h1,h3,by linarith,by linarith⟩

/-- The extra motion plus the distance left to a competitor can be charged
to the old distance and the competitor's own motion. -/
theorem one_step {L U a b z w : ℝ} (x : ℝ)
    (wl : L ≤ w) (wh : w ≤ U) (l : a ≤ z-w) (u : z-w ≤ b) :
    let y := near L U a b x
    |x-y| + |y-w| ≤ |x-z| + |z-w| := by
  let y := near L U a b x
  have hx := le_abs_self (x-z)
  have hnx := neg_le_abs (x-z)
  have hz := le_abs_self (z-w)
  have hnz := neg_le_abs (z-w)
  change |x-y| + |y-w| ≤ _
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have bnd : y ≤ max w (max (x-b) x) := by
      exact max_le (max_le (wl.trans (le_max_left _ _))
        ((le_max_left _ _).trans (le_max_right _ _)))
        ((min_le_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    rw [add_comm _ |y-w|, ← le_sub_iff_add_le]
    apply abs_le.mpr
    rcases le_max_iff.mp bnd with e|e
    · constructor <;> linarith
    rcases le_max_iff.mp e with e|e <;> constructor <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have bnd : min x (min w (x-a)) ≤ y := by
      exact (min_le_min le_rfl (min_le_min wh le_rfl)).trans (le_max_right _ _)
    rw [add_comm _ |y-w|, ← le_sub_iff_add_le]
    apply abs_le.mpr
    rcases min_le_iff.mp bnd with e|e
    · constructor <;> linarith
    rcases min_le_iff.mp e with e|e <;> constructor <;> linarith

variable (e : Efficiency) (B C D target : ℝ)

def gentle (s : Period) (ss : List Period) (x d : ℝ) :=
  let p := plan e B C D target ss
  near p.lo p.hi (draw e s (lowerFlow s C d)) (draw e s (upperFlow s D d)) x

def variation : List Period → List ℝ → ℝ → ℝ
  | s::ss, d::ds, x =>
    let y := gentle e B C D target s ss x d
    |x-y| + variation ss ds y
  | _, _, _ => 0

/-- A trajectory whose successive states keep every remaining continuation
viable. The last argument is total absolute movement in stored energy. -/
inductive Route : List Period → List ℝ → ℝ → ℝ → Prop
  | nil (x : ℝ) (ok : Viable e B C D target [] x) : Route [] [] x 0
  | step {s : Period} {ss : List Period} {d : ℝ} {ds : List ℝ} {x y c : ℝ}
      (lo : s.lo ≤ d) (hi : d ≤ s.hi)
      (start : Viable e B C D target (s::ss) x)
      (move : Allowed e s C D x d y) (tail : Route ss ds y c) :
      Route (s::ss) (d::ds) x (|x-y|+c)

variable {e B C D target} {ss : List Period} {ds : List ℝ} {x z c : ℝ}

theorem Route.ready (r : Route e B C D target ss ds z c) : Viable e B C D target ss z := by
  cases r with
  | nil _ ok => exact ok
  | step _ _ ok _ _ => exact ok

theorem step_allowed {s : Period} {d : ℝ}
    (ok : Viable e B C D target (s::ss) x) (lo : s.lo ≤ d) (hi : d ≤ s.hi) :
    let y := gentle e B C D target s ss x d
    Allowed e s C D x d y ∧ Viable e B C D target ss y := by
  rw [Viable] at ok
  obtain ⟨r,allow,good⟩ := ok.2.2 d lo hi
  obtain ⟨valid,w,v⟩ := (plan_iff _ _ _ _ _ _ _).mpr good
  obtain ⟨l,u⟩ := (allowed_iff _ _ _ _ _ _ _).mp allow
  obtain ⟨h1,h2,h3,h4⟩ := near_ok w v l u
  exact ⟨(allowed_iff _ _ _ _ _ _ _).mpr ⟨h3,h4⟩,
    (plan_iff _ _ _ _ _ _ _).mp ⟨valid,h1,h2⟩⟩

theorem dominates (other : Route e B C D target ss ds z c)
    (ok : Viable e B C D target ss x) :
    Route e B C D target ss ds x (variation e B C D target ss ds x) ∧
    variation e B C D target ss ds x ≤ |x-z| + c := by
  induction other generalizing x with
  | nil => exact ⟨.nil x ok,by simp [variation]⟩
  | @step s ss d ds z w c lo hi _ move tail ih =>
    obtain ⟨allowed,next⟩ := step_allowed ok lo hi
    obtain ⟨route,h⟩ := ih next
    obtain ⟨_,wl,wh⟩ := (plan_iff _ _ _ _ _ _ _).mpr tail.ready
    obtain ⟨a,b⟩ := (allowed_iff _ _ _ _ _ _ _).mp move
    have localCost := one_step x wl wh a b
    rw [variation]
    refine ⟨.step lo hi ok allowed route,?_⟩
    dsimp only [gentle] at h localCost ⊢
    linarith

theorem cheapest_motion (other : Route e B C D target ss ds x c) :
    Route e B C D target ss ds x (variation e B C D target ss ds x) ∧
    variation e B C D target ss ds x ≤ c := by
  simpa using dominates other other.ready

end
end Storage.Efficient
#print axioms Storage.Efficient.step_allowed
#print axioms Storage.Efficient.cheapest_motion
