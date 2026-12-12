import Moments

namespace OMA.S_mo_462058.Fold

abbrev Upper (v : Vertex) := v.2 < v.1
abbrev depth (v : Vertex) := v.1 + v.2

theorem east (x y : ℕ) : (x+1,y) ∈ neighbors (x,y) := by simp [neighbors]
theorem north (x y : ℕ) : (x,y+1) ∈ neighbors (x,y) := by simp [neighbors]
theorem west (x y : ℕ) : (x,y) ∈ neighbors (x+1,y) := by simp [neighbors]
theorem south (x y : ℕ) : (x,y) ∈ neighbors (x,y+1) := by simp [neighbors]

theorem weak_upper {v w : Vertex} (top : Upper v) (near : w ∈ neighbors v) :
    w.2 ≤ w.1 := by
  rcases v with ⟨x,y⟩
  rcases w with ⟨a,b⟩
  change y < x at top
  change b ≤ a
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [neighbors,hx,hy] at near <;> omega

theorem fan_nonneg {F : Vertex → ℤ} {v : Vertex}
    (h : ∀ w ∈ neighbors v, 0 ≤ F w) : 0 ≤ fan F v := by
  have cmp : (((neighbors v : List Vertex) : Multiset Vertex).map (fun _ => (0 : ℤ))).sum ≤
      fan F v := by
    apply Multiset.sum_map_le_sum_map
    exact fun w hw => h w (Multiset.mem_coe.mp hw)
  simpa using cmp

theorem fan_pos {F : Vertex → ℤ} {v w : Vertex}
    (h : ∀ z ∈ neighbors v, 0 ≤ F z) (near : w ∈ neighbors v) (gt : 0 < F w) :
    0 < fan F v := by
  have cmp : (((neighbors v : List Vertex) : Multiset Vertex).map (fun _ => (0 : ℤ))).sum <
      fan F v := by
    apply Multiset.sum_lt_sum
    · exact fun z hz => h z (Multiset.mem_coe.mp hz)
    · exact ⟨w,Multiset.mem_coe.mpr near,gt⟩
  simpa using cmp

theorem count_nonneg (m : ℕ) (v : Vertex) : 0 ≤ count m v := by
  unfold count
  positivity

theorem count_pos (v : Vertex) : 0 < count (depth v) v := by
  obtain ⟨x,y⟩ := v
  induction x with
  | zero =>
    induction y with
    | zero => simp [count,walkSums]
    | succ y ih =>
      rw [show depth (0,y+1) = depth (0,y) + 1 by rfl,count_step]
      exact fan_pos (fun w _ => count_nonneg _ w) (south 0 y) ih
  | succ x ih =>
    rw [show depth (x+1,y) = depth (x,y) + 1 by simp [depth,Nat.succ_add],count_step]
    exact fan_pos (fun w _ => count_nonneg _ w) (west x y) ih

/-- Positivity propagating at each step throughout a region. -/
def Spread (region : Vertex → Prop) (F : ℕ → Vertex → ℤ) :=
  ∀ {m : ℕ} {u v : Vertex}, region v → u ∈ neighbors v → 0 < F m u → 0 < F (m+1) v

theorem to_corner {F : ℕ → Vertex → ℤ} (step : Spread (fun _ => True) F)
    {m : ℕ} {u : Vertex} (start : 0 < F m u) :
    0 < F (m + depth u) (0,0) := by
  obtain ⟨x,y⟩ := u
  induction x generalizing m with
  | zero =>
    induction y generalizing m with
    | zero => exact start
    | succ y ih =>
      rw [show m + depth (0,y+1) = m + 1 + depth (0,y) by simp [depth]; omega]
      exact ih (step trivial (north 0 y) start)
  | succ x ih =>
    rw [show m + depth (x+1,y) = m + 1 + depth (x,y) by simp [depth]; omega]
    exact ih (step trivial (east x y) start)

def joint (u v : Vertex) : Vertex := (max u.1 v.1,max u.2 v.2)

theorem joint_top {u v : Vertex} (a : Upper u) (b : Upper v) :
    Upper (joint u v) := by
  unfold Upper at *
  unfold joint
  simp only
  omega

/-- Reach a coordinatewise larger site by going east, then north, staying
strictly above the diagonal. -/
theorem up_to {F : ℕ → Vertex → ℤ} (step : Spread Upper F)
    {x y a b : ℕ} (start : 0 < F (x+y) (x,y)) (xy : y < x) (ab : b < a)
    (h : x ≤ a) (k : y ≤ b) : 0 < F (a+b) (a,b) := by
  have eastward : 0 < F (a+y) (a,y) := by
    clear ab
    induction a, h using Nat.le_induction with
    | base => exact start
    | succ a ha ih =>
      rw [Nat.succ_add]
      exact step (show y < a+1 by omega) (west a y) ih
  induction b, k using Nat.le_induction with
  | base => exact eastward
  | succ b hb ih =>
    exact step (show b+1 < a from ab) (south a b) (ih (by omega))

/-- Travel from a larger site down to a target in the same open half. -/
theorem down_to {F : ℕ → Vertex → ℤ} (step : Spread Upper F)
    {x y a b : ℕ} (start : 0 < F (a+b) (a,b)) (xy : y < x) (ab : b < a)
    (h : x ≤ a) (k : y ≤ b) : 0 < F (2*(a+b)-(x+y)) (x,y) := by
  have southward : 0 < F (a+b+(b-y)) (a,y) := by
    suffices ∀ d ≤ b-y, 0 < F (a+b+d) (a,b-d) by
      simpa [show b-(b-y)=y by omega] using this (b-y) (by omega)
    intro d
    induction d with
    | zero =>
      intro _
      simpa using start
    | succ d ih =>
      intro hy
      have last := ih (by omega)
      rw [show b-d = b-(d+1)+1 by omega] at last
      exact step (show b-(d+1) < a by omega) (north _ _) last
  suffices ∀ d ≤ a-x, 0 < F (a+b+(b-y)+d) (a-d,y) by
    have last := this (a-x) le_rfl
    rwa [show a-(a-x)=x by omega,show a+b+(b-y)+(a-x)=2*(a+b)-(x+y) by omega] at last
  intro d
  induction d with
  | zero => intro _; simpa using southward
  | succ d ih =>
    intro hd
    have last := ih (by omega)
    rw [show a-d = a-(d+1)+1 by omega] at last
    exact step (show y < a-(d+1) by omega) (east _ _) last

end OMA.S_mo_462058.Fold
