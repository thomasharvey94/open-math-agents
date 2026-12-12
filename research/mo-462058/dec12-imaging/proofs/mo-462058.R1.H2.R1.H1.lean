import OMAReductions.R_mo_462058_R1_H2_R1

-- Credit: @thomasharvey94

namespace OMA.S_mo_462058.Fold
abbrev Image := Vertex → Bool

def weight (f : Image) (v : Vertex) : ℤ := (f v).toNat
def mirror (f : Image) (v : Vertex) : Bool := f v.swap

@[simp] theorem mirror_mirror (f : Image) : mirror (mirror f) = f := rfl
@[simp] theorem weight_mirror (f : Image) (v : Vertex) :
    weight (mirror f) v = weight f v.swap := rfl

theorem weight_sq (f : Image) (v : Vertex) : weight f v ^ 2 = weight f v := by
  unfold weight
  cases f v <;> decide

def fan (F : Vertex → ℤ) (v : Vertex) :=
  (((neighbors v : List Vertex) : Multiset Vertex).map F).sum

theorem fan_eq (F : Vertex → ℤ) (x y : ℕ) :
    fan F (x,y) = F (x+1,y) + F (x,y+1) + (if x=0 then 0 else F (x-1,y)) +
      (if y=0 then 0 else F (x,y-1)) := by
  by_cases a : x=0 <;> by_cases b : y=0 <;> simp [fan,neighbors,a,b,add_assoc]

theorem fan_add (F G : Vertex → ℤ) (v : Vertex) :
    fan (fun w => F w + G w) v = fan F v + fan G v := by
  obtain ⟨x,y⟩ := v
  rw [fan_eq,fan_eq,fan_eq]
  split_ifs <;> ring

theorem fan_sub (F G : Vertex → ℤ) (v : Vertex) :
    fan (fun w => F w - G w) v = fan F v - fan G v := by
  obtain ⟨x,y⟩ := v
  rw [fan_eq,fan_eq,fan_eq]
  split_ifs <;> ring

theorem fan_swap (F : Vertex → ℤ) (v : Vertex) :
    fan F v.swap = fan (fun w => F w.swap) v := by
  obtain ⟨x,y⟩ := v
  simp only [Prod.swap_prod_mk,fan_eq]
  ring

def count (m : ℕ) (v : Vertex) : ℤ := (walkSums (fun _ => false) m v).card
def first (f : Image) (m : ℕ) (v : Vertex) : ℤ :=
  ((walkSums f m v).map (fun x : ℕ => (x : ℤ))).sum
def second (f : Image) (m : ℕ) (v : Vertex) : ℤ :=
  ((walkSums f m v).map (fun x : ℕ => (x : ℤ)^2)).sum

theorem card_eq (f : Image) (m : ℕ) (v : Vertex) :
    ((walkSums f m v).card : ℤ) = count m v := by
  unfold count
  suffices (walkSums f m v).card = (walkSums (fun _ => false) m v).card by rw [this]
  induction m generalizing v with
  | zero => by_cases h : v = (0,0) <;> simp [walkSums,h]
  | succ m ih => simp only [walkSums,Multiset.card_map,Multiset.card_bind,Function.comp_apply,ih]

private theorem map_shift (c : ℕ) (s : Multiset ℕ) :
    (s.map (fun x => ((c+x : ℕ) : ℤ))).sum =
      (s.map (fun x : ℕ => (x : ℤ))).sum + c * (s.card : ℤ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,ih]
    push_cast
    ring

private theorem square_shift (c : ℕ) (s : Multiset ℕ) :
    (s.map (fun x => ((c+x : ℕ) : ℤ)^2)).sum =
      (s.map (fun x : ℕ => (x : ℤ)^2)).sum +
        2*c*(s.map (fun x : ℕ => (x : ℤ))).sum + (c : ℤ)^2 * s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,ih]
    push_cast
    ring

theorem count_step (m : ℕ) (v : Vertex) : count (m+1) v = fan (count m) v := by
  rcases v with ⟨x,y⟩
  rw [fan_eq]
  change ((walkSums _ (m+1) _).card : ℤ) = _
  rw [walkSums,Multiset.card_map,Multiset.card_bind]
  by_cases a : x=0 <;> by_cases b : y=0 <;> simp [count,neighbors,a,b,add_assoc]

theorem first_step (f : Image) (m : ℕ) (v : Vertex) :
    first f (m+1) v = fan (first f m) v + weight f v * count (m+1) v := by
  unfold first
  rw [walkSums,Multiset.map_map]
  simp only [Function.comp_def,map_shift]
  rw [Multiset.map_bind,Multiset.sum_bind]
  have card := card_eq f (m+1) v
  rw [walkSums,Multiset.card_map] at card
  rw [card]
  rfl

theorem second_step (f : Image) (m : ℕ) (v : Vertex) :
    second f (m+1) v = fan (second f m) v + 2*weight f v*fan (first f m) v +
      weight f v ^ 2 * count (m+1) v := by
  unfold second
  rw [walkSums,Multiset.map_map]
  simp only [Function.comp_def,square_shift]
  rw [Multiset.map_bind,Multiset.sum_bind,Multiset.map_bind,Multiset.sum_bind]
  have card := card_eq f (m+1) v
  rw [walkSums,Multiset.card_map] at card
  rw [card]
  rfl

theorem count_swap (m : ℕ) (v : Vertex) : count m v.swap = count m v := by
  induction m generalizing v with
  | zero =>
    obtain ⟨x,y⟩ := v
    simp [count,walkSums,and_comm]
  | succ m ih => simp only [count_step,fan_swap,ih]

theorem first_swap (f : Image) (m : ℕ) (v : Vertex) :
    first f m v.swap = first (mirror f) m v := by
  induction m generalizing v with
  | zero =>
    obtain ⟨x,y⟩ := v
    simp [first,walkSums,mirror,and_comm]
  | succ m ih => simp only [first_step,fan_swap,ih,weight_mirror,count_swap]

theorem second_swap (f : Image) (m : ℕ) (v : Vertex) :
    second f m v.swap = second (mirror f) m v := by
  induction m generalizing v with
  | zero =>
    obtain ⟨x,y⟩ := v
    simp [second,walkSums,mirror,and_comm]
  | succ m ih => simp only [second_step,fan_swap,ih,first_swap,weight_mirror,count_swap]

end OMA.S_mo_462058.Fold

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

namespace OMA.S_mo_462058.Fold
variable {f g : Image}

def profile (f : Image) (v : Vertex) := weight f v + weight f v.swap

def gain (f g : Image) (m : ℕ) (v : Vertex) :=
  (first g m v + first (mirror g) m v) - (first f m v + first (mirror f) m v)

theorem gain_step (f g : Image) (m : ℕ) (v : Vertex) :
    gain f g (m+1) v = fan (gain f g m) v + (profile g v - profile f v) * count (m+1) v := by
  unfold gain
  simp only [first_step,profile,fan_add,fan_sub,weight_mirror]
  ring

theorem gain_zero (f g : Image) :
    gain f g 0 (0,0) = profile g (0,0) - profile f (0,0) := by
  simp [gain,first,walkSums,profile,weight,mirror]

theorem gain_corner (f g : Image) (m : ℕ) :
    gain f g m (0,0) = 2 * (first g m (0,0) - first f m (0,0)) := by
  have eq (a : Image) : first (mirror a) m (0,0) = first a m (0,0) :=
    (first_swap a m (0,0)).symm
  unfold gain
  rw [eq f,eq g]
  omega

variable (le : ∀ v, profile f v ≤ profile g v)
include le

theorem gain_nonneg (m : ℕ) (v : Vertex) : 0 ≤ gain f g m v := by
  induction m generalizing v with
  | zero =>
    by_cases hv : v = (0,0)
    · subst v
      rw [gain_zero]
      exact sub_nonneg.mpr (le _)
    · simp [gain,first,walkSums,hv]
  | succ m ih =>
    rw [gain_step]
    exact add_nonneg (fan_nonneg (fun w _ => ih w))
      (mul_nonneg (sub_nonneg.mpr (le v)) (count_nonneg _ _))

theorem gain_spread : Spread (fun _ => True) (gain f g) := by
  intro m u v _ edge gt
  rw [gain_step]
  exact add_pos_of_pos_of_nonneg (fan_pos (fun w _ => gain_nonneg le m w) edge gt)
    (mul_nonneg (sub_nonneg.mpr (le v)) (count_nonneg _ _))

set_option maxHeartbeats 1000000 in
theorem strict_gain {v : Vertex} (lt : profile f v < profile g v) :
    first f (2*depth v) (0,0) < first g (2*depth v) (0,0) := by
  have here : 0 < gain f g (depth v) v := by
    have pos := count_pos v
    cases eq : depth v with
    | zero =>
      have e : v = (0,0) := Prod.ext (by unfold depth at eq; dsimp; omega)
        (by unfold depth at eq; dsimp; omega)
      subst v
      rw [gain_zero]
      exact sub_pos.mpr lt
    | succ m =>
      rw [eq] at pos
      rw [gain_step]
      exact add_pos_of_nonneg_of_pos (fan_nonneg (fun w _ => gain_nonneg le m w))
        (mul_pos (sub_pos.mpr lt) pos)
  have gt := to_corner (gain_spread le) here
  rw [← two_mul,gain_corner] at gt
  omega

end OMA.S_mo_462058.Fold

open OMA.S_mo_462058.Fold in
theorem OMA.solution : OMA.R_mo_462058_R1_H2_R1.H1 := by
  intro f g order obs v
  have le : ∀ u, profile f u ≤ profile g u := by
    intro u
    unfold profile weight
    exact_mod_cast order u
  have equal : profile f v = profile g v := by
    by_contra ne
    have gt := strict_gain le (lt_of_le_of_ne (le v) ne)
    exact (ne_of_lt gt) (obs (depth v))
  unfold profile weight at equal
  exact_mod_cast equal
