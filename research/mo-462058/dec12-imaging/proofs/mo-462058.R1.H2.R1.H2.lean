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

/-- f and g have the same number of occupied sites in each reflection orbit.
Every unpaired occupied site of f lies in the strict upper half. -/
structure Polar (f g : Image) : Prop where
  pairs : ∀ v, weight f v + weight f v.swap = weight g v + weight g v.swap
  sorted : ∀ v, Upper v → weight f v.swap ≤ weight f v

def diff (f g : Image) (v : Vertex) : ℤ := weight f v - weight g v
def mass (f g : Image) (m : ℕ) (v : Vertex) := first f m v - first g m v

def Anti (F : Vertex → ℤ) := ∀ v, F v.swap = -F v
def Positive (F : Vertex → ℤ) := ∀ v, Upper v → 0 ≤ F v

theorem Anti.diagonal {F : Vertex → ℤ} (h : Anti F) (n : ℕ) : F (n,n) = 0 := by
  have eq : F (n,n) = -F (n,n) := h (n,n)
  omega

theorem Anti.fan_anti {F : Vertex → ℤ} (h : Anti F) : Anti (fan F) := by
  intro v
  rw [fan_swap]
  simp only [h _]
  rcases v with ⟨x,y⟩
  rw [fan_eq,fan_eq]
  split_ifs <;> ring

theorem Anti.near {F : Vertex → ℤ} (h : Anti F) (p : Positive F)
    {v : Vertex} (top : Upper v) : ∀ w ∈ neighbors v, 0 ≤ F w := by
  intro w edge
  have bound := weak_upper top edge
  rcases lt_or_eq_of_le bound with lt|eq
  · exact p w lt
  · rcases w with ⟨x,y⟩
    change y=x at eq
    subst y
    exact (h.diagonal x).ge

theorem Anti.fan_positive {F : Vertex → ℤ} (h : Anti F) (p : Positive F) :
    Positive (fan F) := fun _ top => fan_nonneg (h.near p top)

theorem Anti.product {F G : Vertex → ℤ} (a : Anti F) (b : Anti G)
    (p : Positive F) (q : Positive G) (v : Vertex) : 0 ≤ F v * G v := by
  rcases lt_trichotomy v.2 v.1 with lt|eq|gt
  · exact mul_nonneg (p v lt) (q v lt)
  · rcases v with ⟨x,y⟩
    change y=x at eq
    subst y
    simp [a.diagonal]
  · have good := mul_nonneg (p v.swap gt) (q v.swap gt)
    rwa [a v,b v,neg_mul_neg] at good

theorem mass_step (f g : Image) (m : ℕ) (v : Vertex) :
    mass f g (m+1) v = fan (mass f g m) v + diff f g v * count (m+1) v := by
  unfold mass
  simp only [first_step,fan_sub,diff]
  ring

namespace Polar
variable (h : Polar f g)
include h

theorem turn : Polar f (mirror g) where
  pairs v := by simpa only [weight_mirror,Prod.swap_swap,add_comm] using h.pairs v
  sorted := h.sorted

theorem diff_anti : Anti (diff f g) := by
  intro v
  have eq := h.pairs v
  unfold diff
  omega

theorem diff_positive : Positive (diff f g) := by
  intro v top
  have eq := h.pairs v
  have sorted := h.sorted v top
  have cap : ∀ i j : Bool, i.toNat ≤ 1 ∧ 0 ≤ j.toNat := by decide
  unfold diff
  unfold weight at eq sorted ⊢
  have upper := (cap (g v) (f v)).1
  have binary : (f v).toNat = 0 ∨ (f v).toNat = 1 := by cases f v <;> decide
  omega

theorem mass_zero (v : Vertex) : mass f g 0 v = 0 := by
  by_cases eq : v=(0,0)
  · subst v
    have d := h.diff_anti.diagonal 0
    simpa [mass,first,walkSums,diff,weight] using d
  · simp [mass,first,walkSums,eq]

theorem mass_anti (m : ℕ) : Anti (mass f g m) := by
  induction m with
  | zero => intro v; simp [h.mass_zero]
  | succ m ih =>
    intro v
    rw [mass_step,mass_step,ih.fan_anti v,h.diff_anti v,count_swap]
    ring

theorem mass_positive (m : ℕ) : Positive (mass f g m) := by
  induction m with
  | zero => intro v _; simp [h.mass_zero]
  | succ m ih =>
    intro v top
    rw [mass_step]
    exact add_nonneg ((h.mass_anti m).fan_positive ih _ top)
      (mul_nonneg (h.diff_positive v top) (count_nonneg _ _))

theorem mass_spread : Spread Upper (mass f g) := by
  intro m u v top near gt
  rw [mass_step]
  exact add_pos_of_pos_of_nonneg (fan_pos ((h.mass_anti m).near (h.mass_positive m) top) near gt)
    (mul_nonneg (h.diff_positive v top) (count_nonneg _ _))

theorem source {u : Vertex} (top : Upper u) (d : 0 < diff f g u) :
    0 < mass f g (depth u) u := by
  obtain ⟨m,hm⟩ : ∃ m, depth u = m+1 := by
    unfold Upper at top
    unfold depth
    exact ⟨u.1+u.2-1,by omega⟩
  have count_gt := count_pos u
  rw [hm] at count_gt ⊢
  rw [mass_step]
  exact add_pos_of_nonneg_of_pos ((h.mass_anti m).fan_positive (h.mass_positive m) _ top)
    (mul_pos d count_gt)

end Polar
end OMA.S_mo_462058.Fold

namespace OMA.S_mo_462058.Fold
variable {f g : Image}

/-- Difference of second moments, summed over the reflected starting sites. -/
def contrast (f g : Image) (m : ℕ) (v : Vertex) :=
  (second f m v + second (mirror f) m v) - (second g m v + second (mirror g) m v)

namespace Polar

variable (h : Polar f g)
include h

/-- The part coming from the current pixel is a sum of two products of
antisymmetric functions. The diagonal is absorbing for these functions. -/
theorem contrast_step (m : ℕ) (v : Vertex) :
    contrast f g (m+1) v = fan (contrast f g m) v +
      2 * (diff f g v * mass f (mirror g) (m+1) v +
           diff f (mirror g) v * fan (mass f g m) v) := by
  have w : weight f v.swap = weight g v + weight g v.swap - weight f v := by
    have := h.pairs v
    omega
  have t : fan (first (mirror f) m) v =
      fan (first g m) v + fan (first (mirror g) m) v - fan (first f m) v := by
    have eq := (h.mass_anti m).fan_anti v
    rw [fan_swap] at eq
    unfold mass at eq
    simp only [first_swap,fan_sub] at eq
    omega
  unfold contrast mass
  simp only [second_step,first_step,diff,fan_sub,fan_add,weight_mirror]
  rw [w,t]
  ring

theorem contrast_zero (v : Vertex) : contrast f g 0 v = 0 := by
  have same : weight f (0,0) = weight g (0,0) := sub_eq_zero.mp (h.diff_anti.diagonal 0)
  by_cases eq : v=(0,0)
  · subst v
    unfold weight at same
    simp [contrast,second,walkSums,mirror,same]
  · simp [contrast,second,walkSums,eq]

theorem contribution (m : ℕ) (v : Vertex) :
    0 ≤ diff f (mirror g) v * fan (mass f g m) v :=
  h.turn.diff_anti.product (h.mass_anti m).fan_anti h.turn.diff_positive
    ((h.mass_anti m).fan_positive (h.mass_positive m)) v

theorem propagation (m : ℕ) (v : Vertex) :
    fan (contrast f g m) v ≤ contrast f g (m+1) v := by
  rw [h.contrast_step]
  exact le_add_of_nonneg_right (mul_nonneg (by decide) (add_nonneg
    (h.diff_anti.product (h.turn.mass_anti _) h.diff_positive (h.turn.mass_positive _) v)
    (h.contribution m v)))

theorem contrast_nonneg (m : ℕ) (v : Vertex) : 0 ≤ contrast f g m v := by
  induction m generalizing v with
  | zero => exact (h.contrast_zero v).ge
  | succ m ih => exact (fan_nonneg fun w _ => ih w).trans (h.propagation m v)

theorem contrast_spread : Spread (fun _ => True) (contrast f g) := by
  intro m u v _ near gt
  exact (fan_pos (fun z _ => h.contrast_nonneg m z) near gt).trans_le (h.propagation m v)

theorem strict {m : ℕ} {v : Vertex} (d : 0 < diff f g v)
    (q : 0 < mass f (mirror g) m v) : 0 < contrast f g m v := by
  cases m with
  | zero => rw [h.turn.mass_zero] at q; omega
  | succ m =>
    rw [h.contrast_step]
    exact add_pos_of_nonneg_of_pos (fan_nonneg (fun z _ => h.contrast_nonneg m z))
      (mul_pos (by decide) (add_pos_of_pos_of_nonneg (mul_pos d q) (h.contribution m v)))

set_option maxHeartbeats 1000000 in
theorem strict_corner {u v : Vertex} (up : Upper u) (vp : Upper v)
    (a : 0 < diff f (mirror g) u) (b : 0 < diff f g v) :
    0 < contrast f g (2*depth (joint u v)) (0,0) := by
  have top := joint_top up vp
  have rise : 0 < mass f (mirror g) (depth (joint u v)) (joint u v) :=
    up_to (x := u.1) (y := u.2) (a := max u.1 v.1) (b := max u.2 v.2)
      h.turn.mass_spread (h.turn.source up a) up top (le_max_left _ _) (le_max_left _ _)
  have reach : 0 < mass f (mirror g) (2*depth (joint u v) - depth v) v :=
    down_to (x := v.1) (y := v.2) (a := max u.1 v.1) (b := max u.2 v.2)
      h.turn.mass_spread rise vp top (le_max_right _ _) (le_max_right _ _)
  have endpt := to_corner h.contrast_spread (h.strict b reach)
  have size : depth v ≤ 2*depth (joint u v) := by
    simp only [depth,joint]
    omega
  rwa [Nat.sub_add_cancel size] at endpt

end Polar

theorem corner_identity (f g : Image) (m : ℕ) :
    contrast f g m (0,0) = 2 * (second f m (0,0) - second g m (0,0)) := by
  have eq (a : Image) : second (mirror a) m (0,0) = second a m (0,0) :=
    (second_swap a m (0,0)).symm
  unfold contrast
  rw [eq f,eq g]
  omega

end OMA.S_mo_462058.Fold

namespace OMA.S_mo_462058.Fold
variable {f g : Image} {r : ℕ}

/-- Half the longest walk required to synchronize the reflection choices. -/
def horizon (r : ℕ) := r + (r-1)/2
def OnBall (r : ℕ) (f g : Image) := ∀ u, depth u ≤ r → f u = g u

theorem joint_bound {u v : Vertex} (tu : Upper u) (tv : Upper v)
    (du : depth u ≤ r) (dv : depth v ≤ r) : depth (joint u v) ≤ horizon r := by
  unfold Upper at tu tv
  simp only [depth,joint,horizon] at *
  omega

theorem Polar.locate (h : Polar f g) (ne : ¬ OnBall r f g) :
    ∃ u, Upper u ∧ depth u ≤ r ∧ 0 < diff f g u := by
  unfold OnBall at ne
  push Not at ne
  obtain ⟨u,du,neq⟩ := ne
  have nz : diff f g u ≠ 0 := by
    unfold diff weight
    cases eq : f u <;> cases eg : g u <;> simp_all
  rcases lt_trichotomy u.2 u.1 with t|e|t
  · exact ⟨u,t,du,lt_of_le_of_ne (h.diff_positive u t) (Ne.symm nz)⟩
  · rcases u with ⟨x,y⟩
    change y=x at e
    subst y
    exact (nz (h.diff_anti.diagonal x)).elim
  · refine ⟨u.swap,t,by simpa [depth,add_comm] using du,?_⟩
    have pos := h.diff_positive u.swap t
    rw [h.diff_anti u] at pos ⊢
    omega

/-- If both global orientations fail inside the ball, one of the measured
second moments is strictly larger for the sorted image. -/
theorem Polar.separate (h : Polar f g) (a : ¬ OnBall r f g) (b : ¬ OnBall r f (mirror g)) :
    ∃ n ≤ horizon r,
      second g (2*n) (0,0) < second f (2*n) (0,0) := by
  obtain ⟨u,tu,du,hu⟩ := h.turn.locate b
  obtain ⟨v,tv,dv,hv⟩ := h.locate a
  refine ⟨depth (joint u v),joint_bound tu tv du dv,?_⟩
  have gt := h.strict_corner tu tv hu hv
  rw [corner_identity] at gt
  omega

theorem Polar.recover (h : Polar f g)
    (data : ∀ n ≤ horizon r,
      walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0)) :
    OnBall r f g ∨ OnBall r f (mirror g) := by
  by_contra! no
  obtain ⟨n,hn,gt⟩ := h.separate no.1 no.2
  unfold second at gt
  rw [data n hn] at gt
  exact lt_irrefl _ gt

theorem Polar.recover_all (h : Polar f g)
    (data : ∀ n, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0)) :
    f = g ∨ f = mirror g := by
  by_contra! no
  obtain ⟨u,hu⟩ := Function.ne_iff.mp no.1
  obtain ⟨v,hv⟩ := Function.ne_iff.mp no.2
  rcases h.recover (r := max (depth u) (depth v)) (fun n _ => data n) with a|b
  · exact hu (a u (le_max_left _ _))
  · exact hv (b v (le_max_right _ _))

end OMA.S_mo_462058.Fold

open OMA.S_mo_462058.Fold in
theorem OMA.solution : OMA.R_mo_462058_R1_H2_R1.H2 := by
  intro f g same sorted r obs
  have h : Polar f g := by
    constructor
    · intro v
      unfold weight
      exact_mod_cast same v
    · intro v top
      unfold weight
      exact_mod_cast sorted v top
  change OnBall r f g ∨ OnBall r f (mirror g)
  by_contra! no
  obtain ⟨n,hn,gt⟩ := h.separate no.1 no.2
  exact (ne_of_lt gt) (obs n hn).symm
