import Motion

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
