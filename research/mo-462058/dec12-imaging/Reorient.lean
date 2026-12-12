import Contrast
import Pascal

/-! Reorient each orbit of a pair of images together to obtain a polarized pair.
The signed orientation differences become their absolute values. -/

namespace OMA.S_mo_462058.Fold

def Same (f g : Image) :=
  ∀ v, weight f v + weight f v.swap = weight g v + weight g v.swap

def orient (f g : Image) (v : Vertex) : Bool :=
  if (Upper v ∧ f v = false ∧ f v.swap = true) ∨
     (Upper v.swap ∧ f v.swap = false ∧ f v = true) then g v.swap else g v

theorem orient_swap (f g : Image) : orient f (mirror g) = mirror (orient f g) := by
  funext v
  simp only [orient,mirror,Prod.swap_swap,or_comm]

variable {f g : Image}

theorem Same.polar (h : Same f g) : Polar (orient f f) (orient f g) := by
  constructor
  · intro v
    have hv := h v
    unfold weight at hv ⊢
    simp only [orient,Prod.swap_swap,or_comm]
    split_ifs <;> omega
  · intro v top
    have lower : ¬ Upper v.swap := fun lt => lt_asymm top lt
    simp only [weight,orient,Prod.swap_swap,top,lower,true_and,false_and,false_or,or_false]
    cases f v <;> cases f v.swap <;> decide

theorem Same.orient_abs (h : Same f g) {v : Vertex} (top : Upper v) :
    diff (orient f f) (orient f g) v = |diff f g v| := by
  have hv := h v
  have lower : ¬ Upper v.swap := fun lt => lt_asymm top lt
  unfold weight at hv
  simp only [diff,weight,orient,top,lower,false_and,true_and,or_false]
  revert hv
  cases f v <;> cases f v.swap <;> cases g v <;> cases g v.swap <;> decide

namespace Same

variable (h : Same f g)
include h

theorem turn : Same f (mirror g) := by
  intro v
  simpa only [weight_mirror,Prod.swap_swap,add_comm] using h v

theorem diff_anti : Anti (diff f g) := by
  intro v
  have eq := h v
  unfold diff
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

theorem contrast_zero (v : Vertex) : contrast f g 0 v = 0 := by
  have same : weight f (0,0) = weight g (0,0) := sub_eq_zero.mp (h.diff_anti.diagonal 0)
  by_cases eq : v=(0,0)
  · subst v
    unfold weight at same
    simp [contrast,second,walkSums,mirror,same]
  · simp [contrast,second,walkSums,eq]

theorem contrast_step (m : ℕ) (v : Vertex) :
    contrast f g (m+1) v = fan (contrast f g m) v +
      2 * (diff f g v * mass f (mirror g) (m+1) v +
           diff f (mirror g) v * mass f g (m+1) v) := by
  have w : weight f v.swap = weight g v + weight g v.swap - weight f v := by
    have := h v
    omega
  have t : fan (first (mirror f) m) v =
      fan (first g m) v + fan (first (mirror g) m) v - fan (first f m) v := by
    have eq := (h.mass_anti m).fan_anti v
    rw [fan_swap] at eq
    unfold mass at eq
    simp only [first_swap,fan_sub] at eq
    omega
  have zero : diff f (mirror g) v * diff f g v = 0 := by
    have hv := h v
    unfold weight at hv
    simp only [diff,weight,mirror]
    revert hv
    cases f v <;> cases f v.swap <;> cases g v <;> cases g v.swap <;> decide
  rw [mass_step f g, mul_add (diff f (mirror g) v), ← mul_assoc,zero,zero_mul,add_zero]
  unfold contrast mass
  simp only [second_step,first_step,diff,fan_sub,fan_add,weight_mirror]
  rw [w,t]
  ring

end Same
end OMA.S_mo_462058.Fold

#print axioms OMA.S_mo_462058.Fold.Same.contrast_step
