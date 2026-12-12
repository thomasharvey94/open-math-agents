import Polar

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
