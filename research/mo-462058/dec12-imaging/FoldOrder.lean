import Motion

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
