import Reorient

/-! Compare mixed and polarized orientations in a bounded observation window. -/

namespace OMA.S_mo_462058.Fold

theorem fan_congr {A B : Vertex → ℤ} {v : Vertex} (eq : ∀ w ∈ neighbors v, A w = B w) :
    fan A v = fan B v := by
  unfold fan
  congr 1
  exact Multiset.map_congr rfl (fun w hw => eq w (Multiset.mem_coe.mp hw))

theorem fan_scale (A : Vertex → ℤ) (v : Vertex) (c : ℤ) :
    c * fan A v = fan (fun w => c * A w) v := by
  obtain ⟨x,y⟩ := v
  rw [fan_eq,fan_eq]
  split_ifs <;> ring

variable {f g F G : Image} {N : ℕ}

/-- The first moment at a starting site can only see sources reachable on a
return of the stated length. For antisymmetric sources one can restrict to
the open upper half and absorb at the diagonal. -/
theorem mass_local (h : Same f g) (H : Same F G) (a b : ℤ)
    (m : ℕ) (v : Vertex) (upper : Upper v)
    (agree : ∀ w, Upper w → distance v w + depth w ≤ m →
      a * diff f g w = b * diff F G w) : a * mass f g m v = b * mass F G m v := by
  induction m generalizing v with
  | zero => rw [h.mass_zero,H.mass_zero,mul_zero,mul_zero]
  | succ m ih =>
    rw [mass_step,mass_step,mul_add,mul_add,fan_scale,fan_scale,← mul_assoc,← mul_assoc]
    congr 1
    · apply fan_congr
      intro w hw
      rcases lt_or_eq_of_le (weak_upper upper hw) with top|diag
      · apply ih w top
        intro z tz hz
        have := (adjacent_cost hw z).1
        exact agree z tz (by omega)
      · obtain ⟨x,y⟩ := w
        change y=x at diag
        subst y
        rw [(h.mass_anti _).diagonal,(H.mass_anti _).diagonal,mul_zero,mul_zero]
    · by_cases fit : depth v ≤ m+1
      · rw [agree v upper (by simpa [distance])]
      · rw [count_short (lt_of_not_ge fit),mul_zero,mul_zero]

/-- All orientation products visible by time 2N are nonnegative. -/
def Coherent (f g : Image) (N : ℕ) :=
  ∀ u v, Upper u → Upper v → depth (joint u v) ≤ N →
    0 ≤ diff f (mirror g) u * diff f g v

theorem Coherent.turn (c : Coherent f g N) : Coherent f (mirror g) N := by
  intro u v tu tv budget
  rw [mirror_mirror,mul_comm]
  apply c v u tv tu
  simpa only [joint,max_comm] using budget

theorem joint_cost (u v : Vertex) :
    2*depth (joint u v) = depth u + distance v u + depth v := by
  simp only [joint,depth,distance]
  omega

theorem product_local (h : Same f g) (c : Coherent f g N)
    (v : Vertex) (m : ℕ) (bound : m + depth v ≤ 2*N) :
    diff f (mirror g) v * mass f g m v =
      diff (orient f f) (mirror (orient f g)) v * mass (orient f f) (orient f g) m v := by
  have H : Same (orient f f) (orient f g) := h.polar.pairs
  have top (x : Vertex) (tx : Upper x) (ok : m + depth x ≤ 2*N) :
      diff f (mirror g) x * mass f g m x =
        diff (orient f f) (mirror (orient f g)) x * mass (orient f f) (orient f g) m x := by
    apply mass_local h H _ _ m x tx
    intro w tw reach
    have cost := joint_cost x w
    have dist : distance w x = distance x w := by unfold distance; omega
    have pos := c x w tx tw (by omega)
    rw [← orient_swap,h.turn.orient_abs tx,h.orient_abs tw,← abs_mul,abs_of_nonneg pos]
  rcases lt_trichotomy v.2 v.1 with t|eq|t
  · exact top v t bound
  · obtain ⟨x,y⟩ := v
    change y=x at eq
    subst y
    rw [h.turn.diff_anti.diagonal,H.turn.diff_anti.diagonal,zero_mul,zero_mul]
  · have swap := top v.swap t (by simpa [depth,add_comm,add_left_comm,add_assoc] using bound)
    rwa [h.turn.diff_anti v,(h.mass_anti m) v,H.turn.diff_anti v,(H.mass_anti m) v,
      neg_mul_neg,neg_mul_neg] at swap

theorem contrast_local (h : Same f g) (c : Coherent f g N)
    (v : Vertex) (m : ℕ) (bound : m + depth v ≤ 2*N) :
    contrast f g m v = contrast (orient f f) (orient f g) m v := by
  have H : Same (orient f f) (orient f g) := h.polar.pairs
  induction m generalizing v with
  | zero => rw [h.contrast_zero,H.contrast_zero]
  | succ m ih =>
    rw [h.contrast_step,H.contrast_step]
    have other := product_local h.turn c.turn v (m+1) bound
    rw [orient_swap,mirror_mirror,mirror_mirror] at other
    rw [other,product_local h c v (m+1) bound]
    congr 1
    apply fan_congr
    intro w hw
    have := (adjacent_cost hw v).2.2
    exact ih w (by omega)

end OMA.S_mo_462058.Fold

#print axioms OMA.S_mo_462058.Fold.contrast_local
