import LocalContrast

namespace OMA.S_mo_462058.Fold

/-- On the upper half, this product is nonzero just when u is a common
unpaired site of f and g, whereas v is an unpaired site whose bit flips.
Its sign compares their orientations in f. -/
def cross (f g : Image) (u v : Vertex) :=
  diff f (mirror g) u * diff f g v

variable {f g : Image} {u v : Vertex} {n : ℕ}

theorem cross_reverse (h : Same f g) (u v : Vertex) : cross g f u v = -cross f g u v := by
  have eq := h u
  have t : diff g (mirror f) u = diff f (mirror g) u := by
    simp only [diff,weight_mirror]
    omega
  unfold cross
  rw [t]
  unfold diff
  ring

theorem strongest_return (h : Same f g) (tu : Upper u) (tv : Upper v)
    (found : cross f g u v ≠ 0) (uniform : Coherent f g (depth (joint u v))) :
    second g (2*depth (joint u v)) (0,0) < second f (2*depth (joint u v)) (0,0) := by
  have a : diff f (mirror g) u ≠ 0 := fun e => found (by rw [cross,e,zero_mul])
  have b : diff f g v ≠ 0 := fun e => found (by rw [cross,e,mul_zero])
  have aa := abs_pos.mpr a
  have bb := abs_pos.mpr b
  rw [← h.turn.orient_abs tu,orient_swap] at aa
  rw [← h.orient_abs tv] at bb
  have gt := h.polar.strict_corner tu tv aa bb
  rw [← contrast_local h uniform _ _ (by simp [depth]),corner_identity] at gt
  omega

def Visible (f g : Image) (n : ℕ) (u v : Vertex) :=
  Upper u ∧ Upper v ∧ depth (joint u v) = n ∧ cross f g u v ≠ 0

def FirstCross (f g : Image) (n : ℕ) :=
  (∃ u v, Visible f g n u v) ∧
  ∀ u v, Upper u → Upper v → depth (joint u v) < n → cross f g u v = 0

theorem FirstCross.reverse (h : Same f g) (a : FirstCross f g n) : FirstCross g f n := by
  unfold FirstCross Visible
  simp only [cross_reverse h, ne_eq, neg_eq_zero]
  exact a

theorem needs_negative (h : Same f g) (a : FirstCross f g n)
    (eq : second f (2*n) (0,0) = second g (2*n) (0,0)) :
    ∃ u v, Visible f g n u v ∧ cross f g u v < 0 := by
  by_contra! no
  have mono : Coherent f g n := by
    intro u v tu tv cost
    change 0 ≤ cross f g u v
    rcases lt_or_eq_of_le cost with small|hit
    · exact (a.2 u v tu tv small).ge
    by_cases zero : cross f g u v = 0
    · exact zero.ge
    exact no u v ⟨tu,tv,hit,zero⟩
  obtain ⟨u,v,tu,tv,cost,found⟩ := a.1
  subst n
  exact (strongest_return h tu tv found mono).ne eq.symm

/-- At the first possible joint visit, mixed orientations with a common
folded profile can hide from the second moment only if both signs occur at
that very same length. The rest of the images are unrestricted. -/
theorem first_collision (h : Same f g) (a : FirstCross f g n)
    (eq : second f (2*n) (0,0) = second g (2*n) (0,0)) :
    (∃ u v, Visible f g n u v ∧ cross f g u v < 0) ∧
    (∃ u v, Visible f g n u v ∧ 0 < cross f g u v) := by
  refine ⟨needs_negative h a eq,?_⟩
  have rev : Same g f := fun w => (h w).symm
  obtain ⟨u,v,⟨tu,tv,cost,_⟩,pos⟩ := needs_negative rev (a.reverse h) eq.symm
  rw [cross_reverse h] at pos
  exact ⟨u,v,⟨tu,tv,cost,by omega⟩,by omega⟩

end OMA.S_mo_462058.Fold

#print axioms OMA.S_mo_462058.Fold.first_collision
