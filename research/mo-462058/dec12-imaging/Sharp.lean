import Orientation
import Travel

namespace OMA.S_mo_462058.Fold

private theorem pair_value (a b v : Vertex) (h : a ≠ b) :
    weight (pair a b) v = weight (dot a) v + weight (dot b) v := by
  by_cases x : v = a
  · subst v
    simp [weight,pair,dot,h]
  · simp [weight,pair,dot,x]

private theorem pair_polar {a b : Vertex} (top : Upper a) (other : Upper b) (ne : a ≠ b) :
    Polar (pair a b) (pair a b.swap) := by
  have diff : a ≠ b.swap := by
    intro eq
    rw [eq] at top
    exact lt_asymm top other
  constructor
  · intro v
    rw [pair_value _ _ _ ne,pair_value _ _ _ ne,pair_value _ _ _ diff,pair_value _ _ _ diff,
        dot_swap b,weight_mirror,weight_mirror,Prod.swap_swap]
    ring
  · intro v tv
    have av : v.swap ≠ a := fun eq => lt_asymm tv (show Upper v.swap from eq.symm ▸ top)
    have bv : v.swap ≠ b := fun eq => lt_asymm tv (show Upper v.swap from eq.symm ▸ other)
    simp [weight,pair,av,bv]

/-- Before the first joint visit, replacing just the second mark by its
reflection leaves the entire histogram unchanged. -/
theorem indistinguishable {a b : Vertex} {m : ℕ}
    (ab : m < jointCost (0,0) a b) (ba : m < jointCost (0,0) b a)
    (ac : m < jointCost (0,0) a b.swap) (ca : m < jointCost (0,0) b.swap a) :
    walkSums (pair a b) m (0,0) = walkSums (pair a b.swap) m (0,0) := by
  suffices walkSums (pair a b) m (0,0) + walkSums empty m (0,0) =
      walkSums (pair a b.swap) m (0,0) + walkSums empty m (0,0) from add_right_cancel this
  rw [split_histogram a b ab ba,split_histogram a b.swap ac ca,dot_swap b,swapped_walk]
  rfl

/-- For every r ≥ 3, two two-pixel images give the full three witnesses
in H2. All shorter histograms coincide and their second moments separate at
the first possible joint visit. -/
theorem sharp (r : ℕ) (large : 3 ≤ r) :
    ∃ f g : Image, Polar f g ∧
      (∃ u : Vertex, depth u ≤ r ∧ (g u).toNat < (f u).toNat) ∧
      (∃ v : Vertex, depth v ≤ r ∧ (f v).toNat < (g v).toNat) ∧
      (∃ w : Vertex, depth w ≤ r ∧ f w ≠ g w.swap) ∧
      (∀ n < horizon r, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0)) ∧
      second g (2*horizon r) (0,0) < second f (2*horizon r) (0,0) := by
  let a : Vertex := (r,0)
  let b : Vertex := (r-(r-1)/2,(r-1)/2)
  have ta : Upper a := by simp [Upper,a]; omega
  have tb : Upper b := by simp [Upper,b]; omega
  have ne : a ≠ b := by simp [a,b]; omega
  have nt : a ≠ b.swap := by simp [a,b]; omega
  have bt : b ≠ b.swap := by simp [b]; omega
  have at' : a ≠ a.swap := by simp [a]; omega
  have asb : a.swap ≠ b.swap := by simpa using ne
  have h := pair_polar ta tb ne
  have db : depth b = r := by simp [depth,b]; omega
  have db' : depth b.swap = r := by simp [depth,b]; omega
  have da : depth a = r := by simp [depth,a]
  refine ⟨_,_,h,⟨b,db.le,?_⟩,⟨b.swap,db'.le,?_⟩,⟨a,da.le,?_⟩,?_,?_⟩
  · simp [pair,ne.symm,bt]
  · simp [pair,nt.symm,bt.symm]
  · simp [pair,at'.symm,asb]
  · intro n hn
    unfold horizon at hn
    apply indistinguishable <;> simp only [jointCost,distance,depth,a,b,Prod.swap_prod_mk] <;> omega
  · have joint_depth : depth (joint a b) = horizon r := by
      simp only [depth,joint,a,b,horizon]
      omega
    have x : 0 < diff (pair a b) (mirror (pair a b.swap)) a := by
      simp [diff,weight,pair,mirror,at'.symm,asb]
    have y : 0 < diff (pair a b) (pair a b.swap) b := by
      simp [diff,weight,pair,ne.symm,bt]
    have gt := h.strict_corner ta tb x y
    rw [joint_depth,corner_identity] at gt
    omega

end OMA.S_mo_462058.Fold

#print axioms OMA.S_mo_462058.Fold.sharp
