import Contrast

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

#print axioms OMA.S_mo_462058.Fold.Polar.recover
