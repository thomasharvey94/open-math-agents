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
