open OMA.S_mo_462058.Fold in
theorem OMA.solution : OMA.R_mo_462058_R1_H2_R1.H1 := by
  intro f g order obs v
  have le : ∀ u, profile f u ≤ profile g u := by
    intro u
    unfold profile weight
    exact_mod_cast order u
  have equal : profile f v = profile g v := by
    by_contra ne
    have gt := strict_gain le (lt_of_le_of_ne (le v) ne)
    exact (ne_of_lt gt) (obs (depth v))
  unfold profile weight at equal
  exact_mod_cast equal
