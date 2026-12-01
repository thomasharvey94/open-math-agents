import OMAStatements.S_mo_212518

open Filter Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_212518.main := by
  rintro P _ _ _ ⟨f, hf⟩
  let k (n : ℕ) := n + (P n).natDegree + 1
  have hk : Tendsto k atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    dsimp [k]
    omega
  have hp : Tendsto (fun n : ℕ => (n, k n)) atTop (atTop ×ˢ atTop) :=
    tendsto_id.prodMk hk
  have he := (tendsto_order.1 (hf.comp hp)).1 0 zero_lt_one
  obtain ⟨n,hn⟩ := he.exists
  have hz : (P n).coeff (k n) = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    dsimp [k]
    omega
  change 0 < (P n).coeff (k n) / f (n,k n) at hn
  simp [hz] at hn
