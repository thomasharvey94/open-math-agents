import OMAStatements.S_mo_140228

namespace OMA.S_mo_140228

private theorem denominator_unique {a b c u v : ℝ} (hc : c ≠ 0) (huv : u ≠ v)
    (hu : 1 + b*u ≠ 0) (hv : 1 + b*v ≠ 0)
    (hu' : 1 + u ≠ 0) (hv' : 1 + v ≠ 0)
    (he₁ : rat a b u = c / (1+u)) (he₂ : rat a b v = c / (1+v)) : b = 1 := by
  have h₁ := (div_eq_div_iff hu hu').mp he₁
  have h₂ := (div_eq_div_iff hv hv').mp he₂
  have hprod : (a-c*b)*(u-v) = 0 := by linear_combination h₁ - h₂
  have hab := (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr huv)
  have hac : a = c := by linear_combination h₁ - u*hab
  have hb : c*(b-1) = 0 := by linear_combination hac - hab
  exact sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left hc)

end OMA.S_mo_140228

open OMA.S_mo_140228 in
theorem OMA.solution : type_of% @OMA.S_mo_140228.main := by
  refine ⟨?_, ?_⟩
  swap
  · intro x hx
    exact ⟨by simp [rat], by linarith [hx.1]⟩
  intro δ hδ
  let c := δ / 2
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨fun x => c / (1+x), ?_, ?_⟩
  · intro x hx
    have hx₀ := hx.1
    have hpos : 0 < 1 + x := by linarith
    simp only [rat, zero_div, sub_zero, abs_of_pos (div_pos hc hpos)]
    apply (div_lt_iff₀ hpos).mpr
    dsimp [c]
    nlinarith [mul_nonneg hδ.le hx₀]
  · intro u hu v hv huv
    have hpos (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 < 1+x := by linarith [hx.1]
    refine ⟨⟨c,1,fun x hx => by simpa using (hpos x hx).ne', by simp [rat], by simp [rat]⟩, ?_⟩
    intro a b hbu hbv h₁ h₂
    rw [denominator_unique hc.ne' huv hbu hbv (hpos u hu).ne' (hpos v hv).ne' h₁ h₂]
    norm_num
