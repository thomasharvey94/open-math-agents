import OMAStatements.S_mo_46219

open scoped BigOperators InnerProduct InnerProductSpace

namespace OMA.S_mo_46219

theorem mexicanHat_tail (u : ℝ) :
    |mexicanHat u| ≤ 4*Real.exp (-(u^2)/4) := by
  have hpoly : |1-u^2| ≤ 4*Real.exp (u^2/4) := by
    calc
      |1-u^2| ≤ 1+u^2 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg u]
      _ ≤ 4*Real.exp (u^2/4) := by
        linarith [Real.add_one_le_exp (u^2/4)]
  calc
    |mexicanHat u| = |1-u^2| * Real.exp (-(u^2)/2) := by
      rw [mexicanHat, abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ (4 * Real.exp (u^2/4)) * Real.exp (-(u^2)/2) :=
      mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

theorem mexicanHat_tail_exact (u R : ℝ) (hR : 3 ≤ R^2) (hu : R^2 ≤ u^2) :
    |mexicanHat u| ≤ (R^2-1)*Real.exp (-(R^2)/2) := by
  have hpoly : u^2-1 ≤ (R^2-1)*Real.exp ((u^2-R^2)/2) := by
    calc
      u^2-1 ≤ (R^2-1)*(1+(u^2-R^2)/2) := by
        nlinarith [mul_nonneg (show 0 ≤ R^2-3 by linarith only [hR])
          (show 0 ≤ u^2-R^2 by linarith only [hu])]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp ((u^2-R^2)/2)])
        (by linarith only [hR])
  rw [mexicanHat, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonpos (by linarith only [hR,hu])]
  calc
    _ = (u^2-1)*Real.exp (-(u^2)/2) := by ring
    _ ≤ ((R^2-1)*Real.exp ((u^2-R^2)/2))*Real.exp (-(u^2)/2) :=
      mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

theorem shannon_tail (u : ℝ) (hu : u ≠ 0) :
    |shannon u| ≤ 2/(Real.pi*|u|) := by
  rw [shannon, if_neg hu, abs_div, abs_mul, abs_of_pos Real.pi_pos]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ |Real.sin (2*Real.pi*u)| + |Real.sin (Real.pi*u)| := abs_sub _ _
    _ ≤ 2 := by linarith [Real.abs_sin_le_one (2*Real.pi*u), Real.abs_sin_le_one (Real.pi*u)]

theorem normalize_windows {J : Type*} [Fintype J] (raw : J → ℝ)
    (h : 0 < ∑ j, (raw j)^2) : ∑ j, (windows raw j)^2 = 1 := by
  simp only [windows, div_pow]
  rw [← Finset.sum_div, Real.sq_sqrt h.le, div_self h.ne']

theorem synthesis_decomposition
    {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (W : E →ₗᵢ[ℂ] F) :
      let S := W.toContinuousLinearMap.adjoint
      (∀ x : E, S (W x) = x) ∧
      (∀ (c : F) (x : E),
        ‖c-W x‖^2 = ‖c-W (S c)‖^2 + ‖S c-x‖^2) ∧
      (∀ (c : F) (x : E), ‖S c-x‖ ≤ ‖c-W x‖) := by
  let S := W.toContinuousLinearMap.adjoint
  have hSW (x : E) : S (W x) = x :=
    DFunLike.congr_fun W.adjoint_comp_self x
  have hOrth (c : F) (x : E) : ⟪c-W (S c), W x⟫_ℂ = 0 := by
    rw [inner_sub_left]
    have h1 : ⟪c,W x⟫_ℂ = ⟪S c,x⟫_ℂ :=
      (W.toContinuousLinearMap.adjoint_inner_left x c).symm
    have h2 : ⟪W (S c),W x⟫_ℂ = ⟪S (W (S c)),x⟫_ℂ :=
      (W.toContinuousLinearMap.adjoint_inner_left x (W (S c))).symm
    rw [h1,h2,hSW,sub_self]
  have hP (c : F) (x : E) : ‖c-W x‖^2 = ‖c-W (S c)‖^2 + ‖S c-x‖^2 := by
    have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (c-W (S c)) (W (S c-x)) (hOrth c (S c-x))
    rw [W.norm_map] at hp
    have he : c-W (S c)+W (S c-x) = c-W x := by
      rw [map_sub]
      abel
    rw [he] at hp
    simpa only [pow_two] using hp
  refine ⟨hSW,hP,?_⟩
  intro c x
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith [hP c x, sq_nonneg ‖c-W (S c)‖]

theorem no_universal_repair {ι : Type} [DecidableEq ι] [Nonempty ι] :
    ¬ ∃ repair : (ι → ℝ) → (ι → ℝ),
      (∀ x, repair x = x) ∧ ∀ x k a, repair (addSpike x k a) = x := by
  rintro ⟨repair, hclean, hspike⟩
  obtain ⟨k⟩ := ‹Nonempty ι›
  have h := (hclean (addSpike (fun _ => 0) k 1)).symm.trans
    (hspike (fun _ => 0) k 1)
  have hk := congr_fun h k
  norm_num [addSpike] at hk

end OMA.S_mo_46219

open OMA.S_mo_46219

theorem OMA.solution : type_of% @OMA.S_mo_46219.main := by
  refine ⟨?_,?_,normalize_windows,synthesis_decomposition,no_universal_repair⟩
  · intro A s t b R hs hR hdist
    have hh : R ≤ |(t-b)/s| := by
      rw [abs_div, abs_of_pos hs]
      exact (le_div_iff₀ hs).mpr (by simpa only [mul_comm] using hdist)
    have hp : R^2 ≤ ((t-b)/s)^2 := by
      have := (sq_le_sq₀ hR (abs_nonneg ((t-b)/s))).mpr hh
      simpa only [sq_abs] using this
    rw [atom, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (mexicanHat_tail _).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [hp])) (by norm_num))
  · intro A s t b R hs hR hdist
    have hh : R ≤ |(t-b)/s| := by
      rw [abs_div, abs_of_pos hs]
      exact (le_div_iff₀ hs).mpr (by simpa only [mul_comm] using hdist)
    have hu : (t-b)/s ≠ 0 := by
      intro hz
      rw [hz, abs_zero] at hh
      exact (not_le_of_gt hR) hh
    rw [atom, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (shannon_tail _ hu).trans (div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (mul_le_mul_of_nonneg_left hh Real.pi_pos.le))
