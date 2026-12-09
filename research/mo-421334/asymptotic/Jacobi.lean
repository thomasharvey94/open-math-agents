import FirstVariation

namespace ProlateVariation

noncomputable section

open Real Matrix

def lower (D : ℕ) : Matrix (Fin D) (Fin D) ℝ :=
  fun i j => if j.val+1 = i.val then weight D i.val else 0

def shiftedJacobi (D : ℕ) (θ : ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  lower D + (lower D).transpose +
    diagonal (fun i => (center D i.val^2-level D)*cos θ)

def degree (D : ℕ) (i : Fin D) : ℝ := weight D i.val + weight D (i.val+1)

theorem degree_eq (D : ℕ) (i : Fin D) : degree D i = level D - center D i.val ^ 2 := by
  unfold degree weight center level; ring

theorem degree_pos {D : ℕ} (hD : 2 ≤ D) (i : Fin D) : 0 < degree D i := by
  have hi : (i.val : ℝ)<D := by exact_mod_cast i.isLt
  have hi1 : (i.val : ℝ)+1≤D := by exact_mod_cast (show i.val+1≤D by omega)
  have hD' : (2 : ℝ) ≤ D := by exact_mod_cast hD
  by_cases h : i.val=0
  · simp [degree,weight,h]; linarith
  · have hp : (0 : ℝ) < i.val := by exact_mod_cast Nat.pos_of_ne_zero h
    unfold degree weight
    exact add_pos_of_pos_of_nonneg (div_pos (mul_pos hp (sub_pos.mpr hi)) (by norm_num)) (div_nonneg
      (mul_nonneg (by positivity) (sub_nonneg.mpr hi1)) (by norm_num))

/-- Every angular bandwidth is a shift of a fixed weighted path adjacency
by a multiple of its positive degree matrix. -/
theorem weighted_pencil (D : ℕ) (θ : ℝ) :
    shiftedJacobi D θ = (lower D + (lower D).transpose) -
      cos θ • diagonal (degree D) := by
  ext i j; by_cases h : i=j
  · subst j; simp [shiftedJacobi,degree_eq]; ring
  · simp [shiftedJacobi,h]

theorem shiftedJacobi_isSymm (D : ℕ) (θ : ℝ) : (shiftedJacobi D θ).IsSymm := by
  ext i j
  by_cases h : i=j
  · subst j; rfl
  · simp [shiftedJacobi,transpose_apply,h,Ne.symm h,add_comm]

private theorem lower_action (D : ℕ) (i : Fin D) (f : ℝ → ℝ) :
    (lower D).mulVec (fun j => f (center D j.val)) i =
      weight D i.val * f (center D i.val-1) := by
  by_cases hz : i.val=0
  · simp [Matrix.mulVec,dotProduct,lower,hz,weight]
  let p : Fin D := ⟨i.val-1,by omega⟩
  have hi (j : Fin D) : j.val+1=i.val ↔ p=j := by
    constructor
    · intro h; apply Fin.ext; dsimp [p]; omega
    · rintro rfl; dsimp [p]; omega
  have hp : (p.val : ℝ)+1 = i.val := by exact_mod_cast (show p.val+1=i.val by dsimp [p]; omega)
  simp only [Matrix.mulVec,dotProduct,lower,hi,ite_mul,zero_mul,
    Finset.mem_univ,if_true,Finset.sum_ite_eq]
  congr 2
  unfold center; linarith

private theorem upper_action (D : ℕ) (i : Fin D) (f : ℝ → ℝ) :
    (lower D).transpose.mulVec (fun j => f (center D j.val)) i =
      weight D (i.val+1) * f (center D i.val+1) := by
  by_cases he : i.val+1<D
  · let q : Fin D := ⟨i.val+1,he⟩
    have hi (j : Fin D) : i.val+1=j.val ↔ q=j := by
      constructor
      · intro h; apply Fin.ext; exact h
      · rintro rfl; rfl
    simp only [Matrix.mulVec,dotProduct,transpose_apply,lower,hi,ite_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,if_true,q,Nat.cast_add,Nat.cast_one]
    congr 2; unfold center; ring
  · have h (j : Fin D) : i.val+1 ≠ j.val := by omega
    have hD : (i.val : ℝ)+1 = D := by exact_mod_cast (show i.val+1=D by omega)
    simp [Matrix.mulVec,dotProduct,transpose_apply,lower,h,hD,weight]

theorem jacobi_action (D : ℕ) (i : Fin D) (θ : ℝ) (f : ℝ → ℝ) :
    (shiftedJacobi D θ).mulVec (fun j => f (center D j.val)) i =
      weight D i.val * f (center D i.val-1) +
      (center D i.val^2-level D)*cos θ * f (center D i.val) +
      weight D (i.val+1)*f (center D i.val+1) := by
  simp only [shiftedJacobi,add_mulVec,Pi.add_apply,mulVec_diagonal,lower_action,upper_action]
  ring

theorem jacobi_first_variation (D : ℕ) (θ κ : ℝ) (v : Fin D → ℝ)
    (hv : (shiftedJacobi D θ).mulVec v = κ • v) :
    let t := fun i : Fin D => center D i.val
    3*sin θ * dotProduct v ((variation t θ).mulVec v) =
      π*κ * ((dotProduct v (cosine t θ))^2 + (dotProduct v (sine t θ))^2) := by
  dsimp only
  apply first_variation _ _ _ _ _ (shiftedJacobi_isSymm D θ) hv
  · funext i
    change (shiftedJacobi D θ).mulVec (fun j => cos (center D j.val*θ)) i = _
    rw [jacobi_action D i θ (fun x => cos (x*θ))]
    simpa [sine,mul_comm,mul_left_comm,mul_assoc] using trial_cos D i.val θ
  · funext i
    change (shiftedJacobi D θ).mulVec (fun j => sin (center D j.val*θ)) i = _
    rw [jacobi_action D i θ (fun x => sin (x*θ))]
    simpa [cosine,mul_comm,mul_left_comm,mul_assoc] using trial_sin D i.val θ

/-- The signed first variation for the concrete matrix. Endpoint nonvanishing
can be supplied by Slepian's regular-singular ODE. -/
theorem jacobi_slope_sign (D : ℕ) {θ κ : ℝ} (v : Fin D → ℝ)
    (hθ : 0 < θ) (hπ : θ < π) (hv : (shiftedJacobi D θ).mulVec v = κ • v)
    (he : let t := fun i : Fin D => center D i.val
          dotProduct v (cosine t θ) ≠ 0 ∨ dotProduct v (sine t θ) ≠ 0) :
    let t := fun i : Fin D => center D i.val
    (0 < dotProduct v ((variation t θ).mulVec v) ↔ 0 < κ) ∧
    (dotProduct v ((variation t θ).mulVec v) < 0 ↔ κ < 0) := by
  let t := fun i : Fin D => center D i.val
  let C := dotProduct v (cosine t θ)
  let S := dotProduct v (sine t θ)
  let q := dotProduct v ((variation t θ).mulVec v)
  have h := jacobi_first_variation D θ κ v hv
  change 3 * sin θ * q = π * κ * (C^2+S^2) at h
  have hcs : 0 < C^2+S^2 := by
    rcases he with hc|hs
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hc) (sq_nonneg S)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg C) (sq_pos_of_ne_zero hs)
  have hs := sin_pos_of_pos_of_lt_pi hθ hπ
  have hq : q = (π*(C^2+S^2)/(3*sin θ))*κ := by
    field_simp [ne_of_gt hs]
    linarith only [h]
  have hc : 0 < π*(C^2+S^2)/(3*sin θ) := by positivity
  change (0 < q ↔ 0 < κ) ∧ (q < 0 ↔ κ < 0)
  rw [hq]
  refine ⟨mul_pos_iff_of_pos_left hc, ?_, fun hκ => mul_neg_of_pos_of_neg hc hκ⟩
  intro hn; by_contra! hκ
  exact (not_lt_of_ge (mul_nonneg hc.le hκ)) hn

end
end ProlateVariation

#print axioms ProlateVariation.shiftedJacobi_isSymm
#print axioms ProlateVariation.weighted_pencil
#print axioms ProlateVariation.jacobi_first_variation
#print axioms ProlateVariation.jacobi_slope_sign
