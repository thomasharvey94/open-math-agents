import Mesh

namespace MeshContact

open OMA.S_mo_456431

variable {n m : ℕ} {A : Mesh n m}

theorem shift_row (u : Sample A) (C : Coeff m) :
    shift (row u) C = ∑ i, u.weight i • shift (A.modes (u.corners i)) C := by
  simp only [shift, row, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

theorem deformed_sample (u : Sample A) (C : Coeff m) :
    nominal u + shift (row u) C =
      ∑ i, u.weight i • (A.vertex (u.corners i) + shift (A.modes (u.corners i)) C) := by
  simp [nominal, shift_row, smul_add, Finset.sum_add_distrib]

/-- A convex combination of vertex radii suffices for every sample on the face. -/
theorem radius_le_vertex_average (u : Sample A) (E : ℝ) (hE : 0 ≤ E) :
    radius E (row u) ≤ ∑ i, u.weight i * radius E (A.modes (u.corners i)) := by
  have hr : 0 ≤ radius E (row u) := mul_nonneg hE (Real.sqrt_nonneg _)
  let d : Point := EuclideanSpace.single (0 : Fin 3) (radius E (row u))
  have hd : ‖d‖ = radius E (row u) := by simp [d, Real.norm_eq_abs, abs_of_nonneg hr]
  obtain ⟨C,hC,h⟩ := (modal_ball (row u) hE d).mpr hd.le
  calc
    _ = ‖shift (row u) C‖ := by rw [h, hd]
    _ ≤ ∑ i, ‖u.weight i • shift (A.modes (u.corners i)) C‖ := by
      rw [shift_row]; exact norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (u.nonneg i)]
      exact mul_le_mul_of_nonneg_left ((modal_ball _ hE _).mp ⟨C,hC,rfl⟩) (u.nonneg i)

theorem radius_le_face_bound (u : Sample A) (E B : ℝ) (hE : 0 ≤ E)
    (h : ∀ i, radius E (A.modes (u.corners i)) ≤ B) : radius E (row u) ≤ B := by
  calc
    _ ≤ _ := radius_le_vertex_average u E hE
    _ ≤ ∑ i, u.weight i * B := Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (h i) (u.nonneg i))
    _ = B := by rw [← Finset.sum_mul, u.total, one_mul]

/-- Separate energy budgets for frequency bands give an additive displacement bound. -/
theorem band_bound {b : ℕ} (width : Fin b → ℕ) (a : ∀ i, Row (width i))
    (C : ∀ i, Coeff (width i)) (E : Fin b → ℝ) (hE : ∀ i, 0 ≤ E i)
    (hC : ∀ i, energy (C i) ≤ (E i)^2) :
    ‖∑ i, shift (a i) (C i)‖ ≤ ∑ i, radius (E i) (a i) :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ =>
    (modal_ball _ (hE i) _).mp ⟨C i, hC i, rfl⟩))

end MeshContact

#print axioms MeshContact.deformed_sample
#print axioms MeshContact.radius_le_face_bound
#print axioms MeshContact.band_bound
