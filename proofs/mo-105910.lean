import OMAStatements.S_mo_105910

-- Source: Duc Trung, https://mathoverflow.net/questions/105910 (CC BY-SA 3.0).
-- Credit: @thomasharvey94

open OMA.S_mo_105910

namespace TriangleLineProof

theorem threshold_iff {n : ℕ} (b den : Fin n → ℝ) (budget : ℝ)
    (hb : ∀ i, 0 ≤ b i) (hden : ∀ i, 0 < den i) :
    (∑ i, Real.sqrt (b i / den i)) ≤ budget ↔
      ∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i ∧ b i ≤ den i * s i ^ 2) ∧
        (∑ i, s i) ≤ budget := by
  constructor
  · intro h
    refine ⟨fun i => Real.sqrt (b i / den i), ?_, h⟩
    intro i
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    rw [Real.sq_sqrt (div_nonneg (hb i) (hden i).le)]
    exact le_of_eq (by field_simp [(hden i).ne'])
  · rintro ⟨s, hs, hbudget⟩
    apply le_trans (Finset.sum_le_sum fun i _ => ?_) hbudget
    apply (Real.sqrt_le_iff).2
    exact ⟨(hs i).1, (div_le_iff₀ (hden i)).2 (by simpa [mul_comm] using (hs i).2)⟩


theorem projection_identity (u v : Point3) (t : ℝ) :
    normSq (u-t • v) * normSq v =
      normSq (cross u v) + (dot3 u v - t*normSq v)^2 := by
  simp [normSq, dot3, cross, Fin.sum_univ_succ, smul_eq_mul] <;> ring

theorem projected_le (p a v : Point3) (t : ℝ) (hv : 0 < normSq v) :
    perpSq p a v / normSq v ≤ originalResidualSq p a v t := by
  apply (div_le_iff₀ hv).2
  unfold perpSq originalResidualSq
  rw [projection_identity]
  linarith [sq_nonneg (dot3 (p-a) v - t * normSq v)]

theorem projected_eq (p a v : Point3) (hv : 0 < normSq v) :
    originalResidualSq p a v (dot3 (p-a) v / normSq v) = perpSq p a v / normSq v := by
  apply (eq_div_iff hv.ne').2
  unfold originalResidualSq perpSq
  rw [projection_identity, div_mul_cancel₀ _ hv.ne']
  ring

/-- The global calibration decision, with three nonempty groups and straight
infinite lines. The right side contains only finite choices and polynomial
constraints on the unknown coordinates and the nonnegative residuals. -/
theorem global_threshold_iff {n : ℕ} (model : Fin 3 → Point3)
    (anchor direction : Fin n → Point3) (budget : ℝ)
    (hv : ∀ i, 0 < normSq (direction i)) :
    (∃ (pose : Fin 3 → Point3) (g : Fin n → Fin 3),
      congruent model pose ∧ Function.Surjective g ∧
      ∑ i, Real.sqrt (perpSq (pose (g i)) (anchor i) (direction i) / normSq (direction i))
        ≤ budget) ↔
    (∃ (pose : Fin 3 → Point3) (g : Fin n → Fin 3) (s : Fin n → ℝ),
      congruent model pose ∧ Function.Surjective g ∧
      (∀ i, 0 ≤ s i ∧ perpSq (pose (g i)) (anchor i) (direction i) ≤
        normSq (direction i) * s i ^ 2) ∧ (∑ i, s i) ≤ budget) := by
  have h (pose : Fin 3 → Point3) (g : Fin n → Fin 3) :=
    threshold_iff (fun i => perpSq (pose (g i)) (anchor i) (direction i))
      (fun i => normSq (direction i)) budget
      (fun _ => by unfold perpSq normSq; positivity) hv
  constructor
  · rintro ⟨pose, g, hp, hg, hb⟩
    obtain ⟨s, hs, hsum⟩ := (h pose g).1 hb
    exact ⟨pose,g,s,hp,hg,hs,hsum⟩
  · rintro ⟨pose,g,s,hp,hg,hs,hsum⟩
    exact ⟨pose,g,hp,hg,(h pose g).2 ⟨s,hs,hsum⟩⟩


/-- The left side uses actual points on the measured lines, parameterized by t.
The right side eliminates every line parameter and every square root. -/
theorem original_threshold_iff {n : ℕ} (model : Fin 3 → Point3)
    (anchor direction : Fin n → Point3) (budget : ℝ)
    (hv : ∀ i, 0 < normSq (direction i)) :
    (∃ (pose : Fin 3 → Point3) (g : Fin n → Fin 3) (t : Fin n → ℝ),
      congruent model pose ∧ Function.Surjective g ∧
      ∑ i, Real.sqrt (originalResidualSq (pose (g i)) (anchor i) (direction i) (t i))
        ≤ budget) ↔
    (∃ (pose : Fin 3 → Point3) (g : Fin n → Fin 3) (s : Fin n → ℝ),
      congruent model pose ∧ Function.Surjective g ∧
      (∀ i, 0 ≤ s i ∧ perpSq (pose (g i)) (anchor i) (direction i) ≤
        normSq (direction i) * s i ^ 2) ∧ (∑ i, s i) ≤ budget) := by
  rw [← global_threshold_iff model anchor direction budget hv]
  constructor
  · rintro ⟨pose,g,t,hp,hg,hs⟩
    exact ⟨pose,g,hp,hg, (Finset.sum_le_sum fun i _ =>
      Real.sqrt_le_sqrt (projected_le _ _ _ (t i) (hv i))).trans hs⟩
  · rintro ⟨pose,g,hp,hg,hs⟩
    refine ⟨pose,g,fun i => dot3 (pose (g i)-anchor i) (direction i)/normSq (direction i),hp,hg,?_⟩
    simpa only [fun i => projected_eq (pose (g i)) (anchor i) (direction i) (hv i)] using hs


end TriangleLineProof

theorem OMA.solution : type_of% @OMA.S_mo_105910.main := by
  exact @TriangleLineProof.original_threshold_iff
