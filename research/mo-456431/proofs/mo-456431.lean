import OMAStatements.S_mo_456431

open OMA.S_mo_456431

namespace MeshContact

private theorem power_nonneg {m : ℕ} (a : Row m) : 0 ≤ power a :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private theorem radius_nonneg {m : ℕ} (a : Row m) {E : ℝ} (hE : 0 ≤ E) :
    0 ≤ radius E a := mul_nonneg hE (Real.sqrt_nonneg _)

theorem modal_ball {m : ℕ} (a : Row m) {E : ℝ} (hE : 0 ≤ E) (d : Point) :
    (∃ C : Coeff m, energy C ≤ E ^ 2 ∧ shift a C = d) ↔ ‖d‖ ≤ radius E a := by
  have hp := power_nonneg a
  have hs := Real.sq_sqrt hp
  have hr := radius_nonneg a hE
  constructor
  · rintro ⟨C, hC, rfl⟩
    have ht : ‖shift a C‖ ≤ ∑ i, |a i| * ‖C i‖ := by
      simpa [shift, norm_smul, Real.norm_eq_abs] using
        (norm_sum_le Finset.univ (fun i => a i • C i))
    have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |a i|) (fun i => ‖C i‖)
    simp only [sq_abs] at hc
    change _ ≤ power a * energy C at hc
    have hb := hc.trans (mul_le_mul_of_nonneg_left hC hp)
    have ht2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
    have he : radius E a ^ 2 = power a * E ^ 2 := by
      dsimp [radius]; rw [mul_pow, hs, mul_comm]
    exact (sq_le_sq₀ (norm_nonneg _) hr).mp (he ▸ ht2.trans hb)
  · intro hd
    by_cases hzero : power a = 0
    · have dz : d = 0 := norm_le_zero_iff.mp (by simpa [radius, hzero] using hd)
      subst d
      exact ⟨0, by simpa [energy] using sq_nonneg E, by simp [shift]⟩
    let C : Coeff m := fun i => (a i / power a) • d
    have eC : energy C = ‖d‖ ^ 2 / power a := by
      simp only [energy, C, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
      calc
        ∑ i, a i ^ 2 / power a ^ 2 * ‖d‖ ^ 2 =
            (∑ i, a i ^ 2) / power a ^ 2 * ‖d‖ ^ 2 := by
              rw [Finset.sum_div, Finset.sum_mul]
        _ = ‖d‖ ^ 2 / power a := by
          change power a / power a ^ 2 * ‖d‖ ^ 2 = _
          field_simp
    have hd2 := (sq_le_sq₀ (norm_nonneg d) hr).mpr hd
    rw [radius, mul_pow, hs] at hd2
    refine ⟨C, ?_, ?_⟩
    · rw [eC]; exact (div_le_iff₀ (lt_of_le_of_ne hp (Ne.symm hzero))).mpr hd2
    · have hcoef : ∑ i, a i * (a i / power a) = 1 := by
        simp only [← mul_div_assoc, ← pow_two, ← Finset.sum_div]
        exact div_self hzero
      simp only [shift, C, smul_smul, ← Finset.sum_smul, hcoef, one_smul]

private theorem split_displacement (d : Point) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hd : ‖d‖ ≤ r + s) :
    ∃ e f : Point, ‖e‖ ≤ r ∧ ‖f‖ ≤ s ∧ e - f = d := by
  by_cases hz : r+s = 0
  · have ed : d = 0 := norm_le_zero_iff.mp (by simpa [hz] using hd)
    exact ⟨0, 0, by simpa, by simpa, by simp [ed]⟩
  have hp : 0 < r+s := lt_of_le_of_ne (add_nonneg hr hs) (Ne.symm hz)
  have bound (z : ℝ) (h : 0 ≤ z) : ‖(z/(r+s)) • d‖ ≤ z := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg h hp.le)]
    calc
      _ ≤ z/(r+s) * (r+s) := mul_le_mul_of_nonneg_left hd (div_nonneg h hp.le)
      _ = z := div_mul_cancel₀ _ hz
  refine ⟨(r/(r+s)) • d, -((s/(r+s)) • d), bound r hr, by simpa using bound s hs, ?_⟩
  rw [sub_neg_eq_add, ← add_smul, ← add_div, div_self hz, one_smul]

theorem possible {n m p k : ℕ} (A : Mesh n m) (B : Mesh p k) (E F : ℝ)
    (hE : 0 ≤ E) (hF : 0 ≤ F) :
    canContact A B E F ↔ ∃ (u : Sample A) (v : Sample B),
      dist (nominal u) (nominal v) ≤ radius E (row u) + radius F (row v) := by
  constructor
  · rintro ⟨C, D, hC, hD, z, ⟨u, hu⟩, ⟨v, hv⟩⟩
    have hdiff : nominal u - nominal v = shift (row v) D - shift (row u) C := by
      rw [← sub_eq_zero]; abel_nf; rw [hu] at hv; linear_combination (norm := abel) hv
    refine ⟨u, v, ?_⟩
    rw [dist_eq_norm, hdiff, add_comm]
    exact (norm_sub_le _ _).trans (add_le_add
      ((modal_ball _ hF _).mp ⟨D, hD, rfl⟩) ((modal_ball _ hE _).mp ⟨C, hC, rfl⟩))
  · rintro ⟨u, v, h⟩
    rw [dist_comm, dist_eq_norm] at h
    obtain ⟨e,f,he,hf,hef⟩ := split_displacement _ _ _ (radius_nonneg _ hE) (radius_nonneg _ hF) h
    obtain ⟨C,hC,hce⟩ := (modal_ball _ hE _).mpr he
    obtain ⟨D,hD,hdf⟩ := (modal_ball _ hF _).mpr hf
    refine ⟨C, D, hC, hD, nominal u + e, ⟨u, by rw [hce]⟩, v, ?_⟩
    rw [hdf]; linear_combination (norm := abel) hef

theorem translation_obstruction : intrinsicObstruction := by
  intro S K hn hS
  obtain ⟨x,hx⟩ := hn
  have hK := (norm_nonneg x).trans (hS x hx)
  let t : Point := EuclideanSpace.single (0 : Fin 3) (2*K+1)
  have ht : ‖t‖ = 2*K+1 := by simp [t, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 2*K+1)]
  refine ⟨t, ⟨x,hx,hx⟩, Set.disjoint_left.mpr ?_, fun x y => dist_add_right _ _ _⟩
  rintro y hy ⟨z,hz,rfl⟩
  have ht' : t = (z+t)-z := by abel
  have hb : ‖t‖ ≤ ‖z+t‖ + ‖z‖ := by nth_rw 1 [ht']; exact norm_sub_le _ _
  rw [ht] at hb
  linarith [hS _ hy, hS _ hz]

end MeshContact

theorem OMA.solution : type_of% @OMA.S_mo_456431.main :=
  ⟨MeshContact.translation_obstruction, fun _ a _ hE d => MeshContact.modal_ball a hE d,
    fun _ _ _ _ A B E F => MeshContact.possible A B E F⟩
