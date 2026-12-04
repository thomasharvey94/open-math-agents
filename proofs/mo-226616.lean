import OMAStatements.S_mo_226616

/-! Proof for the regular-ring recognition question by noncom,
https://mathoverflow.net/questions/226616 (CC BY-SA 4.0). Credit: @thomasharvey94. -/

open Finset OMA.S_mo_226616
open scoped RealInnerProductSpace
noncomputable section
namespace RingSearchProof

private theorem checks_iff {P a} (ha : a ≠ 0) : checks P a ↔ fits P a := by
  have hn : ⟪a, a⟫ ≠ 0 := fun h => ha (inner_self_eq_zero.mp h)
  constructor
  · intro h B hb
    obtain ⟨hc, ho⟩ := h B hb
    exact ⟨⟨_, hc⟩, ho⟩
  · intro h B hb
    obtain ⟨⟨t, ht⟩, ho⟩ := h B hb
    refine ⟨?_, ho⟩
    rw [ht, real_inner_smul_right, mul_div_cancel_right₀ t hn]

private theorem fits_smul {P} {a} (h : fits P a) {t : ℝ} (ht : t ≠ 0) : fits P (t • a) := by
  intro B hB
  obtain ⟨⟨r, hr⟩, ho⟩ := h B hB
  refine ⟨⟨r / t, ?_⟩, ?_⟩
  · rw [smul_smul, div_mul_cancel₀ r ht, ← hr]
  · intro x hx
    simp [real_inner_smul_left, ho x hx]

private theorem contained {X P} (h : cover X P) : P ∈ X.powerset.powerset := by
  classical
  apply mem_powerset.mpr
  intro B hB
  apply mem_powerset.mpr
  intro x hx
  rw [← h.1]
  exact mem_biUnion.mpr ⟨B, hB, hx⟩

private theorem centered_iff {X P} (h : cover X P) (hz : ∀ B ∈ P, center B = 0) :
    (∃ a ≠ 0, fits P a) ↔ Submodule.span ℝ (X : Set Point) ≠ ⊤ := by
  classical
  let V := Submodule.span ℝ (X : Set Point)
  constructor
  · rintro ⟨a, ha, hf⟩ htop
    have incl : V ≤ (ℝ ∙ a)ᗮ := by
      apply Submodule.span_le.mpr
      intro x hx
      have hx' : x ∈ X := hx
      rw [← h.1] at hx'
      obtain ⟨B, hB, hb⟩ := mem_biUnion.mp hx'
      apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      rw [real_inner_comm]
      simpa [hz B hB] using (hf B hB).2 x hb
    have haV : a ∈ V := by change a ∈ Submodule.span ℝ (X : Set Point); rw [htop]; trivial
    have haa := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (incl haV)
    exact ha (inner_self_eq_zero.mp haa)
  · intro htop
    have hne : Vᗮ ≠ ⊥ := fun hbot => htop (Submodule.orthogonal_eq_bot_iff.mp hbot)
    obtain ⟨a, ha, hne⟩ := (Submodule.ne_bot_iff _).mp hne
    refine ⟨a, hne, ?_⟩
    intro B hB
    refine ⟨⟨0, by simp [hz B hB]⟩, ?_⟩
    intro x hx
    have hxX : x ∈ X := by rw [← h.1]; exact mem_biUnion.mpr ⟨B,hB,hx⟩
    simpa [hz B hB] using (V.mem_orthogonal' a).mp ha x (Submodule.subset_span hxX)

private theorem search_complete (X : Finset Point) : (∃ a, axis X a) ↔ finiteTest X := by
  classical
  constructor
  · rintro ⟨a, ha, P, hp, hf⟩
    refine ⟨P, contained hp, hp, ?_⟩
    by_cases hs : ∃ B ∈ P, center B ≠ 0
    · obtain ⟨B, hb, hc⟩ := hs
      obtain ⟨t, ht⟩ := (hf B hb).1
      have htn : t ≠ 0 := by rintro rfl; simp [ht] at hc
      exact Or.inl ⟨B, hb, hc, (checks_iff hc).mpr (ht ▸ fits_smul hf htn)⟩
    · push Not at hs
      exact Or.inr ⟨hs, (centered_iff hp hs).mp ⟨a,ha,hf⟩⟩
  · rintro ⟨P, _, hp, hcent | ⟨hz, hr⟩⟩
    · obtain ⟨B, _, hn, hf⟩ := hcent
      exact ⟨center B, hn, P, hp, (checks_iff hn).mp hf⟩
    · obtain ⟨a,hn,hf⟩ := (centered_iff hp hz).mpr hr
      exact ⟨a, hn, P, hp, hf⟩

private theorem sum_along {X a} (h : axis X a) : along a (∑ x ∈ X, x) := by
  classical
  obtain ⟨_, P, hp, hf⟩ := h
  have hm : (∑ x ∈ X, x) ∈ ℝ ∙ a := by
    rw [← hp.1, Finset.sum_biUnion hp.2.1]
    apply Submodule.sum_mem
    intro B hB
    change (∑ x ∈ B, x) ∈ ℝ ∙ a
    obtain ⟨s,hs⟩ := (hf B hB).1
    obtain h | h := B.eq_empty_or_nonempty
    · simp [h]
    have hn : (B.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr h
    apply Submodule.mem_span_singleton.mpr
    refine ⟨(B.card : ℝ) * s, ?_⟩
    rw [mul_smul, ← hs, center, smul_inv_smul₀ hn]
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp hm
  exact ⟨s, hs.symm⟩

private theorem mean_error {n : ℕ} (hn : n ≠ 0) (p q : Fin n → Point) (ε : ℝ)
    (h : ∀ i, ‖p i - q i‖ ≤ ε) : ‖mean p - mean q‖ ≤ ε := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [mean, mean, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul]
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le)]
  calc
    _ ≤ (n : ℝ)⁻¹ * (∑ i : Fin n, ε) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hp.le)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => h i))
    _ = ε := by simp [nsmul_eq_mul, hp.ne']

private theorem sum_unique {X a b} (ha : axis X a) (hb : axis X b)
    (hs : (∑ x ∈ X, x) ≠ 0) : along a b := by
  obtain ⟨t, ht⟩ := sum_along ha
  obtain ⟨r, hr⟩ := sum_along hb
  have hr' : r ≠ 0 := by rintro rfl; simp [hr] at hs
  refine ⟨r⁻¹ * t, ?_⟩
  rw [mul_smul, ← ht, hr, inv_smul_smul₀ hr']

private theorem normal_mean_error {n : ℕ} (hn : n ≠ 0) (p q : Fin n → Point)
    (ε : ℝ) (h : ∀ i, ‖p i - q i‖ ≤ ε) (u : Point) (hu : ‖u‖ = 1)
    (hperp : ⟪u, mean p⟫ = 0) : |⟪u, mean q⟫| ≤ ε := by
  have hnorm := norm_inner_le_norm (𝕜 := ℝ) u (mean p - mean q)
  rw [inner_sub_right, hperp, zero_sub, norm_neg, hu, one_mul, Real.norm_eq_abs] at hnorm
  exact hnorm.trans (mean_error hn p q ε h)


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]



theorem projected_dot (n u v : V) (hn : rdot n n = 1) :
    rdot (proj n u) (proj n v) = rdot u v - rdot u n * rdot v n := by
  unfold rdot proj at *
  simp only [rdot, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hn]
  rw [real_inner_comm v n]
  ring

theorem projected_dist (n p q : V) (hn : rdot n n = 1) :
    sqdist (proj n p) (proj n q) = sqdist p q - (rdot p n-rdot q n)^2 := by
  have hsub : proj n p - proj n q = proj n (p - q) := by
    simp only [proj, rdot, inner_sub_left, sub_smul]
    abel
  unfold sqdist
  rw [hsub, projected_dot n _ _ hn]
  simp only [rdot, inner_sub_left]
  ring

private theorem line_heights (x y z : ℝ)
    (h₁ : (x-y)^2 = (y-z)^2) (h₂ : (y-z)^2 = (z-x)^2) : x=y ∧ y=z := by
  have h : ((x-y)-(y-z))*((x-y)+(y-z))=0 := by nlinarith
  rcases mul_eq_zero.mp h with h | h
  · have hz : z=2*y-x := by linarith
    subst z
    have hc : (x-y)*(x-y)=0 := by nlinarith
    rcases mul_eq_zero.mp hc with hxy | hxy <;> constructor <;> linarith
  · have hc : z=x := by linarith
    subst z
    have hc' : (x-y)*(x-y)=0 := by nlinarith
    rcases mul_eq_zero.mp hc' with hxy | hxy <;> constructor <;> linarith

theorem triangle_iff (n p q r : V) (hn : rdot n n=1) (h : equilateral p q r) :
    equilateral (proj n p) (proj n q) (proj n r) ↔ rdot p n=rdot q n ∧ rdot q n=rdot r n := by
  unfold equilateral at *
  rw [projected_dist n p q hn, projected_dist n q r hn, projected_dist n r p hn]
  obtain ⟨ha, hb⟩ := h
  constructor
  · rintro ⟨hc, hd⟩
    apply line_heights <;> linarith
  · rintro ⟨hc, hd⟩
    simp [hc, hd, ha, hb]

/-- Adjacent sides u and v of a square project to perpendicular, equal-length sides
if and only if both original sides are already parallel to the viewing plane. -/
theorem square_iff (n u v : V) (hn : rdot n n=1)
    (hEq : rdot u u=rdot v v) (hOrtho : rdot u v=0) :
    (rdot (proj n u) (proj n u)=rdot (proj n v) (proj n v) ∧
      rdot (proj n u) (proj n v)=0) ↔ rdot u n=0 ∧ rdot v n=0 := by
  rw [projected_dot n u u hn, projected_dot n v v hn, projected_dot n u v hn]
  constructor
  · rintro ⟨ha, hb⟩
    have hprod : rdot u n*rdot v n=0 := by linarith
    rcases mul_eq_zero.mp hprod with h | h <;> constructor <;>
      nlinarith [sq_nonneg (rdot u n), sq_nonneg (rdot v n)]
  · rintro ⟨ha, hb⟩
    simp [ha, hb, hEq, hOrtho]


end RingSearchProof

open RingSearchProof in
theorem OMA.solution : type_of% @OMA.S_mo_226616.main := by
  refine ⟨search_complete, fun _ _ h => sum_along h, fun _ _ _ h g hs => sum_unique h g hs,
    fun n hn p q ε h => ⟨mean_error hn p q ε h, normal_mean_error hn p q ε h⟩, ?_⟩
  exact ⟨triangle_iff, square_iff⟩
