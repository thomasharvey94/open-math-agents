import OMAStatements.S_mo_441214

open OMA.S_mo_441214 Finset Set
open scoped BigOperators

section FiniteModel

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma energy_nonneg (u : ι → ℝ) : 0 ≤ energy u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma energy_zero {u : ι → ℝ} (hu : energy u = 0) (i : ι) : u i = 0 := by
  have hi : (u i)^2 ≤ energy u :=
    Finset.single_le_sum (f := fun i => (u i)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [hu] at hi
  nlinarith

private lemma energy_scale (u : ι → ℝ) (c : ℝ) :
    energy (fun i => c * u i) = c^2 * energy u := by
  simp only [energy, mul_pow, Finset.mul_sum]

omit [Fintype κ] in
private lemma score_scale (A : Matrix ι κ ℝ) (u : ι → ℝ) (c : ℝ) (j : κ) :
    score A (fun i => c * u i) j = c * score A u j := by
  simp only [score, Finset.mul_sum, mul_left_comm]

private lemma gain_scale (A : Matrix ι κ ℝ) (u : ι → ℝ) (c : ℝ) :
    gain A (fun i => c * u i) = c^2 * gain A u := by
  unfold gain
  have h : score A (fun i => c * u i) = fun j => c * score A u j :=
    funext (score_scale A u c)
  rw [h, energy_scale]

private lemma energy_parallelogram (u w : ι → ℝ) (c : ℝ) :
    energy (fun i => u i + c * w i) + energy (fun i => u i - c * w i) =
      2 * energy u + 2 * c^2 * energy w := by
  simp only [energy, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma gain_parallelogram (A : Matrix ι κ ℝ) (u w : ι → ℝ) (c : ℝ) :
    gain A (fun i => u i + c * w i) + gain A (fun i => u i - c * w i) =
      2 * gain A u + 2 * c^2 * gain A w := by
  have hplus : score A (fun i => u i + c * w i) = fun j => score A u j + c * score A w j := by
    ext j
    simp only [score, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
  have hminus : score A (fun i => u i - c * w i) = fun j => score A u j - c * score A w j := by
    ext j
    simp only [score, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm]
  unfold gain
  rw [hplus, hminus, energy_parallelogram]

private lemma continuous_energy : Continuous (energy : (ι → ℝ) → ℝ) := by
  unfold energy
  fun_prop

private lemma continuous_gain (A : Matrix ι κ ℝ) : Continuous (gain A) := by
  unfold gain energy score
  fun_prop

private lemma unit_set_compact : IsCompact {u : ι → ℝ | UnitNonneg u} := by
  have hclosed : IsClosed {u : ι → ℝ | UnitNonneg u} := by
    have eq : {u : ι → ℝ | UnitNonneg u} =
        (⋂ i, {u : ι → ℝ | 0 ≤ u i}) ∩ energy ⁻¹' ({1} : Set ℝ) := by
      ext u
      simp [UnitNonneg]
    rw [eq]
    exact (isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).inter
      (isClosed_singleton.preimage continuous_energy)
  apply (isCompact_Icc (a := (0 : ι → ℝ)) (b := (1 : ι → ℝ))).of_isClosed_subset hclosed
  intro u hu
  refine ⟨hu.1, ?_⟩
  intro i
  have hi : (u i)^2 ≤ energy u :=
    Finset.single_le_sum (f := fun i => (u i)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [hu.2] at hi
  change u i ≤ 1
  nlinarith [hu.1 i]

private lemma unit_set_nonempty [Nonempty ι] : {u : ι → ℝ | UnitNonneg u}.Nonempty := by
  classical
  let i₀ : ι := Classical.choice inferInstance
  refine ⟨fun i => if i = i₀ then 1 else 0, fun i => by dsimp; split <;> norm_num, ?_⟩
  simp [energy]

private lemma homogeneous_bound {A : Matrix ι κ ℝ} {omega : ℝ}
    (h : ∀ u, UnitNonneg u → gain A u ≤ omega) (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) :
    gain A z ≤ omega * energy z := by
  rcases (energy_nonneg z).eq_or_lt with he | he
  · have hz0 : z = 0 := funext (energy_zero he.symm)
    subst z
    simp [gain, energy, score]
  · let s := Real.sqrt (energy z)
    have hs : 0 < s := Real.sqrt_pos_of_pos he
    have hs2 : s^2 = energy z := Real.sq_sqrt he.le
    have hn : UnitNonneg (fun i => s⁻¹ * z i) := by
      refine ⟨fun i => mul_nonneg (inv_nonneg.mpr hs.le) (hz i), ?_⟩
      rw [energy_scale, inv_pow, hs2, inv_mul_cancel₀ he.ne']
    have hh := h _ hn
    rw [gain_scale, inv_pow, hs2, ← div_eq_inv_mul, div_le_iff₀ he] at hh
    exact hh

omit [Fintype ι] in
private lemma finite_radius (S : Finset ι) (b : ι → ℝ) (hb : ∀ i ∈ S, 0 < b i) :
    ∃ c > 0, ∀ i ∈ S, c ≤ b i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert j T hj ih =>
    obtain ⟨c, hc, hsmall⟩ := ih (fun i hi => hb i (mem_insert_of_mem hi))
    refine ⟨min c (b j), lt_min hc (hb j (mem_insert_self j T)), ?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hsmall i hi)

private lemma face_bound (A : Matrix ι κ ℝ) {u : ι → ℝ} (hu : UnitNonneg u)
    (hmax : ∀ z, UnitNonneg z → gain A z ≤ gain A u)
    (S : Finset ι) (hS : ∀ i, 0 < u i ↔ i ∈ S)
    (w : ι → ℝ) (hw : ∀ i ∉ S, w i = 0) : gain A w ≤ gain A u * energy w := by
  obtain ⟨c, hc, hsmall⟩ := finite_radius S (fun i => u i / (1+|w i|))
    (fun i hi => div_pos ((hS i).mpr hi) (by positivity))
  have hboth (i : ι) : 0 ≤ u i + c * w i ∧ 0 ≤ u i - c * w i := by
    by_cases hi : i ∈ S
    · have hs := (le_div_iff₀ (show 0 < 1 + |w i| by positivity)).mp (hsmall i hi)
      have ha := mul_le_mul_of_nonneg_left (le_abs_self (w i)) hc.le
      have hb := mul_le_mul_of_nonneg_left (neg_abs_le (w i)) hc.le
      constructor <;> linarith
    · simp [hw i hi, hu.1 i]
  have hp := homogeneous_bound hmax (fun i => u i + c * w i) (fun i => (hboth i).1)
  have hn := homogeneous_bound hmax (fun i => u i - c * w i) (fun i => (hboth i).2)
  have hs := add_le_add hp hn
  rw [← mul_add, gain_parallelogram, energy_parallelogram, hu.2] at hs
  have hd : (2*c^2) * gain A w ≤ (2*c^2) * (gain A u * energy w) := by nlinarith
  exact le_of_mul_le_mul_left hd (by positivity)

private lemma unit_loss (A : Matrix ι κ ℝ) {u : ι → ℝ} (hu : energy u = 1) (v : κ → ℝ) :
    loss A u v = squaredFrobenius A - gain A u + energy (fun j => v j - score A u j) := by
  have hi (j : κ) : (∑ i, (A i j - u i * v j)^2) =
      (∑ i, (A i j)^2) - 2 * score A u j * v j + energy u * (v j)^2 := by
    unfold score energy
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [loss, hi, squaredFrobenius, gain, energy,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (∑ i, (u i)^2) = 1 from hu]
  ring

private lemma loss_from_maximum (A : Matrix ι κ ℝ) {u : ι → ℝ} (hu : UnitNonneg u)
    (hmax : ∀ z, UnitNonneg z → gain A z ≤ gain A u) :
    OptimalLoss A (squaredFrobenius A - gain A u) := by
  constructor
  · intro w hw v
    rcases (energy_nonneg w).eq_or_lt with he | he
    · have hw0 : w = 0 := funext (energy_zero he.symm)
      subst w
      simpa [loss, gain, squaredFrobenius] using
        (sub_le_self (squaredFrobenius A) (energy_nonneg (score A u)))
    · let s := Real.sqrt (energy w)
      have hs : 0 < s := Real.sqrt_pos_of_pos he
      let w' (i : ι) := s⁻¹ * w i
      let v' (j : κ) := s * v j
      have hw' : UnitNonneg w' := by
        refine ⟨fun i => mul_nonneg (inv_nonneg.mpr hs.le) (hw i), ?_⟩
        change energy (fun i => s⁻¹ * w i) = 1
        rw [energy_scale, inv_pow, show s^2 = energy w from Real.sq_sqrt he.le,
          inv_mul_cancel₀ he.ne']
      have heq : loss A w v = loss A w' v' := by
        unfold loss
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [w', v']
        rw [show s⁻¹ * w i * (s * v j) = w i * v j by field_simp]
      rw [heq, unit_loss A hw'.2]
      linarith [hmax w' hw', energy_nonneg (fun j => v' j - score A w' j)]
  · refine ⟨u, hu, ?_⟩
    rw [unit_loss A hu.2]
    simp [energy]

private lemma optimum_exists [Nonempty ι] (A : Matrix ι κ ℝ) :
    ∃ S : Finset ι, ∃ omega : ℝ, FaceTop A S omega ∧
      (∀ T μ, FaceTop A T μ → μ ≤ omega) ∧ OptimalLoss A (squaredFrobenius A - omega) := by
  classical
  obtain ⟨u, hu, hu_max⟩ := unit_set_compact.exists_isMaxOn unit_set_nonempty
    (continuous_gain A).continuousOn
  have hmax (z : ι → ℝ) (hz : UnitNonneg z) : gain A z ≤ gain A u := hu_max hz
  let S := univ.filter (fun i => 0 < u i)
  have hS (i : ι) : 0 < u i ↔ i ∈ S := by simp [S]
  refine ⟨S, gain A u, ⟨u, hu, hS, rfl, face_bound A hu hmax S hS⟩, ?_,
    loss_from_maximum A hu hmax⟩
  intro T μ hT
  obtain ⟨z, hz, _, rfl, _⟩ := hT
  exact hmax z hz

end FiniteModel

section Stability

open scoped Matrix.Norms.Frobenius

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma matrix_norm (A : Matrix ι κ ℝ) : ‖A‖ = Real.sqrt (squaredFrobenius A) := by
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow, squaredFrobenius, Finset.sum_comm]
  simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma matrix_loss_norm (A : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    Real.sqrt (loss A u v) = ‖A - Matrix.of (fun i j => u i * v j)‖ := by
  rw [matrix_norm]
  rfl

private lemma residual_one_sided {A B : Matrix ι κ ℝ} {e f : ℝ}
    (hA : OptimalLoss A e) (hB : OptimalLoss B f) : Real.sqrt e ≤ Real.sqrt f + ‖A-B‖ := by
  obtain ⟨u, hu, hv⟩ := hB.2
  let C : Matrix ι κ ℝ := Matrix.of (fun i j => u i * score B u j)
  have hC : ‖B-C‖ = Real.sqrt f := by
    rw [← hv]
    exact (matrix_loss_norm B u (score B u)).symm
  calc
    Real.sqrt e ≤ Real.sqrt (loss A u (score B u)) := Real.sqrt_le_sqrt (hA.1 u hu.1 _)
    _ = ‖A-C‖ := matrix_loss_norm A u _
    _ ≤ ‖A-B‖ + ‖B-C‖ := by
      rw [← sub_add_sub_cancel A B C]
      exact norm_add_le _ _
    _ = Real.sqrt f + ‖A-B‖ := by rw [hC, add_comm]

private lemma residual_stable {A B : Matrix ι κ ℝ} {e f : ℝ}
    (hA : OptimalLoss A e) (hB : OptimalLoss B f) :
    |Real.sqrt e - Real.sqrt f| ≤ Real.sqrt (squaredFrobenius (A - B)) := by
  have hAB := residual_one_sided hA hB
  have hBA := residual_one_sided hB hA
  rw [norm_sub_rev B A] at hBA
  rw [← matrix_norm, abs_le]
  constructor <;> linarith

private lemma gram_gain (A : Matrix ι κ ℝ) (u : ι → ℝ) :
    (∑ i, u i * gram A u i) = gain A u := by
  unfold gram gain energy
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul, pow_two]
  congr 1
  simp only [score, mul_comm]

private lemma ray_condition (A : Matrix ι κ ℝ) {τ : ℝ} {u : ι → ℝ} (hτ : 0 ≤ τ)
    (hu : UnitNonneg u) (hg : 0 < gain A u) :
    ProjectedRay A τ u u ↔
      (∀ i, 0 < u i → gram A u i = gain A u * u i) ∧
      (∀ i, u i = 0 → gram A u i ≤ 0) := by
  constructor
  · rintro ⟨r, hr, hh⟩
    have hactive (i : ι) (hi : 0 < u i) : gram A u i = (r-τ) * u i := by
      have hpos : 0 < gram A u i + τ * u i := by
        by_contra! hbad
        have hzero := hh i
        rw [max_eq_left hbad] at hzero
        exact (mul_pos hr hi).ne' hzero.symm
      have he := hh i
      rw [max_eq_right hpos.le] at he
      linarith
    have hoff (i : ι) (hi : u i = 0) : gram A u i ≤ 0 := by
      have he := hh i
      rw [hi, mul_zero, mul_zero, add_zero] at he
      exact (le_max_right 0 _).trans_eq he
    have hsum : gain A u = r-τ := by
      rw [← gram_gain]
      calc
        _ = ∑ i, (r-τ) * (u i)^2 := by
          apply Finset.sum_congr rfl
          intro i _
          rcases (hu.1 i).eq_or_lt with hi | hi
          · simp [hi.symm]
          · rw [hactive i hi]; ring
        _ = _ := by rw [← Finset.mul_sum, ← energy, hu.2, mul_one]
    exact ⟨fun i hi => by rw [hsum]; exact hactive i hi, hoff⟩
  · rintro ⟨hactive, hoff⟩
    refine ⟨gain A u + τ, by linarith, fun i => ?_⟩
    rcases (hu.1 i).eq_or_lt with hi | hi
    · rw [show u i = 0 from hi.symm, mul_zero, mul_zero, add_zero, max_eq_left (hoff i hi.symm)]
    · rw [hactive i hi, ← add_mul, max_eq_right (mul_nonneg (by linarith) hi.le)]

private lemma shift_optima_and_rays (A : Matrix ι κ ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (u : ι → ℝ) (hu : UnitNonneg u) :
    (∀ w, UnitNonneg w →
      (gain A w ≤ gain A u ↔ gain A w + τ * energy w ≤ gain A u + τ * energy u)) ∧
    (0 < gain A u → (ProjectedRay A τ u u ↔ ProjectedRay A 0 u u)) := by
  constructor
  · intro w hw
    rw [hu.2, hw.2]
    exact (add_le_add_iff_right _).symm
  · intro hg
    rw [ray_condition A hτ hu hg, ray_condition A le_rfl hu hg]

end Stability

private lemma example_gram_zero (δ x y : ℝ) :
    gram (skewExample δ) ![x,y] 0 = 4*x-2*y := by
  simp [gram, score, skewExample, Fin.sum_univ_two]
  ring

private lemma example_gram_one (δ x y : ℝ) :
    gram (skewExample δ) ![x,y] 1 = -2*x+(1+δ^2)*y := by
  simp [gram, score, skewExample, Fin.sum_univ_two]
  ring

private lemma example_gain (δ x y : ℝ) :
    gain (skewExample δ) ![x,y] = (2*x-y)^2+(δ*y)^2 := by
  simp [gain, energy, score, skewExample, Fin.sum_univ_two, sub_eq_add_neg]

private lemma trapped_cone (δ τ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hτ : 0 ≤ τ) :
    (skewExample δ).det = 2 * δ ∧
    ∃ u : Fin 2 → ℝ, UnitNonneg u ∧ (∀ i, 0 < u i) ∧
      ProjectedRay (skewExample δ) τ u ![0, 1] ∧
      ProjectedRay (skewExample δ) τ ![0, 1] ![0, 1] ∧
      gain (skewExample δ) ![0, 1] < gain (skewExample δ) ![1, 0] := by
  have hk : 0 < 4 + τ := by linarith
  let x := (4+τ)⁻¹
  have hx : 0 < x := inv_pos.mpr hk
  have hxmul : (4+τ)*x = 1 := mul_inv_cancel₀ hk.ne'
  have hxsmall : x ≤ 1/4 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
    nlinarith [mul_nonneg hτ hx.le]
  let c := (Real.sqrt (x^2+1))⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos_of_pos (by positivity))
  refine ⟨by simp [skewExample, Matrix.det_fin_two], ![c*x,c], ?_, ?_, ?_, ?_, ?_⟩
  · have hunit : c^2 * (x^2+1) = 1 := by
      dsimp only [c]
      rw [inv_pow, Real.sq_sqrt (by positivity : 0 ≤ x^2+1), inv_mul_cancel₀ (by positivity)]
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i <;> simp [hc.le, hx.le, mul_nonneg]
    · simp only [energy, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [hunit]
  · intro i
    fin_cases i <;> simp [hc, hx]
  · refine ⟨c * (-2*x + (1+δ^2+τ)), mul_pos hc (by nlinarith [sq_nonneg δ]), ?_⟩
    intro i
    fin_cases i
    · change max 0 (gram (skewExample δ) ![c*x,c] 0 + τ * (c*x)) = _
      rw [example_gram_zero]
      have he : 4*(c*x)-2*c+τ*(c*x) = -c := by linear_combination c * hxmul
      rw [he, max_eq_left (neg_nonpos.mpr hc.le)]
      simp
    · change max 0 (gram (skewExample δ) ![c*x,c] 1 + τ*c) = _
      rw [example_gram_one]
      have he : -2*(c*x)+(1+δ^2)*c+τ*c = c * (-2*x+(1+δ^2+τ)) := by ring
      rw [he, max_eq_right (mul_nonneg hc.le (by nlinarith [sq_nonneg δ]))]
      simp
  · refine ⟨1+δ^2+τ, by positivity, ?_⟩
    intro i
    fin_cases i
    · change max 0 (gram (skewExample δ) ![0,1] 0 + τ * 0) = _
      rw [example_gram_zero]
      norm_num
    · change max 0 (gram (skewExample δ) ![0,1] 1 + τ * 1) = _
      rw [example_gram_one]
      change max 0 (-2 * 0 + (1 + δ^2) * 1 + τ * 1) = (1+δ^2+τ) * 1
      simp only [mul_zero, mul_one, zero_add]
      exact max_eq_right (by positivity)
  · rw [example_gain, example_gain]
    nlinarith [mul_nonneg hδ.le (show 0 ≤ 1-δ by linarith)]

private lemma shift_ratio (a b τ : ℝ) (hb : 0 ≤ b) (hba : b < a) (hτ : 0 < τ) :
    b/a < (b+τ)/(a+τ) := by
  rw [div_lt_div_iff₀ (hb.trans_lt hba) (by linarith : 0 < a+τ)]
  nlinarith [mul_pos (sub_pos.mpr hba) hτ]

theorem OMA.solution : type_of% @OMA.S_mo_441214.main := by
  refine ⟨?_, ?_, ?_, trapped_cone, shift_ratio⟩
  · intro m n hm A
    let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact optimum_exists A
  · intro m n A B e f he hf
    exact residual_stable he hf
  · intro m n A τ hτ u hu
    exact shift_optima_and_rays A hτ u hu
