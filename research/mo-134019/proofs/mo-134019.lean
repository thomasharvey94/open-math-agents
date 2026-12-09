import OMAStatements.S_mo_134019

open MeasureTheory Matrix Finset Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal Pointwise Function

namespace OMA.S_mo_134019

theorem one_tilt_integral (s : ℝ) (hs : |s| < 1) :
    Integrable (oneTilt s) ∧ (∫ x, oneTilt s x) = oneNorm s := by
  have hlo : 0 < s + 1 := by linarith [(abs_lt.mp hs).1]
  have hhi : s - 1 < 0 := by linarith [(abs_lt.mp hs).2]
  have hpos : EqOn (oneTilt s) (fun x => Real.exp ((s - 1) * x)) (Ioi 0) := by
    intro x hx
    unfold oneTilt
    rw [abs_of_nonneg (le_of_lt hx)]
    congr 1
    ring
  have hneg : EqOn (oneTilt s) (fun x => Real.exp ((s + 1) * x)) (Iic 0) := by
    intro x hx
    unfold oneTilt
    rw [abs_of_nonpos hx]
    congr 1
    ring
  have hiPos : IntegrableOn (oneTilt s) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi hhi 0).congr_fun hpos.symm measurableSet_Ioi
  have hiNeg : IntegrableOn (oneTilt s) (Iic 0) :=
    (integrableOn_exp_mul_Iic hlo 0).congr_fun hneg.symm measurableSet_Iic
  have hi : Integrable (oneTilt s) := by
    simpa [← compl_Ioi] using hiPos.union hiNeg
  refine ⟨hi, ?_⟩
  rw [← integral_add_compl measurableSet_Ioi hi, compl_Ioi,
    setIntegral_congr_fun measurableSet_Ioi hpos, setIntegral_congr_fun measurableSet_Iic hneg,
    integral_exp_mul_Ioi hhi, integral_exp_mul_Iic hlo]
  simp only [mul_zero, Real.exp_zero, oneNorm]
  have hnorm : 1 - s ^ 2 ≠ 0 := by
    have h := mul_pos hlo (show 0 < 1 - s by linarith)
    nlinarith
  field_simp [hlo.ne', hhi.ne, hnorm]
  ring

theorem oneNorm_pos (s : ℝ) (hs : |s| < 1) : 0 < oneNorm s := by
  unfold oneNorm
  refine div_pos (by norm_num) ?_
  have h := abs_lt.mp hs
  nlinarith [mul_pos (show 0 < 1 - s by linarith [h.2]) (show 0 < 1 + s by linarith [h.1])]

theorem normalizer_pos {n : ℕ} (s : Vec n) (hs : ∀ i, |s i| < 1) : 0 < normalizer s :=
  Finset.prod_pos fun i _ => oneNorm_pos (s i) (hs i)

theorem oneDensity_integrable (s : ℝ) (hs : |s| < 1) : Integrable (oneDensity s) :=
  (one_tilt_integral s hs).1.div_const _

theorem oneDensity_nonnegative (s x : ℝ) (hs : |s| < 1) : 0 ≤ oneDensity s x :=
  div_nonneg (Real.exp_pos _).le (oneNorm_pos s hs).le

theorem oneProposal_univ (s : ℝ) (hs : |s| < 1) : IsProbabilityMeasure (oneProposal s) := by
  constructor
  rw [oneProposal, withDensity_apply _ .univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (oneDensity_integrable s hs)
      (ae_of_all _ fun x => oneDensity_nonnegative s x hs)]
  unfold oneDensity
  rw [integral_div, (one_tilt_integral s hs).2, div_self (oneNorm_pos s hs).ne']
  simp

theorem density_integral {n : ℕ} (s : Vec n) (hs : ∀ i, |s i| < 1) :
    Integrable (density s) ∧ (∫ x, density s x) = 1 := by
  constructor
  · exact (Integrable.fintype_prod (fun i => (one_tilt_integral (s i) (hs i)).1)).div_const _
  · unfold density
    rw [integral_div, integral_fintype_prod_volume_eq_prod]
    simp_rw [(one_tilt_integral _ (hs _)).2]
    exact div_self (normalizer_pos s hs).ne'

theorem density_nonnegative {n : ℕ} (s x : Vec n) (hs : ∀ i, |s i| < 1) :
    0 ≤ density s x := by
  exact div_nonneg (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le) (normalizer_pos s hs).le

theorem density_measurable {n : ℕ} (s : Vec n) : Measurable (density s) := by
  unfold density oneTilt
  fun_prop

theorem proposal_probability {n : ℕ} (s : Vec n) (hs : ∀ i, |s i| < 1) :
    IsProbabilityMeasure (proposal s) := by
  constructor
  rw [proposal, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (density_integral s hs).1
      (ae_of_all _ fun x => density_nonnegative s x hs), (density_integral s hs).2]
  simp

theorem proposal_product {n : ℕ} (s : Vec n) (hs : ∀ i, |s i| < 1) :
    proposal s = Measure.pi (fun i => oneProposal (s i)) := by
  let (i : Fin n) : IsProbabilityMeasure (oneProposal (s i)) := oneProposal_univ (s i) (hs i)
  symm
  apply Measure.pi_eq
  intro T hT
  have hm : MeasurableSet (Set.univ.pi T) := MeasurableSet.univ_pi hT
  rw [proposal, withDensity_apply _ hm, ← ofReal_integral_eq_lintegral_ofReal
    ((density_integral s hs).1.restrict) (ae_of_all _ fun x => density_nonnegative s x hs)]
  change ENNReal.ofReal (∫ x in Set.univ.pi T, density s x
    ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ))) = _
  rw [Measure.restrict_pi_pi]
  simp_rw [show ∀ x, density s x = ∏ i, oneDensity (s i) (x i) from fun x => by
    unfold density normalizer oneDensity
    rw [Finset.prod_div_distrib]]
  rw [integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg
    (fun i _ => integral_nonneg fun x => oneDensity_nonnegative (s i) x (hs i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [oneProposal, withDensity_apply _ (hT i), ← ofReal_integral_eq_lintegral_ofReal
    ((oneDensity_integrable (s i) (hs i)).restrict)
    (ae_of_all _ fun x => oneDensity_nonnegative (s i) x (hs i))]

theorem weight_bounds {n : ℕ} (A : Mat n) (c x : Vec n) (hA : QuadraticNonnegative A) :
    0 < weight A c x ∧ weight A c x ≤ 1 := by
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith [hA (x - c)])⟩

theorem quadratic_identity {n : ℕ} (A : Mat n) (b c x : Vec n) (hS : BilinearSymmetric A) :
    -(x ⬝ᵥ (A *ᵥ x)) / 2 + b ⬝ᵥ x - l1 x =
      (c ⬝ᵥ (A *ᵥ c)) / 2 + ((b - A *ᵥ c) ⬝ᵥ x - l1 x) -
        ((x - c) ⬝ᵥ (A *ᵥ (x - c))) / 2 := by
  rw [Matrix.mulVec_sub, dotProduct_sub]
  simp only [sub_dotProduct]
  rw [dotProduct_comm (A *ᵥ c) x, hS x c]
  ring

theorem original_factorization {n : ℕ} (A : Mat n) (b c x : Vec n)
    (hS : BilinearSymmetric A) (hs : ∀ i, |(b - A *ᵥ c) i| < 1) :
    original A b x =
      scale A c (b - A *ᵥ c) * (density (b - A *ᵥ c) x * weight A c x) := by
  unfold original scale density weight oneTilt
  rw [quadratic_identity A b c x hS, sub_eq_add_neg, Real.exp_add, Real.exp_add, ← Real.exp_sum]
  have hsum : (b - A *ᵥ c) ⬝ᵥ x - l1 x = ∑ i, ((b - A *ᵥ c) i * x i - |x i|) := by
    simp [dotProduct, l1, Finset.sum_sub_distrib]
  rw [hsum]
  field_simp [(normalizer_pos _ hs).ne']

theorem weight_measurable {n : ℕ} (A : Mat n) (c : Vec n) : Measurable (weight A c) := by
  unfold weight Matrix.mulVec dotProduct
  fun_prop

theorem evaluate_integral {n : ℕ} (A : Mat n) (b c : Vec n)
    (hS : BilinearSymmetric A) (hA : QuadraticNonnegative A) (hs : ∀ i, |(b - A *ᵥ c) i| < 1) :
    Integrable (original A b) ∧
      (∫ x, original A b x) = scale A c (b - A *ᵥ c) *
        ∫ x, weight A c x ∂proposal (b - A *ᵥ c) := by
  let s := b - A *ᵥ c
  have hp : IsProbabilityMeasure (proposal s) := proposal_probability s hs
  have hI : Integrable (weight A c) (proposal s) := by
    apply Integrable.of_bound (weight_measurable A c).aestronglyMeasurable 1
    exact ae_of_all _ fun x => by simpa [Real.norm_of_nonneg (weight_bounds A c x hA).1.le]
      using (weight_bounds A c x hA).2
  have hprod : Integrable (fun x => density s x * weight A c x) := by
    apply (density_integral s hs).1.mono' ((density_measurable s).mul
      (weight_measurable A c)).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      change ‖density s x * weight A c x‖ ≤ density s x
      rw [Real.norm_of_nonneg (mul_nonneg (density_nonnegative s x hs) (weight_bounds A c x hA).1.le)]
      exact mul_le_of_le_one_right (density_nonnegative s x hs) (weight_bounds A c x hA).2
  have hIdent : original A b = fun x => scale A c s * (density s x * weight A c x) := by
    funext x
    exact original_factorization A b c x hS hs
  refine ⟨by rw [hIdent]; exact hprod.const_mul _, ?_⟩
  rw [hIdent, integral_const_mul]
  congr 1
  unfold proposal
  rw [integral_withDensity_eq_integral_toReal_smul (density_measurable s).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (density_nonnegative s _ hs), smul_eq_mul]

theorem l1_pos {n : ℕ} {v : Vec n} (hv : v ≠ 0) : 0 < l1 v := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  exact (abs_pos.mpr hi).trans_le
    (Finset.single_le_sum (f := fun i => |v i|) (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i))

theorem strict_holder {n : ℕ} (s v : Vec n) (hs : ∀ i, |s i| < 1) (hv : v ≠ 0) :
    |s ⬝ᵥ v| < l1 v := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  unfold dotProduct l1
  apply (Finset.abs_sum_le_sum_abs _ _).trans_lt
  simp only [abs_mul]
  exact Finset.sum_lt_sum (fun j _ => mul_le_of_le_one_left (abs_nonneg _) (hs j).le)
    ⟨i, Finset.mem_univ i, mul_lt_of_lt_one_left (abs_pos.mpr hi) (hs i)⟩

private theorem onb_coefficients {n : ℕ} (f : Vec n →L[ℝ] ℝ) (x : Vec n) :
    f x = (fun i => f (Pi.single i (1 : ℝ))) ⬝ᵥ x := by
  have hx : (∑ i, x i • Pi.single i (1 : ℝ)) = x := by
    ext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  conv_lhs => rw [← hx]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem feasibility_iff {n : ℕ} (A : Mat n) (b : Vec n) (hS : BilinearSymmetric A) :
    (∃ c : Vec n, ∀ i, |(b - A *ᵥ c) i| < 1) ↔
      ∀ v : Vec n, v ≠ 0 → A *ᵥ v = 0 → |b ⬝ᵥ v| < l1 v := by
  classical
  constructor
  · rintro ⟨c, hc⟩ v hv hk
    have hz : (A *ᵥ c) ⬝ᵥ v = 0 := by
      rw [dotProduct_comm, hS v c, hk, dotProduct_zero]
    simpa [sub_dotProduct, hz] using strict_holder (b - A *ᵥ c) v hc hv
  · intro hnull
    let L : Submodule ℝ (Vec n) := LinearMap.range A.mulVecLin
    let U : Set (Vec n) := Metric.ball 0 1
    let C : Set (Vec n) := U + (L : Set (Vec n))
    have hU (x : Vec n) : x ∈ U ↔ ∀ i, |x i| < 1 := by
      simp only [U, Metric.mem_ball, dist_zero_right]
      simpa only [Real.norm_eq_abs] using (pi_norm_lt_iff (x := x) (by norm_num : (0 : ℝ) < 1))
    have h0 : 0 ∈ U := (hU 0).mpr (fun i => by norm_num)
    by_contra! hfail
    have hnb : b ∉ C := by
      rintro ⟨z, hz, y, ⟨c, hc⟩, hzy⟩
      change A *ᵥ c = y at hc
      have hb : b - A *ᵥ c = z := by rw [hc, ← hzy, add_sub_cancel_right]
      obtain ⟨i, hi⟩ := hfail c
      rw [hb] at hi
      exact (not_lt_of_ge hi) ((hU z).mp hz i)
    have hcon : Convex ℝ C := (convex_ball 0 1).add L.convex
    have hopen : IsOpen C := (Metric.isOpen_ball : IsOpen U).add_right
    obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hcon hopen hnb
    let v : Vec n := fun i => f (Pi.single i (1 : ℝ))
    have hrep (x : Vec n) : f x = v ⬝ᵥ x := onb_coefficients f x
    have hbpos : 0 < f b := by
      have hz : 0 ∈ C := by
        exact ⟨0, h0, 0, L.zero_mem, by simp⟩
      simpa using hf 0 hz
    have hv : v ≠ 0 := by
      intro hz
      have h := hrep b
      rw [hz, zero_dotProduct] at h
      linarith
    have hkill (y : Vec n) (hy : y ∈ L) : f y = 0 := by
      by_contra hyf
      let t : ℝ := (f b + 1) / f y
      have hmem : t • y ∈ C := ⟨0, h0, _, L.smul_mem t hy, by simp⟩
      have hh := hf _ hmem
      rw [map_smul, smul_eq_mul] at hh
      have ht : t * f y = f b + 1 := div_mul_cancel₀ _ hyf
      linarith
    have hker : A *ᵥ v = 0 := by
      ext i
      let e : Vec n := Pi.single i 1
      have he := hkill (A *ᵥ e) ⟨e, rfl⟩
      rw [hrep, hS] at he
      change (A *ᵥ v) i = 0
      simpa only [e, single_one_dotProduct] using he
    have hbound : f b < l1 v := by
      have h := hnull v hv hker
      rw [hrep, dotProduct_comm]
      exact (le_abs_self _).trans_lt h
    let t : ℝ := (f b + l1 v) / (2 * l1 v)
    have hvpos := l1_pos hv
    have ht0 : 0 < t := div_pos (by linarith) (by positivity)
    have ht1 : t < 1 := (div_lt_iff₀ (by positivity)).2 (by linarith)
    let z : Vec n := fun i => if 0 ≤ v i then t else -t
    have hzU : z ∈ U := (hU z).mpr (fun i => by
      dsimp [z]
      split <;> simpa [abs_of_pos ht0] using ht1)
    have hzC : z ∈ C := ⟨z, hzU, 0, L.zero_mem, by simp⟩
    have heval : f z = t * l1 v := by
      rw [hrep, dotProduct, l1, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [z]
      split
      · rw [abs_of_nonneg (by assumption)]
        ring
      · rw [abs_of_neg (by linarith)]
        ring
    have htEval : t * l1 v = (f b + l1 v) / 2 := by
      dsimp [t]
      field_simp [hvpos.ne']
    linarith [hf z hzC, heval, htEval]

theorem monotone_along_ray {n : ℕ} (A : Mat n) (b v x : Vec n) (t : ℝ)
    (hS : BilinearSymmetric A) (hk : A *ᵥ v = 0) (hb : l1 v ≤ b ⬝ᵥ v)
    (ht : 0 ≤ t) : original A b x ≤ original A b (x + t • v) := by
  have hAx : A *ᵥ (x + t • v) = A *ᵥ x := by
    change A.mulVecLin (x + t • v) = A.mulVecLin x
    rw [map_add, map_smul, mulVecLin_apply A v, hk, smul_zero, add_zero]
  have hcross : v ⬝ᵥ (A *ᵥ x) = 0 := by rw [hS v x, hk, dotProduct_zero]
  have hnorm : l1 (x + t • v) ≤ l1 x + t * l1 v := by
    unfold l1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    change |x i + t * v i| ≤ |x i| + t * |v i|
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg ht])
  have hb' := mul_le_mul_of_nonneg_left hb ht
  unfold original
  rw [Real.exp_le_exp, hAx, add_dotProduct, smul_dotProduct, hcross, smul_zero, add_zero,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  linarith

theorem divergent_ray {n : ℕ} (A : Mat n) (b v : Vec n) (hS : BilinearSymmetric A)
    (hv : v ≠ 0) (hk : A *ᵥ v = 0) (hb : l1 v ≤ b ⬝ᵥ v) :
    (∫⁻ x, ENNReal.ofReal (original A b x)) = ∞ := by
  have hcont : Continuous (original A b) := by
    unfold original l1 Matrix.mulVec dotProduct
    fun_prop
  have hz : original A b 0 = 1 := by simp [original, l1]
  have hu : IsOpen ((original A b) ⁻¹' Ioi (1 / 2)) := isOpen_Ioi.preimage hcont
  have hzero : (0 : Vec n) ∈ (original A b) ⁻¹' Ioi (1/2) := by simp [hz]; norm_num
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hu 0 hzero
  let q : ℕ → ℝ := fun k => (k : ℝ) * (3 * r / ‖v‖)
  let u : ℕ → Vec n := fun k => q k • v
  let S : ℕ → Set (Vec n) := fun k => Metric.ball (u k) r
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hq (k : ℕ) : 0 ≤ q k := by dsimp [q]; positivity
  have hsep (i j : ℕ) (hij : i ≠ j) : 3 * r ≤ dist (u i) (u j) := by
    have hh : 1 ≤ |(i : ℝ) - (j : ℝ)| := by
      rcases lt_or_gt_of_ne hij with h | h
      · rw [abs_of_nonpos (by exact sub_nonpos.mpr (by exact_mod_cast h.le))]
        have hh' : ((i : ℝ) + 1) ≤ j := by exact_mod_cast h
        linarith
      · rw [abs_of_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast h.le))]
        have hh' : ((j : ℝ) + 1) ≤ i := by exact_mod_cast h
        linarith
    simp only [u, dist_eq_norm, ← sub_smul, norm_smul, q, ← sub_mul, Real.norm_eq_abs, abs_mul]
    rw [abs_of_nonneg (by positivity : 0 ≤ 3 * r / ‖v‖), mul_assoc, div_mul_cancel₀ _ hnorm.ne']
    simpa using mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 3 * r)
  have hd : Pairwise (Disjoint on S) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hi hj => ?_
    have hi' : dist x (u i) < r := hi
    have hj' : dist x (u j) < r := hj
    have ht := dist_triangle (u i) x (u j)
    rw [dist_comm (u i) x] at ht
    linarith [hsep i j hij]
  have hh (k : ℕ) (x : Vec n) (hx : x ∈ S k) : 1 / 2 ≤ original A b x := by
    have hmem : x - u k ∈ Metric.ball 0 r := by
      simpa [S, Metric.mem_ball, dist_eq_norm] using hx
    have hg : 1 / 2 < original A b (x - u k) := hrsub hmem
    have he := monotone_along_ray A b v (x - u k) (q k) hS hk hb (hq k)
    change original A b (x - u k) ≤ original A b (x - u k + u k) at he
    exact hg.le.trans (by simpa using he)
  have hvol (k : ℕ) : volume (S k) = volume (Metric.ball (0 : Vec n) r) := by
    have he : S k = (fun x => -u k + x) ⁻¹' Metric.ball 0 r := by
      ext x
      simp [S, Metric.mem_ball, dist_eq_norm, sub_eq_add_neg, add_comm]
    rw [he, measure_preimage_add]
  let d := ENNReal.ofReal (1 / 2) * volume (Metric.ball (0 : Vec n) r)
  have hdpos : d ≠ 0 := mul_ne_zero (by norm_num) (Metric.measure_ball_pos volume 0 hr).ne'
  have hSm (k : ℕ) : MeasurableSet (S k) := measurableSet_ball
  apply top_unique
  calc
    ∞ = ∑' _ : ℕ, d := (ENNReal.tsum_const_eq_top_of_ne_zero hdpos).symm
    _ ≤ ∑' k : ℕ, ∫⁻ x in S k, ENNReal.ofReal (original A b x) := by
      apply ENNReal.tsum_le_tsum
      intro k
      rw [show d = ∫⁻ _ in S k, ENNReal.ofReal (1 / 2) by
        simp [d, Measure.restrict_apply, hvol]]
      exact setLIntegral_mono' (hSm k) fun x hx => ENNReal.ofReal_le_ofReal (hh k x hx)
    _ = ∫⁻ x in ⋃ k, S k, ENNReal.ofReal (original A b x) :=
      (lintegral_iUnion hSm hd _).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (original A b x) := lintegral_mono' Measure.restrict_le_self le_rfl

theorem finiteness_iff {n : ℕ} (A : Mat n) (b : Vec n) (hS : BilinearSymmetric A)
    (hA : QuadraticNonnegative A) :
    (∫⁻ x, ENNReal.ofReal (original A b x)) < ∞ ↔
      (∃ c : Vec n, ∀ i, |(b - A *ᵥ c) i| < 1) := by
  constructor
  · intro hfinite
    apply (feasibility_iff A b hS).mpr
    intro v hv hk
    by_contra! hbad
    by_cases hp : 0 ≤ b ⬝ᵥ v
    · rw [abs_of_nonneg hp] at hbad
      rw [divergent_ray A b v hS hv hk hbad] at hfinite
      exact (lt_irrefl _) hfinite
    · have hneg : l1 (-v) ≤ b ⬝ᵥ (-v) := by
        rw [abs_of_neg (lt_of_not_ge hp)] at hbad
        simpa [l1, dotProduct_neg] using hbad
      rw [divergent_ray A b (-v) hS (neg_ne_zero.mpr hv) (by rw [Matrix.mulVec_neg, hk, neg_zero]) hneg]
        at hfinite
      exact (lt_irrefl _) hfinite
  · rintro ⟨c, hc⟩
    have h := (evaluate_integral A b c hS hA hc).1.hasFiniteIntegral
    have hpos (x : Vec n) : 0 ≤ original A b x := (Real.exp_pos _).le
    simpa only [HasFiniteIntegral, Real.enorm_eq_ofReal_abs, abs_of_nonneg (hpos _)] using h

theorem bounded_mean_error {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : ℕ) (hN : 0 < N) (W : Fin N → Ω → ℝ) (p δ : ℝ)
    (hδ : 0 ≤ δ) (hI : iIndepFun W P) (hm : ∀ i, Measurable (W i))
    (hb : ∀ i ω, W i ω ∈ Icc (0 : ℝ) 1) (hmean : ∀ i, (∫ ω, W i ω ∂P) = p) :
    P.real {ω | δ ≤ |(∑ i, W i ω) / (N : ℝ) - p|} ≤
      2 * Real.exp (-2 * (N : ℝ) * δ ^ 2) := by
  let Y (i : Fin N) (ω : Ω) := W i ω - p
  have hY : iIndepFun Y P := hI.comp (fun _ x => x - p) (fun _ => measurable_id.sub_const _)
  have hG (i : Fin N) : HasSubgaussianMGF (Y i) ((1 / 2 : ℝ≥0) ^ 2) P := by
    have h := hasSubgaussianMGF_of_mem_Icc (μ := P) (hm i).aemeasurable (ae_of_all _ (hb i))
    simpa [Y, hmean] using h
  let S (ω : Ω) := ∑ i, Y i ω
  have hSum : HasSubgaussianMGF S (∑ _ : Fin N, (1 / 2 : ℝ≥0) ^ 2) P :=
    HasSubgaussianMGF.sum_of_iIndepFun hY (fun i _ => hG i)
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hNδ : 0 ≤ (N : ℝ) * δ := mul_nonneg hNr.le hδ
  have hplus := hSum.measure_ge_le hNδ
  have hminus := hSum.neg.measure_ge_le hNδ
  have hc : (∑ _ : Fin N, (1 / 2 : ℝ≥0) ^ 2 : ℝ≥0) = (N : ℝ≥0) / 4 := by
    simp [nsmul_eq_mul]
    ring
  have hExp : -((N : ℝ) * δ) ^ 2 / (2 * (↑(∑ _ : Fin N, (1 / 2 : ℝ≥0) ^ 2) : ℝ)) =
      -2 * (N : ℝ) * δ ^ 2 := by
    rw [hc]
    push_cast
    field_simp [hNr.ne']
    ring
  rw [hExp] at hplus hminus
  have hS (ω : Ω) : S ω = N * ((∑ i, W i ω) / (N : ℝ) - p) := by
    simp [S, Y, sum_sub_distrib, nsmul_eq_mul, mul_sub, mul_div_cancel₀ _ hNr.ne', mul_comm]
  let A := {ω | (N : ℝ) * δ ≤ S ω}
  let B := {ω | (N : ℝ) * δ ≤ -S ω}
  have hset : {ω | δ ≤ |(∑ i, W i ω) / (N : ℝ) - p|} ⊆ A ∪ B := by
    intro ω hω
    let z := (∑ i, W i ω) / (N : ℝ) - p
    change δ ≤ |z| at hω
    have he : S ω = N * z := hS ω
    by_cases hp : 0 ≤ z
    · left
      rw [abs_of_nonneg hp] at hω
      change (N : ℝ) * δ ≤ S ω
      rw [he]
      exact mul_le_mul_of_nonneg_left hω hNr.le
    · right
      rw [abs_of_neg (lt_of_not_ge hp)] at hω
      change (N : ℝ) * δ ≤ -S ω
      rw [he, ← mul_neg]
      exact mul_le_mul_of_nonneg_left hω hNr.le
  exact (measureReal_mono hset).trans ((measureReal_union_le A B).trans (by
    simpa [two_mul] using add_le_add hplus hminus))

theorem relative_bound (K estimate p ε : ℝ) (hK : 0 < K) (hε : ε < estimate)
    (h : |estimate - p| ≤ ε) : 0 < K * p ∧
      |K * estimate - K * p| / (K * p) ≤ ε / (estimate - ε) := by
  have hl : estimate - ε ≤ p := by linarith [(abs_le.mp h).2]
  have hp : 0 < p := (sub_pos.mpr hε).trans_le hl
  refine ⟨mul_pos hK hp, ?_⟩
  rw [← mul_sub, abs_mul, abs_of_pos hK, mul_div_mul_left _ _ hK.ne']
  have hn : 0 ≤ ε := (abs_nonneg _).trans h
  exact (div_le_div_of_nonneg_right h hp.le).trans
    (div_le_div_of_nonneg_left hn (sub_pos.mpr hε) hl)

theorem sample_normalizer_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (A : Mat n) (b c : Vec n)
    (hS : BilinearSymmetric A) (hA : QuadraticNonnegative A) (hs : ∀ i, |(b - A *ᵥ c) i| < 1)
    (N : ℕ) (hN : 0 < N) (X : Fin N → Ω → Vec n) (hX : iIndepFun X P)
    (hm : ∀ i, Measurable (X i)) (hLaw : ∀ i, HasLaw (X i) (proposal (b - A *ᵥ c)) P)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    P.real {ω | scale A c (b - A *ᵥ c) * δ ≤
      |scale A c (b - A *ᵥ c) * ((∑ i, weight A c (X i ω)) / (N : ℝ)) -
        (∫ x, original A b x)|} ≤ 2 * Real.exp (-2 * (N : ℝ) * δ ^ 2) := by
  let s := b - A *ᵥ c
  let W (i : Fin N) (ω : Ω) := weight A c (X i ω)
  have hW : iIndepFun W P := hX.comp (fun _ => weight A c) (fun _ => weight_measurable A c)
  have h := bounded_mean_error P N hN W (∫ x, weight A c x ∂proposal s) δ hδ hW
    (fun i => (weight_measurable A c).comp (hm i))
    (fun i ω => ⟨(weight_bounds A c (X i ω) hA).1.le, (weight_bounds A c (X i ω) hA).2⟩)
    (fun i => (hLaw i).integral_comp (weight_measurable A c).aestronglyMeasurable)
  have hK : 0 < scale A c s := mul_pos (Real.exp_pos _) (normalizer_pos s hs)
  rw [(evaluate_integral A b c hS hA hs).2]
  change P.real {ω | scale A c s * δ ≤
    |scale A c s * ((∑ i, W i ω) / (N : ℝ)) - scale A c s *
      (∫ x, weight A c x ∂proposal s)|} ≤ _
  have heq : {ω | scale A c s * δ ≤
      |scale A c s * ((∑ i, W i ω) / (N : ℝ)) - scale A c s *
        (∫ x, weight A c x ∂proposal s)|} =
      {ω | δ ≤ |(∑ i, W i ω) / (N : ℝ) - (∫ x, weight A c x ∂proposal s)|} := by
    ext ω
    change (scale A c s * δ ≤
      |scale A c s * ((∑ i, W i ω) / (N : ℝ)) - scale A c s *
        (∫ x, weight A c x ∂proposal s)|) ↔
      δ ≤ |(∑ i, W i ω) / (N : ℝ) - (∫ x, weight A c x ∂proposal s)|
    rw [← mul_sub, abs_mul, abs_of_pos hK]
    exact mul_le_mul_iff_right₀ hK
  rw [heq]
  exact h

private theorem solution_impl : type_of% @main := by
  intro n A b hS hA
  refine ⟨finiteness_iff A b hS hA, feasibility_iff A b hS, ?_, relative_bound⟩
  intro c s hs
  have hi := evaluate_integral A b c hS hA hs
  refine ⟨proposal_probability s hs, proposal_product s hs, hi.1, hi.2,
    fun x => weight_bounds A c x hA, ?_⟩
  intro Ω _ P _ N hN X hX hm hLaw δ hδ
  exact sample_normalizer_bound P A b c hS hA hs N hN X hX hm hLaw δ hδ

end OMA.S_mo_134019

theorem OMA.solution : type_of% @OMA.S_mo_134019.main :=
  OMA.S_mo_134019.solution_impl
