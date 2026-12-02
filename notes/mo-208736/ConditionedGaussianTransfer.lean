import Mathlib

/-!
# Large deviations under simultaneous subset constraints

Source: TLeble (Thomas Leblé), https://mathoverflow.net/questions/208736
(CC BY-SA 3.0). The author's comment specifies the uniform cube conditioned
on the joint event. The exact support and the probability lower bound apply
to arbitrary positive cardinality-dependent constraint profiles.
Formalization: @thomasharvey94.
-/

section
namespace ConditionedSums
open MeasureTheory ProbabilityTheory Set
open scoped Pointwise ENNReal
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem cap_volume (μ:Measure E) [μ.IsAddHaarMeasure] {K:Set E} (hK:Convex ℝ K)
    (hsym:∀ x∈K,-x∈K) (L:E→ₗ[ℝ]ℝ) {v:E} (hv:v∈K) {t:ℝ} (ht:0 ≤ t) (ht':t ≤ 1) :
    ENNReal.ofReal ((1-t)^Module.finrank ℝ E)*μ K ≤ 2*μ (K∩{x | t*L v ≤ L x}) := by
  let A:=K∩{x|0 ≤ L x}
  have hcover:K⊆A∪(-A) := by
    intro x hx
    by_cases h:0≤L x
    · exact Or.inl ⟨hx,h⟩
    · exact Or.inr (show -x∈A from ⟨hsym x hx,by simpa using le_of_not_ge h⟩)
  have hhalf:μ K ≤ 2*μ A := by
    calc
      _ ≤ μ A + μ (-A) := (measure_mono hcover).trans (measure_union_le _ _)
      _ = _ := by simp [two_mul]
  have htent : (t • v) +ᵥ ((1-t) • A) ⊆ K∩{x|t*L v≤L x} := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    change t • v+(1-t) • x∈K ∧ t*L v≤L (t • v+(1-t) • x)
    refine ⟨hK hv hx.1 ht (sub_nonneg.mpr ht') (by ring),?_⟩
    simp only [map_add,map_smul,smul_eq_mul]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ht') hx.2)
  have hc:=measure_mono (μ:=μ) htent
  rw [measure_vadd,μ.addHaar_smul_of_nonneg (sub_nonneg.mpr ht')] at hc
  calc
    _ ≤ ENNReal.ofReal ((1-t)^Module.finrank ℝ E)*(2*μ A) := by gcongr
    _ = 2*(ENNReal.ofReal ((1-t)^Module.finrank ℝ E)*μ A) := by ring
    _ ≤ _ := by gcongr

theorem cap_probability (μ:Measure E) [μ.IsAddHaarMeasure] {K:Set E} (hKm:MeasurableSet K)
    (hk0:μ K≠0) (hkf:μ K≠⊤) (hK:Convex ℝ K) (hsym:∀ x∈K,-x∈K)
    (L:E→ₗ[ℝ]ℝ) {v:E} (hv:v∈K) {t:ℝ} (ht:0 ≤ t) (ht':t≤1) :
    (1-t)^Module.finrank ℝ E/2 ≤ (cond μ K).real {x|t*L v≤L x} := by
  have hc:=cap_volume μ hK hsym L hv ht ht'
  have hf:μ (K∩{x|t*L v≤L x})≠⊤:=ne_top_of_le_ne_top hkf (measure_mono inter_subset_left)
  have hh:=ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hf) hc
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr ht') _),
    ENNReal.toReal_ofNat] at hh
  rw [measureReal_def,cond_apply hKm,ENNReal.toReal_mul,ENNReal.toReal_inv,←div_eq_inv_mul,
    le_div_iff₀ (ENNReal.toReal_pos hk0 hkf)]
  linarith

end ConditionedSums



end

section
namespace ConditionedSums
open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal
abbrev V (n:ℕ) := Fin n→ℝ
def cube (n:ℕ) : Set (V n) := Set.univ.pi (fun _=>Set.Icc (-1) 1)
def K (n k₀:ℕ) (f:ℕ→ℝ) : Set (V n) :=
  {x| x∈cube n ∧ ∀ s:Finset (Fin n), k₀ ≤ s.card → |∑ i∈s,x i| ≤ f s.card}
noncomputable def L (n:ℕ) : V n →ₗ[ℝ] ℝ := ∑ i:Fin n, LinearMap.proj i
theorem L_apply {n:ℕ} (x:V n) : L n x=∑ i,x i := by simp [L]

noncomputable def caps (n k₀:ℕ) (f:ℕ→ℝ) :=
  insert (1:ℝ) ((Finset.Icc k₀ n).image fun k=>f k/(k:ℝ))
noncomputable def c (n k₀:ℕ) (f:ℕ→ℝ) := (caps n k₀ f).min' (insert_nonempty _ _)
theorem c_le_one (n k₀:ℕ) (f:ℕ→ℝ) : c n k₀ f≤1 := min'_le _ _ (mem_insert_self _ _)
theorem c_le_cap {n k₀ k:ℕ} (f:ℕ→ℝ) (hl:k₀≤k) (hr:k≤n) :
    c n k₀ f ≤ f k/(k:ℝ) := min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hl,hr⟩)))
theorem c_pos {n k₀:ℕ} (hk:0<k₀) {f:ℕ→ℝ} (hf:∀ k,k₀≤k→k≤n→0<f k) : 0<c n k₀ f := by
  have hc: c n k₀ f ∈ caps n k₀ f:=min'_mem _ _
  rcases mem_insert.mp hc with h|h
  · rw [h];norm_num
  · obtain ⟨k,hk',he⟩:=mem_image.mp h
    rcases Finset.mem_Icc.mp hk' with ⟨hl,hr⟩
    rw [←he]
    exact div_pos (hf k hl hr) (Nat.cast_pos.mpr (hk.trans_le hl))

theorem cube_le (n:ℕ) {x:V n} (h:x∈cube n) (i:Fin n) : x i≤1 := (h i (mem_univ i)).2

theorem box_inside {n k₀:ℕ} (hk:0<k₀) (f:ℕ→ℝ) {x:V n} (hx:∀ i,|x i|≤c n k₀ f) : x∈K n k₀ f := by
  constructor
  · intro i _
    exact abs_le.mp ((hx i).trans (c_le_one _ _ _))
  · intro s hs
    have hsn:s.card≤n:=by simpa using card_le_univ s
    have hpos:0<(s.card:ℝ):=Nat.cast_pos.mpr (hk.trans_le hs)
    calc
      _ ≤ ∑ i∈s, |x i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i∈s, c n k₀ f := sum_le_sum fun i _=>hx i
      _ = c n k₀ f*(s.card:ℝ) := by simp [mul_comm]
      _ ≤ _ := (le_div_iff₀ hpos).mp (c_le_cap f hs hsn)

theorem support_upper {n k₀:ℕ} (hn:0<n) (hk:0<k₀) (f:ℕ→ℝ)
    {x:V n} (hx:x∈K n k₀ f) : L n x ≤ (n:ℝ)*c n k₀ f := by
  have hn':0<(n:ℝ):=Nat.cast_pos.mpr hn
  have hmean:L n x/(n:ℝ) ≤ c n k₀ f := by
    apply le_min'
    intro v hv
    rcases mem_insert.mp hv with hv|hv
    · rw [hv,div_le_iff₀ hn',L_apply,one_mul]
      simpa using Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin n) _=>cube_le n hx.1 i)
    · obtain ⟨k,hk',rfl⟩:=mem_image.mp hv
      obtain ⟨hl,hr⟩:=Finset.mem_Icc.mp hk'
      have hk':0<(k:ℝ):=Nat.cast_pos.mpr (hk.trans_le hl)
      have hncard:k≤(Finset.univ:Finset (Fin n)).card:=by simpa using hr
      obtain ⟨s,-,hs⟩:=Finset.exists_subset_card_eq hncard
      haveI : NeZero n:=⟨hn.ne'⟩
      have hsum (i:Fin n) : ∑ j∈s,x (j+i)≤ f k := by
        let e:Fin n ≃ Fin n:=Equiv.addRight i
        have hc:(s.map e.toEmbedding).card=k:=by simp [hs]
        have h:=hx.2 (s.map e.toEmbedding) (by rwa [hc])
        calc
          _ = ∑ j∈s.map e.toEmbedding,x j := by simp [e]
          _ ≤ _ := (le_abs_self _).trans (by simpa [hc] using h)
      have htot:=Finset.sum_le_sum (s:=Finset.univ) fun (i:Fin n) _=>hsum i
      rw [Finset.sum_comm] at htot
      have he (j:Fin n) : ∑ i:Fin n,x (j+i) = ∑ i:Fin n,x i := Equiv.sum_comp (Equiv.addLeft j) _
      simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hs,←L_apply] at htot
      rw [div_le_div_iff₀ hn' hk']
      nlinarith
  exact (mul_comm (n:ℝ) _ ▸ (div_le_iff₀ hn').mp hmean)

end ConditionedSums

end

section
namespace ConditionedSums
open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

theorem cube_meas (n:ℕ) : MeasurableSet (cube n) := MeasurableSet.univ_pi fun _=>measurableSet_Icc
theorem cube_vol (n:ℕ) : volume (cube n)=(2:ℝ≥0∞)^n := by
  rw [cube,volume_pi_pi]
  norm_num [Real.volume_Icc]

noncomputable def iid (n:ℕ) : Measure (V n) :=
  Measure.pi fun _:Fin n=>cond (volume:Measure ℝ) (Icc (-1) 1)
theorem iid_cube (n:ℕ) : iid n=cond (volume:Measure (V n)) (cube n) := by
  apply Measure.pi_eq
  intro s hs
  rw [cond_apply (cube_meas n),cube]
  simp only [←Set.pi_inter_distrib,volume_pi_pi,cond_apply measurableSet_Icc,Finset.prod_mul_distrib,
    Finset.prod_const,card_univ,Fintype.card_fin,ENNReal.inv_pow]

theorem K_meas (n k₀:ℕ) (f:ℕ→ℝ) : MeasurableSet (K n k₀ f) := by
  change MeasurableSet (cube n∩{x:V n | ∀ s:Finset (Fin n), k₀ ≤ s.card → |∑ i∈s,x i|≤f s.card})
  apply (cube_meas n).inter
  simp only [setOf_forall]
  apply MeasurableSet.iInter
  intro s
  apply MeasurableSet.iInter
  intro _
  apply measurableSet_le _ measurable_const
  fun_prop

theorem K_symm {n k₀:ℕ} {f:ℕ→ℝ} (x:V n) (hx:x∈K n k₀ f) : -x∈K n k₀ f := by
  constructor
  · intro i h
    obtain ⟨h1,h2⟩:=hx.1 i h
    exact ⟨by change -1 ≤ -x i;linarith,by change -x i≤1;linarith⟩
  · intro s hs
    simpa only [Pi.neg_apply,sum_neg_distrib,abs_neg] using hx.2 s hs

theorem K_convex (n k₀:ℕ) (f:ℕ→ℝ) : Convex ℝ (K n k₀ f) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i h
    exact convex_Icc _ _ (hx.1 i h) (hy.1 i h) ha hb hab
  · intro s hs
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,←mul_sum]
    calc
      _ ≤ |a*(∑ i∈s,x i)|+|b*(∑ i∈s,y i)| := abs_add_le _ _
      _ ≤ a*f s.card+b*f s.card := by
        rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
        gcongr <;> first | exact hx.2 s hs | exact hy.2 s hs
      _ = _ := by rw [←add_mul,hab,one_mul]

theorem law_eq (n k₀:ℕ) (f:ℕ→ℝ) : cond (iid n) (K n k₀ f)=cond volume (K n k₀ f) := by
  rw [iid_cube,cond_cond_eq_cond_inter' (cube_meas _) (K_meas _ _ _) (by rw [cube_vol];finiteness)]
  congr 1
  exact inter_eq_right.mpr fun _ hx=>hx.1

theorem finite_volume (n k₀:ℕ) (f:ℕ→ℝ) : volume (K n k₀ f) ≠ ⊤ :=
  ne_top_of_le_ne_top (show volume (cube n)≠⊤ by rw [cube_vol];finiteness)
    (measure_mono fun _ hx=>hx.1)

theorem pos_volume {n k₀:ℕ} (hk:0<k₀) {f:ℕ→ℝ} (hf:∀ k,k₀≤k→k≤n→0<f k) :
    0<volume (K n k₀ f) := by
  let a:=c n k₀ f
  have ha:0<a:=c_pos hk hf
  let B:Set (V n):=Set.univ.pi fun _=>Icc (-a) a
  have hB:B⊆K n k₀ f := fun x hx=>box_inside hk f (fun i=>abs_le.mpr (hx i (mem_univ i)))
  apply lt_of_lt_of_le _ (measure_mono hB)
  change 0<volume (Set.univ.pi (fun _:Fin n=>Icc (-a) a))
  rw [volume_pi_pi]
  simp only [Real.volume_Icc,prod_const,card_univ,Fintype.card_fin]
  exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by linarith)).ne')

theorem optimal {n k₀:ℕ} (hn:0<n) (hk:0<k₀) {f:ℕ→ℝ} (hf:∀ k,k₀≤k→k≤n→0<f k) :
    IsGreatest (L n '' K n k₀ f) ((n:ℝ)*c n k₀ f) := by
  refine ⟨⟨fun _=>c n k₀ f,box_inside hk f (fun _=>by simp [abs_of_pos (c_pos hk hf)]),?_⟩,?_⟩
  · simp [L_apply]
  · rintro _ ⟨x,hx,rfl⟩
    exact support_upper hn hk f hx

theorem finite_tail {n k₀:ℕ} (hn:0<n) (hk:0<k₀) {f:ℕ→ℝ} (hf:∀ k,k₀≤k→k≤n→0<f k)
    {t:ℝ} (ht:0≤t) (ht':t≤1) :
    (1-t)^n/2 ≤ (cond (iid n) (K n k₀ f)).real {x | t*((n:ℝ)*c n k₀ f)≤L n x} := by
  rw [law_eq]
  obtain ⟨v,hv,he⟩:=(optimal hn hk hf).1
  have hh:=cap_probability volume (K_meas _ _ _) (pos_volume hk hf).ne' (finite_volume _ _ _)
    (K_convex _ _ _) K_symm (L n) hv ht ht'
  simpa [he,Module.finrank_pi] using hh

end ConditionedSums


end

section
namespace ConditionedSums
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

theorem tail_le_one {n k₀:ℕ} (hk:0<k₀) {f:ℕ→ℝ} (hf:∀ k,k₀≤k→k≤n→0<f k) (s:Set (V n)) :
    (cond (iid n) (K n k₀ f)).real s≤1 := by
  rw [law_eq]
  letI : IsProbabilityMeasure (cond volume (K n k₀ f)) :=
    cond_isProbabilityMeasure_of_finite (pos_volume hk hf).ne' (finite_volume _ _ _)
  exact measureReal_le_one

theorem small_fraction_log_rate (p t:ℕ→ℝ) (h0:Tendsto t atTop (𝓝 0))
    (hf:∀ᶠ n in atTop,(1-t n)^n/2 ≤ p n) (hu:∀ᶠ n in atTop,p n≤1) :
    Tendsto (fun n:ℕ=>Real.log (p n)/(n:ℝ)) atTop (𝓝 0) := by
  have h1:Tendsto (fun n=>1-t n) atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub h0
  have hlow:Tendsto (fun n:ℕ=>Real.log (1-t n)-Real.log 2/(n:ℝ)) atTop (𝓝 0) := by
    simpa using (h1.log one_ne_zero).sub (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow (tendsto_const_nhds (x:=(0:ℝ)))
  · filter_upwards [hf,h1.eventually_const_lt zero_lt_one,eventually_gt_atTop (0:ℕ)] with n hn hpos hn0
    change 0<1-t n at hpos
    have hp:0<p n:=lt_of_lt_of_le (by positivity) hn
    have hlog:=Real.log_le_log (show 0<(1-t n)^n/2 by positivity) hn
    rw [Real.log_div (by positivity) (by norm_num),Real.log_pow] at hlog
    have hnr:0<(n:ℝ):=Nat.cast_pos.mpr hn0
    rw [le_div_iff₀ hnr]
    field_simp [hnr.ne']
    nlinarith [mul_le_mul_of_nonneg_right hlog hnr.le]
  · filter_upwards [hf,hu,h1.eventually_const_lt zero_lt_one] with n hn hu hpos
    change 0<1-t n at hpos
    exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (le_trans (by positivity) hn) hu) (Nat.cast_nonneg _)

noncomputable def tail (n k₀:ℕ) (f:ℕ→ℝ) (t:ℝ) :=
  (cond (iid n) (K n k₀ f)).real {x | t*((n:ℝ)*c n k₀ f)≤L n x}

theorem asymptotic_tail (k₀:ℕ→ℕ) (f:ℕ→ℕ→ℝ) (t:ℕ→ℝ) (hk:∀ n,0<k₀ n)
    (hf:∀ n k,k₀ n≤k→k≤n→0<f n k) (ht:∀ n,0≤t n) (ht0:Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n:ℕ=>Real.log (tail n (k₀ n) (f n) (t n))/(n:ℝ)) atTop (𝓝 0) := by
  apply small_fraction_log_rate _ t ht0
  · filter_upwards [eventually_gt_atTop (0:ℕ),ht0.eventually_lt_const zero_lt_one] with n hn htn
    exact finite_tail hn (hk n) (hf n) (ht n) htn.le
  · exact .of_forall fun n=>tail_le_one (hk n) (hf n) _

theorem c_of_last {n k₀:ℕ} (hk:k₀≤n) (f:ℕ→ℝ)
    (hd:∀ k,k₀≤k→k≤n→f n/(n:ℝ)≤f k/(k:ℝ)) :
    c n k₀ f=min 1 (f n/(n:ℝ)) := by
  apply le_antisymm (le_min (c_le_one _ _ _) (c_le_cap f hk le_rfl))
  apply Finset.le_min'
  intro x hx
  rcases Finset.mem_insert.mp hx with h|h
  · rw [h];exact min_le_left _ _
  · obtain ⟨k,hk',rfl⟩:=Finset.mem_image.mp h
    obtain ⟨hl,hr⟩:=Finset.mem_Icc.mp hk'
    exact (min_le_right _ _).trans (hd _ hl hr)

theorem power_cap {n k₀:ℕ} (hk:0<k₀) (hn:k₀≤n) {a:ℝ} (ha:0≤a) (C:ℝ) (hC:0≤C) :
    c n k₀ (fun k=>C*(k:ℝ)^(1-a))=min 1 (C*(n:ℝ)^(-a)) := by
  have he (k:ℕ) (h:0<k): C*(k:ℝ)^(1-a)/(k:ℝ)=C*(k:ℝ)^(-a) := by
    have hpos:0<(k:ℝ):=Nat.cast_pos.mpr h
    rw [Real.rpow_sub hpos, Real.rpow_one,Real.rpow_neg hpos.le]
    field_simp
  rw [c_of_last hn _]
  · rw [he n (hk.trans_le hn)]
  · intro k hl hr
    rw [he k (hk.trans_le hl),he n (hk.trans_le hn)]
    apply mul_le_mul_of_nonneg_left _ hC
    exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (hk.trans_le hl)) (by exact_mod_cast hr) (by linarith)

end ConditionedSums

end

#print axioms ConditionedSums.cap_probability
#print axioms ConditionedSums.law_eq
#print axioms ConditionedSums.optimal
#print axioms ConditionedSums.finite_tail
#print axioms ConditionedSums.asymptotic_tail
#print axioms ConditionedSums.power_cap

namespace ConditionedSums
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

theorem deletion_core {n k₀ : ℕ} (h₀ : k₀ ≤ n) (f : ℕ → ℝ) (hf : MonotoneOn f (Set.Icc k₀ n))
    {x : V n} (hx : x ∈ cube n) (hL : |L n x| + (n - k₀ : ℕ) ≤ f k₀) : x ∈ K n k₀ f := by
  refine ⟨hx, ?_⟩
  intro s hs
  have hcard : s.card ≤ n := by simpa using s.card_le_univ
  have hsum : (∑ i ∈ s, x i) = L n x - ∑ i ∈ sᶜ, x i := by
    rw [L_apply]; linarith [Finset.sum_add_sum_compl s x]
  have hrem : |∑ i ∈ sᶜ, x i| ≤ (n - k₀ : ℕ) := by
    calc
      _ ≤ ∑ i ∈ sᶜ, |x i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ sᶜ, (1 : ℝ) := Finset.sum_le_sum fun i _ => abs_le.mpr (hx i (mem_univ i))
      _ = (n - s.card : ℕ) := by simp [Finset.card_compl]
      _ ≤ _ := by exact_mod_cast Nat.sub_le_sub_left hs n
  rw [hsum]
  exact (abs_sub _ _).trans ((add_le_add le_rfl hrem).trans (hL.trans (hf ⟨le_rfl, h₀⟩ ⟨hs,hcard⟩ hs)))

theorem conditioning_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : Set Ω} (hA : MeasurableSet A) (hm : μ A ≠ 0) (B : Set Ω) :
    |(cond μ A).real B - μ.real B| ≤ μ.real Aᶜ := by
  haveI : IsProbabilityMeasure (cond μ A) := cond_isProbabilityMeasure_of_finite hm (measure_ne_top _ _)
  have hdecomp := measure_inter_add_sdiff B hA (μ := μ)
  rw [← Set.inter_comm A B, ← cond_mul_eq_inter hA B μ] at hdecomp
  have hd := congrArg ENNReal.toReal hdecomp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul] at hd
  change (cond μ A).real B * μ.real A + μ.real (B \ A) = μ.real B at hd
  have hc : μ.real Aᶜ = 1 - μ.real A := by simp [measureReal_compl hA]
  have hb : (cond μ A).real B ≤ 1 := measureReal_le_one
  have h0 := measureReal_nonneg (μ := cond μ A) (s := B)
  have h1 := measureReal_nonneg (μ := μ) (s := Aᶜ)
  have hsub : μ.real (B \ A) ≤ μ.real Aᶜ := measureReal_mono (fun _ hx => hx.2)
  have h2 := measureReal_nonneg (μ := μ) (s := B \ A)
  apply abs_le.mpr
  rw [hc] at *
  constructor <;> nlinarith [mul_nonneg h0 h1,mul_nonneg (sub_nonneg.mpr hb) h1]

end ConditionedSums

#print axioms ConditionedSums.deletion_core
#print axioms ConditionedSums.conditioning_error
