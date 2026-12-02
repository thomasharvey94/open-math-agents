import Mathlib

/-! Lemma 4.1 of Caffarelli and Silvestre, Regularity theory for fully nonlinear integro-differential equations, in every Euclidean dimension. Source question: MathOverflow 476420, user124759. Formalization: @thomasharvey94. -/

section

namespace EuclideanConvolution
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal

abbrev Space (n:ℕ) := EuclideanSpace ℝ (Fin n)

variable {n:ℕ}

theorem translated_L1 {g:Space n→ℝ} (hg:Integrable g) (x:Space n) :
    Tendsto (fun y=>∫ z:Space n,dist (g (x-z)) (g (y-z))) (𝓝 x) (𝓝 0) := by
  let T (y:Space n):C(Space n,Space n):=⟨fun z=>y-z,continuous_const.sub continuous_id⟩
  have hT : Continuous T := ContinuousMap.continuous_of_continuous_uncurry _ (continuous_fst.sub continuous_snd)
  have hm (y:Space n) : MeasurePreserving (T y) volume volume := Measure.measurePreserving_sub_left _ _
  let U (y:Space n) := Lp.compMeasurePreserving (T y) (hm y) (hg.toL1 g)
  have hU : Continuous U := continuous_const.compMeasurePreservingLp hT hm (by simp)
  have hre (y:Space n) : ⇑(U y) =ᵐ[volume] fun z=>g (y-z) :=
    (Lp.coeFn_compMeasurePreserving (hg.toL1 g) (hm y)).trans ((hm y).quasiMeasurePreserving.ae_eq_comp hg.coeFn_toL1)
  have hi (y:Space n) : dist (U x) (U y)=∫ z:Space n,dist (g (x-z)) (g (y-z)) := by
    rw [L1.dist_eq_integral_dist]
    apply integral_congr_ae
    filter_upwards [hre x,hre y] with z hx hy using congrArg₂ dist hx hy
  simp_rw [←hi]
  simpa using (tendsto_const_nhds (x:=U x)).dist (hU.tendsto x)

noncomputable def weightedConv (K:Set (Space n)) (k f:Space n→ℝ) (x:Space n) := ∫ z in K, f (x-z)*k z

theorem compact_density_equi {ι:Type*} {k:ι→Space n→ℝ} (hk:∀ i,Measurable (k i))
    {C:ℝ} (hC:0 < C) (hb:∀ i z,|k i z| ≤ C) {R:ℝ} (f:Space n→ℝ)
    (hf:Measurable f) {B:ℝ} (hB:∀ z,|f z| ≤ B) :
    Equicontinuous (fun i=>weightedConv (closedBall 0 R) (k i) f) := by
  intro x
  let K:=closedBall (0:Space n) R
  let J:=closedBall x (R+1)
  haveI : IsFiniteMeasure (volume.restrict J) := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  haveI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  let g:=J.indicator f
  have hJ : MeasurableSet J := isClosed_closedBall.measurableSet
  have gg:Integrable g := (integrable_indicator_iff hJ).mpr
    (Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB))
  have he (y z:Space n) (hy:dist x y < 1) (hz:z∈K) : g (y-z)=f (y-z) := by
    apply indicator_of_mem
    change dist (y-z) x ≤ R+1
    have hzNorm : ‖z‖ ≤ R := by simpa [K,Metric.mem_closedBall,dist_eq_norm] using hz
    have ht:=dist_triangle (y-z) y x
    rw [dist_comm y x] at ht
    rw [show dist (y-z) y = ‖z‖ by simp] at ht
    linarith
  have hi (i:ι) (y:Space n) : IntegrableOn (fun z=>f (y-z)*k i z) K := by
    apply Integrable.of_bound (((hf.comp (continuous_const.sub continuous_id).measurable).mul (hk i)).aestronglyMeasurable) (B*C)
    exact ae_of_all _ (fun z=>by change |f (y-z)*k i z| ≤ B*C;rw [abs_mul];exact mul_le_mul (hB _) (hb _ _) (abs_nonneg _) ((abs_nonneg (f 0)).trans (hB 0)))
  have ht (y:Space n) : Integrable (fun z=>g (y-z)) := (Measure.measurePreserving_sub_left volume y).integrable_comp gg.aestronglyMeasurable |>.mpr gg
  have hdist (i:ι) (y:Space n) (hy:dist x y < 1) :
      dist (weightedConv K (k i) f x) (weightedConv K (k i) f y) ≤
        (∫ z:Space n,dist (g (x-z)) (g (y-z)))*C := by
    rw [Real.dist_eq,weightedConv,weightedConv,←integral_sub (hi i x) (hi i y)]
    apply abs_integral_le_integral_abs.trans
    calc
      _ ≤ ∫ z in K,dist (g (x-z)) (g (y-z))*C := by
        apply integral_mono_ae ((hi i x).sub (hi i y)).abs (((ht x).sub (ht y)).abs.mul_const C).integrableOn
        filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet K from isClosed_closedBall.measurableSet)] with z hz
        change |f (x-z)*k i z-f (y-z)*k i z| ≤ |g (x-z)-g (y-z)| * C
        rw [←sub_mul,abs_mul,he x z (by simp) hz,he y z hy hz]
        gcongr
        exact hb i z
      _ ≤ ∫ z:Space n,dist (g (x-z)) (g (y-z))*C :=
        setIntegral_le_integral (((ht x).sub (ht y)).abs.mul_const C)
          (ae_of_all _ fun _=>mul_nonneg dist_nonneg hC.le)
      _ = _ := integral_mul_const _ _
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  have hsmall:= (tendsto_order.mp (translated_L1 gg x)).2 (ε/C) (div_pos hε hC)
  have hnear : ∀ᶠ y in 𝓝 x,dist x y < 1 := by
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0:ℝ)<1)] with y hy using (dist_comm x y) ▸ hy
  filter_upwards [hnear,hsmall] with y hy hεy
  exact fun i=>(hdist i y hy).trans_lt ((lt_div_iff₀ hC).mp hεy)

end EuclideanConvolution

end

section


namespace EuclideanConvolution
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal

variable {d:ℕ}

def clipSet (D:Space d→ℝ) (n:ℕ) : Set (Space d) := {z | ‖z‖ ≤ n ∧ |D z| ≤ n}
theorem clip_meas {D:Space d→ℝ} (hD:Measurable D) (n:ℕ) : MeasurableSet (clipSet D n) :=
  (measurableSet_le measurable_id.norm measurable_const).inter (measurableSet_le hD.abs measurable_const)

theorem clip_tail {D:Space d→ℝ} (hD:Measurable D) (hI:Integrable D) :
    Tendsto (fun n:ℕ=>∫ z in (clipSet D n)ᶜ,|D z|) atTop (𝓝 0) := by
  have hanti : Antitone (fun n=>(clipSet D n)ᶜ) := by
    intro m n hmn
    apply compl_subset_compl.mpr
    intro z hz
    exact ⟨hz.1.trans (by exact_mod_cast hmn),hz.2.trans (by exact_mod_cast hmn)⟩
  have hempty : (⋂ n,(clipSet D n)ᶜ)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨n,hn⟩:=exists_nat_ge (max ‖z‖ |D z|)
    exact (mem_iInter.mp hz n) ⟨(le_max_left ..).trans hn,(le_max_right ..).trans hn⟩
  simpa [hempty] using tendsto_setIntegral_of_antitone (fun n=>(clip_meas hD n).compl)
    hanti ⟨0,hI.abs.integrableOn⟩

noncomputable def densityConv (k f:Space d→ℝ) (x:Space d) := ∫ z,f (x-z)*k z

theorem densityConv_clip_bound {k D f:Space d→ℝ} (hD:Measurable D) (hI:Integrable D)
    (hk:Measurable k) (hdom:∀ z,|k z| ≤ |D z|) (hf:Measurable f)
    {B:ℝ} (hB:∀ z,|f z| ≤ B) (n:ℕ) (x:Space d) :
    dist (densityConv k f x)
      (weightedConv (closedBall 0 (n:ℝ)) ((clipSet D n).indicator k) f x) ≤
      B*(∫ z in (clipSet D n)ᶜ,|D z|) := by
  let A:=clipSet D n
  let prod (z:Space d) := f (x-z)*k z
  have hA : MeasurableSet A := clip_meas hD n
  have hB0 := (abs_nonneg (f 0)).trans (hB 0)
  have hprod (z:Space d) : |prod z| ≤ B*|D z| := by
    change |f (x-z)*k z| ≤ _
    rw [abs_mul]
    exact mul_le_mul (hB _) (hdom _) (abs_nonneg _) hB0
  have hIp : Integrable prod := (hI.abs.const_mul B).mono'
    (((hf.comp (continuous_const.sub continuous_id).measurable).mul hk).aestronglyMeasurable) (ae_of_all _ hprod)
  have hcut : weightedConv (closedBall 0 (n:ℝ)) (A.indicator k) f x = ∫ z in A,prod z := by
    have hfun : (fun z=>f (x-z)*A.indicator k z)=A.indicator prod := by
      funext z
      by_cases hz:z∈A <;> simp [hz,prod]
    unfold weightedConv
    rw [hfun,integral_indicator hA,Measure.restrict_restrict hA]
    congr 2
    exact inter_eq_left.mpr (fun z hz=>by simpa [Metric.mem_closedBall,dist_eq_norm] using hz.1)
  rw [hcut,Real.dist_eq]
  change |(∫ z,prod z)-(∫ z in A,prod z)| ≤ _
  rw [←integral_add_compl hA hIp,add_sub_cancel_left]
  apply abs_integral_le_integral_abs.trans
  rw [←integral_const_mul]
  exact integral_mono hIp.abs.integrableOn (hI.abs.const_mul B).integrableOn hprod

theorem density_majorant_equi {ι:Type*} {k:ι→Space d→ℝ} {D:Space d→ℝ} (hD:Measurable D)
    (hI:Integrable D) (hk:∀ i,Measurable (k i)) (hd:∀ i z,|k i z| ≤ |D z|)
    (f:Space d→ℝ) (hf:Measurable f) {B:ℝ} (hB:∀ z,|f z| ≤ B) :
    Equicontinuous (fun i=>densityConv (k i) f) := by
  intro x
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  have hz : Tendsto (fun n:ℕ=>B*(∫ z in (clipSet D n)ᶜ,|D z|)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=B)).mul (clip_tail hD hI)
  obtain ⟨n,hn⟩:=((tendsto_order.mp hz).2 (ε/4) (by positivity)).exists
  let L (i:ι):=(clipSet D n).indicator (k i)
  have hL (i:ι) (z:Space d) : |L i z| ≤ (n:ℝ)+1 := by
    by_cases hz:z∈clipSet D n
    · simp [L,hz]
      linarith [hd i z,hz.2]
    · simp [L,hz];positivity
  have he := compact_density_equi (R:=(n:ℝ))
    (fun i=>(hk i).indicator (clip_meas hD n)) (show 0 < (n:ℝ)+1 by positivity) hL f hf hB x
  have hbound (i:ι) (y:Space d) := (densityConv_clip_bound hD hI (hk i) (hd i) hf hB n y).trans_lt hn
  filter_upwards [(Metric.equicontinuousAt_iff_right.mp he) (ε/2) (by positivity)] with y hy
  intro i
  apply (dist_triangle4 _ (weightedConv _ (L i) f x) (weightedConv _ (L i) f y) _).trans_lt
  have hh:=hbound i y
  rw [dist_comm] at hh
  linarith [hbound i x,hy i]

def trunc (b u:ℝ) := max (-b) (min b u)
theorem trunc_bound {b:ℝ} (hb:0 ≤ b) (u:ℝ) : |trunc b u| ≤ b := by
  exact abs_le.mpr ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩
theorem trunc_eq {b u:ℝ} (h:|u| ≤ b) : trunc b u=u := by
  rw [trunc,min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

theorem caffarelli_silvestre {ι:Type*} (k:ι→Space d→ℝ) (D f:Space d→ℝ)
    (hD:Measurable D) (hI:Integrable D) (hk:∀ i,Measurable (k i))
    (hd:∀ i,∀ᵐ z ∂volume,|k i z| ≤ |D z|) (hf:Measurable f)
    {B:ℝ} (hB0:0 ≤ B) (hB:∀ᵐ z ∂volume,|f z| ≤ B) (S:Set (Space d)) (hS:IsCompact S) :
    UniformEquicontinuousOn (fun i=>densityConv (k i) f) S := by
  let f' (z:Space d):=trunc B (f z)
  let k' (i:ι) (z:Space d):=trunc |D z| (k i z)
  have hf' : Measurable f' := measurable_const.max (measurable_const.min hf)
  have hk' (i:ι) : Measurable (k' i) := hD.abs.neg.max (hD.abs.min (hk i))
  have heqf : f'=ᵐ[volume] f := hB.mono (fun _ hz=>trunc_eq hz)
  have heqk (i:ι) : k' i=ᵐ[volume] k i := (hd i).mono (fun _ hz=>trunc_eq hz)
  have hconv (i:ι) : densityConv (k' i) f'=densityConv (k i) f := by
    funext x
    apply integral_congr_ae
    filter_upwards [(Measure.measurePreserving_sub_left (volume:Measure (Space d)) x).quasiMeasurePreserving.ae_eq_comp heqf,heqk i] with z hfz hkz
    exact congrArg₂ (· * ·) hfz hkz
  have h := density_majorant_equi hD hI hk' (fun i z=>trunc_bound (abs_nonneg _) _) f' hf'
    (fun z=>trunc_bound hB0 (f z))
  simp_rw [hconv] at h
  exact uniformEquicontinuousOn_iff_uniformContinuousOn.mpr
    (hS.uniformContinuousOn_of_continuous (equicontinuous_iff_continuous.mp h).continuousOn)

end EuclideanConvolution

end

#print axioms EuclideanConvolution.caffarelli_silvestre
