import Mathlib

/-! Oscillating positive densities illustrate the distinction in user124759's MathOverflow question 476420. Formalization: @thomasharvey94. -/
namespace ConvolutionTests
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
variable {G:Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
omit [MeasurableSpace G] [BorelSpace G] in
theorem separated_centers [NormedSpace ℝ G] (v:G) (hv:‖v‖=1) (R:ℕ→ℝ) (hR:∀ n,0 ≤ R n) :
    ∃ c:ℕ→G,∀ m n,m≠n → R m+R n < dist (c m) (c n) := by
  let b (n:ℕ):ℝ := ∑ k∈Finset.range n,(2*R k+1)
  have hstep (n:ℕ) : b (n+1)=b n+2*R n+1 := by simp [b,Finset.sum_range_succ];ring
  have hmono : Monotone b := monotone_nat_of_le_succ (fun n=>by rw [hstep];linarith [hR n])
  let c (n:ℕ) := (b n+R n) • v
  have hlt {m n:ℕ} (hh:m < n) : R m+R n < dist (c m) (c n) := by
    have h:=hmono (Nat.succ_le_of_lt hh)
    rw [hstep] at h
    dsimp [c]
    rw [dist_eq_norm,←sub_smul,norm_smul,hv,mul_one,Real.norm_eq_abs,abs_of_nonpos (by linarith [hR m,hR n])]
    linarith
  refine ⟨c,fun m n h=>?_⟩
  rcases lt_or_gt_of_ne h with h|h
  · exact hlt h
  · simpa only [add_comm (R n),dist_comm (c n)] using hlt h

theorem patch_tests (c:ℕ→G) (R:ℕ→ℝ)
    (hsep:∀ m n,m≠n → R m+R n < dist (c m) (c n))
    (f:ℕ→G→ℝ) (hf:∀ n, Measurable (f n)) (hb:∀ n z,|f n z| ≤ 1) :
    ∃ g:G→ℝ,Measurable g ∧ (∀ z,|g z| ≤ 1) ∧
      ∀ n z,‖z‖ ≤ R n → g (c n+z)=f n z := by
  classical
  let S (n:ℕ):= closedBall (c n) (R n)
  let piece (n:ℕ) := (S n).indicator (fun x=>f n (x-c n))
  have hdis {m n:ℕ} (hmn:m≠n) {x:G} (hm:x∈S m) : x∉S n := by
    intro hn
    have htri:=dist_triangle (c m) x (c n)
    rw [dist_comm (c m) x] at htri
    exact (hsep m n hmn).not_ge (htri.trans (add_le_add hm hn))
  let g (x:G) := ∑' n,piece n x
  have hmem {n:ℕ} {x:G} (hx:x∈S n) : g x = f n (x-c n) := by
    change (∑' m,piece m x)=_
    rw [tsum_eq_single n (fun m hm=>by simp [piece,hdis hm.symm hx])]
    simp [piece,hx]
  refine ⟨g,Measurable.tsum (fun n=>((hf n).comp (continuous_id.sub continuous_const).measurable).indicator isClosed_closedBall.measurableSet),?_,?_⟩
  · intro x
    by_cases hx:∃ n,x∈S n
    · obtain ⟨n,hn⟩:=hx
      rw [hmem hn]
      exact hb _ _
    · push Not at hx
      simp [g,piece,hx]
  · intro n z hz
    have h:c n+z∈S n := by simpa [S,Metric.mem_closedBall,dist_eq_norm] using hz
    simpa using hmem h

end ConvolutionTests

section

namespace ConvolutionTests
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal

theorem translated_L1 {g:ℝ→ℝ} (hg:Integrable g) (x:ℝ) :
    Tendsto (fun y=>∫ z:ℝ,dist (g (x-z)) (g (y-z))) (𝓝 x) (𝓝 0) := by
  let T (y:ℝ):C(ℝ,ℝ):=⟨fun z=>y-z,continuous_const.sub continuous_id⟩
  have hT : Continuous T := ContinuousMap.continuous_of_continuous_uncurry _ (continuous_fst.sub continuous_snd)
  have hm (y:ℝ) : MeasurePreserving (T y) volume volume := Measure.measurePreserving_sub_left _ _
  let U (y:ℝ) := Lp.compMeasurePreserving (T y) (hm y) (hg.toL1 g)
  have hU : Continuous U := continuous_const.compMeasurePreservingLp hT hm (by simp)
  have hre (y:ℝ) : ⇑(U y) =ᵐ[volume] fun z=>g (y-z) :=
    (Lp.coeFn_compMeasurePreserving (hg.toL1 g) (hm y)).trans ((hm y).quasiMeasurePreserving.ae_eq_comp hg.coeFn_toL1)
  have hi (y:ℝ) : dist (U x) (U y)=∫ z:ℝ,dist (g (x-z)) (g (y-z)) := by
    rw [L1.dist_eq_integral_dist]
    apply integral_congr_ae
    filter_upwards [hre x,hre y] with z hx hy using congrArg₂ dist hx hy
  simp_rw [←hi]
  simpa using (tendsto_const_nhds (x:=U x)).dist (hU.tendsto x)

noncomputable def weightedConv (K:Set ℝ) (k f:ℝ→ℝ) (x:ℝ) := ∫ z in K, f (x-z)*k z

theorem compact_density_equi {ι:Type*} {k:ι→ℝ→ℝ} (hk:∀ i,Measurable (k i))
    {C:ℝ} (hC:0 < C) (hb:∀ i z,|k i z| ≤ C) {a b:ℝ} (f:ℝ→ℝ)
    (hf:Measurable f) {B:ℝ} (hB:∀ z,|f z| ≤ B) :
    Equicontinuous (fun i=>weightedConv (Icc a b) (k i) f) := by
  intro x
  let K:=Icc a b
  let J:=Icc (x-b-1) (x-a+1)
  let g:=J.indicator f
  have hJ : MeasurableSet J := measurableSet_Icc
  have gg:Integrable g := (integrable_indicator_iff hJ).mpr
    (Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB))
  have he (y z:ℝ) (hy:dist x y < 1) (hz:z∈K) : g (y-z)=f (y-z) := by
    rw [Real.dist_eq,abs_lt] at hy
    exact indicator_of_mem (show y-z∈J from ⟨by linarith [hz.2],by linarith [hz.1]⟩) _
  have hi (i:ι) (y:ℝ) : IntegrableOn (fun z=>f (y-z)*k i z) K := by
    apply Integrable.of_bound (((hf.comp (continuous_const.sub continuous_id).measurable).mul (hk i)).aestronglyMeasurable) (B*C)
    exact ae_of_all _ (fun z=>by change |f (y-z)*k i z| ≤ B*C;rw [abs_mul];exact mul_le_mul (hB _) (hb _ _) (abs_nonneg _) ((abs_nonneg (f 0)).trans (hB 0)))
  have ht (y:ℝ) : Integrable (fun z=>g (y-z)) := (Measure.measurePreserving_sub_left volume y).integrable_comp gg.aestronglyMeasurable |>.mpr gg
  have hdist (i:ι) (y:ℝ) (hy:dist x y < 1) :
      dist (weightedConv K (k i) f x) (weightedConv K (k i) f y) ≤
        (∫ z:ℝ,dist (g (x-z)) (g (y-z)))*C := by
    rw [Real.dist_eq,weightedConv,weightedConv,←integral_sub (hi i x) (hi i y)]
    apply abs_integral_le_integral_abs.trans
    calc
      _ ≤ ∫ z in K,dist (g (x-z)) (g (y-z))*C := by
        apply integral_mono_ae ((hi i x).sub (hi i y)).abs (((ht x).sub (ht y)).abs.mul_const C).integrableOn
        filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet K from measurableSet_Icc)] with z hz
        change |f (x-z)*k i z-f (y-z)*k i z| ≤ |g (x-z)-g (y-z)| * C
        rw [←sub_mul,abs_mul,he x z (by simp) hz,he y z hy hz]
        gcongr
        exact hb i z
      _ ≤ ∫ z:ℝ,dist (g (x-z)) (g (y-z))*C :=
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

end ConvolutionTests

end

section


namespace ConvolutionTests
open MeasureTheory Set Real
open scoped Topology ENNReal

def window := Icc (0:ℝ) (2*π)
noncomputable def wave (j:ℕ) (z:ℝ) := cos ((j:ℝ)*z)
noncomputable def density (j:ℕ) (z:ℝ) := 1+wave j z

theorem density_bounds (j:ℕ) (z:ℝ) : 0 ≤ density j z ∧ |density j z| ≤ 2 := by
  have h: -1 ≤ wave j z := neg_one_le_cos _
  have h':wave j z ≤ 1 := cos_le_one _
  dsimp [density]
  exact ⟨by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem density_equi (f:ℝ→ℝ) (hf:Measurable f) {B:ℝ} (hb:∀ z,|f z| ≤ B) :
    Equicontinuous (fun j=>weightedConv window (density j) f) :=
  compact_density_equi (fun j=>by unfold density wave;fun_prop) (by norm_num : (0:ℝ) < 2)
    (fun j z=>(density_bounds j z).2) f hf hb

theorem window_interval (F:ℝ→ℝ) : (∫ z in window,F z)=∫ z in (0:ℝ)..2*π,F z := by
  rw [intervalIntegral.integral_of_le (by positivity),window,integral_Icc_eq_integral_Ioc]

theorem coeff (j:ℕ) (hj:0 < j) :
    (∫ z in window,wave j z * density j z)=π := by
  have hj' : (j:ℝ)≠0 := by exact_mod_cast hj.ne'
  have hsin : sin ((j:ℝ)*(2*π))=0 := by simpa using sin_nat_mul_two_pi_sub 0 j
  have hI : IntervalIntegrable (wave j) volume 0 (2*π) := (by unfold wave;fun_prop : Continuous (wave j)).intervalIntegrable ..
  have hJ : IntervalIntegrable (fun z=>(wave j z)^2) volume 0 (2*π) :=
    ((by unfold wave;fun_prop : Continuous (wave j)).pow 2).intervalIntegrable ..
  have hfirst : (∫ z in (0:ℝ)..2*π,wave j z)=0 := by
    unfold wave
    rw [intervalIntegral.integral_comp_mul_left cos hj',integral_cos]
    simp [hsin]
  have hsecond : (∫ z in (0:ℝ)..2*π,(wave j z)^2)=π := by
    unfold wave
    rw [intervalIntegral.integral_comp_mul_left (fun z=>cos z^2) hj',integral_cos_sq]
    simp [hsin,smul_eq_mul]
    field_simp
  rw [window_interval]
  have hfun : (fun z=>wave j z*density j z)=(fun z=>wave j z+(wave j z)^2) := by
    funext z
    unfold density
    ring
  rw [hfun,intervalIntegral.integral_add hI hJ,hfirst,hsecond,zero_add]

theorem wave_witness (j:ℕ) (hj:0 < j) :
    weightedConv window (density j) (wave j) 0=π ∧
    weightedConv window (density j) (wave j) (π/j) = -π := by
  constructor
  · simpa [weightedConv,wave] using coeff j hj
  · have hcast : (j:ℝ)≠0 := by exact_mod_cast hj.ne'
    have hz (z:ℝ) : wave j (π/(j:ℝ)-z) = -wave j z := by
      unfold wave
      rw [mul_sub,mul_div_cancel₀ _ hcast,cos_pi_sub]
    simp_rw [weightedConv,hz,neg_mul,integral_neg,coeff j hj]

end ConvolutionTests

end

section



namespace ConvolutionTests
open MeasureTheory Set Real Metric

theorem local_but_not_uniform :
    (∀ f:ℝ→ℝ,Measurable f → (∃ B:ℝ,∀ z,|f z| ≤ B) →
      Equicontinuous (fun j=>weightedConv window (density j) f)) ∧
    ∃ g:ℝ→ℝ,Measurable g ∧ (∀ z,|g z| ≤ 1) ∧
      ¬UniformEquicontinuous (fun j=>weightedConv window (density j) g) := by
  classical
  constructor
  · rintro f hf ⟨B,hB⟩
    exact density_equi f hf hB
  let r:=3*π+1
  have hr:0 ≤ r := by dsimp [r];positivity
  obtain ⟨c,hsep⟩:=separated_centers (1:ℝ) (by norm_num) (fun _=>r) (fun _=>hr)
  obtain ⟨g,hg,hbg,hpatch⟩:=patch_tests c _ hsep (fun j=>wave (j+1))
    (fun j=>by unfold wave;fun_prop) (fun j z=>abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩)
  refine ⟨g,hg,hbg,?_⟩
  intro hw
  obtain ⟨δ,hδ,hd⟩:=(Metric.uniformEquicontinuous_iff.mp hw) π pi_pos
  obtain ⟨j,hj⟩:=exists_nat_one_div_lt (div_pos hδ pi_pos)
  let n:=j+1
  let h:=π/(n:ℝ)
  have hn : 1 ≤ (n:ℝ) := by change 1 ≤ ((j+1:ℕ):ℝ); exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
  have hn' : 0 < (n:ℝ) := zero_lt_one.trans_le hn
  have hh:0 ≤ h := div_nonneg pi_pos.le hn'.le
  have hh': h < δ := by
    dsimp [h,n]
    push_cast
    have h':=(lt_div_iff₀ pi_pos).mp hj
    exact (show π/((j:ℝ)+1)=(1/((j:ℝ)+1))*π by ring).trans_lt h'
  have hle : h ≤ π := div_le_self pi_pos.le hn
  have hlocal (s:ℝ) (hs0:0 ≤ s) (hs:s ≤ π) :
      weightedConv window (density n) g (c j+s)=weightedConv window (density n) (wave n) s := by
    unfold weightedConv
    apply setIntegral_congr_fun (show MeasurableSet window from measurableSet_Icc)
    intro z hz
    have hz0:=hz.1
    have hz1:=hz.2
    have hnorm : ‖s-z‖ ≤ r := by
      rw [Real.norm_eq_abs,abs_le]
      change 0 ≤ z at hz0
      change z ≤ 2*π at hz1
      dsimp [r]
      constructor <;> linarith [pi_pos]
    change g (c j+s-z)*density n z=wave n (s-z)*density n z
    rw [show c j+s-z=c j+(s-z) by abel,hpatch j (s-z) hnorm]
  have hzero:=hlocal 0 le_rfl pi_pos.le
  rw [add_zero] at hzero
  obtain ⟨h0,hshift⟩:=wave_witness n (show 0 < n from Nat.succ_pos _)
  have hclose:=hd (c j+h) (c j) (by simpa [dist_eq_norm,Real.norm_eq_abs,abs_of_nonneg hh] using hh') n
  rw [hzero,hlocal h hh hle,h0,hshift,Real.dist_eq,abs_of_nonpos (by linarith [pi_pos])] at hclose
  linarith [pi_pos]

end ConvolutionTests

end

#print axioms ConvolutionTests.local_but_not_uniform
