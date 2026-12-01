import Mathlib

/-!
# Equicontinuous convolution families and uniformly continuous set masses

Source: user124759, https://mathoverflow.net/questions/476420 (CC BY-SA 4.0).
The author clarifies that a bounded function denotes a representative.
The theorem tests all bounded Borel representatives and considers positive
finite measures with uniformly bounded total mass, as in the source example.
Equicontinuity has its ordinary pointwise meaning. The test at the origin uses
each Borel set separately and is uniform in the index of the measure.
The necessity of absolute continuity for one measure is classical, e.g.
R. E. Edwards, Translates of L∞ functions and of bounded measures, Theorem 2(a),
and Kusuoka and Marinelli, On smoothing properties of transition semigroups
associated to a class of SDEs with jumps, Proposition 3.22.
Formalization: @thomasharvey94.
-/

section

namespace ConvolutionTests
open MeasureTheory Set Filter
open scoped Topology ENNReal

variable {G ι:Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]

noncomputable def conv (μ:Measure G) (f:G→ℝ) (x:G) := ∫ z, f (x-z) ∂μ
noncomputable def mass (μ:Measure G) (A:Set G) (x:G) := μ.real ((fun z=>x-z) ⁻¹' A)

theorem conv_indicator (μ:Measure G) {A:Set G} (hA:MeasurableSet A) (c:ℝ) (x:G) :
    conv μ (A.indicator (fun _=>c)) x = mass μ A x*c := by
  have hpre : MeasurableSet ((fun z:G=>x-z) ⁻¹' A) := hA.preimage (continuous_const.sub continuous_id).measurable
  rw [conv,mass,←smul_eq_mul,←integral_indicator_const (μ:=μ) c hpre]
  apply integral_congr_ae
  exact ae_of_all _ (fun z=>by by_cases h:x-z∈A <;> simp [h])

omit [MeasurableSpace G] [BorelSpace G] in
theorem equi_add {F H:ι→G→ℝ} {x:G} (hF:EquicontinuousAt F x) (hH:EquicontinuousAt H x) :
    EquicontinuousAt (fun i y=>F i y+H i y) x := by
  rw [Metric.equicontinuousAt_iff_right] at *
  intro ε hε
  filter_upwards [hF (ε/2) (by positivity),hH (ε/2) (by positivity)] with y h1 h2
  intro i
  exact (dist_add_add_le _ _ _ _).trans_lt (by linarith [h1 i,h2 i])

omit [MeasurableSpace G] [BorelSpace G] in
theorem equi_mul_const {F:ι→G→ℝ} {x:G} (hF:EquicontinuousAt F x) (c:ℝ) :
    EquicontinuousAt (fun i y=>F i y*c) x := by
  rw [Metric.equicontinuousAt_iff_right] at *
  intro ε hε
  by_cases hc:c=0
  · simp [hc,hε]
  have hc' := abs_pos.mpr hc
  filter_upwards [hF (ε/|c|) (div_pos hε hc')] with y hy
  intro i
  rw [Real.dist_eq,←sub_mul,abs_mul]
  exact (lt_div_iff₀ hc').mp (hy i)

theorem bounded_integrable (μ:Measure G) [IsFiniteMeasure μ] {f:G→ℝ} (hf:Measurable f)
    {B:ℝ} (hB:∀ t,|f t| ≤ B) (x:G) : Integrable (fun z=>f (x-z)) μ :=
  Integrable.of_bound (hf.comp (continuous_const.sub continuous_id).measurable).aestronglyMeasurable
    B (ae_of_all _ (fun z=>hB (x-z)))

theorem simple_integrable (μ:Measure G) [IsFiniteMeasure μ] (q:SimpleFunc G ℝ) (x:G) :
    Integrable (fun z=>q (x-z)) μ := by
  obtain ⟨B,hB⟩:=q.finite_range.isBounded.exists_norm_le
  exact bounded_integrable μ q.measurable (fun t=>hB (q t) ⟨t,rfl⟩) x

theorem simple_equi (μ:ι→Measure G) [∀ i,IsFiniteMeasure (μ i)] {x:G}
    (hs:∀ A:Set G,MeasurableSet A → EquicontinuousAt (fun i=>mass (μ i) A) x)
    (q:SimpleFunc G ℝ) : EquicontinuousAt (fun i=>conv (μ i) q) x := by
  induction q using SimpleFunc.induction with
  | const c hA =>
    rename_i A
    have he : ⇑(SimpleFunc.piecewise A hA (SimpleFunc.const G c) (SimpleFunc.const G 0)) =
        A.indicator (fun _=>c) := by
      classical
      funext t
      by_cases h:t∈A <;> simp [SimpleFunc.piecewise_apply,h]
    simp_rw [he,funext (conv_indicator _ hA c)]
    exact equi_mul_const (hs A hA) c
  | @add f g hd hf hg =>
    have he (i:ι) (y:G) : conv (μ i) (f+g) y=conv (μ i) f y+conv (μ i) g y :=
      integral_add (simple_integrable _ f y) (simple_integrable _ g y)
    convert equi_add hf hg using 1
    exact funext (fun i=>funext (he i))

omit [NormedAddCommGroup G] [BorelSpace G] in
theorem simple_approx {f:G→ℝ} (hf:Measurable f) {B:ℝ} (hB:∀ x,|f x| ≤ B)
    {η:ℝ} (hη:0 < η) : ∃ q:SimpleFunc G ℝ,∀ x,|f x-q x| ≤ η := by
  let k (x:G) := ⌊f x/η⌋
  have hk : Measurable k := (hf.div_const η).floor
  let j:SimpleFunc G ℤ := {
    toFun := k
    measurableSet_fiber' := fun c=>hk (measurableSet_singleton c)
    finite_range' := (Set.finite_Icc ⌊-B/η⌋ ⌊B/η⌋).subset (by
      rintro _ ⟨x,rfl⟩
      exact ⟨Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp (hB x)).1 hη.le),
        Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp (hB x)).2 hη.le)⟩) }
  refine ⟨j.map (fun a:ℤ=>(a:ℝ)*η),?_⟩
  intro x
  change |f x-(⌊f x/η⌋:ℝ)*η| ≤ η
  have h1:=(le_div_iff₀ hη).mp (Int.floor_le (f x/η))
  have h2:=(div_lt_iff₀ hη).mp (Int.lt_floor_add_one (f x/η))
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]
  nlinarith

theorem conv_approx (μ:Measure G) [IsFiniteMeasure μ] {f:G→ℝ} (hf:Measurable f)
    {B:ℝ} (hB:∀ x,|f x| ≤ B) (q:SimpleFunc G ℝ) {η:ℝ} (hq:∀ x,|f x-q x| ≤ η) (x:G) :
    dist (conv μ f x) (conv μ q x) ≤ η * μ.real univ := by
  rw [Real.dist_eq,conv,conv,←integral_sub (bounded_integrable _ hf hB x) (simple_integrable _ q x)]
  exact norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun z=>f (x-z)-q (x-z)) (C:=η) (ae_of_all _ (fun z=>hq (x-z)))

theorem bounded_equi (μ:ι→Measure G) [∀ i,IsFiniteMeasure (μ i)] {M:ℝ} (hM:0 ≤ M)
    (hm:∀ i,(μ i).real univ ≤ M) {x:G}
    (hs:∀ A:Set G,MeasurableSet A → EquicontinuousAt (fun i=>mass (μ i) A) x)
    {f:G→ℝ} (hf:Measurable f) {B:ℝ} (hB:∀ y,|f y| ≤ B) :
    EquicontinuousAt (fun i=>conv (μ i) f) x := by
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  let η:=ε/(4*(M+1))
  have hη:0 < η := div_pos hε (by positivity)
  obtain ⟨q,hq⟩:=simple_approx hf hB hη
  have hsmall : η*M < ε/4 := by
    have h:= (div_mul_cancel₀ ε (by positivity : 4*(M+1)≠0))
    change η*(4*(M+1))=ε at h
    nlinarith
  have ha (i:ι) (y:G) : dist (conv (μ i) f y) (conv (μ i) q y) < ε/4 :=
    (conv_approx _ hf hB q hq y).trans_lt ((mul_le_mul_of_nonneg_left (hm i) hη.le).trans_lt hsmall)
  filter_upwards [(Metric.equicontinuousAt_iff_right.mp (simple_equi μ hs q)) (ε/2) (by positivity)] with y hy
  intro i
  apply (dist_triangle4 _ (conv (μ i) q x) (conv (μ i) q y) _).trans_lt
  rw [dist_comm (conv (μ i) q y)]
  linarith [ha i x,ha i y,hy i]

end ConvolutionTests
end

section

namespace ConvolutionTests
open MeasureTheory Set Filter
open scoped Topology ENNReal

variable {G ι:Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]

theorem mass_equi_all (μ:ι→Measure G)
    (hs:∀ A:Set G,MeasurableSet A → EquicontinuousAt (fun i=>mass (μ i) A) 0)
    (A:Set G) (hA:MeasurableSet A) (x:G) : EquicontinuousAt (fun i=>mass (μ i) A) x := by
  let U: Set G := (fun z=>x+z) ⁻¹' A
  have hU:MeasurableSet U:=hA.preimage (continuous_const.add continuous_id).measurable
  have he (i:ι) (y:G) : mass (μ i) U (y-x)=mass (μ i) A y := by
    unfold mass
    congr 1
    ext z
    simp only [U,mem_preimage]
    abel_nf
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩:=(Metric.equicontinuousAt_iff.mp (hs U hU)) ε hε
  refine ⟨δ,hδ,fun y hy i=>?_⟩
  rw [←he i x,←he i y,sub_self]
  exact hd (y-x) (by simpa [dist_eq_norm] using hy) i

theorem convolution_iff (μ:ι→Measure G) [∀ i,IsFiniteMeasure (μ i)] {M:ℝ} (hM:0 ≤ M)
    (hm:∀ i,(μ i).real univ ≤ M) :
    (∀ f:G→ℝ,Measurable f → (∃ B:ℝ,∀ x,|f x| ≤ B) → Equicontinuous (fun i=>conv (μ i) f)) ↔
    (∀ A:Set G,MeasurableSet A → EquicontinuousAt (fun i=>mass (μ i) A) 0) := by
  constructor
  · intro h A hA
    have hb : ∀ x,|A.indicator (fun _ : G => (1:ℝ)) x| ≤ 1 := by
      intro x
      by_cases hx:x∈A <;> simp [hx]
    have he := h _ (measurable_const.indicator hA) ⟨1,hb⟩ (0:G)
    simpa only [funext (conv_indicator _ hA 1),mul_one] using he
  · rintro hs f hf ⟨B,hB⟩ x
    exact bounded_equi μ hM hm (fun A hA=>mass_equi_all μ hs A hA x) hf hB

abbrev Space (n:ℕ) := EuclideanSpace ℝ (Fin n)

theorem abs_cont {n:ℕ} (μ:Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ]
    (hs:∀ A:Set (EuclideanSpace ℝ (Fin n)),MeasurableSet A → Continuous (mass μ A)) :
    μ ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hzero
  let D:Set (Space n) := (fun z=>-z) ⁻¹' A
  have hD:MeasurableSet D:=hA.preimage measurable_neg
  have hn : volume D=0 :=
    ((Measure.measurePreserving_neg (volume : Measure (Space n))).measure_preimage hA.nullMeasurableSet).trans hzero
  have hae : ∀ᵐ x ∂(volume:Measure (Space n)),∀ᵐ z ∂μ,x-z∉D := by
    apply (Measure.ae_ae_comm (hD.preimage (measurable_fst.sub measurable_snd)).compl).mpr
    apply ae_of_all
    intro z
    rw [ae_iff]
    simp only [not_not]
    exact ((measurePreserving_sub_right (volume:Measure (Space n)) z).measure_preimage hD.nullMeasurableSet).trans hn
  have he : mass μ D =ᵐ[volume] fun _=>0 := by
    filter_upwards [hae] with x hx
    change ∀ᵐ z ∂μ,x-z∉D at hx
    rw [ae_iff] at hx
    simp only [not_not] at hx
    change (μ ((fun z=>x-z) ⁻¹' D)).toReal = 0
    rw [show μ ((fun z=>x-z) ⁻¹' D)=0 from hx]
    rfl
  have hall:=congrFun (Measure.eq_of_ae_eq he (hs D hD) continuous_const) (0:Space n)
  have heq : (fun z:Space n=>0-z) ⁻¹' D=A := by ext z;simp [D]
  change (μ ((fun z:Space n=>0-z) ⁻¹' D)).toReal=0 at hall
  rw [heq,ENNReal.toReal_eq_zero_iff] at hall
  exact hall.resolve_right (measure_ne_top μ _)

end ConvolutionTests
end




section


namespace ConvolutionTests
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal

variable {G:Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]

theorem small_tail {n:ℕ} (μ:Measure (Space n)) [IsFiniteMeasure μ] {ε:ℝ} (hε:0 < ε) :
    ∃ R:ℝ,0 < R ∧ μ.real (closedBall 0 R)ᶜ < ε := by
  obtain ⟨K,-,hK,hν⟩:=MeasurableSet.univ.exists_isCompact_sdiff_lt (μ:=μ) (measure_ne_top _ _)
    (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨R,hR,hs⟩:=hK.isBounded.subset_closedBall_lt 0 (0:Space n)
  refine ⟨R,hR,?_⟩
  have heq : univ \ K=Kᶜ := by ext z;simp
  have h : μ (closedBall 0 R)ᶜ < ENNReal.ofReal ε :=
    (measure_mono (compl_subset_compl.mpr hs)).trans_lt (by rwa [heq] at hν)
  simpa [Measure.real,ENNReal.toReal_ofReal hε.le] using
    (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr h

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

theorem patch_error (μ:Measure G) [IsFiniteMeasure μ] {f g:G→ℝ}
    (hf:Measurable f) (hg:Measurable g) (bf:∀ z,|f z| ≤ 1) (bg:∀ z,|g z| ≤ 1)
    (c h:G) (R:ℝ) (he:∀ z,‖z‖ ≤ R → g ((c+h)-z)=f (h-z)) :
    dist (conv μ g (c+h)) (conv μ f h) ≤ 2*μ.real (closedBall 0 R)ᶜ := by
  let D:= (closedBall (0:G) R)ᶜ
  have hD : MeasurableSet D:=isClosed_closedBall.measurableSet.compl
  have hu:= (bounded_integrable μ hg bg (c+h)).sub (bounded_integrable μ hf bf h)
  rw [Real.dist_eq,conv,conv,←integral_sub (bounded_integrable μ hg bg (c+h)) (bounded_integrable μ hf bf h)]
  calc
    _ ≤ ∫ z, |g ((c+h)-z)-f (h-z)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ z, D.indicator (fun _=>(2:ℝ)) z ∂μ := by
      apply integral_mono hu.abs ((integrable_const 2).indicator hD)
      intro z
      by_cases hz:z∈D
      · rw [indicator_of_mem hz]
        exact (abs_sub _ _).trans (by linarith [bg ((c+h)-z),bf (h-z)])
      · have hn : ‖z‖ ≤ R := by simpa [D,Metric.mem_closedBall,dist_eq_norm] using hz
        simp [hz,he z hn]
    _ = _ := by rw [integral_indicator_const _ hD,smul_eq_mul,mul_comm]

end ConvolutionTests

end

section


namespace ConvolutionTests
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal

variable {G ι:Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]

/-- Uniform continuity of translations in the total variation norm,
written in the equivalent bounded-Borel-unit-ball dual formulation. -/
def VariationContinuous (μ:ι→Measure G) : Prop :=
  ∀ ε:ℝ,0 < ε → ∃ δ:ℝ,0 < δ ∧ ∀ h:G,‖h‖ < δ → ∀ i f,Measurable f →
    (∀ z,|f z| ≤ 1) → dist (conv (μ i) f h) (conv (μ i) f 0) < ε

omit [BorelSpace G] in
theorem conv_shift_scale (μ:Measure G) (f:G→ℝ) (x h:G) {d:ℝ} (hd:d≠0) :
    conv μ (fun u=>f (x+u)/d) h * d = conv μ f (x+h) := by
  unfold conv
  rw [←integral_mul_const]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  change (f (x+(h-z))/d)*d=f ((x+h)-z)
  rw [div_mul_cancel₀ _ hd]
  congr 1
  abel

theorem uniform_of_variation (μ:ι→Measure G) (hμ:VariationContinuous μ)
    {f:G→ℝ} (hf:Measurable f) {B:ℝ} (hB:∀ z,|f z| ≤ B) :
    UniformEquicontinuous (fun i=>conv (μ i) f) := by
  let d:=max 1 B
  have hd : 0 < d := zero_lt_one.trans_le (le_max_left ..)
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  obtain ⟨δ,hδ,hv⟩:=hμ (ε/d) (div_pos hε hd)
  refine ⟨δ,hδ,fun x y hxy i=>?_⟩
  let g (u:G):=f (y+u)/d
  have hg:Measurable g := (hf.comp (continuous_const.add continuous_id).measurable).div_const _
  have hbg (u:G) : |g u| ≤ 1 := by
    dsimp [g]
    rw [abs_div,abs_of_pos hd,div_le_one hd]
    exact (hB _).trans (le_max_right ..)
  have h:=hv (x-y) (by simpa [dist_eq_norm] using hxy) i g hg hbg
  have hx : conv (μ i) g (x-y)*d=conv (μ i) f x := by
    simpa [g] using conv_shift_scale (μ i) f y (x-y) hd.ne'
  have hy : conv (μ i) g 0*d=conv (μ i) f y := by
    simpa [g] using conv_shift_scale (μ i) f y 0 hd.ne'
  rw [←hx,←hy,Real.dist_eq,←sub_mul,abs_mul,abs_of_pos hd]
  exact (lt_div_iff₀ hd).mp h

theorem variation_of_uniform {n:ℕ} (μ:ι→Measure (Space (n+1))) [∀ i,IsFiniteMeasure (μ i)]
    (H:∀ g:Space (n+1)→ℝ,Measurable g → (∀ z,|g z| ≤ 1) →
      UniformEquicontinuous (fun i=>conv (μ i) g)) : VariationContinuous μ := by
  classical
  by_contra hn
  unfold VariationContinuous at hn
  push Not at hn
  obtain ⟨ε,hε,hn⟩:=hn
  have hseq (j:ℕ):=hn (1/((j:ℝ)+1)) (by positivity)
  choose h hh i f hf hb hbad using hseq
  have h1 (j:ℕ) : ‖h j‖ < 1 := (hh j).trans_le ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) j]))
  choose R hR htail using fun j=>small_tail (μ (i j)) (show 0 < ε/16 by positivity)
  let v : Space (n+1) := EuclideanSpace.single 0 (1:ℝ)
  have hv : ‖v‖=1 := by simp [v]
  obtain ⟨c,hsep⟩:=separated_centers v hv (fun j=>R j+1) (fun j=>by linarith [hR j])
  obtain ⟨g,hg,hbg,hpatch⟩:=patch_tests c _ hsep f hf hb
  obtain ⟨δ,hδ,hd⟩:=(Metric.uniformEquicontinuous_iff.mp (H g hg hbg)) (ε/2) (by positivity)
  obtain ⟨j,hj⟩:=exists_nat_one_div_lt hδ
  have hδj:‖h j‖ < δ := (hh j).trans hj
  have hp (s:Space (n+1)) (hs:‖s‖ ≤ 1) :
      dist (conv (μ (i j)) g (c j+s)) (conv (μ (i j)) (f j) s) < ε/8 := by
    apply (patch_error (μ (i j)) (hf j) hg (hb j) hbg (c j) s (R j) ?_).trans_lt
    · linarith [htail j]
    · intro z hz
      rw [show (c j+s)-z=c j+(s-z) by abel]
      exact hpatch j (s-z) ((norm_sub_le _ _).trans (by linarith))
  have hp1:=hp (h j) (h1 j).le
  have hp0:=hp 0 (by simp)
  rw [add_zero] at hp0
  have hmid:=hd (c j+h j) (c j) (by simpa [dist_eq_norm] using hδj) (i j)
  have htri:=dist_triangle4 (conv (μ (i j)) (f j) (h j)) (conv (μ (i j)) g (c j+h j))
    (conv (μ (i j)) g (c j)) (conv (μ (i j)) (f j) 0)
  rw [dist_comm (conv (μ (i j)) g (c j+h j)) (conv (μ (i j)) (f j) (h j))] at hp1
  linarith [hbad j]

theorem uniform_iff_variation {n:ℕ} (μ:ι→Measure (Space (n+1))) [∀ i,IsFiniteMeasure (μ i)] :
    (∀ f:Space (n+1)→ℝ,Measurable f → (∃ B:ℝ,∀ z,|f z| ≤ B) →
      UniformEquicontinuous (fun i=>conv (μ i) f)) ↔ VariationContinuous μ := by
  constructor
  · intro H
    exact variation_of_uniform μ (fun f hf hb=>H f hf ⟨1,hb⟩)
  · rintro h f hf ⟨B,hB⟩
    exact uniform_of_variation μ h hf hB

end ConvolutionTests

end

#print axioms ConvolutionTests.uniform_iff_variation
