import Mathlib

/-!
# Stationary expectations under a linear Markov perturbation

Source: Jeremy Voltz, https://mathoverflow.net/questions/98788 (CC BY-SA 3.0).
Formalization: @thomasharvey94.

References: P. Schweitzer, Perturbation theory and finite Markov chains (1968);
B. Heidergott and A. Hordijk, Taylor series expansions for stationary Markov
chains (2003), https://research.vu.nl/files/1907622/taylorseriesexpansions.pdf.
The result uses the usual supremum norm on all bounded measurable observables
on an arbitrary state space. The centered operator is required to have 1 in
its resolvent. The output gives the stationary expectation and every Taylor
coefficient for a bounded affine perturbation.
-/

section
namespace MarkovResponse
open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Real bounded measurable observables with the actual sup norm. -/
def observableSpace (S : Type*) [MeasurableSpace S] : Submodule ℝ (lp (fun _ : S => ℝ) ∞) where
  carrier := {f | Measurable (fun x => f x)}
  zero_mem' := measurable_const
  add_mem' := fun hf hg => hf.add hg
  smul_mem' := fun _ _ hf => measurable_const.smul hf

abbrev Observables (S : Type*) [MeasurableSpace S] := ↥(observableSpace S)

variable {S : Type*} [MeasurableSpace S]

theorem observableSpace_closed : IsClosed (observableSpace S : Set (lp (fun _ : S => ℝ) ∞)) := by
  apply IsSeqClosed.isClosed
  intro u v hu hv
  refine measurable_of_tendsto_metrizable (fun n => hu n) (tendsto_pi_nhds.mpr (fun x => ?_))
  exact ((lp.evalCLM ℝ (fun _ : S => ℝ) ∞ x).continuous.tendsto _).comp hv

instance : CompleteSpace (Observables S) := observableSpace_closed.completeSpace_coe

def value (f : Observables S) (x : S) : ℝ := f.1 x

noncomputable def oneObservable (S : Type*) [MeasurableSpace S] : Observables S :=
  ⟨1,measurable_const⟩

def ofFunction (f : S → ℝ) (hf : Measurable f) (hb : BddAbove (Set.range (fun x => ‖f x‖))) :
    Observables S := ⟨⟨f,memℓp_infty hb⟩,hf⟩

theorem integral_exists (μ : Measure S) [IsProbabilityMeasure μ] (f : Observables S) :
    Integrable (value f) μ := by
  exact Integrable.of_bound f.property.aestronglyMeasurable ‖f‖
    (Eventually.of_forall (fun x => lp.norm_apply_le_norm ENNReal.top_ne_zero f.1 x))

noncomputable def expectation (μ : Measure S) [IsProbabilityMeasure μ] : Observables S →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, value f x ∂μ
      map_add' := fun f g => integral_add (integral_exists μ f) (integral_exists μ g)
      map_smul' := fun c f => integral_smul c (value f) }
    1 (fun f => by
      rw [one_mul]
      calc
        ‖∫ x, value f x ∂μ‖ ≤ ∫ x, ‖value f x‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : S, ‖f‖ ∂μ := integral_mono (integral_exists μ f).norm (integrable_const _)
          (fun x => lp.norm_apply_le_norm ENNReal.top_ne_zero f.1 x)
        _ = ‖f‖ := by simp)

theorem expectation_one (μ : Measure S) [IsProbabilityMeasure μ] :
    expectation μ (oneObservable S) = 1 := by
  change (∫ _ : S, (1:ℝ) ∂μ)=1
  simp

end MarkovResponse
end

section
namespace MarkovResponse
open Filter Set
open scoped Topology
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

def fundamental (P : B →L[ℝ] B) (π : B →L[ℝ] ℝ) (e : B) : B →L[ℝ] B :=
  1-P+π.smulRight e

noncomputable def perturbation (P Q : B →L[ℝ] B) (π : B →L[ℝ] ℝ) (e : B) : B →L[ℝ] B :=
  Q * Ring.inverse (fundamental P π e)

omit [CompleteSpace B] in
theorem formula (P Q : B →L[ℝ] B) (π ν : B →L[ℝ] ℝ) (e : B) (z : ℝ)
    (hπe : π e=1) (hπ : ∀ g, π (P g)=π g)
    (hνe : ν e=1) (hν : ∀ g, ν ((P + z • Q) g)=ν g)
    (hA : IsUnit (fundamental P π e)) (hD : IsUnit (1-z • perturbation P Q π e)) :
    ∀ g, ν g = π ((Ring.inverse (1-z • perturbation P Q π e)) g) := by
  let A := fundamental P π e
  let D := perturbation P Q π e
  have Ainv (g : B) : A ((Ring.inverse A) g)=g :=
    congrArg (fun L : B →L[ℝ] B => L g) (Ring.mul_inverse_cancel A hA)
  have Dav (g : B) : D g = Q (Ring.inverse A g) := rfl
  have πA (g : B) : π (A g)=π g := by
    simp [A,fundamental,hπ,hπe]
  have νA (g : B) : ν (A g) = z*ν (Q g)+π g := by
    have H := hν g
    simp only [add_apply,smul_apply,map_add,map_smul,smul_eq_mul] at H
    simp [A,fundamental,hνe]
    linarith
  have balance (g : B) : ν ((1-z • D : B →L[ℝ] B) g)=π g := by
    have hn := νA (Ring.inverse A g)
    have hp := πA (Ring.inverse A g)
    rw [Ainv] at hn hp
    simp [Dav]
    linarith
  intro g
  have finv : (1-z • D : B →L[ℝ] B) (Ring.inverse (1-z • D) g)=g :=
    congrArg (fun L : B →L[ℝ] B => L g) (Ring.mul_inverse_cancel (1-z • D) hD)
  simpa only [finv] using balance ((Ring.inverse (1-z • D)) g)

theorem analytic_resolvent (D : B →L[ℝ] B) (π : B →L[ℝ] ℝ) (f : B) :
    AnalyticAt ℝ (fun z : ℝ => π ((Ring.inverse (1-z • D)) f)) 0 := by
  let T := π.comp (ContinuousLinearMap.apply ℝ B f)
  exact (T.analyticAt _).comp (spectrum.hasFPowerSeriesOnBall_inverse_one_sub_smul ℝ D).analyticAt

theorem sum_resolvent (D : B →L[ℝ] B) (π : B →L[ℝ] ℝ) (f : B) (z : ℝ)
    (hz : ‖z • D‖ < 1) :
    HasSum (fun n : ℕ => z^n*π ((D^n) f)) (π ((Ring.inverse (1-z • D)) f)) := by
  let T := π.comp (ContinuousLinearMap.apply ℝ B f)
  have hsum : HasSum (fun n : ℕ => (z • D)^n) (Ring.inverse (1-z • D)) := by
    rw [NormedRing.inverse_one_sub _ hz]
    exact (summable_geometric_of_norm_lt_one hz).hasSum
  simpa [T,smul_pow,smul_eq_mul] using T.hasSum hsum


theorem stationary_response (P Q : B →L[ℝ] B) (ν : ℝ → B →L[ℝ] ℝ) (e : B)
    (h1 : ∀ z, ν z e=1) (hA : IsUnit (fundamental P (ν 0) e))
    (hs : ∀ᶠ z in 𝓝 (0:ℝ), ∀ g, ν z ((P+z • Q) g)=ν z g) (g : B) :
    AnalyticAt ℝ (fun z => ν z g) 0 ∧
      ∀ᶠ z in 𝓝 (0:ℝ), HasSum
        (fun n : ℕ => z^n*ν 0 (((perturbation P Q (ν 0) e)^n) g)) (ν z g) := by
  let D := perturbation P Q (ν 0) e
  have hπ (f : B) : ν 0 (P f)=ν 0 f := by
    simpa only [zero_smul,add_zero] using (mem_of_mem_nhds hs) f
  have hsml : ∀ᶠ z in 𝓝 (0:ℝ), ‖z • D‖<1 := by
    have hc : Continuous (fun z : ℝ => ‖z • D‖) := continuous_id.smul continuous_const |>.norm
    exact hc.continuousAt.eventually_lt continuousAt_const (by simp)
  have heq : (fun z => ν z g) =ᶠ[𝓝 0] (fun z : ℝ => ν 0 ((Ring.inverse (1-z • D)) g)) := by
    filter_upwards [hs,hsml] with z hz hn
    exact formula P Q (ν 0) (ν z) e z (h1 0) hπ (h1 z) hz hA (Units.oneSub (z • D) hn).isUnit g
  refine ⟨(analytic_resolvent D (ν 0) g).congr heq.symm,?_⟩
  filter_upwards [heq,hsml] with z hz hn
  rw [hz]
  exact sum_resolvent D (ν 0) g z hn

end MarkovResponse
end

section
namespace MarkovResponse
open MeasureTheory Set Filter
open scoped ENNReal Topology

theorem unit_of_centered_gap {A : Type*} [Ring A] [Algebra ℝ A] (P R : A)
    (hgap : (1:ℝ)∉spectrum ℝ (P-R)) : IsUnit (1-P+R) := by
  have h := not_not.mp (show ¬¬IsUnit (algebraMap ℝ A (1:ℝ) - (P-R)) from hgap)
  have eq : (1:A)-(P-R)=1-P+R := by abel
  simpa only [map_one,eq] using h

set_option maxHeartbeats 600000 in
theorem source_response {S : Type*} [MeasurableSpace S]
    (P Q R : Observables S →L[ℝ] Observables S) (μ : ℝ → ProbabilityMeasure S)
    (hR : ∀ g x, value (R g) x = ∫ y, value g y ∂(μ 0 : Measure S))
    (hgap : (1:ℝ) ∉ spectrum ℝ (P-R))
    (hstat : ∀ᶠ z in 𝓝 (0:ℝ), ∀ g : Observables S,
      (∫ x, value ((P+z • Q) g) x ∂(μ z : Measure S))=∫ x, value g x ∂(μ z : Measure S)) :
    let D := Q * Ring.inverse (1-P+R)
    ∀ g : Observables S, AnalyticAt ℝ (fun z => ∫ x, value g x ∂(μ z : Measure S)) 0 ∧
      ∀ᶠ z in 𝓝 (0:ℝ),
        HasSum (fun n : ℕ => z^n*(∫ x, value ((D^n) g) x ∂(μ 0 : Measure S)))
          (∫ x, value g x ∂(μ z : Measure S)) := by
  let e := oneObservable S
  let π := expectation (μ 0 : Measure S)
  let D := perturbation P Q π e
  have eR : R = π.smulRight e := by
    ext1 g
    apply Subtype.ext
    ext x
    change value (R g) x = (∫ y, value g y ∂(μ 0 : Measure S))*1
    simpa only [mul_one] using hR g x
  have heA : fundamental P π e = 1-P+R := by rw [fundamental,eR]
  have heD : D = Q * Ring.inverse (1-P+R) := by dsimp [D,perturbation]; rw [heA]
  have hA := unit_of_centered_gap P R hgap
  intro D₀ g
  have H := stationary_response P Q (fun z => expectation (μ z : Measure S)) e
    (fun z => expectation_one _) (by rwa [heA]) hstat g
  have hD₀ : D=D₀ := heD
  rw [←hD₀]
  exact H

end MarkovResponse
end

section
namespace MarkovResponse
open Set MeasureTheory
open scoped ENNReal

theorem spectral_value {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (R : B →L[ℝ] B) (v : B) (hv : v≠0) (r : ℝ) (h : R v=r • v) :
    r∈spectrum ℝ R := by
  change ¬IsUnit (algebraMap ℝ (B →L[ℝ] B) r-R)
  intro hu
  let A := algebraMap ℝ (B →L[ℝ] B) r-R
  have hz : A v=0 := by simp [A,h,Algebra.algebraMap_eq_smul_one]
  have eq : (Ring.inverse A) (A v)=v :=
    congrArg (fun T : B →L[ℝ] B => T v) (Ring.inverse_mul_cancel A hu)
  exact hv (by simpa [hz] using eq.symm)

theorem reset_spectrum {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (π : B →L[ℝ] ℝ) (e v : B) (hπ : π e=1) (hv : v≠0) (hz : π v=0) :
    spectrum ℝ (π.smulRight e)={0,1} := by
  let R := π.smulRight e
  have hid : IsIdempotentElem R := by
    ext x
    change π (π x • e) • e = π x • e
    simp [hπ]
  refine Set.Subset.antisymm (hid.spectrum_subset ℝ) ?_
  intro r hr
  rcases Set.mem_insert_iff.mp hr with rfl|hr
  · exact spectral_value R v hv 0 (by simp [R,hz])
  · rw [Set.mem_singleton_iff] at hr
    subst r
    have he : e≠0 := by intro he;simp [he] at hπ
    exact spectral_value R e he 1 (by simp [R,hπ])

variable {S : Type*} [MeasurableSpace S]

/-- Independent refresh from μ has the same spectrum for every μ, provided
the observables distinguish at least two states. -/
theorem independent_refresh_spectrum (μ : Measure S) [IsProbabilityMeasure μ]
    (f : Observables S) (x y : S) (hxy : value f x≠value f y) :
    spectrum ℝ ((expectation μ).smulRight (oneObservable S))={0,1} := by
  let π := expectation μ
  let e := oneObservable S
  let v := f-(π f) • e
  have hv : v≠0 := by
    intro hz
    have hx := congrArg (fun g : Observables S => value g x) hz
    have hy := congrArg (fun g : Observables S => value g y) hz
    change value f x-(π f)*1=0 at hx
    change value f y-(π f)*1=0 at hy
    apply hxy
    linarith
  have h0 : π v = 0 := by simp [v,π,e,expectation_one]
  exact reset_spectrum π e v (expectation_one _) hv h0


open ProbabilityTheory

/-- The refresh operator is induced by a genuine Markov kernel. Its only
stationary probability is the prescribed law, independently of its spectrum. -/
theorem independent_refresh (μ : Measure S) [IsProbabilityMeasure μ]
    (f : Observables S) (x y : S) (hxy : value f x≠value f y) :
    let R := (expectation μ).smulRight (oneObservable S)
    (∀ g s, value (R g) s = ∫ t, value g t ∂Kernel.const S μ s) ∧
    spectrum ℝ R={0,1} ∧
    ∀ ν : Measure S, IsProbabilityMeasure ν → (Kernel.const S μ ∘ₘ ν=ν ↔ ν=μ) := by
  dsimp only
  refine ⟨?_,independent_refresh_spectrum μ f x y hxy,?_⟩
  · intro g s
    change (∫ t, value g t ∂μ)*1=∫ t, value g t ∂μ
    exact mul_one _
  · intro ν hν
    letI := hν
    simp [eq_comm]

end MarkovResponse
end

#print axioms MarkovResponse.source_response
#print axioms MarkovResponse.independent_refresh
