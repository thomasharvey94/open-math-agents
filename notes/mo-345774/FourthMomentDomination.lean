import Mathlib

/-!
# Distribution domination for the second and fourth moments of centered sums

Source: Iv Yar, https://mathoverflow.net/questions/345774 (CC BY-SA 4.0).
This theorem treats finite independent real families with fourth moments.
The scalar fourth moment follows by expanding the independent centered sum,
as in the classical Rosenthal moment estimates. Domination of the aggregate
laws outside zero suffices, even for different probability spaces.
Formalization: @thomasharvey94.
-/

section
namespace FourthComparison
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
noncomputable def mom (μ : Measure Ω) (f : Ω → ℝ) (j : ℕ) := ∫ x, (f x)^j ∂μ

theorem pow_int {f : Ω → ℝ} (hf : MemLp f 4 μ) (j : ℕ) (hj : j ≤ 4) :
    Integrable (fun x => (f x)^j) μ := by
  have hp : MemLp f (j : ℝ≥0∞) μ := hf.mono_exponent (by exact_mod_cast hj)
  apply (integrable_norm_iff (hf.aestronglyMeasurable.pow j)).mp
  simpa only [Pi.pow_apply,norm_pow] using hp.integrable_norm_pow'

theorem moment_add {X Y : Ω → ℝ} (hi : IndepFun X Y μ) (hx : MemLp X 4 μ) (hy : MemLp Y 4 μ)
    (h0 : mom μ X 1 = 0) (h1 : mom μ Y 1 = 0) :
    mom μ (X + Y) 1 = 0 ∧ mom μ (X+Y) 2 = mom μ X 2 + mom μ Y 2 ∧
    mom μ (X+Y) 4 = mom μ X 4 + mom μ Y 4 + 6*mom μ X 2*mom μ Y 2 := by
  have hi' (k l : ℕ) : IndepFun (fun x => (X x)^k) (fun x => (Y x)^l) μ :=
    hi.comp (φ := fun z : ℝ => z^k) (ψ := fun z : ℝ => z^l) (by fun_prop) (by fun_prop)
  have hmul (k l : ℕ) : (∫ x, (X x)^k*(Y x)^l ∂μ) = mom μ X k * mom μ Y l :=
    (hi' k l).integral_fun_mul_eq_mul_integral (hx.aestronglyMeasurable.pow _) (hy.aestronglyMeasurable.pow _)
  have hint (k l : ℕ) (hk : k≤4) (hl : l≤4) : Integrable (fun x => (X x)^k*(Y x)^l) μ :=
    (hi' k l).integrable_mul (pow_int hx k hk) (pow_int hy l hl)
  have hs (a : ℝ) (k l : ℕ) (hk : k≤4) (hl : l≤4) :
      Integrable (fun x => a*((X x)^k*(Y x)^l)) μ := (hint k l hk hl).const_mul _
  have hX := pow_int hx
  have hY := pow_int hy
  constructor
  · simpa [mom, integral_add (hx.integrable (by norm_num)) (hy.integrable (by norm_num))] using congrArg₂ (· + ·) h0 h1
  constructor
  · have e : (fun x => ((X+Y) x)^2) = fun x => (X x)^2+(Y x)^2+2*((X x)^1*(Y x)^1) := by funext x; simp [Pi.add_apply]; ring
    unfold mom
    rw [e]
    repeat rw [integral_add (by repeat first | apply Integrable.add | apply hs <;> decide | apply hX <;> decide | apply hY <;> decide)
         (by first | apply hs <;> decide | apply hY <;> decide)]
    rw [integral_const_mul,hmul,h0,zero_mul,mul_zero,add_zero]
  · have e : (fun x => ((X+Y) x)^4) = fun x => (X x)^4+(Y x)^4+4*((X x)^3*(Y x)^1)+
        4*((X x)^1*(Y x)^3)+6*((X x)^2*(Y x)^2) := by funext x; simp [Pi.add_apply]; ring
    unfold mom
    rw [e]
    repeat rw [integral_add (by repeat first | apply Integrable.add | apply hs <;> decide | apply hX <;> decide | apply hY <;> decide)
         (by first | apply hs <;> decide | apply hY <;> decide)]
    simp only [integral_const_mul,hmul,h0,h1,mul_zero,zero_mul,add_zero]
    unfold mom
    ring

theorem moment_sum {ι : Type*} [DecidableEq ι] (X : ι → Ω → ℝ) (hi : iIndepFun X μ)
    (hm : ∀ i, Measurable (X i)) (hp : ∀ i, MemLp (X i) 4 μ) (h0 : ∀ i, mom μ (X i) 1 = 0) (s : Finset ι) :
    mom μ (∑ i ∈ s, X i) 1 = 0 ∧ mom μ (∑ i ∈ s, X i) 2 = ∑ i ∈ s, mom μ (X i) 2 ∧
    mom μ (∑ i ∈ s, X i) 4 = ∑ i ∈ s, mom μ (X i) 4 +
      3*((∑ i ∈ s, mom μ (X i) 2)^2-∑ i ∈ s, (mom μ (X i) 2)^2) := by
  induction s using Finset.induction with
  | empty => simp [mom]
  | insert a s ha ih =>
    have hs : MemLp (∑ i ∈ s, X i) 4 μ := by convert! memLp_finsetSum s (fun i _ => hp i) using 1; ext x; simp
    obtain ⟨h1,h2,h4⟩ := moment_add (hi.indepFun_finsetSum_of_notMem hm ha).symm (hp a) hs (h0 a) ih.1
    simp only [Finset.sum_insert ha]
    rw [ih.2.1] at h2 h4
    rw [ih.2.2] at h4
    exact ⟨h1,h2,by rw [h4];ring⟩
end FourthComparison
end

section
namespace FourthComparison
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

noncomputable def aggregate (μ : Measure Ω) (X : ι → Ω → ℝ) : Measure ℝ :=
  (∑ i, Measure.map (X i) μ).restrict ({0}ᶜ : Set ℝ)

theorem marginal_sum (X : ι → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hp : ∀ i, MemLp (X i) 4 μ)
    {k : ℕ} (hk : k ≠ 0) (hb : k≤4) :
    (∫ x : ℝ, x^k ∂aggregate μ X) = ∑ i, mom μ (X i) k := by
  have hi (i : ι) : Integrable (fun x : ℝ => x^k) (Measure.map (X i) μ) :=
    (integrable_map_measure (by fun_prop) (hm i).aemeasurable).mpr (pow_int (hp i) k hb)
  unfold aggregate
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simpa using (show x^k=0 from by
    have he : x=0 := by simpa using hx
    simp [he,hk])),integral_finsetSum_measure (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ => integral_map (hm i).aemeasurable (by fun_prop)

theorem square_moment (Z : Ω → ℝ) (hp : MemLp Z 4 μ) : (mom μ Z 2)^2 ≤ mom μ Z 4 := by
  let T := fun x => (Z x)^2
  have h : MemLp T 2 μ := (memLp_two_iff_integrable_sq (hp.aestronglyMeasurable.pow 2)).2 (by
    simpa [←pow_mul] using pow_int hp 4 (by decide))
  have hv := variance_nonneg T μ
  rw [variance_eq_sub h] at hv
  exact sub_nonneg.mp (by simpa [mom,T,Pi.pow_apply,←pow_mul] using hv)

theorem comparison (X : ι → Ω → ℝ) (Y : κ → Ω' → ℝ)
    (hx : iIndepFun X μ) (hy : iIndepFun Y ν)
    (mx : ∀ i, Measurable (X i)) (myy : ∀ i, Measurable (Y i))
    (lx : ∀ i, MemLp (X i) 4 μ) (ly : ∀ i, MemLp (Y i) 4 ν)
    (zx : ∀ i, mom μ (X i) 1 = 0) (zy : ∀ i, mom ν (Y i) 1 = 0)
    (hdom : aggregate μ X ≤ aggregate ν Y) :
    mom μ (∑ i, X i) 2 ≤ mom ν (∑ i, Y i) 2 ∧
    mom μ (∑ i, X i) 4 ≤ 4*mom ν (∑ i, Y i) 4 := by
  classical
  have hcmp (k:ℕ) (hk:k≠0) (hb:k≤4) (hpos:∀ x:ℝ,0≤x^k) :
      (∑ i, mom μ (X i) k) ≤ ∑ i, mom ν (Y i) k := by
    rw [←marginal_sum X mx lx hk hb,←marginal_sum Y myy ly hk hb]
    apply integral_mono_measure hdom (.of_forall hpos)
    apply Integrable.restrict
    apply integrable_finsetSum_measure.mpr
    intro i _
    exact (integrable_map_measure (by fun_prop) (myy i).aemeasurable).mpr (pow_int (ly i) k hb)
  obtain ⟨_,xs,xf⟩ := moment_sum X hx mx lx zx univ
  obtain ⟨_,ys,yf⟩ := moment_sum Y hy myy ly zy univ
  have cm2 := hcmp 2 (by decide) (by decide) sq_nonneg
  have cm4 := hcmp 4 (by decide) (by decide) (fun _ => by positivity)
  constructor
  · rwa [xs,ys]
  have hx0 (i:ι) : 0 ≤ mom μ (X i) 2 := integral_nonneg fun _ => sq_nonneg _
  have hy0 (i:κ) : 0 ≤ mom ν (Y i) 2 := integral_nonneg fun _ => sq_nonneg _
  have e := sum_sq_le_sq_sum_of_nonneg (s:=univ) (fun i _ => hy0 i)
  have e' := square_moment (∑ i,Y i) (by convert! memLp_finsetSum univ (fun i _ => ly i) using 1; ext x; simp)
  rw [ys] at e'
  have hxpos : 0≤∑ i,(mom μ (X i) 2)^2 := sum_nonneg fun i _ => sq_nonneg _
  have hsq := mul_self_le_mul_self (sum_nonneg fun i _ => hx0 i) cm2
  rw [xf]
  nlinarith
end FourthComparison
end

#print axioms FourthComparison.comparison
