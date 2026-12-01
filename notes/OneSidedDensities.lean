import Mathlib

/-! A refinement of https://mathoverflow.net/questions/474556. Contributor: @thomasharvey94. -/


namespace Eikonal
open MeasureTheory Metric Set Filter Asymptotics
open scoped Topology


open Metric Set Filter
open scoped Topology
variable {X : Type*} [MetricSpace X] [ProperSpace X]

/-- A compact set can be augmented by a countable set whose mesh is quadratically
smaller than the distance to the original set. -/
theorem isolated_dense_anchors (E : Set X) (hE : IsCompact E) (hne : E.Nonempty) :
    ∃ F : Set X, IsCompact F ∧ E ⊆ F ∧ (F \ E).Countable ∧
      (∀ x, infDist x E ≤ 1 → infDist x F ≤ 4*(infDist x E)^2) ∧
      ∀ x∉E, ∀ᶠ y in 𝓝 x, y∈F → y=x := by
  classical
  let r (n : ℕ) := (1/2:ℝ)^n
  have hpos (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hmono : Antitone r := pow_right_anti₀ (by norm_num) (by norm_num)
  have equivR (x : X) (n : ℕ) : x∈cthickening (r n) E ↔ infDist x E ≤ r n := by
    rw [mem_cthickening_iff, ← ENNReal.ofReal_toReal (infEDist_ne_top hne),
      ENNReal.ofReal_le_ofReal_iff (hpos n).le]
    rfl
  have hcover (n : ℕ) := (hE.cthickening (r:=r n)).finite_cover_balls
      (show 0 < (r n)^2 by positivity)
  choose Q hQ hfin hnet using hcover
  let S := E ∪ ⋃ n, Q n
  let finitePart (n : ℕ) := ⋃ i ∈ Finset.range n, Q i
  have hpre (n : ℕ) : (finitePart n).Finite :=
    (Finset.finite_toSet _).biUnion (fun i _ => hfin i)
  have localize (n : ℕ) : closure S ⊆ cthickening (r n) E ∪ finitePart n := by
    apply closure_minimal _ (isClosed_cthickening.union (hpre n).isClosed)
    intro x hx
    rcases hx with h | h
    · exact Or.inl ((equivR x n).mpr (by rw [infDist_zero_of_mem h]; exact (hpos n).le))
    · obtain ⟨m,hm⟩ := mem_iUnion.mp h
      by_cases hl : m<n
      · exact Or.inr (mem_iUnion₂.mpr ⟨m,Finset.mem_range.mpr hl,hm⟩)
      · exact Or.inl (cthickening_mono (hmono (Nat.le_of_not_gt hl)) E (hQ m hm))
  refine ⟨closure S,?_,(subset_union_left.trans subset_closure),?_,?_,?_⟩
  · apply (hE.cthickening (r:=r 0)).of_isClosed_subset isClosed_closure
    simpa [finitePart] using localize 0
  · refine (countable_iUnion (fun n => (hfin n).countable)).mono ?_
    rintro x ⟨hx,hout⟩
    have hdist := (hE.isClosed.notMem_iff_infDist_pos hne).mp hout
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hdist (show (1/2:ℝ)<1 by norm_num)
    have hnot : x∉cthickening (r n) E := fun hh => (not_le_of_gt hn) ((equivR _ _).mp hh)
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp ((localize n hx).resolve_left hnot)
    exact mem_iUnion.mpr ⟨i,hi⟩
  · intro x hx
    by_cases he : x∈E
    · have hF : x∈closure S := subset_closure (Or.inl he)
      simp [infDist_zero_of_mem he,infDist_zero_of_mem hF]
    have hd := (hE.isClosed.notMem_iff_infDist_pos hne).mp he
    obtain ⟨n,hl,hr⟩ := exists_nat_pow_near_of_lt_one hd hx
      (show (0:ℝ)<1/2 by norm_num) (show (1/2:ℝ)<1 by norm_num)
    have H := hnet n ((equivR _ _).mpr hr)
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp H
    have hyF : y∈closure S := subset_closure (Or.inr (mem_iUnion.mpr ⟨n,hy⟩))
    have hdist : dist x y < (r n)^2 := hxy
    apply (infDist_le_dist_of_mem hyF).trans (hdist.le.trans ?_)
    change (1/2:ℝ)^(n+1) < infDist x E at hl
    rw [pow_succ] at hl
    have h2 : r n ≤ 2*infDist x E := by dsimp [r]; linarith
    nlinarith [pow_le_pow_left₀ (hpos n).le h2 2]

  · intro x hout
    have hd := (hE.isClosed.notMem_iff_infDist_pos hne).mp hout
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hd (show (1/2:ℝ)<1 by norm_num)
    have ht : x∉cthickening (r n) E :=
      fun hh => (not_le_of_gt hn) ((equivR _ _).mp hh)
    have hf : (finitePart n \ {x}).Finite := (hpre n).sdiff
    have hs : x∈(cthickening (r n) E ∪ (finitePart n \ {x}))ᶜ := by simp [ht]
    filter_upwards [(isClosed_cthickening.union hf.isClosed).isOpen_compl.mem_nhds hs] with y hy hS
    by_contra hne
    have hh := localize n hS
    exact hy (hh.imp_right (fun ha => ⟨ha,hne⟩))

theorem dense_anchors (E : Set X) (hE : IsCompact E) (hne : E.Nonempty) :
    ∃ F : Set X, IsCompact F ∧ E ⊆ F ∧ (F \ E).Countable ∧
      ∀ x, infDist x E ≤ 1 → infDist x F ≤ 4*(infDist x E)^2 := by
  obtain ⟨F,hc,hs,hn,hm,_⟩ := isolated_dense_anchors E hE hne
  exact ⟨F,hc,hs,hn,hm⟩


theorem variable_envelope (E F : Set ℝ) (hF : IsCompact F) (hne : E.Nonempty)
    (hsub : E ⊆ F) (hnul : volume F=0)
    (hmesh : ∀ x, infDist x E ≤ 1 → infDist x F ≤ 4*(infDist x E)^2)
    (g : ℝ → ℝ) (k : NNReal) (hk : (k:ℝ)<1) (hg : LipschitzWith k g) :
    ∃ f : ℝ → ℝ, LipschitzWith 1 f ∧ (∀ᵐ x, |deriv f x|=1) ∧
      (∀ x∈E, f x=g x) ∧
      (∀ x, infDist x E ≤ 1 → 0 ≤ f x-g x ∧ f x-g x ≤ 8*(infDist x E)^2) ∧
      (∀ x∈E, HasDerivAt (fun y => f y-g y) 0 x) ∧
      ∀ x∉E, (∀ᶠ y in 𝓝 x, y∈F → y=x) → ∀ w, HasDerivAt f w x → |w|=1 := by
  classical
  have mins (x : ℝ) := hF.exists_isMinOn (hne.mono hsub)
    (f:=fun z : ℝ => g z+|x-z|) (hg.continuous.add (by fun_prop)).continuousOn
  choose foot hfoot least using mins
  let f (x : ℝ) := g (foot x)+|x-foot x|
  have contact (x z : ℝ) (hz : z∈F) : f x ≤ g z+|x-z| := least x hz
  have lip : LipschitzWith 1 f := by
    have H (x y : ℝ) : f x - f y ≤ |x-y| := by
      have h := contact x (foot y) (hfoot y)
      change f x-(g (foot y)+|y-foot y|) ≤ |x-y|
      linarith [abs_sub_le x y (foot y)]
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one,one_mul,Real.dist_eq,abs_le]
    exact ⟨by have := H y x; rw [abs_sub_comm y x] at this; linarith,H x y⟩
  have bound (x y : ℝ) : g x - g y ≤ (k:ℝ) * |x-y| := by
    exact (le_abs_self _).trans (by simpa [Real.dist_eq] using hg.dist_le_mul x y)
  have unit (x y : ℝ) : g x - g y ≤ |x-y| :=
    (bound x y).trans (by simpa using mul_le_mul_of_nonneg_right hk.le (abs_nonneg (x-y)))
  have below (x : ℝ) : 0 ≤ f x-g x := by
    dsimp [f]
    linarith only [unit x (foot x)]
  have above (x : ℝ) : f x-g x ≤ 2*infDist x F := by
    obtain ⟨z,hz,H⟩ := hF.exists_infDist_eq_dist (hne.mono hsub) x
    rw [H,Real.dist_eq]
    have hb := unit z x
    rw [abs_sub_comm z x] at hb
    linarith [contact x z hz]
  have exactF (x : ℝ) (hx : x∈F) : f x=g x := by
    have ha := above x
    rw [infDist_zero_of_mem hx] at ha
    linarith [below x]
  have away (x : ℝ) (hx : x∉F) (hd : DifferentiableAt ℝ f x) : |deriv f x|=1 := by
    let z := foot x
    have hxz : x≠z := fun eq => hx (eq ▸ hfoot x)
    let cone (y : ℝ) := g z+|y-z|
    have H : IsLocalMax (fun y => f y-cone y) x := by
      apply IsMaxOn.isLocalMax (s:=univ) _ (by simp)
      intro y _
      change f y-(g z+|y-z|) ≤ (g (foot x)+|x-foot x|)-(g z+|x-z|)
      dsimp [z]
      linarith [contact y (foot x) (hfoot x)]
    have hxsub : HasDerivAt (fun y : ℝ => y-z) 1 x := by
      simpa using (hasDerivAt_id x).sub_const z
    have compute (w : ℝ) (hw : HasDerivAt cone w x) : deriv f x=w := by
      have G := H.deriv_eq_zero
      exact sub_eq_zero.mp (((hd.hasDerivAt.sub hw).deriv).symm.trans G)
    rcases lt_or_gt_of_ne hxz with h | h
    · have hg : HasDerivAt cone (-1) x := by
        simpa [cone] using ((hasDerivAt_abs_neg (sub_neg.mpr h)).comp x hxsub).const_add (g z)
      rw [compute (-1) hg]
      norm_num
    · have hg : HasDerivAt cone 1 x := by
        simpa [cone] using ((hasDerivAt_abs_pos (sub_pos.mpr h)).comp x hxsub).const_add (g z)
      rw [compute 1 hg,abs_one]
  refine ⟨f,lip,?_,?_,?_,?_,?_⟩
  · have hout : ∀ᵐ x ∂(volume : Measure ℝ), x∉F := by simpa [ae_iff] using hnul
    filter_upwards [hout,lip.ae_differentiableAt (μ:=volume)] with x hx hdiff
    exact away x hx hdiff
  · exact fun x hx => exactF x (hsub hx)
  · exact fun x hx => ⟨below x, by linarith [above x, hmesh x hx]⟩
  · intro x hx
    rw [hasDerivAt_iff_isLittleO, isLittleO_iff]
    intro ε he
    filter_upwards [ball_mem_nhds x (show 0 < min 1 (ε/8) by positivity)] with y hy
    have hxy : |y-x| < min 1 (ε/8) := hy
    have h1 := hxy.trans_le (min_le_left _ _)
    have h2 := hxy.trans_le (min_le_right _ _)
    have hdist : infDist y E ≤ |y-x| := infDist_le_dist_of_mem hx
    have Q := hmesh y (hdist.trans h1.le)
    have Q' := pow_le_pow_left₀ (infDist_nonneg) hdist 2
    simp only [exactF x (hsub hx), sub_self, sub_zero, smul_zero,
      Real.norm_eq_abs, abs_of_nonneg (below y)]
    nlinarith [above y,mul_nonneg (abs_nonneg (y-x)) (show 0 ≤ ε-8* |y-x| by linarith)]

  · intro x hout hiso w hd
    by_cases hx : x∈F
    · obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hiso
      have localF : f =ᶠ[𝓝 x] fun y => g x+|y-x| := by
        filter_upwards [ball_mem_nhds x (show 0 < (1-(k:ℝ)) * δ/3 by positivity)] with y hy
        have hxy : |y-x| < (1-(k:ℝ)) * δ/3 := hy
        have he : foot y=x := by
          by_contra hn
          have hg : δ ≤ |foot y-x| := le_of_not_gt (fun H => hn (hball H (hfoot y)))
          have hval := bound x (foot y)
          rw [abs_sub_comm x (foot y)] at hval
          have ht := abs_sub_le (foot y) y x
          rw [abs_sub_comm (foot y) y] at ht
          have hh := contact y x hx
          change g (foot y)+|y-foot y| ≤ g x+|y-x| at hh
          nlinarith [mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hk.le)]
        simp [f,he]
      have hg : HasDerivAt (fun y => g x+|y-x|) w x := hd.congr_of_eventuallyEq localF.symm
      have hlin : HasDerivAt (fun y : ℝ => g x+(y-x)) 1 x := by
        simpa using ((hasDerivAt_id x).sub_const x).const_add (g x)
      have hright : HasDerivWithinAt (fun y => g x+|y-x|) 1 (Ici x) x := by
        apply hlin.hasDerivWithinAt.congr
        · intro z hz
          rw [abs_of_nonneg (sub_nonneg.mpr hz)]
        · simp
      have h1 : w=1 := (hg.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici x)).symm.trans
        (hright.derivWithin (uniqueDiffWithinAt_Ici x))
      rw [h1,abs_one]

    · have H := away x hx hd.differentiableAt
      rwa [hd.deriv] at H



/-- The envelope agrees to second order with the datum on the prescribed set;
all of its classical derivatives outside the set have modulus one. -/
theorem prescribe_variable_germ (E : Set ℝ) (hE : IsCompact E) (hne : E.Nonempty)
    (hnull : volume E=0) (g : ℝ → ℝ) (k : NNReal) (hk : (k:ℝ)<1)
    (hg : LipschitzWith k g) :
    ∃ f : ℝ → ℝ, LipschitzWith 1 f ∧ (∀ᵐ x, |deriv f x|=1) ∧
      (∀ x∈E, f x=g x) ∧
      (∀ x, infDist x E ≤ 1 → 0 ≤ f x-g x ∧ f x-g x ≤ 8*(infDist x E)^2) ∧
      (∀ x∈E, HasDerivAt (fun y => f y-g y) 0 x) ∧
      (∀ x∈E, ∀ w, HasDerivAt f w x ↔ HasDerivAt g w x) ∧
      ∀ x∉E, ∀ w, HasDerivAt f w x → |w|=1 := by
  obtain ⟨F,hF,hsub,hcount,hmesh,hiso⟩ := isolated_dense_anchors E hE hne
  have hFnull : volume F=0 := by
    have hh := measure_union_null hnull (hcount.measure_zero (μ:=volume))
    exact measure_mono_null (fun x hx => by by_cases he : x∈E
                                            · exact Or.inl he
                                            · exact Or.inr ⟨hx,he⟩) hh
  obtain ⟨f,hl,ha,he,hq,hd,ho⟩ := variable_envelope E F hF hne hsub hFnull hmesh g k hk hg
  refine ⟨f,hl,ha,he,hq,hd,?_,fun x hx => ho x hx (hiso x hx)⟩
  intro x hx w
  constructor
  · intro hf
    have eq : f - (fun y => f y-g y) = g := by ext y; simp
    simpa [eq] using hf.sub (hd x hx)
  · intro hgw
    have eq : (fun y => f y-g y) + g = f := by ext y; simp
    simpa [eq] using (hd x hx).add hgw

#print axioms prescribe_variable_germ
end Eikonal


namespace Eikonal
open Set MeasureTheory
open scoped Interval
/-- Any continuous field of strictly subunit slopes on a nonempty compact null
set is realized exactly there by a Lipschitz solution of the eikonal equation. -/
theorem prescribe_continuous_slopes (E : Set ℝ) (hE : IsCompact E) (hne : E.Nonempty)
    (hnull : volume E = 0) (v : C(E, ℝ)) (hv : ∀ x, |v x| < 1) :
    ∃ f : ℝ → ℝ, LipschitzWith 1 f ∧ (∀ᵐ x, |deriv f x| = 1) ∧
      (∀ x : E, HasDerivAt f (v x) x) ∧
      ∀ x ∉ E, ∀ w, HasDerivAt f w x → |w| = 1 := by
  classical
  letI : CompactSpace E := isCompact_iff_compactSpace.mp hE
  obtain ⟨a, ha⟩ := hne
  have hnon : (univ : Set E).Nonempty := ⟨⟨a,ha⟩, mem_univ _⟩
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMaxOn hnon v.continuous.abs.continuousOn
  let k : NNReal := ⟨|v z|, abs_nonneg _⟩
  have hk : (k:ℝ) < 1 := hv z
  have hmem (x : E) : v x ∈ Icc (-(k:ℝ)) (k:ℝ) :=
    abs_le.mp (hz (mem_univ x))
  have hn : (Icc (-(k:ℝ)) (k:ℝ)).Nonempty := ⟨v z, hmem z⟩
  obtain ⟨V,hV,he⟩ := v.exists_restrict_eq_forall_mem_of_closed hmem hn hE.isClosed
  let g (x : ℝ) := ∫ t in (0:ℝ)..x, V t
  have dg (x : ℝ) : HasDerivAt g (V x) x := by
    exact intervalIntegral.integral_hasDerivAt_right (V.continuous.intervalIntegrable _ _)
      V.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter V.continuous.continuousAt
  have hLip : LipschitzWith k g := by
    apply lipschitzWith_of_nnnorm_deriv_le (fun x => (dg x).differentiableAt)
    intro x
    rw [(dg x).deriv]
    exact_mod_cast (show ‖V x‖ ≤ (k:ℝ) from abs_le.mpr (hV x))
  obtain ⟨f,hl,hu,_,_,_,hder,hout⟩ := prescribe_variable_germ E hE ⟨a,ha⟩ hnull g k hk hLip
  refine ⟨f,hl,hu,?_,hout⟩
  intro x
  have heq : V x = v x := congrArg (fun q : C(E,ℝ) => q x) he
  exact (hder x x.property _).mpr (heq ▸ dg x)

#print axioms prescribe_continuous_slopes
end Eikonal


/-!
# Prescribing both one-sided densities on a compact null set

The one-sided limits use Lebesgue measure of half-open intervals. Endpoints have
zero measure, so these are the usual one-sided densities.
-/

namespace Eikonal
open MeasureTheory Metric Set Filter
open scoped Topology Interval

def HasOneSidedDensities (A : Set ℝ) (x q : ℝ) : Prop :=
  Tendsto (fun y => volume.real (A ∩ Ioc y x) / (x-y)) (𝓝[<] x) (𝓝 q) ∧
  Tendsto (fun y => volume.real (A ∩ Ioc x y) / (y-x)) (𝓝[>] x) (𝓝 q)

theorem density_iff_hasDerivAt {A : Set ℝ} {F : ℝ → ℝ}
    (mass : ∀ a b, a ≤ b → F b - F a = volume.real (A ∩ Ioc a b)) (x q : ℝ) :
    HasOneSidedDensities A x q ↔ HasDerivAt F q x := by
  rw [HasOneSidedDensities, hasDerivAt_iff_tendsto_slope_left_right]
  apply and_congr
  · apply tendsto_congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field, ← mass y x (le_of_lt hy)]
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
  · apply tendsto_congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field, ← mass x y (le_of_lt hy)]

theorem measure_primitive {F : ℝ → ℝ} {K : NNReal} (hLip : LipschitzWith K F)
    (hbin : ∀ᵐ x, deriv F x = 0 ∨ deriv F x = 1) :
    ∃ A : Set ℝ, MeasurableSet A ∧
      ∀ a b, a ≤ b → F b - F a = volume.real (A ∩ Ioc a b) := by
  classical
  let A : Set ℝ := {x | deriv F x = 1}
  have hm : MeasurableSet A := (measurable_deriv F) (measurableSet_singleton (1:ℝ))
  refine ⟨A,hm,?_⟩
  intro a b hab
  have hI : AbsolutelyContinuousOnInterval F a b := hLip.lipschitzOnWith.absolutelyContinuousOnInterval
  rw [← hI.integral_deriv_eq_sub]
  calc
    _ = ∫ x in a..b, A.indicator (1 : ℝ → ℝ) x := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hbin] with x hx _
      rcases hx with h|h <;> simp [A,h]
    _ = volume.real (A ∩ Ioc a b) := by
      rw [intervalIntegral.integral_of_le hab,integral_indicator_one hm, measureReal_restrict_apply hm]

/-- A compact null subset of the real line supports an arbitrary continuous
field of densities strictly between zero and one. It is the entire locus where
the two one-sided densities exist with a common strictly intermediate value. -/
theorem prescribe_one_sided_densities (E : Set ℝ) (hE : IsCompact E) (hne : E.Nonempty)
    (hnull : volume E = 0) (p : C(E,ℝ)) (hp : ∀ x, p x ∈ Ioo (0:ℝ) 1) :
    ∃ A : Set ℝ, MeasurableSet A ∧ ∀ x q : ℝ, 0 < q → q < 1 →
      (HasOneSidedDensities A x q ↔ ∃ hx : x ∈ E, p ⟨x,hx⟩ = q) := by
  let v : C(E,ℝ) := ⟨fun x => 2*p x-1, by fun_prop⟩
  have hv (x : E) : |v x| < 1 := by
    change |2*p x-1| < 1
    rw [abs_lt]
    have H := hp x
    constructor <;> linarith [H.1,H.2]
  obtain ⟨f,hl,hu,he,ho⟩ := prescribe_continuous_slopes E hE hne hnull v hv
  let F (x : ℝ) := (f x+x)/2
  have hd (x w : ℝ) (h : HasDerivAt f w x) : HasDerivAt F ((w+1)/2) x := by
    simpa [F] using (h.add (hasDerivAt_id x)).div_const 2
  have back (x q : ℝ) (h : HasDerivAt F q x) : HasDerivAt f (2*q-1) x := by
    have hh := (h.const_mul 2).sub (hasDerivAt_id x)
    have eq : (fun x => 2*F x) - id = f := by funext t; simp [F]; ring
    simpa [eq] using hh
  have hL : LipschitzWith 1 F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have H := hl.dist_le_mul x y
    simp only [NNReal.coe_one,one_mul,Real.dist_eq] at *
    rw [show F x-F y = ((f x-f y)+(x-y))/2 by dsimp [F]; ring, abs_div]
    have B := abs_add_le (f x - f y) (x-y)
    norm_num
    linarith
  have hbin : ∀ᵐ x, deriv F x = 0 ∨ deriv F x = 1 := by
    filter_upwards [hu,hl.ae_differentiableAt (μ:=volume)] with x hx hdiff
    rw [(hd _ _ hdiff.hasDerivAt).deriv]
    rcases abs_choice (deriv f x) with H|H <;> rw [H] at hx
    · right; linarith
    · left; linarith
  obtain ⟨A,hm,mass⟩ := measure_primitive hL hbin
  refine ⟨A,hm,fun x q hq₀ hq₁ => ?_⟩
  rw [density_iff_hasDerivAt mass]
  constructor
  · intro h
    have H := back x q h
    have hx : x ∈ E := by
      by_contra hx
      have ht : |2*q-1| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
      exact ht.ne (ho x hx _ H)
    refine ⟨hx,?_⟩
    have eq := H.unique (he ⟨x,hx⟩)
    change 2*q-1 = 2*p ⟨x,hx⟩-1 at eq
    linarith
  · rintro ⟨hx,rfl⟩
    convert hd _ _ (he ⟨x,hx⟩) using 1
    dsimp [v]
    ring

#print axioms prescribe_one_sided_densities
end Eikonal
