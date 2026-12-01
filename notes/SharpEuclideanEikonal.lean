import Mathlib

/-!
# Sharp exceptional-gradient dimension in Euclidean space

Source: https://mathoverflow.net/questions/474556
Contributor: @thomasharvey94

A single Lipschitz function attains the full ambient Hausdorff dimension for
every nontrivial threshold. Its exceptional set is compact and null.
-/

section

namespace Eikonal
open Set MeasureTheory
open scoped ENNReal NNReal
noncomputable section

def evenDigit {b : ℕ} (i : Fin b) : Fin (2*b) := ⟨2*i.val,by omega⟩
def encode {b : ℕ} (a : ℕ → Fin b) := Real.ofDigits (fun n => evenDigit (a n))
def digitSet (b : ℕ) : Set ℝ := range (@encode b)

theorem digit_compact (b : ℕ) : IsCompact (digitSet b) := by
  apply isCompact_range
  apply Real.continuous_ofDigits.comp
  exact continuous_pi (fun n => (show Continuous (@evenDigit b) from continuous_of_discreteTopology).comp (continuous_apply n))

theorem digit_ne {b : ℕ} (hb : 0<b) : (digitSet b).Nonempty := by
  exact ⟨_,fun _ => ⟨0,hb⟩,rfl⟩

theorem digit_mem {b : ℕ} (a : ℕ → Fin b) : encode a ∈ Icc (0:ℝ) 1 :=
  ⟨Real.ofDigits_nonneg _,Real.ofDigits_le_one _⟩

theorem shift_encode {b : ℕ} (hb : 0<b) (a : ℕ → Fin b) :
    (2*b:ℝ)*encode a - 2*(a 0).val = encode (fun j => a (j+1)) := by
  unfold encode
  rw [Real.ofDigits_eq_sum_add_ofDigits (fun n => evenDigit (a n)) 1]
  simp [Real.ofDigitsTerm,evenDigit]
  field_simp
  ring

theorem digit_null {b : ℕ} (hb : 0<b) : volume (digitSet b)=0 := by
  let E := digitSet b
  let cell (d : Fin b) := (fun x : ℝ => (2*b:ℝ)*x - 2*d.val) ⁻¹' E
  have cover : E ⊆ ⋃ d, cell d := by
    rintro _ ⟨a,rfl⟩
    apply mem_iUnion.2 ⟨a 0,?_⟩
    change (2*b:ℝ)*encode a-2*(a 0).val ∈ E
    exact ⟨_,(shift_encode hb a).symm⟩
  have hc (d : Fin b) : volume (cell d)=ENNReal.ofReal ((2*b:ℝ)⁻¹)*volume E := by
    change volume ((fun x : ℝ => (2*b:ℝ)*x) ⁻¹' ((fun x : ℝ => x-2*d.val) ⁻¹' E)) = _
    rw [Real.volume_preimage_mul_left (by positivity),abs_of_pos (by positivity)]
    simp [sub_eq_add_neg]
  have h := (measure_mono (μ:=volume) cover).trans (measure_iUnion_le _)
  simp only [hc,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have he : volume E ≠ ⊤ := (digit_compact b).measure_lt_top.ne
  have hfin : (b:ℝ≥0∞)*(ENNReal.ofReal ((2*b:ℝ)⁻¹)*volume E) ≠ ⊤ := by finiteness
  have hn := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (by positivity)] at hn
  have hh : (b:ℝ)*(2*(b:ℝ))⁻¹=1/2 := by field_simp
  rw [← mul_assoc,hh] at hn
  have hz : (volume E).toReal=0 := by linarith [ENNReal.toReal_nonneg (a:=volume E)]
  exact (ENNReal.toReal_eq_zero_iff _).1 hz |>.resolve_right he

theorem encode_separated {b : ℕ} (hb : 0<b) (a c : ℕ → Fin b) (n : ℕ)
    (hpre : ∀ j<n, a j=c j) (hd : a n < c n) :
    ((2*(b:ℝ))^(n+1))⁻¹ ≤ encode c-encode a := by
  let A := fun j => evenDigit (a j)
  let C := fun j => evenDigit (c j)
  have heq : ∑ j ∈ Finset.range n, Real.ofDigitsTerm A j = ∑ j ∈ Finset.range n, Real.ofDigitsTerm C j :=
    Finset.sum_congr rfl (fun j hj => by simp [Real.ofDigitsTerm,A,C,hpre j (Finset.mem_range.1 hj)])
  change _ ≤ Real.ofDigits C - Real.ofDigits A
  rw [Real.ofDigits_eq_sum_add_ofDigits C (n+1),Real.ofDigits_eq_sum_add_ofDigits A (n+1),
      Finset.sum_range_succ,Finset.sum_range_succ,←heq]
  have htA := Real.ofDigits_le_one (fun i => A (i+(n+1)))
  have htC := Real.ofDigits_nonneg (fun i => C (i+(n+1)))
  have hc : (((a n).val:ℝ)+1) ≤ (c n).val := by exact_mod_cast hd
  simp only [Real.ofDigitsTerm,A,C,evenDigit,Nat.cast_mul,Nat.cast_ofNat] at *
  have ht : 0<((2*(b:ℝ))^(n+1))⁻¹ := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hc ht.le,mul_le_mul_of_nonneg_left htA ht.le,
    mul_nonneg ht.le htC]

end
end Eikonal

end

section

namespace Eikonal
open Set MeasureTheory
open scoped NNReal ENNReal
noncomputable section

theorem first_digit_gap {b : ℕ} (hb : 0<b) {a c : ℕ → Fin b} (h : a≠c) :
    ∃ n, |Real.ofDigits a-Real.ofDigits c| ≤ ((b:ℝ)^n)⁻¹ ∧
      ((2*(b:ℝ))^(n+1))⁻¹ ≤ |encode a-encode c| := by
  classical
  have hne : ∃ n, a n≠c n := Function.ne_iff.mp h
  let n := Nat.find hne
  have hp (j) (hj : j<n) : a j=c j := by simpa using Nat.find_min hne hj
  refine ⟨n,Real.abs_ofDigits_sub_ofDigits_le hp,?_⟩
  rcases lt_or_gt_of_ne (Nat.find_spec hne) with hlt|hlt
  · exact (encode_separated hb a c n hp hlt).trans (by rw [abs_sub_comm]; apply le_abs_self)
  · exact (encode_separated hb c a n (fun j hj => (hp j hj).symm) hlt).trans (le_abs_self _)

theorem encode_inj {b : ℕ} (hb : 0<b) : Function.Injective (@encode b) := by
  intro a c hac
  by_contra hn
  obtain ⟨n,_,h⟩ := first_digit_gap hb hn
  rw [hac,sub_self,abs_zero] at h
  have : 0<((2*(b:ℝ))^(n+1))⁻¹ := by positivity
  linarith

def decode {b : ℕ} (x : ℝ) : ℝ := by
  classical
  exact if h : x∈digitSet b then Real.ofDigits (Classical.choose h) else 0

theorem decode_encode {b : ℕ} (hb : 0<b) (a : ℕ → Fin b) :
    decode (b:=b) (encode a)=Real.ofDigits a := by
  classical
  have hx : encode a ∈ digitSet b := mem_range_self a
  simp only [decode,dif_pos hx]
  exact congrArg Real.ofDigits (encode_inj hb (Classical.choose_spec hx))

theorem decoder_dist {b : ℕ} (hb : 1<b) (s : ℝ≥0)
    (hexp : (2*(b:ℝ))^(s:ℝ) ≤ b) (x y : ℝ) (hx : x∈digitSet b) (hy : y∈digitSet b) :
    |decode (b:=b) x-decode (b:=b) y| ≤ (b:ℝ)*|x-y|^(s:ℝ) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨c,rfl⟩ := hy
  rw [decode_encode (by omega),decode_encode (by omega)]
  by_cases he : a=c
  · rw [he,sub_self,abs_zero]; positivity
  obtain ⟨n,hupper,hlower⟩ := first_digit_gap (by omega) he
  have hb' : 0<(b:ℝ) := by exact_mod_cast (show 0<b by omega)
  have hp : 0<2*(b:ℝ) := by positivity
  have htr : (b:ℝ)^n * b = (b:ℝ)^(n+1) := (pow_succ _ n).symm
  have hpowers : ((2*(b:ℝ))^(s:ℝ))^(n+1) ≤ (b:ℝ)^(n+1) :=
    pow_le_pow_left₀ (Real.rpow_nonneg hp.le _) hexp _
  have hpow : (((2*(b:ℝ))^(n+1))⁻¹)^(s:ℝ) = (((2*(b:ℝ))^(s:ℝ))^(n+1))⁻¹ := by
    rw [Real.inv_rpow (by positivity),←Real.rpow_natCast_mul hp.le, mul_comm ((n+1:ℕ):ℝ) (s:ℝ),Real.rpow_mul_natCast hp.le]
  have hbase : ((b:ℝ)^n)⁻¹ = (b:ℝ)*((b:ℝ)^(n+1))⁻¹ := by rw [pow_succ]; field_simp
  calc
    _ ≤ _ := hupper
    _ = _ := hbase
    _ ≤ (b:ℝ) * (((2*(b:ℝ))^(n+1))⁻¹)^(s:ℝ) := by
      rw [hpow]
      gcongr
    _ ≤ _ := by gcongr

theorem decoder_holder {b : ℕ} (hb : 1<b) (s : ℝ≥0) (hexp : (2*(b:ℝ))^(s:ℝ) ≤ b) :
    HolderOnWith (b:ℝ≥0) s (@decode b) (digitSet b) := by
  intro x hx y hy
  have h := ENNReal.ofReal_le_ofReal (decoder_dist hb s hexp x y hx hy)
  simp only [edist_dist,Real.dist_eq]
  simpa [ENNReal.ofReal_mul (show 0≤(b:ℝ) by positivity),
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) s.coe_nonneg] using h

end
end Eikonal

end

section

namespace Eikonal
open Set MeasureTheory
open scoped NNReal ENNReal
noncomputable section

theorem digit_dimension {b : ℕ} (hb : 1<b) (s : ℝ≥0) (hs : 0<s)
    (hexp : (2*(b:ℝ))^(s:ℝ) ≤ b) : (s:ℝ≥0∞) ≤ dimH (digitSet b) := by
  have hi : Icc (0:ℝ) 1 ⊆ (@decode b) '' digitSet b := by
    intro x hx
    obtain ⟨a,_,ha⟩ := Real.ofDigits_SurjOn hb hx
    exact ⟨encode a,mem_range_self _,(decode_encode (by omega) a).trans ha⟩
  have hh := (dimH_mono hi).trans ((decoder_holder hb s hexp).dimH_image_le hs)
  have hdim : dimH (Icc (0:ℝ) 1)=1 := by
    rw [Real.dimH_of_nonempty_interior,Module.finrank_self,Nat.cast_one]
    rw [interior_Icc]
    exact ⟨1/2,by norm_num,by norm_num⟩
  rw [hdim] at hh
  simpa using (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hs.ne')) (Or.inl ENNReal.coe_ne_top)).1 hh

theorem large_base {s : ℝ≥0} (hs : s<1) :
    ∃ b : ℕ, 1<b ∧ (2*(b:ℝ))^(s:ℝ) ≤ b := by
  have h : (s:ℝ)<1 := hs
  obtain ⟨k,hk⟩ := exists_nat_gt ((s:ℝ)/(1-s))
  have hk' := (div_lt_iff₀ (by linarith : 0<1-(s:ℝ))).1 hk
  have hk0 : 0<k := by
    by_contra! hz
    have : k=0 := by omega
    rw [this] at hk'
    simp at hk'
  refine ⟨2^k,one_lt_pow₀ (by decide) (by omega),?_⟩
  push_cast
  rw [show (2:ℝ)*2^k = 2^(k+1) by ring,←Real.rpow_natCast_mul (by norm_num),←Real.rpow_natCast 2 k]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  nlinarith

theorem large_null_compact {s : ℝ≥0} (hs : s < 1) :
    ∃ E : Set ℝ, IsCompact E ∧ E.Nonempty ∧ volume E=0 ∧ (s:ℝ≥0∞) ≤ dimH E := by
  obtain ⟨b,hb,he⟩ := large_base hs
  refine ⟨digitSet b,digit_compact _,digit_ne (by omega),digit_null (by omega),?_⟩
  rcases eq_zero_or_pos s with rfl|h
  · simp
  · exact digit_dimension hb _ h he

end
end Eikonal

end

section

namespace Eikonal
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

end Eikonal

end

section

/-! A compact null subset of any nontrivial finite-dimensional real inner
product space can be prescribed as the entire intermediate-gradient locus. -/

namespace Eikonal
open Metric Set MeasureTheory Filter Asymptotics
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [Nontrivial H] [MeasurableSpace H] [BorelSpace H]

/-- A contractive datum is interpolated with quadratic contact on a null set,
while all classical derivatives outside that set have unit operator norm. -/
theorem prescribe_hilbert_germ (μ : Measure H) [μ.IsAddHaarMeasure]
    (E : Set H) (hE : IsCompact E) (hne : E.Nonempty) (hnull : μ E = 0)
    (g : H → ℝ) (k : NNReal) (hk : (k:ℝ)<1) (hg : LipschitzWith k g) :
    ∃ f : H → ℝ, LipschitzWith 1 f ∧ (∀ᵐ x ∂μ, ‖fderiv ℝ f x‖=1) ∧
      (∀ x∈E, f x=g x) ∧
      (∀ x, infDist x E ≤ 1 → 0 ≤ f x-g x ∧ f x-g x ≤ 8*(infDist x E)^2) ∧
      (∀ x∈E, HasFDerivAt (fun y => f y-g y) (0 : H →L[ℝ] ℝ) x) ∧
      (∀ x∈E, ∀ L : H →L[ℝ] ℝ, HasFDerivAt f L x ↔ HasFDerivAt g L x) ∧
      ∀ x∉E, ∀ L : H →L[ℝ] ℝ, HasFDerivAt f L x → ‖L‖=1 := by
  classical
  obtain ⟨F,hF,hs,hc,hm,hiso⟩ := isolated_dense_anchors E hE hne
  have hn : μ F = 0 := by
    apply measure_mono_null _ (measure_union_null hnull (hc.measure_zero (μ:=μ)))
    intro x hx
    by_cases h : x∈E
    · exact Or.inl h
    · exact Or.inr ⟨hx,h⟩
  have mins (x : H) := hF.exists_isMinOn (hne.mono hs)
    (f:=fun z => g z+dist x z) (hg.continuous.add (by fun_prop)).continuousOn
  choose foot memfoot least using mins
  let f (x : H) := g (foot x)+dist x (foot x)
  have contact (x z : H) (hz : z∈F) : f x ≤ g z+dist x z := least x hz
  have lip : LipschitzWith 1 f := by
    have one (x y : H) : f x-f y ≤ dist x y := by
      have hh := contact x (foot y) (memfoot y)
      change f x-(g (foot y)+dist y (foot y)) ≤ dist x y
      linarith [dist_triangle x y (foot y)]
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one,one_mul,Real.dist_eq,abs_le]
    exact ⟨by have ht := one y x; rw [dist_comm y x] at ht; linarith,one x y⟩
  have bound (x y : H) : g x-g y ≤ (k:ℝ)*dist x y :=
    (le_abs_self _).trans (by simpa [Real.dist_eq] using hg.dist_le_mul x y)
  have unit (x y : H) : g x-g y ≤ dist x y :=
    (bound x y).trans (by simpa using mul_le_mul_of_nonneg_right hk.le (dist_nonneg (x:=x) (y:=y)))
  have below (x : H) : 0 ≤ f x-g x := by dsimp [f]; linarith only [unit x (foot x)]
  have above (x : H) : f x-g x ≤ 2*infDist x F := by
    obtain ⟨z,hz,hd⟩ := hF.exists_infDist_eq_dist (hne.mono hs) x
    rw [hd]
    have hb := unit z x
    rw [dist_comm z x] at hb
    linarith [contact x z hz]
  have exactF (x : H) (hx : x∈F) : f x=g x := by
    have ha := above x
    rw [infDist_zero_of_mem hx] at ha
    linarith [below x]
  have away (x : H) (hx : x∉F) (hD : DifferentiableAt ℝ f x) : ‖fderiv ℝ f x‖=1 := by
    let z := foot x
    have hzero : x-z ≠ 0 := sub_ne_zero.mpr (fun eq => hx (eq ▸ memfoot x))
    let D := fderiv ℝ (fun t : H => ‖t‖) (x-z)
    have hN : DifferentiableAt ℝ (fun t : H => ‖t‖) (x-z) :=
      differentiableAt_id.norm (𝕜:=ℝ) hzero
    have hshift : HasFDerivAt (fun t : H => t-z) (ContinuousLinearMap.id ℝ H) x :=
      (hasFDerivAt_id x).sub_const z
    let cone (y : H) := g z+dist y z
    have dcone : HasFDerivAt cone D x := by
      simpa [cone,D,dist_eq_norm,Function.comp_def] using ((hN.hasFDerivAt.comp x hshift).const_add (g z))
    have hmax : IsLocalMax (fun y => f y-cone y) x := by
      apply IsMaxOn.isLocalMax (s:=univ) _ (by simp)
      intro y _
      change f y-(g z+dist y z) ≤ (g (foot x)+dist x (foot x))-(g z+dist x z)
      dsimp [z]
      linarith [contact y (foot x) (memfoot x)]
    have eq : fderiv ℝ f x=D :=
      sub_eq_zero.mp (((hD.hasFDerivAt.sub dcone).fderiv).symm.trans hmax.fderiv_eq_zero)
    rw [eq]
    exact norm_fderiv_norm hN
  have grd (x : H) (hx : x∈E) : HasFDerivAt (fun y => f y-g y) (0 : H →L[ℝ] ℝ) x := by
    rw [hasFDerivAt_iff_isLittleO,isLittleO_iff]
    intro ε he
    filter_upwards [ball_mem_nhds x (show 0 < min 1 (ε/8) by positivity)] with y hy
    have hxy : dist y x < min 1 (ε/8) := hy
    have h1 := hxy.trans_le (min_le_left _ _)
    have h2 := hxy.trans_le (min_le_right _ _)
    have hd : infDist y E ≤ dist y x := infDist_le_dist_of_mem hx
    have hmesh := hm y (hd.trans h1.le)
    have hpow := pow_le_pow_left₀ (infDist_nonneg) hd 2
    simp only [exactF x (hs hx),sub_self,sub_zero,zero_apply,←dist_eq_norm]
    rw [Real.dist_eq,abs_of_nonneg (below y)]
    nlinarith [above y,mul_nonneg (dist_nonneg (x:=y) (y:=x)) (show 0 ≤ ε-8*dist y x by linarith)]
  refine ⟨f,lip,?_,fun x hx => exactF x (hs hx),fun x hx => ⟨below x,by linarith [above x,hm x hx]⟩,
    grd,?_,?_⟩
  · have hout : ∀ᵐ x ∂μ, x∉F := by simpa [ae_iff] using hn
    filter_upwards [hout,lip.ae_differentiableAt (μ:=μ)] with x hx hD
    exact away x hx hD
  · intro x hx L
    constructor
    · intro hf
      have eq : f - (fun y => f y-g y) = g := by ext y; simp
      simpa [eq] using hf.sub (grd x hx)
    · intro hd
      have eq : (fun y => f y-g y) + g = f := by ext y; simp
      simpa [eq] using (grd x hx).add hd
  · intro x hx L hder
    by_cases hFmem : x∈F
    · obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hiso x hx)
      have loc : f =ᶠ[𝓝 x] fun y => g x+dist y x := by
        filter_upwards [ball_mem_nhds x (show 0 < (1-(k:ℝ))*δ/3 by positivity)] with y hy
        have hxy : dist y x < (1-(k:ℝ))*δ/3 := hy
        have hfoot : foot y=x := by
          by_contra hne'
          have hg' : δ ≤ dist (foot y) x := le_of_not_gt (fun h => hne' (hball h (memfoot y)))
          have hb := bound x (foot y)
          rw [dist_comm x (foot y)] at hb
          have ht := dist_triangle (foot y) y x
          rw [dist_comm (foot y) y] at ht
          have hh := contact y x hFmem
          change g (foot y)+dist y (foot y) ≤ g x+dist y x at hh
          nlinarith [mul_le_mul_of_nonneg_left hg' (sub_nonneg.mpr hk.le)]
        simp [f,hfoot]
      have dcone := (hder.congr_of_eventuallyEq loc.symm).differentiableAt
      have dshift : DifferentiableAt ℝ (fun t : H => t+x) 0 := differentiableAt_id.add_const x
      have hd0 : DifferentiableAt ℝ (fun y : H => g x+dist y x-g x) ((fun t : H => t+x) 0) := by
        simpa only [zero_add] using dcone.sub_const (g x)
      have hdc := hd0.comp (0:H) dshift
      exfalso
      apply not_differentiableAt_norm_zero H
      simpa [Function.comp_def,dist_eq_norm] using hdc
    · have h := away x hFmem hder.differentiableAt
      rwa [hder.fderiv] at h

end Eikonal

end

section

namespace Eikonal
open Metric Set MeasureTheory
open scoped NNReal ENNReal
/-- A single compact null subset of the line contains a scaled copy of every
separated-digit Cantor set used in the dimension estimate. -/
theorem universal_digit_compact :
    ∃ K : Set ℝ, IsCompact K ∧ K.Nonempty ∧ volume K = 0 ∧
      ∀ b : ℕ, 2 ≤ b → ∃ T : ℝ →L[ℝ] ℝ, digitSet b ⊆ T '' K := by
  classical
  let r (n : ℕ) := (1/2:ℝ)^n
  have hpos (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hmono : Antitone r := pow_right_anti₀ (by norm_num) (by norm_num)
  let T (n : ℕ) : ℝ →L[ℝ] ℝ := (r n)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  let C (n : ℕ) := (T n) ⁻¹' digitSet (n+2)
  have hclosed (n : ℕ) : IsClosed (C n) := (digit_compact _).isClosed.preimage (T n).continuous
  have hbound (n : ℕ) : C n ⊆ Icc 0 (r n) := by
    rintro y ⟨a,ha⟩
    have h := digit_mem a
    change encode a = (r n)⁻¹*y at ha
    rw [ha,inv_mul_eq_div] at h
    exact ⟨by have H := (le_div_iff₀ (hpos n)).mp h.1; simpa using H,(div_le_one (hpos n)).mp h.2⟩
  have hnull (n : ℕ) : volume (C n)=0 := by
    change volume ((fun x : ℝ => (r n)⁻¹*x) ⁻¹' digitSet (n+2))=0
    rw [Real.volume_preimage_mul_left (inv_ne_zero (hpos n).ne'), digit_null (by omega), mul_zero]
  let E := ({0}:Set ℝ) ∪ ⋃ n, C n
  let finitePart (n : ℕ) := ⋃ i ∈ Finset.range n, C i
  have localize (n : ℕ) : closure E ⊆ Icc 0 (r n) ∪ finitePart n := by
    apply closure_minimal _ (isClosed_Icc.union (isClosed_biUnion_finset (fun i _ => hclosed i)))
    intro x hx
    rcases hx with h | h
    · obtain rfl : x=0 := h
      exact Or.inl ⟨le_refl _,(hpos n).le⟩
    · obtain ⟨m,hm⟩ := mem_iUnion.mp h
      by_cases hl : m<n
      · exact Or.inr (mem_iUnion₂.mpr ⟨m,Finset.mem_range.mpr hl,hm⟩)
      · exact Or.inl ⟨(hbound m hm).1,(hbound m hm).2.trans (hmono (Nat.le_of_not_gt hl))⟩
  have hb : closure E ⊆ Icc 0 1 := by simpa [finitePart,r] using localize 0
  have hc : IsClosed E := by
    suffices hh : closure E ⊆ E by simpa [Subset.antisymm hh subset_closure] using isClosed_closure (s:=E)
    intro x hx
    by_cases he : x=0
    · exact Or.inl he
    have hposx : 0<x := lt_of_le_of_ne (hb hx).1 (Ne.symm he)
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hposx (show (1/2:ℝ)<1 by norm_num)
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp ((localize n hx).resolve_left (fun hi => hn.not_ge hi.2))
    exact Or.inr (mem_iUnion.mpr ⟨i,hi⟩)
  refine ⟨E,isCompact_Icc.of_isClosed_subset hc (subset_closure.trans hb),⟨0,Or.inl rfl⟩,
    measure_union_null (measure_singleton _) (measure_iUnion_null hnull),?_⟩
  intro b hb
  obtain ⟨j,rfl⟩ : ∃ j,b=j+2 := ⟨b-2,by omega⟩
  refine ⟨T j,?_⟩
  intro x hx
  have e : T j (r j*x)=x := by
    change (r j)⁻¹*(r j*x)=x
    rw [←mul_assoc,inv_mul_cancel₀ (hpos j).ne',one_mul]
  exact ⟨r j*x,Or.inr (mem_iUnion.mpr ⟨j,show T j (r j*x)∈digitSet (j+2) by rwa [e]⟩),e⟩

def cantorCube (n : ℕ) (K : Set ℝ) : Set (Fin n → ℝ) := pi univ (fun _ => K)

theorem digit_cube_dimension (n : ℕ) {b : ℕ} (hb : 1<b) (s : ℝ≥0) (hs : 0<s)
    (hexp : (2*(b:ℝ))^(s:ℝ) ≤ b) :
    (n:ℝ≥0∞)*(s:ℝ≥0∞) ≤ dimH (cantorCube n (digitSet b)) := by
  let D (x : Fin n → ℝ) (i : Fin n) := decode (b:=b) (x i)
  have Ho : HolderOnWith (b:ℝ≥0) s D (cantorCube n (digitSet b)) := by
    intro x hx y hy
    apply edist_pi_le_iff.2
    intro i
    exact (decoder_holder hb s hexp (x i) (hx i (mem_univ i)) (y i) (hy i (mem_univ i))).trans
      (by gcongr <;> exact edist_le_pi_edist x y i)
  let cube := cantorCube n (Icc (0:ℝ) 1)
  have hi : cube ⊆ D '' cantorCube n (digitSet b) := by
    intro x hx
    have prep (i : Fin n) : ∃ a : ℕ → Fin b, Real.ofDigits a = x i := by
      obtain ⟨a,_,ha⟩ := Real.ofDigits_SurjOn hb (hx i (mem_univ i))
      exact ⟨a,ha⟩
    choose a ha using prep
    refine ⟨fun i => encode (a i),fun i _ => mem_range_self (a i),?_⟩
    funext i
    exact (decode_encode (by omega) (a i)).trans (ha i)
  have hdim : dimH cube = n := by
    rw [Real.dimH_of_nonempty_interior]
    · simp
    · change (interior (pi univ (fun _ : Fin n => Icc (0:ℝ) 1))).Nonempty
      rw [interior_pi_set finite_univ]
      exact ⟨fun _ => 1/2,fun i _ => by rw [interior_Icc]; norm_num⟩
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hs.ne')) (Or.inl ENNReal.coe_ne_top)).mp
  rw [←hdim]
  exact (dimH_mono hi).trans (Ho.dimH_image_le hs)

theorem full_null_cube (n : ℕ) :
    ∃ K : Set (Fin (n+1) → ℝ), IsCompact K ∧ K.Nonempty ∧ volume K = 0 ∧ dimH K = n+1 := by
  classical
  obtain ⟨K,hc,⟨z,hz⟩,hn,hu⟩ := universal_digit_compact
  let S := cantorCube (n+1) K
  have hS : IsCompact S := isCompact_univ_pi (fun _ => hc)
  have hZ : volume S=0 := by
    change volume (pi univ (fun _ : Fin (n+1) => K))=0
    simp [volume_pi_pi,hn]
  refine ⟨S,hS,⟨fun _ => z, fun _ _ => hz⟩,hZ,?_⟩
  have upper : dimH (univ : Set (Fin (n+1) → ℝ)) = n+1 := by
    simpa using Real.dimH_univ_pi_fin (n+1)
  apply le_antisymm ((dimH_mono (subset_univ S)).trans upper.le)
  apply ENNReal.le_of_forall_nnreal_lt
  intro t ht
  by_cases hz : t=0
  · simp [hz]
  let d : ℝ≥0 := n+1
  have dpos : 0<d := by dsimp [d]; positivity
  have ht' : t<d := by dsimp [d]; exact_mod_cast ht
  let s := t/d
  have hs : 0<s := div_pos (pos_iff_ne_zero.mpr hz) dpos
  have hsmall : s<1 := (div_lt_one dpos).2 ht'
  obtain ⟨b,hb,he⟩ := large_base hsmall
  obtain ⟨T,hT⟩ := hu b (by omega)
  let P (x : Fin (n+1) → ℝ) (i : Fin (n+1)) := T (x i)
  have hP : LipschitzWith ‖T‖₊ P := by
    intro x y
    apply edist_pi_le_iff.mpr
    intro i
    exact (T.lipschitz (x i) (y i)).trans (by gcongr; exact edist_le_pi_edist x y i)
  have hi : cantorCube (n+1) (digitSet b) ⊆ P '' S := by
    intro x hx
    have H (i : Fin (n+1)) := hT (hx i (mem_univ i))
    choose y hy heq using H
    exact ⟨y,fun i _ => hy i,funext heq⟩
  have eq : d*s=t := by simp [s, dpos.ne', mul_div_cancel₀]
  have hh := (digit_cube_dimension (n+1) hb s hs he).trans ((dimH_mono hi).trans (hP.dimH_image_le S))
  calc
    (t:ℝ≥0∞) = ((d*s:ℝ≥0):ℝ≥0∞) := by rw [eq]
    _ = ((n+1:ℕ):ℝ≥0∞)*(s:ℝ≥0∞) := by simp [d]
    _ ≤ dimH S := hh

/-- Any positive-dimensional Euclidean space contains a compact null set of
full Hausdorff dimension. -/
theorem euclidean_full_null_compact (n : ℕ) :
    ∃ E : Set (EuclideanSpace ℝ (Fin (n+1))), IsCompact E ∧ E.Nonempty ∧
      volume E=0 ∧ dimH E=n+1 := by
  obtain ⟨K,hK,hne,hn,hd⟩ := full_null_cube n
  let e := EuclideanSpace.equiv (Fin (n+1)) ℝ
  let E := e ⁻¹' K
  have he : E=e.symm '' K := by
    ext x
    constructor
    · intro hx; exact ⟨e x,hx,e.symm_apply_apply x⟩
    · rintro ⟨y,hy,rfl⟩; change e (e.symm y) ∈ K; simpa using hy
  refine ⟨E,he ▸ hK.image e.symm.continuous,he ▸ hne.image _,?_,?_⟩
  · exact (PiLp.volume_preserving_ofLp (Fin (n+1))).measure_preimage hK.isClosed.measurableSet.nullMeasurableSet |>.trans hn
  · rw [he]
    apply le_antisymm ((e.symm.lipschitz.dimH_image_le K).trans hd.le)
    rw [←hd]
    have H := e.lipschitz.dimH_image_le (e.symm '' K)
    simpa [image_image] using H

end Eikonal

end

section

namespace Eikonal
open MeasureTheory Set Metric
open scoped ENNReal NNReal

/-- One function attains full dimension at every threshold below one half, with
one and the same compact null exceptional set. -/
theorem euclidean_eikonal_attainment (n : ℕ) :
    ∃ (f : EuclideanSpace ℝ (Fin (n+1)) → ℝ) (E : Set (EuclideanSpace ℝ (Fin (n+1)))),
      LipschitzWith 1 f ∧ (∀ᵐ x, ‖fderiv ℝ f x‖=1) ∧
      IsCompact E ∧ volume E=0 ∧ dimH E=n+1 ∧
      ∀ ε : ℝ, 0≤ε → ε<1/2 →
        {x | DifferentiableAt ℝ f x ∧ ε<‖fderiv ℝ f x‖ ∧ ‖fderiv ℝ f x‖<1-ε}=E := by
  let H := EuclideanSpace ℝ (Fin (n+1))
  obtain ⟨u,hu⟩ := exists_norm_eq (E:=H) (show (0:ℝ)≤1/2 by norm_num)
  let L : H →L[ℝ] ℝ := innerSL ℝ u
  have hL : ‖L‖=1/2 := (innerSL_apply_norm ℝ u).trans hu
  obtain ⟨E,hE,hne,hn,hd⟩ := euclidean_full_null_compact n
  obtain ⟨f,hl,ha,_,_,_,he,ho⟩ := prescribe_hilbert_germ volume E hE hne hn L ‖L‖₊
    (by change ‖L‖<1; rw [hL]; norm_num) L.lipschitz
  refine ⟨f,E,hl,ha,hE,hn,hd,fun ε h0 hε => ?_⟩
  ext x
  constructor
  · rintro ⟨hdf,_,hhi⟩
    by_contra hx
    have H := ho x hx _ hdf.hasFDerivAt
    linarith
  · intro hx
    have df := (he x hx L).2 L.hasFDerivAt
    exact ⟨df.differentiableAt,by rw [df.fderiv,hL]; exact hε,by rw [df.fderiv,hL]; linarith⟩

/-- Sharp dimension for the exceptional derivative band in every positive
Euclidean dimension. Operator norm is the Euclidean norm of the gradient. -/
theorem euclidean_eikonal_dimension (n : ℕ) (ε : ℝ) (hε : 0≤ε) :
    sSup {d | ∃ f : EuclideanSpace ℝ (Fin (n+1)) → ℝ,
      (∃ k : NNReal, LipschitzWith k f) ∧ (∀ᵐ x, ‖fderiv ℝ f x‖=1) ∧
      d=dimH {x | DifferentiableAt ℝ f x ∧ ε<‖fderiv ℝ f x‖ ∧ ‖fderiv ℝ f x‖<1-ε}}
      = if ε<1/2 then (n+1:ℝ≥0∞) else 0 := by
  by_cases hsmall : ε<1/2
  · rw [if_pos hsmall]
    apply le_antisymm
    · apply sSup_le
      rintro _ ⟨f,_,_,rfl⟩
      apply (dimH_mono (subset_univ _)).trans
      rw [Real.dimH_univ_eq_finrank]
      simp
    · apply le_sSup
      obtain ⟨f,E,hl,ha,_,_,hd,hset⟩ := euclidean_eikonal_attainment n
      exact ⟨f,⟨1,hl⟩,ha,by rw [hset ε hε hsmall,hd]⟩
  · rw [if_neg hsmall]
    apply bot_unique
    apply sSup_le
    rintro _ ⟨f,_,_,rfl⟩
    have em : {x | DifferentiableAt ℝ f x ∧ ε<‖fderiv ℝ f x‖ ∧ ‖fderiv ℝ f x‖<1-ε}=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨_,ha,hb⟩
      linarith
    simp [em]

/-- The maximum in the gradient notation of the source question. -/
theorem euclidean_gradient_dimension (n : ℕ) (ε : ℝ) (hε : 0≤ε) :
    sSup {d | ∃ f : EuclideanSpace ℝ (Fin (n+1)) → ℝ,
      (∃ k : NNReal, LipschitzWith k f) ∧ (∀ᵐ x, ‖gradient f x‖=1) ∧
      d=dimH {x | DifferentiableAt ℝ f x ∧ ε<‖gradient f x‖ ∧ ‖gradient f x‖<1-ε}}
      = if ε<1/2 then (n+1:ℝ≥0∞) else 0 := by
  simpa [gradient] using euclidean_eikonal_dimension n ε hε

end Eikonal

end

#print axioms Eikonal.prescribe_hilbert_germ

#print axioms Eikonal.euclidean_full_null_compact

#print axioms Eikonal.euclidean_eikonal_attainment

#print axioms Eikonal.euclidean_gradient_dimension
