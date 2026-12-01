import OMAStatements.S_mo_474556

/-!
# Exceptional derivatives of eikonal functions

Proof by @thomasharvey94 for the full statement proposed in PR 121983.
Source: https://mathoverflow.net/questions/474556

A Lipschitz envelope has unit derivative modulus almost everywhere and slope one-half
on any prescribed compact null set. Separated digit sets are null and compact,
and their Holder decoders give dimensions arbitrarily close to one.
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
    have hf : (finitePart n \ {x}).Finite := (hpre n).diff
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

namespace Eikonal
open MeasureTheory Metric Set Filter Asymptotics
open scoped Topology

theorem exact_envelope (E F : Set ℝ) (hF : IsCompact F) (hne : E.Nonempty)
    (hsub : E ⊆ F) (hnul : volume F=0)
    (hmesh : ∀ x, infDist x E ≤ 1 → infDist x F ≤ 4*(infDist x E)^2)
    (v : ℝ) (hv : |v| < 1) :
    ∃ f : ℝ → ℝ, LipschitzWith 1 f ∧ (∀ᵐ x, |deriv f x|=1) ∧
      (∀ x∈E, HasDerivAt f v x) ∧
      ∀ x∉E, (∀ᶠ y in 𝓝 x, y∈F → y=x) → ¬HasDerivAt f v x := by
  classical
  have mins (x : ℝ) := hF.exists_isMinOn (hne.mono hsub)
    (f:=fun z : ℝ => v*z+|x-z|) (by fun_prop)
  choose foot hfoot least using mins
  let f (x : ℝ) := v*foot x+|x-foot x|
  have contact (x z : ℝ) (hz : z∈F) : f x ≤ v*z+|x-z| := least x hz
  have lip : LipschitzWith 1 f := by
    have H (x y : ℝ) : f x - f y ≤ |x-y| := by
      have h := contact x (foot y) (hfoot y)
      change f x-(v*foot y+|y-foot y|) ≤ |x-y|
      linarith [abs_sub_le x y (foot y)]
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one,one_mul,Real.dist_eq,abs_le]
    exact ⟨by have := H y x; rw [abs_sub_comm y x] at this; linarith,H x y⟩
  have unit (a : ℝ) : v*a ≤ |a| := by
    calc
      _ ≤ |v*a| := le_abs_self _
      _ = |v| * |a| := abs_mul _ _
      _ ≤ 1* |a| := mul_le_mul_of_nonneg_right hv.le (abs_nonneg _)
      _ = _ := one_mul _
  have below (x : ℝ) : 0 ≤ f x-v*x := by
    dsimp [f]
    linarith only [unit (x-foot x)]
  have above (x : ℝ) : f x-v*x ≤ 2*infDist x F := by
    obtain ⟨z,hz,H⟩ := hF.exists_infDist_eq_dist (hne.mono hsub) x
    rw [H,Real.dist_eq]
    have hb := unit (z-x)
    rw [abs_sub_comm z x] at hb
    linarith [contact x z hz]
  have exactF (x : ℝ) (hx : x∈F) : f x=v*x := by
    have ha := above x
    rw [infDist_zero_of_mem hx] at ha
    linarith [below x]
  have away (x : ℝ) (hx : x∉F) (hd : DifferentiableAt ℝ f x) : |deriv f x|=1 := by
    let z := foot x
    have hxz : x≠z := fun eq => hx (eq ▸ hfoot x)
    let g (y : ℝ) := v*z+|y-z|
    have H : IsLocalMax (fun y => f y-g y) x := by
      apply IsMaxOn.isLocalMax (s:=univ) _ (by simp)
      intro y _
      change f y-(v*z+|y-z|) ≤ (v*foot x+|x-foot x|)-(v*z+|x-z|)
      dsimp [z]
      linarith [contact y (foot x) (hfoot x)]
    have hxsub : HasDerivAt (fun y : ℝ => y-z) 1 x := by
      simpa using (hasDerivAt_id x).sub_const z
    have compute (w : ℝ) (hw : HasDerivAt g w x) : deriv f x=w := by
      have G := H.deriv_eq_zero
      exact sub_eq_zero.mp (((hd.hasDerivAt.sub hw).deriv).symm.trans G)
    rcases lt_or_gt_of_ne hxz with h | h
    · have hg : HasDerivAt g (-1) x := by
        simpa [g] using ((hasDerivAt_abs_neg (sub_neg.mpr h)).comp x hxsub).const_add (v*z)
      rw [compute (-1) hg]
      norm_num
    · have hg : HasDerivAt g 1 x := by
        simpa [g] using ((hasDerivAt_abs_pos (sub_pos.mpr h)).comp x hxsub).const_add (v*z)
      rw [compute 1 hg,abs_one]
  refine ⟨f,lip,?_,?_,?_⟩
  · have hout : ∀ᵐ x ∂(volume : Measure ℝ), x∉F := by simpa [ae_iff] using hnul
    filter_upwards [hout,lip.ae_differentiableAt (μ:=volume)] with x hx hdiff
    exact away x hx hdiff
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
    have heq : f y-f x-(y-x) • v = f y-v*y := by
      rw [exactF x (hsub hx),smul_eq_mul]; ring
    simp only [heq,Real.norm_eq_abs,abs_of_nonneg (below y)]
    nlinarith [above y,mul_nonneg (abs_nonneg (y-x)) (show 0 ≤ ε-8* |y-x| by linarith)]

  · intro x hout hiso hd
    by_cases hx : x∈F
    · obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hiso
      have localF : f =ᶠ[𝓝 x] fun y => v*x+|y-x| := by
        filter_upwards [ball_mem_nhds x (show 0 < (1-|v|) * δ/3 by positivity)] with y hy
        have hxy : |y-x| < (1-|v|) * δ/3 := hy
        have he : foot y=x := by
          by_contra hn
          have hg : δ ≤ |foot y-x| := le_of_not_gt (fun H => hn (hball H (hfoot y)))
          have hval : v*(x-foot y) ≤ |v| * |foot y-x| := by
            calc _ ≤ |v*(x-foot y)| := le_abs_self _
                 _ = _ := by rw [abs_mul,abs_sub_comm x (foot y)]
          have ht := abs_sub_le (foot y) y x
          rw [abs_sub_comm (foot y) y] at ht
          have hh := contact y x hx
          change v*foot y+|y-foot y| ≤ v*x+|y-x| at hh
          nlinarith [mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hv.le)]
        simp [f,he]
      have hg : HasDerivAt (fun y => v*x+|y-x|) v x := hd.congr_of_eventuallyEq localF.symm
      have hlin : HasDerivAt (fun y : ℝ => v*x+(y-x)) 1 x := by
        simpa using ((hasDerivAt_id x).sub_const x).const_add (v*x)
      have hright : HasDerivWithinAt (fun y => v*x+|y-x|) 1 (Ici x) x := by
        apply hlin.hasDerivWithinAt.congr
        · intro z hz
          rw [abs_of_nonneg (sub_nonneg.mpr hz)]
        · simp
      have h1 : v=1 := (hg.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici x)).symm.trans
        (hright.derivWithin (uniqueDiffWithinAt_Ici x))
      rw [h1,abs_one] at hv
      exact hv.false
    · have H := away x hx hd.differentiableAt
      rw [hd.deriv] at H
      exact hv.ne H

theorem realize_from_anchors (E F : Set ℝ) (hF : IsCompact F) (hne : E.Nonempty)
    (hsub : E ⊆ F) (hnul : volume F=0)
    (hmesh : ∀ x, infDist x E ≤ 1 → infDist x F ≤ 4*(infDist x E)^2)
    (v : ℝ) (hv : |v| < 1) :
    ∃ f : ℝ → ℝ, LipschitzWith 1 f ∧ (∀ᵐ x, |deriv f x|=1) ∧
      ∀ x∈E, HasDerivAt f v x := by
  obtain ⟨f,h1,h2,h3,_⟩ := exact_envelope E F hF hne hsub hnul hmesh v hv
  exact ⟨f,h1,h2,h3⟩

end Eikonal

end

section

namespace Eikonal
open Metric Set MeasureTheory

theorem realize_slope (E : Set ℝ) (hE : IsCompact E) (hne : E.Nonempty) (hnull : volume E=0)
    (v : ℝ) (hv : |v| < 1) :
    ∃ f : ℝ→ℝ, LipschitzWith 1 f ∧ (∀ᵐ x, |deriv f x|=1) ∧
      ∀ x∈E, HasDerivAt f v x := by
  obtain ⟨F,hF,hsub,hcount,hmesh⟩ := dense_anchors E hE hne
  have hFnull : volume F=0 := by
    have hh := measure_union_null hnull (hcount.measure_zero (μ:=volume))
    exact measure_mono_null (fun x hx => by by_cases he : x∈E
                                            · exact Or.inl he
                                            · exact Or.inr ⟨hx,he⟩) hh
  exact realize_from_anchors E F hF hne hsub hFnull hmesh v hv

theorem realize (E : Set ℝ) (hE : IsCompact E) (hne : E.Nonempty) (hnull : volume E=0) :
    ∃ f : ℝ→ℝ, LipschitzWith 1 f ∧ (∀ᵐ x, |deriv f x|=1) ∧ ∀ x∈E, HasDerivAt f (1/2) x :=
  realize_slope E hE hne hnull _ (by norm_num)

end Eikonal

end

section

namespace Eikonal
open Set MeasureTheory
open scoped NNReal ENNReal

def subunit (ε : ℝ) (f : ℝ → ℝ) := {x : ℝ | DifferentiableAt ℝ f x ∧
    ε < |deriv f x| ∧ |deriv f x| < 1-ε}

def dimensions (ε : ℝ) := {d : ℝ≥0∞ | ∃ f : ℝ → ℝ, (∃ K : ℝ≥0, LipschitzWith K f) ∧
    (∀ᵐ x, |deriv f x|=1) ∧ d=dimH (subunit ε f)}

theorem supremal (ε : ℝ) : sSup (dimensions ε) = if ε<1/2 then 1 else 0 := by
  classical
  split_ifs with hε
  · apply le_antisymm
    · apply sSup_le
      rintro _ ⟨f,_,_,rfl⟩
      exact (dimH_mono (subset_univ _)).trans_eq Real.dimH_univ
    · by_contra! hlt
      obtain ⟨s,hs,hs1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
      obtain ⟨E,hc,hne,hnull,hd⟩ := large_null_compact (by exact_mod_cast hs1 : s<1)
      obtain ⟨f,hL,hae,hf⟩ := realize E hc hne hnull
      have hsub : E ⊆ subunit ε f := by
        intro x hx
        have hv := hf x hx
        exact ⟨hv.differentiableAt,by rw [hv.deriv]; simpa using hε,
          by rw [hv.deriv]; rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]; linarith⟩
      have hmem : dimH (subunit ε f) ∈ dimensions ε := ⟨f,⟨1,hL⟩,hae,rfl⟩
      exact (not_lt_of_ge (hd.trans ((dimH_mono hsub).trans (le_sSup hmem)))) hs
  · apply le_antisymm _ bot_le
    apply sSup_le
    rintro _ ⟨f,_,_,rfl⟩
    have hz : subunit ε f=∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      rintro x ⟨_,h1,h2⟩
      linarith
    simp [hz]

end Eikonal

theorem OMA.solution : type_of% @OMA.S_mo_474556.main :=
  fun ε _ => Eikonal.supremal ε

end
