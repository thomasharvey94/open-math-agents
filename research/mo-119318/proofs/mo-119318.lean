import OMAStatements.S_mo_119318
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set Filter MeasureTheory OMA.S_mo_119318
open scoped Topology ENNReal BigOperators

namespace DetectorProof

variable {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

private theorem small_piece (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [Q.OuterRegular] [NullSingletonClass Q]
    {D : Set X} (hD : MeasurableSet D) (hP : 0 < P.real D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A ⊆ D, MeasurableSet A ∧ 0 < P.real A ∧ Q.real A < δ := by
  have hpos := (measureReal_ne_zero_iff (μ := P)).mp hP.ne'
  obtain ⟨x, hx, hsupport⟩ := exists_mem_forall_mem_nhdsWithin_pos_measure hpos
  have hs : Q ({x} : Set X) < ENNReal.ofReal δ := by simpa using hδ
  obtain ⟨U, hU, ho, hcost⟩ := ({x} : Set X).exists_isOpen_lt_of_lt _ hs
  have hnh : U ∩ D ∈ 𝓝[D] x :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (hU (mem_singleton x)))) self_mem_nhdsWithin
  have hsignal := hsupport _ hnh
  refine ⟨U ∩ D, inter_subset_right, ho.measurableSet.inter hD,
    ENNReal.toReal_pos hsignal.ne' (measure_ne_top _ _), ?_⟩
  exact (measureReal_mono (μ := Q) inter_subset_left).trans_lt
    (by simpa [Measure.real, ENNReal.toReal_ofReal hδ.le] using
      (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hcost)

private theorem strict_opt : strictOptimality := by
  intro X _ _ _ _ P Q _ _ _ _ ε D hD hε
  have hprob (A : Set X) : P.real A ≤ 1 := by
    simp
  constructor
  · intro hopt
    by_contra h
    have h1 : P.real D < 1 := lt_of_le_of_ne (hprob D) h
    have hc : 0 < P.real Dᶜ := by simp [measureReal_compl hD, h1]
    obtain ⟨B, hB, hm, hp, hq⟩ := small_piece P Q hD.compl hc (sub_pos.mpr hε)
    have dis : Disjoint D B := disjoint_left.mpr fun x hx hy => hB hy hx
    have hcost : Q.real (D ∪ B) < ε := by
      rw [measureReal_union dis hm]
      linarith
    have hpower := hopt (D ∪ B) (hD.union hm) hcost
    rw [measureReal_union dis hm] at hpower
    linarith
  · intro h A _ _
    simp [h]

private theorem strict_approx : strictApproximation := by
  intro X _ _ _ _ P Q _ _ _ _ ε δ D hε hδ hm hcost
  rcases hcost.lt_or_eq with h | h
  · exact ⟨D,Subset.rfl,hm,h,by linarith⟩
  · obtain ⟨B,hB,hBm,hq,hp⟩ := small_piece Q P hm (h.symm ▸ hε) hδ
    refine ⟨D \ B, sdiff_subset, hm.diff hBm, ?_, ?_⟩ <;>
      rw [measureReal_sdiff hB hBm] <;> linarith

open ProbabilityTheory in
private theorem gaussian : gaussianNonattainment := by
  intro s c v hv ε hε
  rintro ⟨D,hD,hcost,hopt⟩
  let P := gaussianReal s v
  let Q := gaussianReal c v
  have : NullSingletonClass Q := nullSingletonClass_gaussianReal hv
  have hone := (strict_opt ℝ P Q ε D hD hcost).mp hopt
  have hp : P.real Dᶜ = 0 := by simp [measureReal_compl hD, hone]
  have ac : Q ≪ P :=
    (gaussianReal_absolutelyContinuous c hv).trans (gaussianReal_absolutelyContinuous' s hv)
  have hq : Q.real Dᶜ = 0 := (measureReal_eq_zero_iff).mpr (ac <| (measureReal_eq_zero_iff).mp hp)
  rw [measureReal_compl hD, probReal_univ] at hq
  change Q.real D < ε at hcost
  linarith

private theorem likelihood : likelihoodOptimality := by
  intro X _ μ p q u v k hk hv hu htop hbot hup hvp huq hvq hbudget
  have point (x : X) : v x*p x - u x*p x ≤ k*(v x*q x-u x*q x) := by
    rcases lt_trichotomy (p x) (k*q x) with h | h | h
    · rw [hbot x h]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (hv x).1 (sub_nonpos.mpr h.le)]
    · rw [h]
      ring_nf
      rfl
    · rw [htop x h]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hv x).2) (sub_nonneg.mpr h.le)]
  have integrated := integral_mono (hvp.sub hup) ((hvq.sub huq).const_mul k) point
  simp only [Pi.sub_apply] at integrated
  rw [integral_sub hvp hup, integral_const_mul, integral_sub hvq huq] at integrated
  linarith [mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr hbudget)]

private theorem adc : quantizedCertificate := by
  intro n p q b k hk
  have bound (d : Vec n) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) (hb : mass q d ≤ b) :
      mass p d ≤ upper p q b k := by
    have point (i : Fin n) : d i*p i - k*(d i*q i) ≤ max (p i-k*q i) 0 := by
      rcases le_total (p i-k*q i) 0 with h | h
      · rw [max_eq_right h]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (hd i).1 h]
      · rw [max_eq_left h]
        nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hd i).2) h]
    have s := Finset.sum_le_sum (s := Finset.univ) fun i _ => point i
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at s
    change mass p d - k * mass q d ≤ _ at s
    unfold upper
    linarith [mul_le_mul_of_nonneg_left hb hk]
  refine ⟨bound, ?_⟩
  intro d j θ hp _ hθ hbreak _ htop hbot hbudget
  have term (i : Fin n) : d i*p i-k*(d i*q i) = max (p i-k*q i) 0 := by
    rcases lt_trichotomy (p i) (k*q i) with h | h | h
    · simp [hbot i h, max_eq_right (sub_nonpos.mpr h.le)]
    · rw [h, sub_self, max_self]
      ring
    · simp [htop i h, max_eq_left (sub_nonneg.mpr h.le)]
  have s := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => term i)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at s
  change mass p d - k * mass q d = _ at s
  have htotal : mass p d+θ*p j = upper p q b k := by
    rw [upper, ← s, ← hbudget, hbreak]
    ring
  refine ⟨htotal, ?_⟩
  intro v hv hb
  have h := bound v hv hb
  rw [← htotal] at h
  constructor <;> linarith [mul_le_of_le_one_left hp hθ]

private theorem exact_bins : deterministicOptimum := by
  intro bins
  induction bins with
  | nil =>
    intro cap
    refine ⟨⟨[],List.Sublist.refl _,by simp [falseCount],by simp [trueCount,best]⟩,?_⟩
    intro use h _
    cases h
    simp [trueCount,best]
  | cons bin bins ih =>
    obtain ⟨c,a⟩ := bin
    intro cap
    obtain ⟨⟨skip,hsub,hcap,hgain⟩,hskip⟩ := ih cap
    by_cases h : c ≤ cap
    · rw [best, if_pos h]
      obtain ⟨⟨take,htsub,htcap,htgain⟩,htake⟩ := ih (cap-c)
      constructor
      · by_cases hbetter : a+best bins (cap-c) ≤ best bins cap
        · exact ⟨skip,hsub.cons _,hcap,hgain.trans (max_eq_left hbetter).symm⟩
        · refine ⟨(c,a)::take,htsub.cons_cons _, ?_, ?_⟩
          · change c+falseCount take ≤ cap
            omega
          · change a+trueCount take = _
            rw [htgain,max_eq_right (by omega)]
      · intro use hs hc
        cases hs with
        | cons _ hsub => exact (hskip _ hsub hc).trans (le_max_left _ _)
        | cons_cons _ hsub =>
          change c+falseCount _ ≤ cap at hc
          change a+trueCount _ ≤ _
          exact (Nat.add_le_add_left (htake _ hsub (by omega)) a).trans (le_max_right _ _)
    · rw [best, if_neg h]
      refine ⟨⟨skip,hsub.cons _,hcap,hgain⟩,?_⟩
      intro use hs hc
      cases hs with
      | cons _ hsub => exact hskip _ hsub hc
      | cons_cons _ _ =>
        change c+falseCount _ ≤ cap at hc
        omega

end DetectorProof

theorem OMA.solution : type_of% @OMA.S_mo_119318.main :=
  ⟨DetectorProof.strict_opt, DetectorProof.strict_approx, DetectorProof.gaussian,
    DetectorProof.likelihood, DetectorProof.adc, DetectorProof.exact_bins⟩
