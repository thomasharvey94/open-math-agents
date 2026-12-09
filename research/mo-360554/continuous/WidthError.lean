import WidthContinuity
import BandLaw

open MeasureTheory Filter Set
open scoped Topology ENNReal Classical

namespace OMA.S_mo_360554

private abbrev CutIndex (k : ℕ) :=
  Fin k ⊕ (Fin k ⊕ ↥((Finset.univ : Finset (Fin k)).offDiag))

private def cutValue {k : ℕ} (x : Fin k → ℝ) : CutIndex k → ℝ
  | .inl i => x i
  | .inr (.inl i) => 1 - x i
  | .inr (.inr p) => x p.1.1 - x p.1.2

private theorem agree_away_from_cuts (k n : ℕ) (x : Fin k → ℝ) (a b : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (away : ∀ t, cutValue x t ∉ Icc a b) :
    window 1 a n k x ↔ window 1 b n k x := by
  let flag (v : ℝ) : Bool := decide (window 1 v n k x)
  have hc : ContinuousOn flag (Icc a b) := by
    intro w hw
    have miss (j : CutIndex k) : w ≠ cutValue x j := fun heq => away j (heq ▸ hw)
    have diff (i j : Fin k) : w ≠ x i - x j := by
      by_cases h : i = j
      · simpa [h] using (ha.trans_le hw.1).ne'
      · exact miss (.inr (.inr ⟨(i,j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, h⟩⟩))
    have stable := window_width_stable (n := n) x (hw.2.trans_lt hb).ne
      (fun i => miss (.inl i)) (fun i => miss (.inr (.inl i)))
      diff
    have eq : (fun _ : ℝ => flag w) =ᶠ[𝓝 w] flag :=
      stable.mono fun _ h => by simp [flag, h]
    exact (tendsto_const_nhds.congr' eq).mono_left nhdsWithin_le_nhds
  have heq := isPreconnected_Icc.constant hc (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  simpa [flag] using heq

private theorem error_from_band_bounds (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (n k : ℕ)
    (hbound : ∀ j : CutIndex k, sampleLaw 1 k {x | cutValue x j ∈ Icc a b} ≤
      ENNReal.ofReal (b-a)) :
    let pa := sampleLaw 1 k {x | window 1 a n k x}
    let pb := sampleLaw 1 k {x | window 1 b n k x}
    let err := ((2*k + k*(k-1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (b-a)
    pa ≤ pb + err ∧ pb ≤ pa + err := by
  let μ := sampleLaw 1 k
  let A : Set (Fin k → ℝ) := {x | window 1 a n k x}
  let B : Set (Fin k → ℝ) := {x | window 1 b n k x}
  let bands (j : CutIndex k) : Set (Fin k → ℝ) := {x | cutValue x j ∈ Icc a b}
  let bad := ⋃ j, bands j
  have hc : Fintype.card (CutIndex k) = 2*k + k*(k-1) := by
    simp only [CutIndex, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe,
      Finset.offDiag_card, Finset.card_univ, Nat.mul_sub, Nat.mul_one, two_mul, Nat.add_assoc]
  have hbad : μ bad ≤ ((2*k + k*(k-1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (b-a) := by
    calc
      μ bad ≤ ∑ j, μ (bands j) := measure_iUnion_fintype_le μ bands
      _ ≤ ∑ _j : CutIndex k, ENNReal.ofReal (b-a) := Finset.sum_le_sum (fun j _ => hbound j)
      _ = _ := by simp [hc]
  have agree (x) (hx : x ∉ bad) : x ∈ A ↔ x ∈ B :=
    agree_away_from_cuts k n x a b ha hab hb (fun j hj => hx (mem_iUnion.mpr ⟨j,hj⟩))
  have transfer {U V : Set (Fin k → ℝ)} (incl : ∀ x ∉ bad, x ∈ U → x ∈ V) :
      μ U ≤ μ V + ((2*k + k*(k-1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (b-a) := by
    have sub : U ⊆ V ∪ bad := by
      intro x hx
      by_cases h : x ∈ bad
      · exact Or.inr h
      · exact Or.inl (incl x h hx)
    exact (measure_mono sub).trans ((measure_union_le V bad).trans (add_le_add le_rfl hbad))
  exact ⟨transfer (fun x h => (agree x h).mp), transfer (fun x h => (agree x h).mpr)⟩

/-- On a unit horizon the conditional scan probability moves by at most
(2k+k(k−1))(b−a) when the width changes from a to b in the interior. -/
theorem conditional_width_error (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (n k : ℕ) :
    let pa := sampleLaw 1 k {x | window 1 a n k x}
    let pb := sampleLaw 1 k {x | window 1 b n k x}
    let err := ((2*k + k*(k-1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (b-a)
    pa ≤ pb + err ∧ pb ≤ pa + err := by
  apply error_from_band_bounds a b ha hab hb n k
  rintro (i | i | p)
  · exact BandLaw.eval_band k i a b
  · exact BandLaw.one_sub_band k i a b
  · exact BandLaw.sub_band k p.1.1 p.1.2 a b ha

#print axioms conditional_width_error

end OMA.S_mo_360554
