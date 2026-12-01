import OMAStatements.S_mo_439503

/-!
# Unbounded planar cone discrepancy

Proof by @thomasharvey94 for the full statement proposed in PR 134853.
Source: https://mathoverflow.net/questions/439503

Arbitrarily large even-radius lattice shells in the first quadrant have constant phase
+1 at the half-integer frequency. Continuity of the disk integral bounds every jump
under the proposed uniform discrepancy assumption.
-/

section

namespace ConeDisproof
open MeasureTheory Filter Set Metric OMA.S_mo_439503
open scoped Topology

theorem phase_continuous (a b : ℝ) : Continuous (phase a b) := by
  unfold phase
  fun_prop

private theorem ballIntegral_continuous (D : Set E) (f : E → ℂ) (hf : Continuous f) :
    Continuous (fun r : ℝ => ∫ x in D ∩ closedBall 0 r, f x) := by
  classical
  let μ := (volume : Measure E).restrict D
  let F (r : ℝ) := (closedBall (0:E) r).indicator f
  have he (r : ℝ) : (∫ x, F r x ∂μ) = ∫ x in D ∩ closedBall 0 r, f x := by
    rw [show F r = (closedBall (0:E) r).indicator f by rfl,
      integral_indicator measurableSet_closedBall, Measure.restrict_restrict measurableSet_closedBall,
      inter_comm]
  simp_rw [← he]
  apply continuous_iff_continuousAt.mpr
  intro r
  let B := closedBall (0:E) (r+1)
  let major := B.indicator (fun x : E => ‖f x‖)
  apply tendsto_integral_filter_of_dominated_convergence (μ:=μ) major
  · exact Eventually.of_forall (fun t => hf.aestronglyMeasurable.indicator measurableSet_closedBall)
  · filter_upwards [gt_mem_nhds (show r<r+1 by linarith)] with t ht
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ closedBall (0:E) t
    · have hxB : x∈B := closedBall_subset_closedBall ht.le hx
      simp [F,major,hx,hxB]
    · simp only [F,indicator_of_notMem hx, norm_zero]
      exact indicator_nonneg (fun _ _ => norm_nonneg _) _
  · apply (integrable_indicator_iff measurableSet_closedBall).mpr
    exact hf.norm.continuousOn.integrableOn_compact (isCompact_closedBall 0 (r+1))
  · have hs : μ (sphere (0:E) r)=0 := by
      apply le_antisymm _ bot_le
      exact (Measure.restrict_apply_le D _).trans (Measure.addHaar_sphere volume (0:E) r).le
    have hae : ∀ᵐ x ∂μ, dist x 0 ≠ r := by
      simpa only [ae_iff,not_not,Metric.sphere] using hs
    filter_upwards [hae] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hx0 : x∈closedBall (0:E) r := hlt.le
      apply tendsto_const_nhds.congr'
      filter_upwards [lt_mem_nhds hlt] with t ht
      simp [F, hx0, show x∈closedBall (0:E) t from ht.le]
    · have hx0 : x∉closedBall (0:E) r := not_le_of_gt hgt
      apply tendsto_const_nhds.congr'
      filter_upwards [gt_mem_nhds hgt] with t ht
      simp [F, hx0, show x∉closedBall (0:E) t from not_le_of_gt ht]

theorem integral_continuous_all (u v : ZPoint) (a b : ℝ) :
    Continuous (fun s : ℝ => regionIntegral u v a b s) :=
  (ballIntegral_continuous (cone u v) _ (phase_continuous a b)).comp Real.continuous_sqrt

theorem integral_continuous (a b : ℝ) :
    Continuous (fun s : ℝ => regionIntegral (1,0) (0,1) a b s) :=
  integral_continuous_all _ _ _ _

end ConeDisproof

end

section

open OMA.S_mo_439503
namespace ConeDisproof

theorem jump_bound (w : ℕ → ℂ) (g : ℝ → ℂ) (hg : Continuous g) (K : ℝ)
    (hK : ∀ s : ℝ, 0 ≤ s → ‖(∑ k ∈ Finset.range (⌊s⌋₊+1), w k) - g s‖ ≤ K)
    (m : ℕ) (hm : 0 < m) : ‖w m‖ ≤ 2*K+1 := by
  obtain ⟨δ, hδ, hclose⟩ := (Metric.continuousAt_iff.mp (hg.continuousAt (x := (m:ℝ)))) 1 zero_lt_one
  let h := min (1/2:ℝ) (δ/2)
  have hp : 0 < h := lt_min (by norm_num) (by positivity)
  have hu : h ≤ 1/2 := min_le_left _ _
  have hd : h ≤ δ/2 := min_le_right _ _
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hs : 0 ≤ (m:ℝ)-h := by linarith
  have hfloor : ⌊(m:ℝ)-h⌋₊ + 1 = m := by
    have hlow := Nat.floor_le hs
    have hhigh := Nat.lt_floor_add_one ((m:ℝ)-h)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl|hl
    · have : ((⌊(m:ℝ)-h⌋₊ : ℝ)+1)+1 ≤ m := by exact_mod_cast hl
      linarith
    · have : (m:ℝ) ≤ ⌊(m:ℝ)-h⌋₊ := by exact_mod_cast (show m ≤ ⌊(m:ℝ)-h⌋₊ by omega)
      linarith
  have near := hclose (x := (m:ℝ)-h) (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hp]; linarith)
  rw [dist_eq_norm] at near
  have hbefore := hK ((m:ℝ)-h) hs
  rw [hfloor] at hbefore
  have hafter := hK m (by positivity)
  rw [Nat.floor_natCast, Finset.sum_range_succ] at hafter
  let S := ∑ k ∈ Finset.range m, w k
  have hident : w m = ((S+w m)-g m) + (g m-g ((m:ℝ)-h)) - (S-g ((m:ℝ)-h)) := by ring
  calc
    ‖w m‖ = _ := congrArg norm hident
    _ ≤ ‖(S+w m)-g m‖ + ‖g m-g ((m:ℝ)-h)‖ + ‖S-g ((m:ℝ)-h)‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ _ := by rw [norm_sub_rev (g m)]; dsimp [S]; linarith

end ConeDisproof

end

section

open OMA.S_mo_439503
namespace ConeDisproof

private theorem pythagorean_mem (R x y : ℕ) (h : x^2 + y^2 = R^2) :
    ((x : ℤ), (y : ℤ)) ∈ shell (1,0) (0,1) (R^2) := by
  classical
  have hx : x ≤ R^2 := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) x]
  have hy : y ≤ R^2 := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) y]
  have hx' : (x : ℤ) ≤ (R^2 : ℕ) := by exact_mod_cast hx
  have hy' : (y : ℤ) ≤ (R^2 : ℕ) := by exact_mod_cast hy
  simp only [shell, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_, ?_⟩
  · exact_mod_cast h
  · refine ⟨x, y, by positivity, by positivity, ?_, ?_⟩ <;> simp [loc]

theorem many_shell_points (M : ℕ) :
    ∃ R : ℕ, 0 < R ∧ Even R ∧ M ≤ (shell (1,0) (0,1) (R^2)).card := by
  classical
  let R := 2 * (M^2 + 2).factorial
  let j (i : Fin M) := i.val + 1
  let d (i : Fin M) := (j i)^2 + 1
  let q (i : Fin M) := R / d i
  have hR : 0 < R := by dsimp [R]; positivity
  have hj (i : Fin M) : 0 < j i := Nat.succ_pos _
  have hd (i : Fin M) : d i ∣ R := by
    apply dvd_mul_of_dvd_right _ _
    apply Nat.dvd_factorial (by dsimp [d]; positivity)
    have hij : j i ≤ M := i.isLt
    dsimp [d]
    have := Nat.pow_le_pow_left hij 2
    omega
  have hq (i : Fin M) : q i * d i = R := Nat.div_mul_cancel (hd i)
  have hqp (i : Fin M) : 0 < q i := by
    by_contra! hz
    have hzero : q i = 0 := by omega
    simpa [hzero, Nat.ne_of_gt hR] using (hq i).symm
  let x (i : Fin M) := ((j i)^2 - 1) * q i
  let y (i : Fin M) := 2 * j i * q i
  have hx (i : Fin M) : x i + 2 * q i = R := by
    have hsq : 1 ≤ (j i)^2 := by exact Nat.one_le_pow 2 (j i) (hj i)
    dsimp [x]
    rw [← hq i]
    dsimp [d]
    have hsub := Nat.sub_add_cancel hsq
    nlinarith [congrArg (fun t : ℕ => t * q i) hsub]
  have hxy (i : Fin M) : x i ^ 2 + y i ^ 2 = R ^ 2 := by
    have hsq : 1 ≤ (j i)^2 := by exact Nat.one_le_pow 2 (j i) (hj i)
    have hsub := Nat.sub_add_cancel hsq
    rw [← hq i]
    dsimp [x, y, d]
    generalize (j i)^2 - 1 = w at *
    calc
      _ = (w^2 + 4*(j i)^2) * (q i)^2 := by ring
      _ = _ := by rw [← hsub]; ring
  let f (i : Fin M) : ZPoint := (x i, y i)
  have hinj : Function.Injective f := by
    intro i k he
    have heq : x i = x k := by have h : (x i : ℤ) = (x k : ℤ) := congrArg Prod.fst he; exact_mod_cast h
    have hqi : q i = q k := by have := hx i; have := hx k; omega
    have heq' : q k * d i = q k * d k := by rw [← hqi, hq i, hqi, hq k]
    have hd' := Nat.eq_of_mul_eq_mul_left (hqp k) heq'
    have hj' : j i = j k := by dsimp [d] at hd'; nlinarith
    apply Fin.ext
    dsimp [j] at hj'
    omega
  refine ⟨R, hR, ⟨(M^2 + 2).factorial, by dsimp [R]; omega⟩, ?_⟩
  have hcard := Finset.card_le_card_of_injOn f
    (s := (Finset.univ : Finset (Fin M))) (t := shell (1,0) (0,1) (R^2))
    (fun i _ => pythagorean_mem R (x i) (y i) (hxy i)) hinj.injOn
  simpa using hcard

end ConeDisproof

end

section

open OMA.S_mo_439503
namespace ConeDisproof

private theorem even_coords_of_even_radius (x y R : ℤ) (he : Even R)
    (hsq : x^2 + y^2 = R^2) : Even (x + y) := by
  rcases he with ⟨k, rfl⟩
  have hx := Int.emod_nonneg x (by decide : (2:ℤ) ≠ 0)
  have hy := Int.emod_nonneg y (by decide : (2:ℤ) ≠ 0)
  have hx' := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 2)
  have hy' := Int.emod_lt_of_pos y (by decide : (0:ℤ) < 2)
  have hk : (k + k) % 2 = 0 := by omega
  have hs : (k + k)^2 % 2 = 0 := by rw [pow_two, Int.mul_emod, hk]; norm_num
  have h' := congrArg (fun z : ℤ => z % 2) hsq
  change (x^2 + y^2) % 2 = (k+k)^2 % 2 at h'
  rw [hs, Int.add_emod, pow_two, pow_two, Int.mul_emod, Int.mul_emod y] at h'
  rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with hx0|hx0 <;>
    rcases (show y % 2 = 0 ∨ y % 2 = 1 by omega) with hy0|hy0 <;>
    simp [hx0, hy0] at h' <;> exact ⟨(x+y)/2, by omega⟩

theorem shellSum_card (R : ℕ) (he : Even R) :
    shellSum (1,0) (0,1) (1/2) (1/2) (R^2) =
      ((shell (1,0) (0,1) (R^2)).card : ℂ) := by
  classical
  unfold shellSum
  have hone (z : ZPoint) (hz : z ∈ shell (1,0) (0,1) (R^2)) :
      phase (1/2) (1/2) (loc z) = 1 := by
    simp only [shell, Finset.mem_filter] at hz
    have hsq : z.1^2 + z.2^2 = (R:ℤ)^2 := by exact_mod_cast hz.2.1
    obtain ⟨t, ht⟩ := even_coords_of_even_radius z.1 z.2 R (by exact_mod_cast he) hsq
    have hc : (z.1 : ℂ) + (z.2 : ℂ) = (t:ℂ)+(t:ℂ) := by exact_mod_cast ht
    simp [phase, loc]
    convert Complex.exp_int_mul_two_pi_mul_I t using 2; linear_combination (Complex.I * Real.pi) * hc
  rw [Finset.sum_congr rfl hone]
  simp

end ConeDisproof

end

section

open OMA.S_mo_439503

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_439503.main) := by
  intro hall
  have hn (k : ℤ) : (1/2:ℝ) ≠ k := by
    intro eq
    have : (0:ℝ) < k := by linarith
    have : (k:ℝ) < 1 := by linarith
    norm_cast at *
    omega
  obtain ⟨K, hK⟩ := hall (1,0) (0,1) (by norm_num) (1/2) (1/2) hn hn
  obtain ⟨M, hM⟩ := exists_nat_gt (2*K+1)
  obtain ⟨R,hR,he,hcount⟩ := ConeDisproof.many_shell_points M
  have hb := ConeDisproof.jump_bound _ _ (ConeDisproof.integral_continuous (1/2) (1/2)) K hK
    (R^2) (pow_pos hR _)
  rw [ConeDisproof.shellSum_card R he, Complex.norm_natCast] at hb
  have hcm : (M:ℝ) ≤ _ := Nat.cast_le.mpr hcount
  linarith

end
