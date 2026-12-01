import Mathlib

/-!
# Unbounded Euclidean-ball discrepancy in every dimension at least two

Source: Hugo Chapdelaine, https://mathoverflow.net/questions/439503 (CC BY-SA 4.0).
Lattice points in the positive orthant are indexed by their nonnegative
integer coordinates. All frequencies are one half. The cutoff parameter is
the squared Euclidean radius.
-/
namespace RadialDiscrepancy
open MeasureTheory Filter Set Metric
open scoped Topology

def shell (d m : ℕ) : Finset (Fin d → ℕ) := by
  classical
  exact (Fintype.piFinset (fun _ => Finset.range (m+1))).filter
    (fun z => ∑ i, (z i)^2=m)

theorem mem_shell {d m : ℕ} (z : Fin d → ℕ) : z ∈ shell d m ↔ ∑ i,(z i)^2=m := by
  classical
  simp only [shell,Finset.mem_filter]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Finset.mem_range.mpr
  have hz := Nat.le_self_pow (by decide : 2 ≠ 0) (z i)
  have hsq : (z i)^2 ≤ ∑ j, (z j)^2 := Finset.single_le_sum (f:=fun j => (z j)^2)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

theorem many_shell_points (n M : ℕ) :
    ∃ R : ℕ, 0<R ∧ Even R ∧ M ≤ (shell (n+2) (R^2)).card := by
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
  let f (i : Fin M) : Fin (n+2) → ℕ := Fin.cons (x i) (Fin.cons (y i) (fun _ => 0))
  have hinj : Function.Injective f := by
    intro i k he
    have heq : x i = x k := congrFun he 0
    have hqi : q i = q k := by have := hx i; have := hx k; omega
    have heq' : q k * d i = q k * d k := by rw [← hqi, hq i, hqi, hq k]
    have hd' := Nat.eq_of_mul_eq_mul_left (hqp k) heq'
    have hj' : j i = j k := by dsimp [d] at hd'; nlinarith
    apply Fin.ext
    dsimp [j] at hj'
    omega
  have hmem (i : Fin M) : f i ∈ shell (n+2) (R^2) := by
    rw [mem_shell]
    simpa [f,Fin.sum_univ_succ] using hxy i
  refine ⟨R,hR,⟨(M^2 + 2).factorial,by dsimp [R];omega⟩,?_⟩
  have hcard := Finset.card_le_card_of_injOn f (s:=Finset.univ) (t:=shell (n+2) (R^2))
    (fun i _ => hmem i) hinj.injOn
  simpa using hcard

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


private theorem ballIntegral_continuous {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin (n+2)))) (f : EuclideanSpace ℝ (Fin (n+2)) → ℂ) (hf : Continuous f) :
    Continuous (fun r : ℝ => ∫ x in D ∩ closedBall 0 r, f x) := by
  classical
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin (n+2)))).restrict D
  let F (r : ℝ) := (closedBall (0:EuclideanSpace ℝ (Fin (n+2))) r).indicator f
  have he (r : ℝ) : (∫ x, F r x ∂μ) = ∫ x in D ∩ closedBall 0 r, f x := by
    rw [show F r = (closedBall (0:EuclideanSpace ℝ (Fin (n+2))) r).indicator f by rfl,
      integral_indicator measurableSet_closedBall, Measure.restrict_restrict measurableSet_closedBall,
      inter_comm]
  simp_rw [← he]
  apply continuous_iff_continuousAt.mpr
  intro r
  let B := closedBall (0:EuclideanSpace ℝ (Fin (n+2))) (r+1)
  let major := B.indicator (fun x : EuclideanSpace ℝ (Fin (n+2)) => ‖f x‖)
  apply tendsto_integral_filter_of_dominated_convergence (μ:=μ) major
  · exact Eventually.of_forall (fun t => hf.aestronglyMeasurable.indicator measurableSet_closedBall)
  · filter_upwards [gt_mem_nhds (show r<r+1 by linarith)] with t ht
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ closedBall (0:EuclideanSpace ℝ (Fin (n+2))) t
    · have hxB : x∈B := closedBall_subset_closedBall ht.le hx
      simp [F,major,hx,hxB]
    · simp only [F,indicator_of_notMem hx, norm_zero]
      exact indicator_nonneg (fun _ _ => norm_nonneg _) _
  · apply (integrable_indicator_iff measurableSet_closedBall).mpr
    exact hf.norm.continuousOn.integrableOn_compact (isCompact_closedBall 0 (r+1))
  · have hs : μ (sphere (0:EuclideanSpace ℝ (Fin (n+2))) r)=0 := by
      apply le_antisymm _ bot_le
      exact (Measure.restrict_apply_le D _).trans (Measure.addHaar_sphere volume (0:EuclideanSpace ℝ (Fin (n+2))) r).le
    have hae : ∀ᵐ x ∂μ, dist x 0 ≠ r := by
      simpa only [ae_iff,not_not,Metric.sphere] using hs
    filter_upwards [hae] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hx0 : x∈closedBall (0:EuclideanSpace ℝ (Fin (n+2))) r := hlt.le
      apply tendsto_const_nhds.congr'
      filter_upwards [lt_mem_nhds hlt] with t ht
      simp [F, hx0, show x∈closedBall (0:EuclideanSpace ℝ (Fin (n+2))) t from ht.le]
    · have hx0 : x∉closedBall (0:EuclideanSpace ℝ (Fin (n+2))) r := not_le_of_gt hgt
      apply tendsto_const_nhds.congr'
      filter_upwards [gt_mem_nhds hgt] with t ht
      simp [F, hx0, show x∉closedBall (0:EuclideanSpace ℝ (Fin (n+2))) t from not_le_of_gt ht]

theorem even_total (d R : ℕ) (he : Even R) (z : Fin d → ℕ) (hz : z∈shell d (R^2)) :
    Even (∑ i, z i) := by
  have hR : (R : ZMod 2)=0 := (ZMod.natCast_eq_zero_iff R 2).mpr (even_iff_two_dvd.mp he)
  have h := congrArg (fun m : ℕ => (m : ZMod 2)) ((mem_shell z).mp hz)
  push_cast at h
  have htwo (x : ZMod 2) : x^2=x := ZMod.pow_card x
  apply even_iff_two_dvd.mpr
  apply (ZMod.natCast_eq_zero_iff _ 2).mp
  simpa [Nat.cast_sum,hR,htwo] using h

noncomputable def phase {d : ℕ} (x : Fin d → ℝ) : ℂ :=
  Complex.exp (((∑ i, x i : ℝ):ℂ) * (Real.pi:ℂ) * Complex.I)

noncomputable def shellSum (d m : ℕ) : ℂ := ∑ z ∈ shell d m, phase (fun i => z i)

theorem shellSum_eq_card (d R : ℕ) (he : Even R) :
    shellSum d (R^2)=((shell d (R^2)).card : ℂ) := by
  unfold shellSum
  have hone (z) (hz : z∈shell d (R^2)) : phase (fun i => z i)=1 := by
    obtain ⟨k,hk⟩ := even_total d R he z hz
    have hcc : (∑ i, (z i : ℂ))=k+k := by exact_mod_cast hk
    change Complex.exp (((∑ i, (z i:ℝ):ℝ):ℂ) * (Real.pi:ℂ) * Complex.I)=1
    push_cast
    rw [hcc]
    convert Complex.exp_nat_mul_two_pi_mul_I k using 2
    ring
  rw [Finset.sum_congr rfl hone]
  simp

noncomputable def ballIntegral (d : ℕ) (s : ℝ) : ℂ :=
  ∫ x in {x : EuclideanSpace ℝ (Fin d) | ∀ i, 0 ≤ x i} ∩ closedBall 0 (Real.sqrt s),
    phase (fun i => x i)

theorem euclidean_unbounded (n : ℕ) :
    ¬ (∃ K : ℝ, ∀ s : ℝ, 0 ≤ s →
      ‖(∑ m ∈ Finset.range (⌊s⌋₊+1), shellSum (n+2) m) - ballIntegral (n+2) s‖ ≤ K) := by
  rintro ⟨K,hK⟩
  have hcont : Continuous (ballIntegral (n+2)) := by
    apply (ballIntegral_continuous _ _ (by unfold phase; fun_prop)).comp Real.continuous_sqrt
  obtain ⟨M,hM⟩ := exists_nat_gt (2*K+1)
  obtain ⟨R,hR,he,hcount⟩ := many_shell_points n M
  have h := jump_bound _ _ hcont K hK (R^2) (pow_pos hR _)
  rw [shellSum_eq_card _ R he,Complex.norm_natCast] at h
  have hcm : (M:ℝ) ≤ _ := Nat.cast_le.mpr hcount
  linarith

#print axioms euclidean_unbounded
end RadialDiscrepancy
