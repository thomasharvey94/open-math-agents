import OMAStatements.S_mo_262960

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory BigOperators

namespace OMA.S_mo_262960

theorem rateMatrix_valid {S : Type*} [Fintype S] [DecidableEq S]
    (rate : ℝ) (next : S → S) (hrate : 0 ≤ rate) : IsRateMatrix (rateMatrix rate next) := by
  refine ⟨?_,?_⟩
  · intro i j hij
    simp only [rateMatrix, if_neg hij, sub_zero]
    exact mul_nonneg hrate (by split <;> norm_num)
  · intro i
    simp only [rateMatrix, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, sub_self, mul_zero]

theorem tagged_injective {S : Type*} {L M : ℕ} (step : ℝ) (K : ℕ)
    (level : S → Fin L) (key : S → Fin M) (hs : 0 < step) (hk : Function.Injective key) :
    Function.Injective (tagged step K level key) := by
  let base (s : S) := step*((level s).val-(K : ℝ))
  let off (s : S) := step*(key s).val/(2*M)
  have hoff (s : S) : 0 ≤ off s ∧ off s < step/2 := by
    have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (key s).isLt)
    have hkeyM : ((key s).val : ℝ) < M := by exact_mod_cast (key s).isLt
    have he : off s = step/2 * ((key s).val/(M : ℝ)) := by
      dsimp [off]
      field_simp
    rw [he]
    exact ⟨by positivity, by
      have h := (div_lt_one hM).mpr hkeyM
      simpa using mul_lt_mul_of_pos_left h (show 0 < step/2 by positivity)⟩
  have horder (x y : S) (hxy : level x < level y) :
      tagged step K level key x < tagged step K level key y := by
    have hsmall : ((level x).val : ℝ)+1 ≤ (level y).val := by
      exact_mod_cast Nat.succ_le_of_lt hxy
    have hd : base x + step ≤ base y := by
      dsimp [base]
      have hh := mul_le_mul_of_nonneg_left
        (show ((level x).val : ℝ)-K+1 ≤ (level y).val-K by linarith only [hsmall]) hs.le
      linarith only [hh]
    change base x+off x < base y+off y
    linarith only [hd,(hoff x).2,(hoff y).1,hs]
  intro x y hxy
  rcases lt_trichotomy (level x) (level y) with h|h|h
  · exact ((horder x y h).ne hxy).elim
  · apply hk
    apply Fin.ext
    have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (key x).isLt)
    unfold tagged at hxy
    rw [h] at hxy
    have he := add_left_cancel hxy
    have hD : (2*(M : ℝ)) ≠ 0 := by positivity
    have he' := (div_left_inj' hD).mp he
    exact_mod_cast (mul_left_cancel₀ hs.ne' he')
  · exact ((horder y x h).ne hxy.symm).elim

theorem bin_error (K : ℕ) (step x : ℝ) (hs : 0 < step) (hx : |x| ≤ step*K) :
    |midpoint K step (bin K step x)-x| ≤ step := by
  let y := x/step+K
  have hneg : -(step*(K : ℝ)) ≤ x := (abs_le.mp hx).1
  have hpos : x ≤ step*(K : ℝ) := (abs_le.mp hx).2
  have hy0 : 0 ≤ y := by
    have h := (le_div_iff₀ hs).mpr (show -(K : ℝ)*step ≤ x by linarith only [hneg])
    dsimp [y]
    linarith only [h]
  have hy : y ≤ ((2*K : ℕ) : ℝ) := by
    have h := (div_le_iff₀ hs).mpr (show x ≤ (K : ℝ)*step by linarith only [hpos])
    push_cast
    dsimp [y]
    linarith only [h]
  have hk : ⌊y⌋₊ ≤ 2*K := Nat.floor_le_of_le hy
  have hfloor : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
  have hsucc : y < (⌊y⌋₊ : ℝ)+1 := Nat.lt_floor_add_one y
  have hX : step*y = x+step*K := by
    dsimp [y]
    field_simp
  have hf := mul_le_mul_of_nonneg_left hfloor hs.le
  have hg := mul_lt_mul_of_pos_left hsucc hs
  rw [hX] at hf hg
  unfold midpoint bin
  change |step*(((min (2*K) ⌊y⌋₊ : ℕ) : ℝ)-K)-x| ≤ step
  rw [min_eq_right hk, abs_le]
  constructor <;> linarith only [hf,hg,hs]

private theorem stage_seen {n : ℕ} (arrival : Fin (n+1) → ℝ) (t : ℝ)
    (h0 : arrival 0 ≤ t) :
    arrival (stage arrival t) ≤ t ∧ ∀ k, stage arrival t < k → t < arrival k := by
  classical
  let S := Finset.univ.filter (fun k => arrival k ≤ t)
  have hS : S.Nonempty := ⟨0, by simp [S,h0]⟩
  have hstage : stage arrival t = S.max' hS := by
    unfold stage
    exact dif_pos hS
  rw [hstage]
  refine ⟨(Finset.mem_filter.mp (S.max'_mem hS)).2,?_⟩
  intro k hk
  by_contra hh
  have hm : k ∈ S := by simp [S,le_of_not_gt hh]
  exact (not_le_of_gt hk) (S.le_max' k hm)

theorem gridTime_mem {n : ℕ} (T : ℝ) (hn : 0 < n) (hT : 0 ≤ T) (k : Fin (n+1)) :
    gridTime T n k ∈ Icc 0 T := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk : (k.val : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
  refine ⟨by unfold gridTime; positivity,?_⟩
  unfold gridTime
  calc
    T/n*(k.val : ℝ) ≤ T/n*(n : ℝ) := mul_le_mul_of_nonneg_left hk (by positivity)
    _ = T := div_mul_cancel₀ T hnR.ne'

theorem clock_error {n : ℕ} (T η : ℝ) (hn : 0 < n) (hT : 0 < T)
    (hη : 0 < η) (arrival : Fin (n+1) → ℝ) (t : ℝ) (ht : t ∈ Icc 0 T)
    (h0 : arrival 0 = 0) (harr : ∀ k, |arrival k-gridTime T n k| < η) :
    |gridTime T n (stage arrival t)-t| ≤ η+T/n := by
  have hSeen := stage_seen arrival t (h0 ▸ ht.1)
  let k := stage arrival t
  have hLeft := (abs_lt.mp (harr k)).1
  have hRight : t ≤ gridTime T n k + η + T/n := by
    by_cases hk : k.val = n
    · have hEnd : gridTime T n k = T := by
        unfold gridTime
        rw [hk, div_mul_cancel₀ _ (by exact_mod_cast hn.ne')]
      rw [hEnd]
      linarith [ht.2, show 0 ≤ T/n by positivity]
    · have hkn : k.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hk
      let l : Fin (n+1) := ⟨k.val+1, by omega⟩
      have hkl : k < l := Nat.lt_succ_self _
      have hNext := (abs_lt.mp (harr l)).2
      have hLate := hSeen.2 l hkl
      have hGrid : gridTime T n l = gridTime T n k + T/n := by
        unfold gridTime
        change T/n*((k.val+1 : ℕ) : ℝ) = T/n*(k.val : ℝ)+T/n
        push_cast
        ring
      linarith only [hGrid,hNext,hLate]
  have hΔ : 0 ≤ T/n := by positivity
  exact abs_le.mpr ⟨by linarith only [hRight], by linarith only [hSeen.1,hLeft,hΔ]⟩

end OMA.S_mo_262960

open OMA.S_mo_262960

theorem OMA.solution : type_of% @OMA.S_mo_262960.main := by
  classical
  refine ⟨fun n R K rate h => rateMatrix_valid rate (nextState (n := n) (R := R) (K := K)) h,
    tagged_injective,?_⟩
  intro Ω _ P _ n K hn T step η ε hT hs hη X Y arrival hzero hLp hmean hread
  let amplitude := {ω | ∃ t ∈ Icc 0 T, step*K < |X ω t|}
  let modulus := {ω | ∃ s ∈ Icc 0 T, ∃ t ∈ Icc 0 T,
    |s-t| ≤ η + T/n ∧ ε < |X ω s-X ω t|}
  let late (k : Fin (n+1)) := {ω | η ≤ |arrival k ω - gridTime T n k|}
  let bad := {ω | ∃ t ∈ Icc 0 T, ε + 3*step/2 < |Y ω t - X ω t|}
  change P bad ≤ P amplitude + P modulus + _
  have hSub : bad ⊆ (amplitude ∪ modulus) ∪ ⋃ k, late k := by
    intro ω hω
    by_contra hOutside
    obtain ⟨t,ht,hbad⟩ := hω
    have harr (k : Fin (n+1)) : |arrival k ω - gridTime T n k| < η := by
      apply lt_of_not_ge
      intro hk
      exact hOutside (Or.inr (mem_iUnion.mpr ⟨k,hk⟩))
    let s := gridTime T n (stage (fun k => arrival k ω) t)
    have hsIn : s ∈ Icc 0 T := gridTime_mem T hn hT.le _
    have hst : |s-t| ≤ η + T/n := clock_error T η hn hT hη _ t ht (hzero ω) harr
    have hamp : |X ω s| ≤ step*K := le_of_not_gt fun hh =>
      hOutside (Or.inl (Or.inl ⟨s,hsIn,hh⟩))
    have hmod : |X ω s-X ω t| ≤ ε := le_of_not_gt fun hh =>
      hOutside (Or.inl (Or.inr ⟨s,hsIn,t,ht,hst,hh⟩))
    let z := readout T K step (X ω) (fun k => arrival k ω) t
    have hz : |z-X ω s| ≤ step := bin_error K step (X ω s) hs hamp
    have hy := hread ω t ht
    change |Y ω t-z| ≤ step/2 at hy
    have hfinal : |Y ω t-X ω t| ≤ ε+3*step/2 := by
      have h1 := abs_sub_le (Y ω t) z (X ω t)
      have h2 := abs_sub_le z (X ω s) (X ω t)
      linarith only [h1,h2,hz,hy,hmod]
    exact (not_lt_of_ge hfinal) hbad
  have hClock : P (⋃ k, late k) ≤ ∑ k, ENNReal.ofReal (variance (arrival k) P / η^2) := by
    calc
      _ ≤ ∑ k, P (late k) := by simpa only [tsum_fintype] using measure_iUnion_le late
      _ ≤ _ := Finset.sum_le_sum fun k _ => by
        have hk := meas_ge_le_variance_div_sq (hLp k) hη
        simpa only [late,hmean] using hk
  calc
    P bad ≤ P ((amplitude ∪ modulus) ∪ ⋃ k, late k) := measure_mono hSub
    _ ≤ P (amplitude ∪ modulus) + P (⋃ k, late k) := measure_union_le _ _
    _ ≤ _ := add_le_add (measure_union_le _ _) hClock
