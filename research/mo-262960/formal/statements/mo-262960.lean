import Mathlib

/-!
# Finite-state clock approximation on a fixed horizon

Source: https://mathoverflow.net/questions/262960
Credit: @thomasharvey94

Finite paths are sampled from the joint snapshot law. A homogeneous
continuous-time chain stores its chosen template and an exponential clock.
The generator and injective scalar labeling are given below. The error
bound uses only first and second arrival-time moments, and applies in
particular to sums of independent exponential waiting times.
-/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory BigOperators

namespace OMA.S_mo_262960

def rateMatrix {S : Type*} [DecidableEq S] (rate : ℝ) (next : S → S) : Matrix S S ℝ :=
  fun i j => rate * ((if next i = j then 1 else 0) - (if i = j then 1 else 0))

def IsRateMatrix {S : Type*} [Fintype S] (Q : Matrix S S ℝ) : Prop :=
  (∀ i j, i ≠ j → 0 ≤ Q i j) ∧ ∀ i, (∑ j, Q i j) = 0

abbrev Template (n K : ℕ) := Fin (n+1) → Fin (2*K+1)
abbrev State (n R K : ℕ) := Template n K × Fin (n*R+1)

def nextState {n R K : ℕ} (s : State n R K) : State n R K :=
  (s.1, ⟨min (s.2.val+1) (n*R), Nat.lt_succ_of_le (min_le_right _ _)⟩)

noncomputable def gridTime (T : ℝ) (n : ℕ) (k : Fin (n+1)) : ℝ :=
  T/n * k.val

noncomputable def bin (K : ℕ) (step x : ℝ) : Fin (2*K+1) :=
  ⟨min (2*K) ⌊x/step+K⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

noncomputable def midpoint (K : ℕ) (step : ℝ) (j : Fin (2*K+1)) : ℝ :=
  step*((j.val : ℝ)-K)

/-- Distinct state labels separated by a positive grid step remain distinct
after a perturbation in the half-open interval of length half a step. -/
noncomputable def tagged {S : Type*} {L M : ℕ} (step : ℝ) (K : ℕ)
    (level : S → Fin L) (key : S → Fin M) (s : S) : ℝ :=
  step*((level s).val-(K : ℝ)) + step*(key s).val/(2*M)

noncomputable def stage {n : ℕ} (arrival : Fin (n+1) → ℝ) (t : ℝ) : Fin (n+1) := by
  classical
  let seen := Finset.univ.filter (fun k => arrival k ≤ t)
  exact if h : seen.Nonempty then seen.max' h else 0

noncomputable def readout {n : ℕ} (T : ℝ) (K : ℕ) (step : ℝ)
    (x : ℝ → ℝ) (arrival : Fin (n+1) → ℝ) (t : ℝ) : ℝ :=
  midpoint K step (bin K step (x (gridTime T n (stage arrival t))))

theorem main :
    (∀ n R K : ℕ, ∀ rate : ℝ, 0 ≤ rate →
      IsRateMatrix (rateMatrix rate (nextState (n := n) (R := R) (K := K)))) ∧
    (∀ {S : Type*} {L M : ℕ} (step : ℝ) (K : ℕ) (level : S → Fin L) (key : S → Fin M),
      0 < step → Function.Injective key → Function.Injective (tagged step K level key)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n K : ℕ) (hn : 0 < n) (T step η ε : ℝ),
      0 < T → 0 < step → 0 < η →
      ∀ (X Y : Ω → ℝ → ℝ) (arrival : Fin (n+1) → Ω → ℝ),
        (∀ ω, arrival 0 ω = 0) →
        (∀ k, MemLp (arrival k) 2 P) →
        (∀ k, (∫ ω, arrival k ω ∂P) = gridTime T n k) →
        (∀ ω t, t ∈ Icc 0 T →
          |Y ω t - readout T K step (X ω) (fun k => arrival k ω) t| ≤ step/2) →
        P {ω | ∃ t ∈ Icc 0 T, ε + 3*step/2 < |Y ω t - X ω t|} ≤
          P {ω | ∃ t ∈ Icc 0 T, step*K < |X ω t|} +
          P {ω | ∃ s ∈ Icc 0 T, ∃ t ∈ Icc 0 T,
            |s-t| ≤ η + T/n ∧ ε < |X ω s-X ω t|} +
          ∑ k : Fin (n+1), ENNReal.ofReal (variance (arrival k) P / η^2)) := by
  sorry

end OMA.S_mo_262960
