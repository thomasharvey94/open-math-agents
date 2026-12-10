import Mathlib

/-! A stopped frontier exploration with a specified chance of reaching each discovery.
The variable n counts possible discoveries after the initial vertex, so population = n+1.
-/
open Finset

namespace DiscoveryWeights

def stoppedMean (p f : ℕ → ℚ) (n : ℕ) : ℚ :=
  (∑ i ∈ range n, (p i - p (i+1)) * f i) + p n * f n

private theorem step (p f : ℕ → ℚ) (n : ℕ) :
    stoppedMean p f (n+1) = stoppedMean p f n + p (n+1) * (f (n+1) - f n) := by
  simp only [stoppedMean, sum_range_succ]
  ring

/-- Monotone survival probabilities give nonnegative stopping masses that total one. -/
theorem probability_law (p : ℕ → ℚ) (p0 : p 0 = 1) (hp : ∀ i, 0 ≤ p i)
    (hm : Antitone p) (n : ℕ) :
    (∀ i < n, 0 ≤ p i - p (i+1)) ∧ 0 ≤ p n ∧ stoppedMean p (fun _ => 1) n = 1 := by
  refine ⟨fun i _ => sub_nonneg.mpr (hm (Nat.le_succ i)), hp n, ?_⟩
  induction n with
  | zero => simp [stoppedMean,p0]
  | succ n ih => rw [step]; simp [ih]

def score (w : ℕ → ℚ) : ℕ → ℚ
  | 0 => w 0
  | n+1 => score w n + w (n+1)

/-- Horvitz–Thompson weights on nested discovery events. -/
theorem unbiased (w : ℕ → ℚ) (hw : ∀ n, w n ≠ 0) (n : ℕ) :
    stoppedMean (fun i => (w i)⁻¹) (score w) n = (n : ℚ) + 1 := by
  induction n with
  | zero => simp [stoppedMean,score, hw]
  | succ n ih =>
    rw [step,ih]
    simp [score,hw,add_assoc]

def second (w : ℕ → ℚ) (n : ℕ) :=
  stoppedMean (fun i => (w i)⁻¹) (fun i => score w i ^ 2) n

private theorem second_step (w : ℕ → ℚ) (hw : ∀ n, w n ≠ 0) (n : ℕ) :
    second w (n+1) = second w n + 2 * score w n + w (n+1) := by
  unfold second
  rw [step]
  simp only [score]
  field_simp [hw]
  ring

def fair (i : ℕ) : ℚ := 2 ^ i
def polynomial : ℕ → ℚ
  | 0 => 1
  | n+1 => ((n : ℚ)+1) * ((n : ℚ)+2)

private theorem fair_nz (n : ℕ) : fair n ≠ 0 := by simp [fair]
private theorem polynomial_nz (n : ℕ) : polynomial n ≠ 0 := by
  cases n with
  | zero => simp [polynomial]
  | succ n => dsimp [polynomial]; positivity

private theorem score_fair (n : ℕ) : score fair n = 2 * (2:ℚ)^n - 1 := by
  induction n with
  | zero => norm_num [score,fair]
  | succ n ih => rw [score,ih]; simp [fair,pow_succ]; ring

private theorem score_polynomial (n : ℕ) :
    score polynomial n = 1 + (n : ℚ) * (n+1) * (n+2)/3 := by
  induction n with
  | zero => norm_num [score,polynomial]
  | succ n ih => rw [score,ih]; simp [polynomial]; ring

theorem fair_unbiased (n : ℕ) :
    stoppedMean (fun i => (fair i)⁻¹) (score fair) n = (n : ℚ) + 1 :=
  unbiased fair fair_nz n

theorem polynomial_unbiased (n : ℕ) :
    stoppedMean (fun i => (polynomial i)⁻¹) (score polynomial) n = (n : ℚ) + 1 :=
  unbiased polynomial polynomial_nz n

theorem fair_second (n : ℕ) :
    second fair n = 6 * (2:ℚ)^n - 2*(n+1) - 3 := by
  induction n with
  | zero => norm_num [second,stoppedMean,score,fair]
  | succ n ih => rw [second_step fair fair_nz,ih,score_fair]; simp [fair,pow_succ]; ring

theorem polynomial_second (n : ℕ) :
    second polynomial n = (((n:ℚ)+1)^4 - (n+1)^2 + 12*(n+1) - 6)/6 := by
  induction n with
  | zero => norm_num [second,stoppedMean,score,polynomial]
  | succ n ih => rw [second_step polynomial polynomial_nz,ih,score_polynomial]; simp [polynomial]; ring

/-- Expected number of discovered vertices. -/
def work (w : ℕ → ℚ) (n : ℕ) :=
  stoppedMean (fun i => (w i)⁻¹) (fun i => (i : ℚ)+1) n

theorem fair_work (n : ℕ) : work fair n = 2 - ((2:ℚ)^n)⁻¹ := by
  induction n with
  | zero => norm_num [work,stoppedMean,fair]
  | succ n ih =>
    unfold work at ih ⊢
    rw [step,ih]
    simp [fair,pow_succ]
    ring

theorem polynomial_work (n : ℕ) : work polynomial n = 2 - ((n:ℚ)+1)⁻¹ := by
  induction n with
  | zero => norm_num [work,stoppedMean,polynomial]
  | succ n ih =>
    unfold work at ih ⊢
    rw [step,ih]
    simp only [polynomial,Nat.cast_succ]
    have h₁ : (n:ℚ)+1 ≠ 0 := by positivity
    have h₂ : (n:ℚ)+2 ≠ 0 := by positivity
    have h₃ : (n:ℚ)+1+1 ≠ 0 := by positivity
    field_simp [h₁,h₂,h₃]
    ring

theorem polynomial_survival (n : ℕ) :
    (∀ i < n, 0 ≤ (polynomial i)⁻¹ - (polynomial (i+1))⁻¹) ∧
    0 ≤ (polynomial n)⁻¹ ∧ stoppedMean (fun i => (polynomial i)⁻¹) (fun _ => 1) n = 1 := by
  have hpos (i : ℕ) : 0 < polynomial i := by
    cases i with
    | zero => norm_num [polynomial]
    | succ i => dsimp [polynomial]; positivity
  have hmono : Monotone polynomial := by
    apply monotone_nat_of_le_succ
    intro i
    cases i with
    | zero => norm_num [polynomial]
    | succ i => simp [polynomial]; nlinarith
  exact probability_law _ (by norm_num [polynomial]) (fun i => (inv_pos.mpr (hpos i)).le)
    (fun i _ h => inv_anti₀ (hpos i) (hmono h)) n

private theorem gap_step (n : ℕ) :
    (second fair (n+8) - second polynomial (n+8)) -
      2 * (second fair (n+7) - second polynomial (n+7)) =
      ((n:ℚ)^4 + 28*n^3 + 281*n^2 + 1190*n + 1764)/6 := by
  simp only [fair_second,polynomial_second,Nat.cast_add,Nat.cast_ofNat,pow_add]
  ring

/-- For N=n+8 vertices and identical unbiased means, the alternative has lower variance. -/
theorem lower_variance (n : ℕ) :
    second polynomial (n+7) - ((n:ℚ)+8)^2 < second fair (n+7) - ((n:ℚ)+8)^2 := by
  suffices h : ∀ k : ℕ, second polynomial (k+7) < second fair (k+7) by linarith [h n]
  intro k
  induction k with
  | zero => norm_num [fair_second,polynomial_second]
  | succ k ih =>
    have h := gap_step k
    have pos : 0 < ((k:ℚ)^4 + 28*k^3 + 281*k^2 + 1190*k + 1764)/6 := by positivity
    change second polynomial (k+8) < second fair (k+8)
    linarith

end DiscoveryWeights
