import Mathlib

open Matrix
open scoped BigOperators

namespace DelayedTelemetry

/-- Exact propagation from any last observed instant, taking its label as time zero.
The forcing sequence may contain known controls, process disturbances, or both. -/
theorem unroll {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ)
    (x f : ℕ → I → ℝ) (step : ∀ i, x (i + 1) = A *ᵥ x i + f i) (n : ℕ) :
    x n = (A ^ n) *ᵥ x 0 + ∑ i ∈ Finset.range n, (A ^ (n - 1 - i)) *ᵥ f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [step, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_sum,
      Finset.sum_range_succ, pow_succ']
    have shift : ∀ i ∈ Finset.range n, A *ᵥ ((A ^ (n - 1 - i)) *ᵥ f i) =
        A ^ (n + 1 - 1 - i) *ᵥ f i := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [Matrix.mulVec_mulVec, ← pow_succ']
      congr 2 <;> omega
    rw [Finset.sum_congr rfl shift]
    simp [add_assoc]

/-- Entries of the covariance in a unit-step constant-velocity tracker.
Each independent acceleration has variance q and loads position by one half. -/
theorem position_covariance (xx xv vv : ℕ → ℝ) (q : ℝ)
    (hxx : ∀ n, xx (n+1) = xx n + 2*xv n + vv n + q/4)
    (hxv : ∀ n, xv (n+1) = xv n + vv n + q/2)
    (hvv : ∀ n, vv (n+1) = vv n + q) (n : ℕ) :
    xx n = xx 0 + 2*n*xv 0 + (n:ℝ)^2*vv 0 + q*n*(4*(n:ℝ)^2-1)/12 ∧
    xv n = xv 0 + n*vv 0 + q*(n:ℝ)^2/2 ∧ vv n = vv 0 + n*q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨h₁, h₂, h₃⟩
    rw [hxx, hxv, hvv, h₁, h₂, h₃, Nat.cast_succ]
    exact ⟨by ring, by ring, by ring⟩

end DelayedTelemetry
