import Mathlib

/-!
# A free boundary problem by finite difference method

Source: https://mathoverflow.net/questions/70986
Credit: @thomasharvey94

The nonnegative finite-difference discretization is an obstacle system.
Support determined by an approximate principal solve can be certified
with a positive discrete barrier and inactive inequality checks.
-/

namespace OMA.S_mo_70986

noncomputable section

open Finset

def row {ι : Type*} [Fintype ι] (d : ι → ℝ) (w : ι → ι → ℝ)
    (u : ι → ℝ) (i : ι) : ℝ :=
  d i * u i - ∑ j, w i j * u j

def Obstacle {ι : Type*} [Fintype ι] (d f : ι → ℝ) (w : ι → ι → ℝ) (u : ι → ℝ) : Prop :=
  ∀ i, 0 ≤ u i ∧ f i ≤ row d w u i ∧ u i * (row d w u i - f i) = 0

/-- An a posteriori certificate for a chosen active set, followed by
uniqueness of the discrete obstacle solution under positive definiteness.
The restricted solve and the discrete barrier conditions are explicit. -/
theorem main :
    (∀ {ι : Type} [Fintype ι] (S : Finset ι) (d f b v u : ι → ℝ)
      (w : ι → ι → ℝ) (ε : ℝ),
      (∀ i j, 0 ≤ w i j) →
      (∀ i ∈ S, 0 < b i ∧ 0 < row d w b i) →
      (∀ i ∉ S, b i = 0 ∧ v i = 0 ∧ u i = 0) →
      (∀ i ∈ S, row d w u i = f i) →
      (∀ i ∈ S, |row d w v i - f i| ≤ ε * row d w b i) →
      (∀ i ∈ S, ε * b i < v i) →
      (∀ i ∉ S, f i + ε * (∑ j, w i j * b j) ≤ row d w v i) →
      (∀ i, |u i - v i| ≤ ε * b i) ∧ Obstacle d f w u ∧
      (∀ i, 0 < u i ↔ i ∈ S)) ∧
    (∀ {ι : Type} [Fintype ι] (d f : ι → ℝ) (w : ι → ι → ℝ),
      (∀ z : ι → ℝ, z ≠ 0 → 0 < ∑ i, z i * row d w z i) →
      ∀ u v : ι → ℝ, Obstacle d f w u → Obstacle d f w v → u = v) := by
  sorry

end

end OMA.S_mo_70986
