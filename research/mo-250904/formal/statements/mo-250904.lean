import Mathlib

/-!
# Weighted sine energy on a midpoint mesh

Source: https://mathoverflow.net/questions/250904
Credit: @thomasharvey94

The samples identify frequencies differing by the reflection and period
relations below. The squared-sine second difference symbol and the
displayed simplified weight are treated separately. A finite alias
estimate controls the energy of the mesh coefficients in terms of the
weighted input coefficients.
-/

open scoped BigOperators

namespace OMA.S_mo_250904

noncomputable def sample (N p : ℕ) (k : ℝ) : ℝ :=
  Real.sin ((p : ℝ)*Real.pi*(2*k+1)/(2*N))

noncomputable def frequencyWeight (p q : ℕ) : ℝ :=
  (q : ℝ)^4 * ((p : ℝ)^2+(q : ℝ)^2)^3

noncomputable def aliases {α β : Type*} [Fintype α] [DecidableEq β]
    (fold : α → β) (sign coefficients : α → ℝ) (b : β) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a => fold a = b), sign a * coefficients a

theorem main :
    (∀ N p k m : ℕ, 0 < N →
      sample N (p+2*N*m) k = (-1 : ℝ)^m * sample N p k) ∧
    (∀ N p k : ℕ, 0 < N → p ≤ 2*N →
      sample N (2*N-p) k = sample N p k) ∧
    (∀ N p : ℕ, 0 < N → ∀ k : ℝ,
      sample N p (k-1)-2*sample N p k+sample N p (k+1) =
        -4*Real.sin ((p : ℝ)*Real.pi/(2*N))^2*sample N p k) ∧
    (∀ i j p q : ℕ, i ≤ p → j ≤ q → frequencyWeight i j ≤ frequencyWeight p q) ∧
    (∀ N i j p q m : ℕ, i ≤ N → j ≤ N → m*N ≤ p →
      (m : ℝ)^6 * frequencyWeight i j ≤
        8*(j : ℝ)^4*((p : ℝ)^2+(q : ℝ)^2)^3) ∧
    (∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
      (fold : α → β) (sign coefficients sourceWeight : α → ℝ)
      (meshWeight : β → ℝ) (C : ℝ),
      (∀ a, |sign a| ≤ 1) → (∀ a, 0 < sourceWeight a) →
      (∀ b, 0 ≤ meshWeight b) →
      (∀ b, meshWeight b * (∑ a ∈ Finset.univ.filter (fun a => fold a = b),
        (sourceWeight a)⁻¹) ≤ C) →
      (∑ b, meshWeight b * (aliases fold sign coefficients b)^2) ≤
        C * ∑ a, sourceWeight a * (coefficients a)^2) := by
  sorry

end OMA.S_mo_250904
