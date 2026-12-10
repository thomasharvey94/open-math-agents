import Mathlib

/-! # Observability inequality for the heat equation

Gustave's question: https://mathoverflow.net/questions/302814

On the Dirichlet rod (0, π), a single mode of wave number k has terminal
coefficient A and solves the backward heat equation. The signed expressions in
the question fail even for smooth modes and the whole rod. With a squared
observation, W is the time-integrated energy of a unit terminal coefficient in
the orthonormal sine basis. Finite sums below use those normalized coefficients.
-/
namespace OMA.S_mo_302814

noncomputable section
open Real MeasureTheory

def mode (k : ℕ) (A T x t : ℝ) : ℝ :=
  A * sin (k * x) * exp ((k : ℝ)^2 * (t-T))

def signedObs (k : ℕ) (A T a b : ℝ) : ℝ :=
  ∫ x in 0..π, ∫ t in a..b, mode k A T x t

def energy (k : ℕ) (A T t : ℝ) : ℝ :=
  ∫ x in 0..π, (mode k A T x t)^2

def W (k : ℕ) (T a b : ℝ) : ℝ :=
  ∫ t in a..b, exp (2 * (k : ℝ)^2 * (t-T))

def bandObs {N : ℕ} (u : Fin (N+1) → ℝ) (T a b : ℝ) : ℝ :=
  ∑ i, (u i)^2 * W (i.val+1) T a b

def bandEnergy {N : ℕ} (u : Fin (N+1) → ℝ) (T t : ℝ) : ℝ :=
  ∑ i, (u i)^2 * exp (2 * ((i.val+1 : ℕ) : ℝ)^2 * (t-T))

theorem main :
    (∀ (k : ℕ) (A T x t : ℝ), mode k A T 0 t = 0 ∧ mode k A T π t = 0 ∧
      deriv (mode k A T x) t + deriv (deriv (fun z => mode k A T z t)) x = 0) ∧
    (∀ (T C : ℝ), 0 < T → ∃ A : ℝ,
      C * signedObs 1 A T 0 T < energy 1 A T 0 ∧
      C * signedObs 1 A T 0 T < energy 1 A T T) ∧
    (∃ T : ℝ, 0 < T ∧ ∀ C : ℝ, ∃ (k : ℕ) (A : ℝ),
      0 < k ∧ C * signedObs k A T 0 T < signedObs k A T (T/4) (3*T/4)) ∧
    (∀ (k : ℕ) (T a b : ℝ), 0 < k →
      W k T a b = (exp (2 * (k : ℝ)^2 * (b-T)) -
        exp (2 * (k : ℝ)^2 * (a-T))) / (2 * (k : ℝ)^2)) ∧
    (∀ (k : ℕ) (A T a b : ℝ), 0 < k →
      (∫ t in a..b, energy k A T t) = ((π/2) * A^2) * W k T a b) ∧
    (∀ (N : ℕ) (u : Fin (N+1) → ℝ) (T : ℝ), 0 < T →
      T * bandEnergy u T 0 ≤ bandObs u T 0 T ∧
      bandObs u T (T/4) (3*T/4) ≤ bandObs u T 0 T) ∧
    (∀ (N : ℕ) (T a b G : ℝ), a ≤ b → b ≤ T →
      ((∀ u : Fin (N+1) → ℝ, bandEnergy u T T ≤ G * bandObs u T a b) ↔
        1 ≤ G * W (N+1) T a b)) ∧
    (∀ (T C : ℝ), 0 < T → ∃ k : ℕ, 0 < k ∧ C * W k T 0 T < 1) := by sorry

end
end OMA.S_mo_302814
