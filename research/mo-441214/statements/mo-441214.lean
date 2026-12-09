import Mathlib

/-!
# Stable optimality guarantees for nonnegative rank-one approximation

Source: P. Quinton, [MathOverflow 441214](https://mathoverflow.net/questions/441214).

The source minimizes the squared Frobenius error of `A - u * vᵀ` with only `u`
constrained to be nonnegative. It asks about instability of projected power
iteration and the shift `A Aᵀ + τ I`. The theorem gives an exact finite search over
the coordinate faces, a perturbation bound for the optimal residual, and the effect
of the shift on global solutions and on positive-gain fixed rays. A two-by-two
invertible example has a strictly positive initialization that reaches a
suboptimal fixed ray for every nonnegative shift, with determinant tending to
zero at a nonzero limiting matrix. The final inequality compares the ordinary
power iteration ratios for the largest two eigenvalues.
-/

open scoped BigOperators

namespace OMA.S_mo_441214

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def energy (u : ι → ℝ) : ℝ := ∑ i, (u i)^2

def score (A : Matrix ι κ ℝ) (u : ι → ℝ) (j : κ) : ℝ := ∑ i, A i j * u i

def gain (A : Matrix ι κ ℝ) (u : ι → ℝ) : ℝ := energy (score A u)

def gram (A : Matrix ι κ ℝ) (u : ι → ℝ) (i : ι) : ℝ := ∑ j, A i j * score A u j

def squaredFrobenius (A : Matrix ι κ ℝ) : ℝ := ∑ j, ∑ i, (A i j)^2

def loss (A : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) : ℝ :=
  ∑ j, ∑ i, (A i j - u i * v j)^2

def UnitNonneg (u : ι → ℝ) : Prop := (∀ i, 0 ≤ u i) ∧ energy u = 1

def FaceTop (A : Matrix ι κ ℝ) (S : Finset ι) (omega : ℝ) : Prop :=
  ∃ u, UnitNonneg u ∧ (∀ i, 0 < u i ↔ i ∈ S) ∧ gain A u = omega ∧
    ∀ w : ι → ℝ, (∀ i ∉ S, w i = 0) → gain A w ≤ omega * energy w

def OptimalLoss (A : Matrix ι κ ℝ) (e : ℝ) : Prop :=
  (∀ u : ι → ℝ, (∀ i, 0 ≤ u i) → ∀ v : κ → ℝ, e ≤ loss A u v) ∧
  ∃ u, UnitNonneg u ∧ loss A u (score A u) = e

def ProjectedRay (A : Matrix ι κ ℝ) (τ : ℝ) (u w : ι → ℝ) : Prop :=
  ∃ r > 0, ∀ i, max 0 (gram A u i + τ * u i) = r * w i

def skewExample (δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; -1, δ]

theorem main :
    (∀ {m n : ℕ}, 0 < m → ∀ A : Matrix (Fin m) (Fin n) ℝ,
      ∃ S : Finset (Fin m), ∃ omega : ℝ, FaceTop A S omega ∧
        (∀ T μ, FaceTop A T μ → μ ≤ omega) ∧ OptimalLoss A (squaredFrobenius A - omega)) ∧
    (∀ {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) {e f : ℝ},
      OptimalLoss A e → OptimalLoss B f →
        |Real.sqrt e - Real.sqrt f| ≤ Real.sqrt (squaredFrobenius (A - B))) ∧
    (∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {τ : ℝ}, 0 ≤ τ →
      ∀ u, UnitNonneg u →
        (∀ w, UnitNonneg w →
          (gain A w ≤ gain A u ↔ gain A w + τ * energy w ≤ gain A u + τ * energy u)) ∧
        (0 < gain A u → (ProjectedRay A τ u u ↔ ProjectedRay A 0 u u))) ∧
    (∀ (δ τ : ℝ), 0 < δ → δ ≤ 1 → 0 ≤ τ →
      (skewExample δ).det = 2 * δ ∧
      ∃ u : Fin 2 → ℝ, UnitNonneg u ∧ (∀ i, 0 < u i) ∧
        ProjectedRay (skewExample δ) τ u ![0, 1] ∧
        ProjectedRay (skewExample δ) τ ![0, 1] ![0, 1] ∧
        gain (skewExample δ) ![0, 1] < gain (skewExample δ) ![1, 0]) ∧
    (∀ (a b τ : ℝ), 0 ≤ b → b < a → 0 < τ → b / a < (b + τ) / (a + τ)) := by
  sorry

end OMA.S_mo_441214
