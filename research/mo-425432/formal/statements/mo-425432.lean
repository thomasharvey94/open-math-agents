import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality

/-!
# Exact online complexity of a dense Kalman measurement update

Diego Méndez, “Is the Kalman Filter computationally optimal for Kalman
filtering?” (25 June 2022), https://mathoverflow.net/questions/425432.
The real arithmetic circuit lower bound uses the classical transcendence-degree
argument for generic matrix-vector multiplication, as discussed in Shoup and
Smolensky, *Lower bounds for polynomial evaluation and interpolation problems*.

The model, covariance matrices and gain may be preprocessed arbitrarily.
A circuit is a fixed list of scalar instructions with unrestricted real
literals, input wires, reusable registers and free output wiring. It must
return the exact zero-prior-mean update on every real observation. Each
binary scalar operation or ReLU costs one gate. ReLU ignores its second
operand. Registers start at zero. Real division uses Lean's total convention.

Every real square gain occurs with strictly positive prior and noise
covariances, and identity innovation covariance. A gain with algebraically
independent entries needs at least half as many gates as entries. Such gains
exist in every dimension. A direct circuit uses at most twice as many
gates as entries; diagonal gains need only one multiplication per coordinate.
These are online bounds for exact estimation, after the gain is known.
-/

namespace OMA.S_mo_425432

open MeasureTheory ProbabilityTheory
open scoped Matrix

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

inductive Wire (n : ℕ)
  | input (i : Fin n)
  | reg (i : ℕ)
  | lit (c : ℝ)

inductive Op
  | add | sub | mul | div | relu

structure Gate (n : ℕ) where
  dest : ℕ
  op : Op
  lhs : Wire n
  rhs : Wire n

variable {n : ℕ}

def readWire (x : Vec n) (r : ℕ → ℝ) : Wire n → ℝ
  | .input i => x i
  | .reg i => r i
  | .lit c => c

noncomputable def operate : Op → ℝ → ℝ → ℝ
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .relu, a, _ => max 0 a

noncomputable def run (x : Vec n) : List (Gate n) → (ℕ → ℝ) → (ℕ → ℝ)
  | [], r => r
  | g :: gs, r => run x gs (Function.update r g.dest
      (operate g.op (readWire x r g.lhs) (readWire x r g.rhs)))

def computes (C : List (Gate n)) (out : Fin n → Wire n) (M : Mat n) : Prop :=
  ∀ (x : Vec n) (i : Fin n), readWire x (run x C 0) (out i) = M.mulVec x i

def independentEntries (M : Mat n) : Prop :=
  AlgebraicIndependent ℚ (fun ij : Fin n × Fin n => M ij.1 ij.2)

noncomputable def gain (P H R : Mat n) : Mat n := P * Hᵀ * (H * P * Hᵀ + R)⁻¹

def gaussianCov (S : Mat n) : Prop :=
  ∀ i j : Fin n, cov[fun x : Point n => x i, fun x : Point n => x j;
    multivariateGaussian 0 S] = S i j

theorem main : ∀ n : ℕ,
    (∀ M : Mat n, ∃ P H R : Mat n, P.PosDef ∧ R.PosDef ∧ gaussianCov P ∧ gaussianCov R ∧
      H * P * Hᵀ + R = 1 ∧ gain P H R = M) ∧
    (∀ (M : Mat n) (C : List (Gate n)) (out : Fin n → Wire n),
      independentEntries M → computes C out M → n * n ≤ 2 * C.length) ∧
    (∃ M : Mat n, independentEntries M) ∧
    (∀ M : Mat n, ∃ (C : List (Gate n)) (out : Fin n → Wire n),
      computes C out M ∧ C.length ≤ 2 * n * n) ∧
    (∀ v : Vec n, ∃ (C : List (Gate n)) (out : Fin n → Wire n),
      computes C out (Matrix.diagonal v) ∧ C.length ≤ n) := by
  sorry

end OMA.S_mo_425432
