import Mathlib

/-!
# Sparse preconditioning for the shifted factored graph Laplacian

Source: Jeff, [MathOverflow 143288](https://mathoverflow.net/questions/143288), September 2013.

A spectral comparison between Laplacians survives the addition of the same
nonnegative multiple of the identity. The shift preserves the Fiedler Rayleigh
minimizers and supplies an inner-solve residual bound. For the source's factorization
we additionally consider entrywise nonnegative factors with symmetric middle factor.
In that case a sparse graph on the original and auxiliary vertices supplies an
energy-minimizing preconditioner with generalized condition number at most three.
The factor positivity is a separate hypothesis on the factor-specific construction.
-/

open scoped BigOperators Matrix

namespace OMA.S_mo_143288

variable {n m : ℕ}

def normSq (x : Fin n → ℝ) : ℝ := ∑ i, (x i)^2

def quad (L : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ := x ⬝ᵥ (L *ᵥ x)

def shift (L : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) : Matrix (Fin n) (Fin n) ℝ := L + c • 1

def FiedlerMin (L : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Prop :=
  (∑ i, x i) = 0 ∧ normSq x = 1 ∧
    ∀ y : Fin n → ℝ, (∑ i, y i) = 0 → normSq y = 1 → quad L x ≤ quad L y

def adjacency (S : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := S * (B * Sᵀ)

def laplace (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => ∑ j, W i j) - W

noncomputable def edgeEnergy (W : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i, ∑ j, W i j * (x i-x j)^2) / 2

def mass (S : Matrix (Fin n) (Fin m) ℝ) (a : Fin m) : ℝ := ∑ i, S i a

def degree (S : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin m) (Fin m) ℝ) (a : Fin m) : ℝ :=
  ∑ b, B a b * mass S b

noncomputable def mean (S : Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) (a : Fin m) : ℝ :=
  (∑ i, S i a*x i) / mass S a

def varianceAt (S : Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ) (a : Fin m) (y : ℝ) : ℝ :=
  ∑ i, S i a*(x i-y)^2

noncomputable def liftEnergy (S : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) : ℝ :=
  (∑ a, degree S B a * varianceAt S x a (y a)) +
    (∑ a, ∑ b, B a b*mass S a*mass S b*(y a-y b)^2)/2

noncomputable def exampleB : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

theorem main :
    (∀ {n : ℕ} (L P : Matrix (Fin n) (Fin n) ℝ) (α β c : ℝ),
      0 ≤ c → (∀ x, 0 ≤ quad L x) →
      (∀ x, α * quad L x ≤ quad P x ∧ quad P x ≤ β * quad L x) →
      ∀ x, min α 1 * quad (shift L c) x ≤ quad (shift P c) x ∧
        quad (shift P c) x ≤ max β 1 * quad (shift L c) x) ∧
    (∀ {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (x : Fin n → ℝ),
      FiedlerMin (shift L c) x ↔ FiedlerMin L x) ∧
    (∀ {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (lam c : ℝ) (x : Fin n → ℝ),
      0 ≤ lam → 0 < c → L *ᵥ x = lam • x →
      shift L c *ᵥ ((lam+c)⁻¹ • x) = x) ∧
    (∀ {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (c : ℝ),
      0 < c → (∀ x, 0 ≤ quad L x) → ∀ rhs exactSol approxSol : Fin n → ℝ,
      shift L c *ᵥ exactSol = rhs →
      Real.sqrt (normSq (exactSol-approxSol)) ≤
        Real.sqrt (normSq (rhs-shift L c *ᵥ approxSol))/c) ∧
    (∀ {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, 0 ≤ W i j) → (∀ i j, W i j = W j i) →
      ∀ d : ℝ, (∀ i, (∑ j, W i j) ≤ d) → ∀ x,
        quad (laplace W) x = edgeEnergy W x ∧ quad (laplace W) x ≤ 2*d*normSq x) ∧
    (∀ {n m : ℕ} (S : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin m) (Fin m) ℝ),
      (∀ i a, 0 ≤ S i a) → (∀ a b, 0 ≤ B a b) → (∀ a b, B a b = B b a) →
      ∀ x : Fin n → ℝ,
      let E := quad (laplace (adjacency S B)) x
      liftEnergy S B x (mean S x) = E ∧ (∀ y, E ≤ 3*liftEnergy S B x y) ∧
      (∃ y, (∀ z, liftEnergy S B x y ≤ liftEnergy S B x z) ∧
        ∀ c, 0 ≤ c →
          (E+c*normSq x)/3 ≤ liftEnergy S B x y+c*normSq x ∧
          liftEnergy S B x y+c*normSq x ≤ E+c*normSq x) ∧
      ((∀ a b, a ≠ b → B a b = 0) → ∀ y,
        liftEnergy S B x (mean S x) ≤ liftEnergy S B x y)) ∧
    ((quad (laplace (adjacency (1 : Matrix (Fin 2) (Fin 2) ℝ) exampleB)) ![1, -1] = 4) ∧
      (liftEnergy (1 : Matrix (Fin 2) (Fin 2) ℝ) exampleB ![1, -1] ![1/3, -1/3] = 4/3)) := by
  sorry

end OMA.S_mo_143288
