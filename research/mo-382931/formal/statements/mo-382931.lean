import Mathlib

/-!
# Smoothly connecting PDEs with finite differences

Source: https://mathoverflow.net/questions/382931
Credit: @thomasharvey94

The forcing is the positive part of the signed distance to the vertical
interface. The trace equations are obtained by differentiating
`L u + (x - 1)^+ = 0` on the two open sides and subtracting one-sided
traces. We give the precise local trace and discrete stability statements.
-/

namespace OMA.S_mo_382931

noncomputable section

open Finset

/-- Partial derivative jumps, indexed by the normal and tangential orders. -/
abbrev Jumps := ℕ → ℕ → ℝ

/-- Coefficients of the nondivergence operator
`a Dxx + 2 b Dxy + c Dyy + d Dx + e Dy + f`. The coefficient arrays
used below give the coefficient values and their first two x derivatives. -/
structure Coefficients where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ

def traceOp (C : Coefficients) (z : Jumps) (j : ℕ) : ℝ :=
  C.a * z (j + 2) 0 + 2 * C.b * z (j + 1) 1 + C.c * z j 2 +
    C.d * z (j + 1) 0 + C.e * z j 1 + C.f * z j 0

/-- The fixed nine-point operator, in negative elliptic sign convention.
Boundary rows can have diagonal 1 and no neighbor weights. -/
def applyRow {ι : Type*} [Fintype ι] (d : ι → ℝ) (w : ι → ι → ℝ)
    (u : ι → ℝ) (i : ι) : ℝ :=
  d i * u i - ∑ j, w i j * u j

def hingePower (p : ℕ) (t : ℝ) : ℝ := max t 0 ^ p

def lift (j3 j4 t : ℝ) : ℝ :=
  j3 * hingePower 3 t / 6 + j4 * hingePower 4 t / 24

def secondDifference (h : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  (u (t + h) - 2 * u t + u (t - h)) / h ^ 2

/-- Jump formulas, exact hinge correction at an aligned stencil, and a
residual certificate for finite difference systems with a positive
discrete barrier. The trace hypotheses encode matching of the indicated
lower-order derivatives and the two one-sided PDE balances; they do not
assert global elliptic regularity or monotonicity of arbitrary stencils. -/
theorem main :
    (∀ (C Cx Cxx : Coefficients) (z : Jumps), 0 < C.a →
      (∀ j, z 0 j = 0) → (∀ j, z 1 j = 0) →
      z 2 1 = 0 → z 2 2 = 0 →
      traceOp C z 0 = 0 →
      traceOp C z 1 + traceOp Cx z 0 = -1 →
      traceOp C z 2 + 2 * traceOp Cx z 1 + traceOp Cxx z 0 = 0 →
      z 2 0 = 0 ∧ z 3 0 = -1 / C.a ∧
        z 4 0 = -((2 * Cx.a + C.d) * z 3 0 + 2 * C.b * z 3 1) / C.a) ∧
    (∀ j3 j4 h : ℝ, 0 < h →
      secondDifference h (lift j3 j4) 0 = j3 * h / 6 + j4 * h ^ 2 / 24) ∧
    (∀ {ι : Type} [Fintype ι] (d b u : ι → ℝ) (w : ι → ι → ℝ) (ε : ℝ),
      (∀ i j, 0 ≤ w i j) → (∀ i, 0 < b i) → (∀ i, 0 < applyRow d w b i) →
      (∀ i, |applyRow d w u i| ≤ ε * applyRow d w b i) →
      ∀ i, |u i| ≤ ε * b i) := by
  sorry

end

end OMA.S_mo_382931
