import Mathlib

/-!
# Milstein correction for a spatially colored square-root noise

Source: https://mathoverflow.net/questions/448123
Credit: @thomasharvey94

After spatial discretization let B multiply independent Brownian drivers. In
the proposed cellwise approximation the kth diffusion column at cell i is
Bᵢₖ √ρᵢ. Each cell's derivative uses only its own state, so b below is its
row of B. The commutative Milstein rule and the Itô-to-Stratonovich drift
conversion are expressed via actual derivatives, evaluated at positive cell
density. The exact one-step probability test concerns frozen drift and this
cellwise approximation. The last two clauses treat the different model in
which random fluxes live on faces and enter cells through a divergence D.

Standard rules: Kloeden and Platen, Numerical Solution of Stochastic
Differential Equations (1992), chapter 10, doi:10.1007/978-3-662-12616-5.
Finite-volume context: Donev et al. (2010), arXiv:0906.2425.
-/

namespace OMA.S_mo_448123
open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable def direction (x p q : ℝ) : ℝ :=
  deriv (fun t : ℝ => q * Real.sqrt (x + t * (p * Real.sqrt x))) 0

noncomputable def rate {n : ℕ} (b : Fin n → ℝ) : ℝ := ∑ j, b j^2

noncomputable def drive {n : ℕ} (b dw : Fin n → ℝ) : ℝ := ∑ j, b j * dw j

noncomputable def correction {n : ℕ} (x h : ℝ) (b dw : Fin n → ℝ) : ℝ :=
  (∑ j, ∑ k, direction x (b j) (b k) *
    (dw j*dw k - if j=k then h else 0)) / 2

noncomputable def stratonovichDrift {n : ℕ} (x a : ℝ) (b : Fin n → ℝ) : ℝ :=
  a - (∑ j, direction x (b j) (b j)) / 2

noncomputable def fullStep (x a h q r : ℝ) : ℝ :=
  x+h*a+Real.sqrt x*r+(r^2-h*q)/4

noncomputable def flux {n m : ℕ} (D : Matrix (Fin n) (Fin m) ℝ)
    (v z : Fin m → ℝ) (i : Fin n) : ℝ := ∑ e, D i e * Real.sqrt (v e) * z e

theorem main :
    (∀ x p q : ℝ, 0 < x → direction x p q = p*q/2 ∧ direction x p q = direction x q p) ∧
    (∀ {n : ℕ} (b dw : Fin n → ℝ) (x h a : ℝ), 0 < x →
      correction x h b dw = ((drive b dw)^2-h*rate b)/4 ∧
      stratonovichDrift x a b = a-rate b/4 ∧
      x+h*a+Real.sqrt x*drive b dw+correction x h b dw =
        (Real.sqrt x+drive b dw/2)^2+h*(a-rate b/4)) ∧
    (∀ {n : ℕ} (b : Fin n → ℝ) (h : ℝ), 0 < h →
      (stdGaussian (EuclideanSpace ℝ (Fin n))).map
        (fun z => drive b (fun j => Real.sqrt h*z j)) =
        gaussianReal 0 (h*rate b).toNNReal) ∧
    (∀ (h q : ℝ), 0 ≤ h → 0 ≤ q →
      (∫ r, (r^2-h*q)/4 ∂gaussianReal 0 (h*q).toNNReal) = 0 ∧
      (∫ r, (r^2-h)/2 ∂gaussianReal 0 (h*q).toNNReal) = h*(q-1)/2) ∧
    (∀ (x a h q : ℝ), 0 < x → 0 < h → 0 < q →
      (0 < gaussianReal 0 (h*q).toNNReal {r | fullStep x a h q r < 0} ↔ a < q/4)) ∧
    (∀ {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (ρ : Fin n → ℝ),
      (∀ i j, K i j = K j i) →
      ((∀ i j, ρ i*K i j = ρ j*K j i) ↔ ∀ i j, K i j ≠ 0 → ρ i = ρ j)) ∧
    ∀ {n m : ℕ} (D : Matrix (Fin n) (Fin m) ℝ) (v : Fin m → ℝ),
      (∀ e, 0 ≤ v e) → (∀ e, ∑ i, D i e = 0) →
      (∀ z, ∑ i, flux D v z i = 0) ∧
      ∀ u w : Fin n → ℝ,
        (∑ e, (∑ i, u i*D i e*Real.sqrt (v e))*(∑ i, w i*D i e*Real.sqrt (v e))) =
          ∑ e, v e*(∑ i, u i*D i e)*(∑ i, w i*D i e) := by
  sorry

end OMA.S_mo_448123
