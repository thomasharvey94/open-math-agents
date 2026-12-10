import Mathlib

/-!
# Modal plate and plug-flow coupling

Source: https://mathoverflow.net/questions/365922
Credit: @thomasharvey94

A cosine surface mode has a harmonic lift with insulated bottom and sides.
Its normal flux and the coolant response can both be evaluated explicitly.
The signs in the wall law give different physical flux directions even
when integration yields the same outlet temperature.
-/

open Set MeasureTheory

namespace OMA.S_mo_365922

noncomputable def wallMode (q h x y : ℝ) : ℝ :=
  Real.cos (q*x) * Real.cosh (q*y) / Real.cosh (q*h)

noncomputable def coolantMode (α q x : ℝ) : ℝ :=
  α / (α^2+q^2) *
    (α * (Real.cos (q*x)-Real.exp (-α*x)) + q*Real.sin (q*x))

noncomputable def normalMultiplier (q h : ℝ) : ℝ :=
  q * Real.sinh (q*h) / Real.cosh (q*h)

noncomputable def fluxPrimitive (q h x : ℝ) : ℝ :=
  Real.sinh (q*h) / Real.cosh (q*h) * Real.sin (q*x)

theorem main :
    (∀ (q h x y : ℝ),
      deriv (fun X => deriv (fun X' => wallMode q h X' y) X) x +
        deriv (fun Y => deriv (wallMode q h x) Y) y = 0) ∧
    (∀ (L h : ℝ) (m : ℕ), 0 < L →
      let q := (m : ℝ)*Real.pi/L
      (∀ x, wallMode q h x h = Real.cos (q*x)) ∧
      (∀ x, deriv (wallMode q h x) 0 = 0) ∧
      (∀ y, deriv (fun x => wallMode q h x y) 0 = 0 ∧
        deriv (fun x => wallMode q h x y) L = 0) ∧
      (∀ x, deriv (wallMode q h x) h = normalMultiplier q h * Real.cos (q*x))) ∧
    (∀ q h : ℝ, fluxPrimitive q h 0 = 0 ∧ ∀ x,
      HasDerivAt (fluxPrimitive q h) (normalMultiplier q h * Real.cos (q*x)) x) ∧
    (∀ (α q : ℝ), 0 < α →
      coolantMode α q 0 = 0 ∧
      ∀ x, HasDerivAt (coolantMode α q) (α*(Real.cos (q*x)-coolantMode α q x)) x) ∧
    (∀ (α L g h : ℝ) (t U F : ℝ → ℝ), 0 ≤ L → h ≠ 0 →
      (∀ x ∈ Icc 0 L, HasDerivAt t (α*(U x-t x)) x) →
      IntervalIntegrable (fun x => U x-t x) volume 0 L →
      (∀ x ∈ Icc 0 L, F x = h*(U x-t x)) →
      (∫ x in (0 : ℝ)..L, F x) = g*L →
      t L-t 0 = α*g*L/h) ∧
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (A B : E →L[ℝ] E) (d η : ℝ),
      η < d → (∀ x, d*‖x‖ ≤ ‖A x‖) → (∀ x, ‖B x‖ ≤ η*‖x‖) →
      ∀ (u v f : E), A u+B u = f →
        ‖u-v‖ ≤ ‖A v+B v-f‖/(d-η)) := by
  sorry

end OMA.S_mo_365922
