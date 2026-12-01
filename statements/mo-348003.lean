import Mathlib

/-!
# Cumulants of the normalized algebraic generating function

Source: https://mathoverflow.net/questions/348003
Contributor: @thomasharvey94

The source requires the ordinary generating function F to have zero constant
coefficient. In its displayed formula this chooses the square root with value
−1 at zero. Equivalently, 1 + X + 8F is the square root with value +1.
With the usual square-root convention the literal printed expression instead
has constant coefficient −1/4. The theorem answers the zero-constant reading
and gives the coefficient asymptotics of the logarithm of the actual EGF.
-/

namespace OMA.S_mo_348003
open PowerSeries Filter
open scoped Topology
noncomputable section

def Normalized (F : PowerSeries ℝ) : Prop :=
  constantCoeff F = 0 ∧ (1 + X + 8*F)^2 = 1 - 14*X + X^2

def G (F : PowerSeries ℝ) (z : ℂ) : ℂ :=
  1 + ∑' n : ℕ, ((PowerSeries.coeff n F : ℝ) : ℂ) * z^n / (n.factorial : ℂ)

def cumulant (F : PowerSeries ℝ) (n : ℕ) : ℂ :=
  iteratedDeriv n (fun z => Complex.log (G F z)) 0

theorem main : (∃! F : PowerSeries ℝ, Normalized F) ∧
    ∀ F : PowerSeries ℝ, Normalized F → ∃ ρ R C : ℝ,
      0 < ρ ∧ ρ ≤ 1 ∧ ρ < R ∧ G F (ρ : ℂ) = 0 ∧
      (∀ z : ℂ, ‖z‖ ≤ ρ → G F z = 0 → z = (ρ : ℂ)) ∧
      (∀ n : ℕ, ‖cumulant F (n+1)/(n.factorial : ℂ) + (ρ : ℂ)⁻¹^(n+1)‖ ≤ C/R^n) ∧
      Tendsto (fun n : ℕ => cumulant F (n+1)/(n.factorial : ℂ) * (ρ : ℂ)^(n+1))
        atTop (𝓝 (-1 : ℂ)) := by
  sorry

end
end OMA.S_mo_348003
