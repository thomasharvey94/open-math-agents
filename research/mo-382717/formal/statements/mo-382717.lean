import Mathlib

/-!
# Certified finite-time response of the forced damped Duffing oscillator

Source: Andrew, [MathOverflow 382717](https://mathoverflow.net/questions/382717).

The source asks for an approximate displacement with given initial conditions and
nonzero drive, starting from polar slow equations. We give an exact nonsingular
rotating-frame formulation of the original forced equation. In the phase-lag
convention, the posted slow equations have an angle-dependent input term with no
continuous extension at zero amplitude for nonzero forcing. The corrected polar
signs correspond to a smooth Cartesian slow system. An a posteriori derivative
residual bound certifies the full-oscillator trajectory and peak response for any
candidate, including a trajectory produced by averaging. A restoring-slope bound
and the damping give the Euclidean growth-rate estimate in a weighted norm.
The claims concern finite intervals and permit the source's sinusoidal forcing as
well as other inputs.
-/

open Set

namespace OMA.S_mo_382717

def DuffingOn (ω γ β : ℝ) (force residual x v : ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, HasDerivAt x (v t) t ∧
    HasDerivAt v (force t - 2*γ*v t - ω^2*x t - β*(x t)^3 + residual t) t

noncomputable def displacement (Ω : ℝ) (X Y : ℝ → ℝ) (t : ℝ) : ℝ :=
  X t*Real.cos (Ω*t)+Y t*Real.sin (Ω*t)

noncomputable def velocity (Ω : ℝ) (X Y : ℝ → ℝ) (t : ℝ) : ℝ :=
  Ω*(-X t*Real.sin (Ω*t)+Y t*Real.cos (Ω*t))

noncomputable def rotateX (Ω : ℝ) (x v : ℝ → ℝ) (t : ℝ) : ℝ :=
  x t*Real.cos (Ω*t) - (v t / Ω)*Real.sin (Ω*t)

noncomputable def rotateY (Ω : ℝ) (x v : ℝ → ℝ) (t : ℝ) : ℝ :=
  x t*Real.sin (Ω*t) + (v t / Ω)*Real.cos (Ω*t)

def rotorForce (Ω ω γ β : ℝ) (f x v : ℝ) : ℝ :=
  f - 2*γ*v + (Ω^2-ω^2)*x - β*x^3

def RotorOn (Ω ω γ β : ℝ) (force X Y : ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T,
    let f := rotorForce Ω ω γ β (force t) (displacement Ω X Y t) (velocity Ω X Y t)
    HasDerivAt X (-(f/Ω)*Real.sin (Ω*t)) t ∧
    HasDerivAt Y ((f/Ω)*Real.cos (Ω*t)) t

noncomputable def lagX (a ψ : ℝ → ℝ) (t : ℝ) : ℝ := a t*Real.cos (ψ t)

noncomputable def lagY (a ψ : ℝ → ℝ) (t : ℝ) : ℝ := a t*Real.sin (ψ t)

noncomputable def postedY (γ δ κ h : ℝ) (p : ℝ × ℝ) : ℝ :=
  -γ*p.2+(δ+κ*(p.1^2+p.2^2))*p.1+h*(p.2^2-p.1^2)/(p.1^2+p.2^2)

def errorSquared (c : ℝ) (x v xApprox vApprox : ℝ → ℝ) (t : ℝ) : ℝ :=
  (c*(x t-xApprox t))^2+(v t-vApprox t)^2

noncomputable def growth (l t : ℝ) : ℝ :=
  if l = 0 then t else (Real.exp (l*t)-1)/l

noncomputable def logRate (γ b c : ℝ) : ℝ :=
  Real.sqrt (γ^2+(b/(2*c))^2)-γ

noncomputable def errorEnvelope (l residual initial t : ℝ) : ℝ :=
  Real.exp (l*t)*initial + residual*growth l t

noncomputable def mechanicalEnergy (ω β : ℝ) (x v : ℝ → ℝ) (t : ℝ) : ℝ :=
  (v t)^2+ω^2*(x t)^2+β*(x t)^4/2

theorem main :
    (∀ Ω ω γ β T : ℝ, Ω ≠ 0 → ∀ force x v : ℝ → ℝ,
      DuffingOn ω γ β force 0 x v T →
      RotorOn Ω ω γ β force (rotateX Ω x v) (rotateY Ω x v) T ∧
      (∀ t, displacement Ω (rotateX Ω x v) (rotateY Ω x v) t = x t ∧
        velocity Ω (rotateX Ω x v) (rotateY Ω x v) t = v t)) ∧
    (∀ Ω ω γ β T : ℝ, Ω ≠ 0 → ∀ force X Y : ℝ → ℝ,
      RotorOn Ω ω γ β force X Y T →
      DuffingOn ω γ β force 0 (displacement Ω X Y) (velocity Ω X Y) T) ∧
    (∀ γ δ κ h t : ℝ, ∀ a ψ : ℝ → ℝ, a t ≠ 0 →
      HasDerivAt a (-γ*a t+h*Real.sin (ψ t)) t →
      HasDerivAt ψ (δ+κ*(a t)^2-(h/a t)*Real.cos (ψ t)) t →
      HasDerivAt (lagY a ψ) (postedY γ δ κ h (lagX a ψ t, lagY a ψ t)) t) ∧
    (∀ γ δ κ h : ℝ, h ≠ 0 →
      ¬ ∃ g : ℝ × ℝ → ℝ, Continuous g ∧ ∀ p ≠ (0,0), g p = postedY γ δ κ h p) ∧
    (∀ γ δ κ h t : ℝ, ∀ a ψ : ℝ → ℝ, a t ≠ 0 →
      HasDerivAt a (-γ*a t+h*Real.sin (ψ t)) t →
      HasDerivAt ψ (δ-κ*(a t)^2+(h/a t)*Real.cos (ψ t)) t →
      HasDerivAt (lagX a ψ) (-γ*lagX a ψ t-(δ-κ*(a t)^2)*lagY a ψ t) t ∧
      HasDerivAt (lagY a ψ) (-γ*lagY a ψ t+(δ-κ*(a t)^2)*lagX a ψ t+h) t) ∧
    (∀ ω γ β c b ρ T : ℝ, 0 < c → 0 ≤ γ → 0 ≤ b → 0 ≤ ρ → 0 ≤ T →
      ∀ force residual x v u w : ℝ → ℝ,
      DuffingOn ω γ β force 0 x v T → DuffingOn ω γ β force residual u w T →
      (∀ t ∈ Icc 0 T, |residual t| ≤ ρ) →
      (∀ t ∈ Icc 0 T, |(ω^2+β*((x t)^2+x t*u t+(u t)^2))-c^2| ≤ b) →
      let l := logRate γ b c
      let E := errorSquared c x v u w
      (∀ t ∈ Icc 0 T, Real.sqrt (E t) ≤ errorEnvelope l ρ (Real.sqrt (E 0)) t) ∧
      (∀ t ∈ Icc 0 T, abs (|x t| - |u t|) ≤ errorEnvelope l ρ (Real.sqrt (E 0)) T/c)) ∧
    (∀ ω β A x y : ℝ, 0 ≤ β → 0 ≤ A → |x| ≤ A → |y| ≤ A →
      |(ω^2+β*(x^2+x*y+y^2))-(ω^2+3*β*A^2/2)| ≤ 3*β*A^2/2) ∧
    (∀ ω γ β F T : ℝ, 0 < ω → 0 < γ → 0 ≤ β → 0 ≤ F → 0 ≤ T →
      ∀ force x v : ℝ → ℝ, DuffingOn ω γ β force 0 x v T →
      (∀ t ∈ Icc 0 T, |force t| ≤ F) →
      ∀ t ∈ Icc 0 T, ω^2*(x t)^2 ≤ mechanicalEnergy ω β x v 0 + F^2/(4*γ)*t) := by
  sorry

end OMA.S_mo_382717
