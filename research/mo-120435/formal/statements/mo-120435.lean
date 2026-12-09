import Mathlib

/-!
# Heat transport bounds in a slender closed pipe

Source: wes, [MathOverflow 120435](https://mathoverflow.net/questions/120435), 31 January 2013.

The source gives the ratio of diameter to height, an unsigned temperature difference, and a
diameter-based Grashof number. An effective heat transfer coefficient depends on the thermal
and mechanical boundary conditions. We treat the sealed Boussinesq enclosure with insulated
sidewall, fixed fluid temperatures on the ends, no-slip velocity and positive expansion
coefficient. Both heating orientations use the magnitude of the Rayleigh number and the signed
conductive gradient. The abstract energy balances and Poincaré/correlation bounds are explicit
hypotheses. We derive the balances from the coordinate equations for a finite Galerkin model.
Hot-top perturbations decay exponentially, and hot-bottom perturbations do so under a
sufficient correlation-based stability condition. Steady Nusselt number is one in either
regime, with a finite-time estimate for deviations. We also solve the signed conductive
end-contact model. Identical pairs of reservoir temperatures and fluid geometry can give different
effective coefficients according to the contacts. The diameter/height conversion checks that
the conservative aspect-ratio test does not settle the hot-bottom source example.
-/

open scoped BigOperators Matrix

namespace OMA.S_mo_120435

inductive Heating
  | top
  | bottom

def Heating.sign : Heating → ℝ
  | .top => -1
  | .bottom => 1

noncomputable def margin (side : Heating) (ra corr : ℝ) : ℝ :=
  match side with
  | .top => 1
  | .bottom => 1 - Real.sqrt (ra * corr)

def stable (side : Heating) (ra corr : ℝ) : Prop :=
  match side with
  | .top => True
  | .bottom => ra * corr < 1

structure EnergyBalance (side : Heating) (pr ra lu lt corr : ℝ) where
  kinetic : ℝ → ℝ
  thermal : ℝ → ℝ
  kineticLoss : ℝ → ℝ
  thermalLoss : ℝ → ℝ
  transport : ℝ → ℝ
  kinetic_nonneg : ∀ t, 0 ≤ t → 0 ≤ kinetic t
  thermal_nonneg : ∀ t, 0 ≤ t → 0 ≤ thermal t
  kinetic_coercive : ∀ t, 0 ≤ t → lu * kinetic t ≤ kineticLoss t
  thermal_coercive : ∀ t, 0 ≤ t → lt * thermal t ≤ thermalLoss t
  transport_loss_bound : ∀ t, 0 ≤ t → (transport t)^2 ≤ corr * (kineticLoss t * thermalLoss t)
  transport_energy_bound : ∀ t, 0 ≤ t → (transport t)^2 ≤ kinetic t * thermal t
  kinetic_balance : ∀ t, 0 ≤ t →
    HasDerivAt kinetic (2 * pr * (-kineticLoss t + ra * transport t)) t
  thermal_balance : ∀ t, 0 ≤ t →
    HasDerivAt thermal (2 * (-thermalLoss t + side.sign * transport t)) t

noncomputable def EnergyBalance.energy {side pr ra lu lt corr}
    (b : EnergyBalance side pr ra lu lt corr) (t : ℝ) : ℝ :=
  b.kinetic t / (2 * pr) + ra * b.thermal t / 2

def EnergyBalance.nu {side pr ra lu lt corr}
    (b : EnergyBalance side pr ra lu lt corr) (t : ℝ) : ℝ := 1 + side.sign * b.transport t

def normSquared {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, (x i)^2

def diffusion {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ := x ⬝ᵥ (A *ᵥ x)

def coupling {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ (B *ᵥ y)

def GalerkinEvolution {m n : ℕ} (side : Heating) (pr ra : ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (u fu : ℝ → Fin m → ℝ) (θ fθ : ℝ → Fin n → ℝ) : Prop :=
  (∀ t, u t ⬝ᵥ fu t = 0) ∧ (∀ t, θ t ⬝ᵥ fθ t = 0) ∧
  (∀ t i, HasDerivAt (fun s => u s i)
    (pr * (-(A *ᵥ u t) i + ra * (B *ᵥ θ t) i) + fu t i) t) ∧
  (∀ t j, HasDerivAt (fun s => θ s j)
    (-(D *ᵥ θ t) j + side.sign * (Bᵀ *ᵥ u t) j + fθ t j) t)

def ContactModel (height conductivity rBottom rTop resBottom resTop : ℝ)
    (fluidBottom fluidTop flux : ℝ) : Prop :=
  fluidBottom = resBottom - rBottom * flux ∧
  fluidTop = resTop + rTop * flux ∧
  flux = conductivity / height * (fluidBottom - fluidTop)

noncomputable def cylinderThreshold (aspect : ℝ) : ℝ := (Real.pi^2 * (1 + 1/aspect^2))^2

noncomputable def heightRayleigh (grDiameter pr aspect : ℝ) : ℝ := grDiameter * pr / aspect^3

theorem main :
    (∀ {m n : ℕ} (side : Heating) (pr ra : ℝ)
      (A : Matrix (Fin m) (Fin m) ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
      (B : Matrix (Fin m) (Fin n) ℝ) (u fu : ℝ → Fin m → ℝ) (θ fθ : ℝ → Fin n → ℝ),
      GalerkinEvolution side pr ra A D B u fu θ fθ → ∀ t,
        HasDerivAt (fun s => normSquared (u s))
          (2 * pr * (-diffusion A (u t) + ra * coupling B (u t) (θ t))) t ∧
        HasDerivAt (fun s => normSquared (θ s))
          (2 * (-diffusion D (θ t) + side.sign * coupling B (u t) (θ t))) t) ∧
    (∀ (side : Heating) (pr ra lu lt corr : ℝ) (b : EnergyBalance side pr ra lu lt corr),
      0 < pr → 0 < ra → 0 < lu → 0 < lt → 0 ≤ corr → stable side ra corr →
      let rate := 2 * margin side ra corr * min (pr * lu) lt
      0 < rate ∧
      (∀ t, 0 ≤ t → b.energy t ≤ b.energy 0 * Real.exp (-rate*t)) ∧
      (∀ t, 0 ≤ t → |b.nu t - 1| ≤ 2 * Real.sqrt (pr/ra) * b.energy 0 * Real.exp (-rate*t)) ∧
      (∀ t, 0 ≤ t → HasDerivAt b.kinetic 0 t → HasDerivAt b.thermal 0 t →
        b.kinetic t = 0 ∧ b.thermal t = 0 ∧ b.nu t = 1)) ∧
    (∀ height conductivity rBottom rTop resBottom resTop : ℝ,
      0 < height → 0 < conductivity → 0 ≤ rBottom → 0 ≤ rTop →
      ∃ fluidBottom fluidTop flux : ℝ,
        ContactModel height conductivity rBottom rTop resBottom resTop fluidBottom fluidTop flux ∧
        ∀ x y q, ContactModel height conductivity rBottom rTop resBottom resTop x y q →
          q = (resBottom-resTop)/(height/conductivity+rBottom+rTop)) ∧
    (∀ height conductivity resBottom resTop : ℝ,
      0 < height → 0 < conductivity → resBottom < resTop →
      ∃ fluidB₁ fluidT₁ flux₁ fluidB₂ fluidT₂ flux₂ : ℝ,
        ContactModel height conductivity 0 0 resBottom resTop fluidB₁ fluidT₁ flux₁ ∧
        ContactModel height conductivity (height/conductivity) 0 resBottom resTop fluidB₂ fluidT₂ flux₂ ∧
        flux₁/(resBottom-resTop) = conductivity/height ∧
        flux₂/(resBottom-resTop) = conductivity/(2*height) ∧
        flux₂/(resBottom-resTop) < flux₁/(resBottom-resTop)) ∧
    (∀ pr : ℝ, 1/100 ≤ pr → cylinderThreshold (7/100) < heightRayleigh 417200 pr (7/100)) := by
  sorry

end OMA.S_mo_120435
