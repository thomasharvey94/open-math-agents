import Mathlib

/-!
# Kálmán filtering with delayed observations

Source: https://mathoverflow.net/questions/180443
Credit: @thomasharvey94

The clock k starts at the latest observed sample. The data y comprise the observations
through that sample, and H is precisely the sigma algebra they generate. In the state
equation b is the known control contribution Bu. From the usual filtered posterior
at k=0, propagate its mean and covariance N steps without a measurement update.
Scalar probes q,r give every covariance entry by choosing coordinate vectors.
Independent centered Gaussian process noise satisfies the noise assumptions.
-/

namespace OMA.S_mo_180443

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

abbrev Vec (d : ℕ) := Fin d → ℝ

def probe {Ω : Type*} {d : ℕ} (x : Ω → Vec d) (q : Vec d) : Ω → ℝ :=
  fun ω => q ⬝ᵥ x ω

noncomputable def residual {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H : MeasurableSpace Ω) (s : Ω → ℝ) : Ω → ℝ :=
  s - μ[s | H]

noncomputable def meanForecast {Ω : Type*} {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b : ℕ → Vec d) (initial : Vec d → Ω → ℝ) : ℕ → Vec d → Ω → ℝ
  | 0, q => initial q
  | k+1, q => fun ω => meanForecast A b initial k (q ᵥ* A) ω + q ⬝ᵥ b k

noncomputable def covForecast {Ω : Type*} {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (Q : ℕ → Vec d → Vec d → ℝ) (initial : Vec d → Vec d → Ω → ℝ) :
    ℕ → Vec d → Vec d → Ω → ℝ
  | 0, q, r => initial q r
  | k+1, q, r => fun ω => covForecast A Q initial k (q ᵥ* A) (r ᵥ* A) ω + Q k q r

theorem main :
  ∀ {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d p t : ℕ} (y : Ω → Fin (t+1) → Vec p)
    (A : Matrix (Fin d) (Fin d) ℝ) (b : ℕ → Vec d) (x w : ℕ → Ω → Vec d)
    (F J : ℕ → MeasurableSpace Ω)
    (hF : ∀ k, F k ≤ m) (hJ : ∀ k, J k ≤ m)
    (hobs : ∀ k, MeasurableSpace.comap y inferInstance ≤ F k)
    (hind : ∀ k, Indep (J k) (F k) μ)
    (hx : ∀ k q, StronglyMeasurable[F k] (probe (x k) q))
    (hw : ∀ k q, StronglyMeasurable[J k] (probe (w k) q))
    (hx2 : ∀ k q, MemLp (probe (x k) q) 2 μ)
    (hw2 : ∀ k q, MemLp (probe (w k) q) 2 μ)
    (hcenter : ∀ k q, (∫ ω, probe (w k) q ω ∂μ) = 0)
    (hstep : ∀ k, ∀ᵐ ω ∂μ, x (k+1) ω = A *ᵥ x k ω + b k + w k ω),
    let H := MeasurableSpace.comap y inferInstance
    let M := fun q => μ[probe (x 0) q | H]
    let P := fun q r => μ[@residual Ω m μ H (probe (x 0) q) * @residual Ω m μ H (probe (x 0) r) | H]
    let Q := fun k q r => ∫ ω, probe (w k) q ω * probe (w k) r ω ∂μ
    ∀ N q r,
      (μ[probe (x N) q | H] =ᵐ[μ] meanForecast A b M N q) ∧
      (μ[@residual Ω m μ H (probe (x N) q) * @residual Ω m μ H (probe (x N) r) | H]
        =ᵐ[μ] covForecast A Q P N q r) := by
  sorry

end OMA.S_mo_180443
