import Mathlib

/-!
# Two high-precision slope brackets for a Painlevé-type boundary-value problem

Source: https://mathoverflow.net/questions/259630
Credit: @thomasharvey94

Holmes and Spence posed the half-line boundary-value problem. Hastings and
Troy subsequently established the two branches. The target here certifies
explicit narrow intervals for the two initial slopes.
-/

open Set Filter
open scoped Topology

namespace OMA.S_mo_259630

def IsPainleveSolution (slope : ℝ) (y v : ℝ → ℝ) : Prop :=
  y 0 = 0 ∧ v 0 = slope ∧
    (∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt y (v x) (Ici 0) x ∧
      HasDerivWithinAt v ((y x)^2-x) (Ici 0) x) ∧
    Tendsto (fun x => y x / Real.sqrt x) atTop (𝓝 1)

theorem main :
    (∃ slope y v,
      9243754874375651183814172893 / (10 : ℝ)^28 < slope ∧
      slope < 9243754874375651183814172903 / (10 : ℝ)^28 ∧
      IsPainleveSolution slope y v) ∧
    (∃ slope y v,
      -37919905994578783505593865671 / (10 : ℝ)^28 < slope ∧
      slope < -37919905994578783505593865661 / (10 : ℝ)^28 ∧
      IsPainleveSolution slope y v) := by
  sorry

end OMA.S_mo_259630
