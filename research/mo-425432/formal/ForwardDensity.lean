import Kalman
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Completing the Gaussian square links the forward observation model and the regression experiment. -/

namespace KalmanDensity

open OMA.S_mo_425432
open scoped Matrix

variable {n : ℕ}

private def form (A : Mat n) (u v : Vec n) : ℝ := dotProduct u (A.mulVec v)

private theorem form_left (A B : Mat n) (u v : Vec n) :
    form A (B.mulVec u) v = form (Bᵀ * A) u v := by
  simp only [form, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec]

private theorem form_right (A B : Mat n) (u v : Vec n) :
    form A u (B.mulVec v) = form (A * B) u v := by simp [form, Matrix.mulVec_mulVec]

private theorem form_add (A B : Mat n) (u v : Vec n) :
    form (A+B) u v = form A u v + form B u v := by simp [form, Matrix.add_mulVec, dotProduct_add]

private theorem form_sub_left (A : Mat n) (u v z : Vec n) :
    form A (u-v) z = form A u z - form A v z := by simp [form, sub_dotProduct]

private theorem form_sub_right (A : Mat n) (z u v : Vec n) :
    form A z (u-v) = form A z u - form A z v := by simp [form, Matrix.mulVec_sub, dotProduct_sub]

/-- The Gaussian normalization determinant and the Mahalanobis exponent both factor.
    Thus the explicit forward prior times likelihood has the same density as a
    standard observation and a conditionally standard error translated by M y. -/
theorem forward_factorization (M : Mat n) :
    let P : Mat n := 1 + M * Mᵀ
    let S : Mat n := 1 + Mᵀ * M
    let R := S⁻¹
    let H := R * Mᵀ
    P.PosDef ∧ R.PosDef ∧ P.det * R.det = 1 ∧
      ∀ x y : Vec n,
        dotProduct x (P⁻¹.mulVec x) +
          dotProduct (y - H.mulVec x) (R⁻¹.mulVec (y - H.mulVec x)) =
          dotProduct (x - M.mulVec y) (x - M.mulVec y) + dotProduct y y := by
  dsimp only
  let P : Mat n := 1 + M * Mᵀ
  let S : Mat n := 1 + Mᵀ * M
  let R : Mat n := S⁻¹
  let H : Mat n := R * Mᵀ
  have hP : P.PosDef := Matrix.PosDef.one.add_posSemidef (by simpa using Matrix.posSemidef_self_mul_conjTranspose M)
  have hS : S.PosDef := Matrix.PosDef.one.add_posSemidef (by simpa using Matrix.posSemidef_conjTranspose_mul_self M)
  let := hP.isUnit.invertible
  let := hS.isUnit.invertible
  refine ⟨hP, hS.inv, ?_, ?_⟩
  · change P.det * R.det = 1
    rw [show P.det = S.det from Matrix.det_one_add_mul_comm M Mᵀ, ← Matrix.det_mul]
    simp [R, Matrix.mul_inv_of_invertible]
  · intro x y
    have hcomm : Mᵀ * P = S * Mᵀ := by simp [P, S, mul_add, add_mul, mul_assoc]
    have hHP : H * P = Mᵀ := by
      rw [show H = S⁻¹ * Mᵀ from rfl, mul_assoc, hcomm, ← mul_assoc, Matrix.inv_mul_of_invertible, one_mul]
    have hd : P⁻¹ + M * H = 1 := by
      calc
        _ = ((P⁻¹ + M * H) * P) * P⁻¹ := by rw [mul_assoc, Matrix.mul_inv_of_invertible, mul_one]
        _ = 1 := by rw [add_mul, Matrix.inv_mul_of_invertible, mul_assoc, hHP,
          show 1 + M * Mᵀ = P from rfl, Matrix.mul_inv_of_invertible]
    have hSH : S * H = Mᵀ := by
      rw [show H = S⁻¹ * Mᵀ from rfl, ← mul_assoc, Matrix.mul_inv_of_invertible, one_mul]
    have htS : Sᵀ = S := by simpa using hS.isHermitian.eq
    have hHS : Hᵀ * S = M := by simpa [Matrix.transpose_mul, htS] using congrArg Matrix.transpose hSH
    have hHM : Hᵀ * Mᵀ = M * H := by rw [← hSH, ← mul_assoc, hHS]
    change form P⁻¹ x x + form R⁻¹ (y-H.mulVec x) (y-H.mulVec x) =
      dotProduct (x-M.mulVec y) (x-M.mulVec y) + dotProduct y y
    have hI (a b : Vec n) : dotProduct a b = form (1 : Mat n) a b := by simp [form]
    rw [hI (x-M.mulVec y) (x-M.mulVec y), hI y y]
    rw [show R⁻¹ = S from Matrix.inv_inv_of_invertible S]
    simp only [form_sub_left, form_sub_right, form_left, form_right, one_mul, mul_one, hSH, hHS, hHM]
    have h₁ := form_add P⁻¹ (M * H) x x
    rw [hd] at h₁
    have h₂ := form_add (1 : Mat n) (Mᵀ * M) y y
    change form S y y = _ at h₂
    linarith

end KalmanDensity

#print axioms KalmanDensity.forward_factorization
