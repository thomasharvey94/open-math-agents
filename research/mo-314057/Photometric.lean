import Mathlib

namespace Photometric

noncomputable def image (s p q A B C x y : ℝ) := s+p*x+q*y+(A*x^2+2*B*x*y+C*y^2)/2
def gx (p A B x y : ℝ) := p+A*x+B*y
def gy (q B C x y : ℝ) := q+B*x+C*y

theorem symmetric_difference (s p q A B C x y h : ℝ) :
    image s p q A B C (x+h) y - image s p q A B C (x-h) y = 2*h*gx p A B x y ∧
    image s p q A B C x (y+h) - image s p q A B C x (y-h) = 2*h*gy q B C x y := by
  constructor <;> dsimp [image, gx, gy] <;> ring

theorem displaced (s p q A B C x y u v : ℝ) :
    image s p q A B C x y - image s p q A B C (x-u) (y-v) =
    gx p A B x y*u + gy q B C x y*v - (A*u^2+2*B*u*v+C*v^2)/2 := by
  dsimp [image, gx, gy]
  ring

/-- Includes rounding of both observed brightness values and spatial gradients. -/
theorem measurement_bound (s p q A B C x y u v e₀ e₁ ex ey η δ K r : ℝ)
    (he₀ : |e₀| ≤ η) (he₁ : |e₁| ≤ η) (hδ : 0 ≤ δ) (hr : 0 ≤ r)
    (hgrad : ex^2+ey^2 ≤ δ^2) (hmove : u^2+v^2 ≤ r^2)
    (hcurv : |A*u^2+2*B*u*v+C*v^2| ≤ K*r^2) :
    |(image s p q A B C x y + e₀ - (image s p q A B C (x-u) (y-v) + e₁)) -
       ((gx p A B x y+ex)*u + (gy q B C x y+ey)*v)| ≤ 2*η + δ*r + K*r^2/2 := by
  have herr : |ex*u+ey*v| ≤ δ*r := by
    have h := mul_le_mul hgrad hmove (by positivity) (sq_nonneg δ)
    have hp : (ex*u+ey*v)^2 ≤ (δ*r)^2 := by nlinarith only [h, sq_nonneg (ex*v-ey*u)]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hp (mul_nonneg hδ hr))
  have hdiff : |e₀-e₁| ≤ 2*η := by
    calc
      _ ≤ |e₀| + |e₁| := abs_sub _ _
      _ ≤ _ := by linarith
  have hquad : |(A*u^2+2*B*u*v+C*v^2)/2| ≤ K*r^2/2 := by
    simpa [abs_div] using (div_le_div_of_nonneg_right hcurv (by norm_num : (0:ℝ) ≤ 2))
  have heq : (image s p q A B C x y + e₀ - (image s p q A B C (x-u) (y-v) + e₁)) -
       ((gx p A B x y+ex)*u + (gy q B C x y+ey)*v) =
       (e₀-e₁) - (ex*u+ey*v) - (A*u^2+2*B*u*v+C*v^2)/2 := by
    linear_combination displaced s p q A B C x y u v
  rw [heq]
  calc
    _ ≤ |(e₀-e₁)-(ex*u+ey*v)| + |(A*u^2+2*B*u*v+C*v^2)/2| := abs_sub _ _
    _ ≤ (|e₀-e₁|+|ex*u+ey*v|) + |(A*u^2+2*B*u*v+C*v^2)/2| :=
      add_le_add_left (abs_sub _ _) _
    _ ≤ _ := by linarith

end Photometric
