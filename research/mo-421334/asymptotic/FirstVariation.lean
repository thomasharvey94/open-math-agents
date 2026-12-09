import Mathlib

/-! Algebraic first variation of the sampled sinc matrix. -/

namespace ProlateVariation

noncomputable section

open Real Matrix

def center (D i : ℝ) := i-(D-1)/2
def level (D : ℝ) := (D^2-1)/4
def weight (D i : ℝ) := i*(D-i)/2

theorem trial_cos (D i θ : ℝ) :
    weight D i * cos ((center D i-1)*θ) +
    (center D i^2-level D)*cos θ*cos (center D i*θ) +
    weight D (i+1)*cos ((center D i+1)*θ) =
    center D i*sin θ*sin (center D i*θ) := by
  rw [sub_mul,add_mul,one_mul,cos_sub,cos_add]
  unfold weight center level; ring

theorem trial_sin (D i θ : ℝ) :
    weight D i * sin ((center D i-1)*θ) +
    (center D i^2-level D)*cos θ*sin (center D i*θ) +
    weight D (i+1)*sin ((center D i+1)*θ) =
    -(center D i)*sin θ*cos (center D i*θ) := by
  rw [sub_mul,add_mul,one_mul,sin_sub,sin_add]
  unfold weight center level; ring

theorem cosine_trial_positive {t θ : ℝ} (hθ : 0 < θ) (hπ : θ < π) (ht : t ≠ 0)
    (hlo : -(π/2) < t*θ) (hhi : t*θ < π/2) : 0 < t * sin θ * sin (t*θ) := by
  have hs := sin_pos_of_pos_of_lt_pi hθ hπ
  rcases lt_or_gt_of_ne ht with hn|hp
  · have hsn : sin (t*θ) < 0 := by
      have hh := sin_pos_of_pos_of_lt_pi (show 0 < -(t*θ) by nlinarith [mul_neg_of_neg_of_pos hn hθ])
        (show -(t*θ)<π by linarith [pi_pos])
      simpa using hh
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hn hs) hsn
  · exact mul_pos (mul_pos hp hs) (sin_pos_of_pos_of_lt_pi (mul_pos hp hθ) (by linarith [pi_pos]))

theorem sine_trial_negative {t θ : ℝ} (hθ : 0 < θ) (hπ : θ < π) (ht : 0 < t)
    (hhi : t*θ < π/2) : -t * sin θ * cos (t*θ) < 0 := by
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos ht) (sin_pos_of_pos_of_lt_pi hθ hπ))
    (cos_pos_of_mem_Ioo ⟨by nlinarith [mul_pos ht hθ,pi_pos],hhi⟩)

variable {I : Type*} [Fintype I]

def cosine (t : I → ℝ) (θ : ℝ) (i : I) := cos (t i*θ)
def sine (t : I → ℝ) (θ : ℝ) (i : I) := sin (t i*θ)
def variation (t : I → ℝ) (θ : ℝ) : Matrix I I ℝ :=
  fun i j => π/6 * (t i-t j) * sin ((t i-t j)*θ)

theorem quadratic (t v : I → ℝ) (θ : ℝ) :
    dotProduct v ((variation t θ).mulVec v) =
      π/3 * (dotProduct v (cosine t θ) * dotProduct v (fun i => t i*sine t θ i) -
        dotProduct v (sine t θ) * dotProduct v (fun i => t i*cosine t θ i)) := by
  let C := fun i => v i*cosine t θ i
  let S := fun i => v i*sine t θ i
  let X := fun i => v i*(t i*sine t θ i)
  let Y := fun i => v i*(t i*cosine t θ i)
  have h (i j : I) : v i*(variation t θ i j * v j) =
      π/6 * ((X i*C j + C i*X j) - (Y i*S j + S i*Y j)) := by
    simp only [variation,sub_mul,sin_sub,X,C,Y,S,cosine,sine]; ring
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum,h]
  simp only [← Finset.mul_sum,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul]
  change π/6 * (((∑ i, X i)*(∑ i, C i)+(∑ i, C i)*(∑ i, X i)) -
    ((∑ i, Y i)*(∑ i, S i)+(∑ i, S i)*(∑ i, Y i))) = _
  dsimp only [C,S,X,Y]; ring

/-- Once the frequency-edge cosine and sine have been tested against the
Jacobi matrix, the sign of the variation follows from an exact identity. -/
theorem first_variation (t v : I → ℝ) (θ κ : ℝ) (K : Matrix I I ℝ)
    (hs : K.IsSymm) (hv : K.mulVec v = κ • v)
    (hc : K.mulVec (cosine t θ) = sin θ • (fun i => t i*sine t θ i))
    (hi : K.mulVec (sine t θ) = (-sin θ) • (fun i => t i*cosine t θ i)) :
    3 * sin θ * dotProduct v ((variation t θ).mulVec v) =
      π * κ * ((dotProduct v (cosine t θ))^2 + (dotProduct v (sine t θ))^2) := by
  have transfer (u : I → ℝ) : dotProduct v (K.mulVec u) = κ * dotProduct v u := by
    rw [dotProduct_mulVec, ← mulVec_transpose,hs.eq,hv,smul_dotProduct,smul_eq_mul]
  have hc' := transfer (cosine t θ)
  have hi' := transfer (sine t θ)
  rw [hc,dotProduct_smul,smul_eq_mul] at hc'
  rw [hi,dotProduct_smul,smul_eq_mul] at hi'
  rw [quadratic]
  linear_combination π * dotProduct v (cosine t θ) * hc' +
    π * dotProduct v (sine t θ) * hi'

end
end ProlateVariation

#print axioms ProlateVariation.trial_cos
#print axioms ProlateVariation.trial_sin
#print axioms ProlateVariation.cosine_trial_positive
#print axioms ProlateVariation.sine_trial_negative
#print axioms ProlateVariation.first_variation
