import Mathlib

namespace ToricSquare

/-- Corner coefficients in order (0,0),(1,0),(0,1),(1,1). -/
structure Coeff (t : ℝ) where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  hd : 0 ≤ d
  total : a+b+c+d = 1
  circuit : a*d = t^2*(b*c)

def gap {t : ℝ} (p : Coeff t) := min p.b p.c

theorem gap_nonneg {t : ℝ} (p : Coeff t) : 0 ≤ gap p := le_min p.hb p.hc

theorem gap_bound {t : ℝ} (ht : 0 < t) (p : Coeff t) :
    gap p ≤ 1/(2*(t+1)) := by
  have h0 := gap_nonneg p
  have hb : gap p ≤ p.b := min_le_left _ _
  have hc : gap p ≤ p.c := min_le_right _ _
  have hm := mul_le_mul hb hc h0 p.hb
  have h := mul_le_mul_of_nonneg_left hm (sq_nonneg t)
  have havg : 2 * (t*gap p) ≤ p.a+p.d := by
    by_contra! bad
    have hpos : 0 < 2*(t*gap p) + (p.a+p.d) := by linarith [p.ha,p.hd]
    have key := mul_pos (sub_pos.mpr bad) hpos
    nlinarith only [key,h,p.circuit,sq_nonneg (p.a-p.d)]
  apply (le_div_iff₀ (by positivity : 0 < 2*(t+1))).2
  nlinarith only [havg,hb,hc,p.total]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def point {t : ℝ} (p : Coeff t) (A B C D : V) : V :=
  p.a • A + p.b • B + p.c • C + p.d • D

/-- Piecewise affine interpolant across the 00–11 diagonal at the same moments. -/
def triangulated {t : ℝ} (p : Coeff t) (A B C D : V) : V :=
  (p.a+gap p) • A + (p.b-gap p) • B + (p.c-gap p) • C + (p.d+gap p) • D

theorem exact_error {t : ℝ} (p : Coeff t) (A B C D : V) :
    dist (point p A B C D) (triangulated p A B C D) = gap p * ‖A-B-C+D‖ := by
  have id : point p A B C D - triangulated p A B C D = (-gap p) • (A-B-C+D) := by
    unfold point triangulated
    module
  rw [dist_eq_norm,id,norm_smul]
  simp [Real.norm_eq_abs,abs_of_nonneg (gap_nonneg p)]

/-- Rational torus chart for four arbitrary positive corner weights. The argument
`q,r` are the positive monomial parameters of the unweighted square. -/
noncomputable def fromWeights {t A B C D q r : ℝ} (hA : 0<A) (hB : 0<B) (hC : 0<C)
    (hD : 0<D) (hq : 0<q) (hr : 0<r) (cross : A*D=t^2*(B*C)) : Coeff t := by
  let z := A + B*q + C*r + D*q*r
  have hz : 0 < z := by dsimp [z]; positivity
  refine ⟨A/z, B*q/z, C*r/z, D*q*r/z, by positivity, by positivity, by positivity,
    by positivity, ?_, ?_⟩
  · dsimp [z]
    field_simp
  · field_simp
    linear_combination cross

/-- The centre in moment coordinates is attainable for every positive gauge
of the four weights, including asymmetric weights. -/
theorem attainable {t A B C D : ℝ} (ht : 0<t) (hA : 0<A) (hB : 0<B) (hC : 0<C)
    (hD : 0<D) (cross : A*D=t^2*(B*C)) :
    ∃ (q r : ℝ) (hq : 0<q) (hr : 0<r),
      gap (fromWeights hA hB hC hD hq hr cross) = 1/(2*(t+1)) := by
  let q := A/(t*B)
  let r := A/(t*C)
  have hq : 0<q := by dsimp [q]; positivity
  have hr : 0<r := by dsimp [r]; positivity
  refine ⟨q,r,hq,hr,?_⟩
  have h1 : B*q=A/t := by dsimp [q]; field_simp
  have h2 : C*r=A/t := by dsimp [r]; field_simp
  have h3 : D*q*r=A := by
    dsimp [q,r]
    field_simp
    linear_combination cross
  simp only [gap,fromWeights,h1,h2,h3,min_self]
  field_simp
  ring

/-- Sharp maximum, attained in the actual positive parametric patch. Bounds on
all nonnegative circuit coefficients above include the boundary as well. -/
theorem sharp_patch_error {t a b c d : ℝ} (ht : 0<t)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) (cross : a*d=t^2*(b*c))
    (A B C D : V) :
    IsGreatest {e : ℝ | ∃ (q r : ℝ) (hq : 0<q) (hr : 0<r),
      let p := fromWeights ha hb hc hd hq hr cross
      e = dist (point p A B C D) (triangulated p A B C D)}
      (1/(2*(t+1)) * ‖A-B-C+D‖) := by
  constructor
  · obtain ⟨q,r,hq,hr,h⟩ := attainable ht ha hb hc hd cross
    exact ⟨q,r,hq,hr,by dsimp only; rw [exact_error,h]⟩
  · rintro e ⟨q,r,hq,hr,rfl⟩
    rw [exact_error]
    exact mul_le_mul_of_nonneg_right (gap_bound ht _) (norm_nonneg _)

end ToricSquare
