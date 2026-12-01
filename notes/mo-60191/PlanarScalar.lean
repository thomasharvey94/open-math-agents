import Mathlib

/-! The scalar comparison for the sharp planar reflection-ratio bound, MO 60191.
The proof uses a divided difference, so both endpoints are covered without derivatives. -/

namespace PlanarReflection

noncomputable def momentBound (c r τ β : ℝ) : ℝ :=
  let T := 1+r-β
  3*c*(1+r/τ-T^2-2*τ*r+r^2/β) + 1-(r/τ)^2-3*τ*r^2+2*r^3/β+T^3

set_option maxHeartbeats 800000 in
private theorem scalar_comparison {c r τ β : ℝ} (hr : 0 < r) (hrt : r ≤ τ) (ht : τ ≤ 1)
    (hc : 1+r ≤ c) (hb : r/τ ≤ β) (hb' : β ≤ 1+r-τ) :
    0 ≤ momentBound c r τ β ∧ (r < 1 → 0 < momentBound c r τ β) := by
  let g := r/τ
  let U := 1+r-g
  let T := 1+r-β
  have tp : 0 < τ := hr.trans_le hrt
  have gp : 0 < g := div_pos hr tp
  have bp : 0 < β := gp.trans_le hb
  have g1 : g ≤ 1 := (div_le_one tp).2 hrt
  have rtg : r=τ*g := by dsimp [g]; field_simp
  have rg : r ≤ g := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) gp.le,rtg]
  have tU : τ ≤ U := by dsimp [U]; nlinarith [mul_nonneg (sub_nonneg.mpr g1) (sub_nonneg.mpr ht),rtg]
  have U1 : U ≤ 1 := by dsimp [U]; linarith
  have tT : τ ≤ T := by dsimp [T]; linarith
  have TU : T ≤ U := by dsimp [T,U]; linarith
  have Uc : U ≤ c := by linarith
  have tc : τ ≤ c := tU.trans Uc
  have τr : τ*r ≤ r := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) hr.le]
  have tsq : τ*r^2 ≤ U^3 := by
    have hs : r^2 ≤ τ^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hrt) (show 0 ≤ τ+r by linarith)]
    have hp : τ^3 ≤ U^3 := pow_le_pow_left₀ tp.le tU 3
    nlinarith [mul_nonneg tp.le (sub_nonneg.mpr hs)]
  have rem0 : 0 ≤ 1-g^2-τ*r^2+U^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr g1) (show 0 ≤ 1+g by linarith)]
  have core0 : 0 ≤ 1-U^2+g-τ*r := by
    nlinarith [mul_nonneg (sub_nonneg.mpr U1) (show 0 ≤ 1+U by linarith)]
  have base : momentBound c r τ g = 3*c*(1-U^2+g-τ*r)+1-g^2-τ*r^2+U^3 := by
    unfold momentBound
    change 3*c*(1+g-U^2-2*τ*r+r^2/g)+1-g^2-3*τ*r^2+2*r^3/g+U^3 = _
    field_simp [gp.ne']
    rw [rtg]
    ring
  have nonneg : 0 ≤ momentBound c r τ g := by
    rw [base]
    nlinarith [mul_nonneg (show 0 ≤ 3*c by linarith) core0]
  have pos (r1 : r < 1) : 0 < momentBound c r τ g := by
    rw [base]
    by_cases h : g<1
    · have : 0 < 1-g^2 := by nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1+g by linarith)]
      nlinarith [mul_nonneg (show 0 ≤ 3*c by linarith) core0]
    · have : 0 < 1-U^2+g-τ*r := by
        nlinarith [mul_nonneg (sub_nonneg.mpr U1) (show 0 ≤ 1+U by linarith)]
      nlinarith [mul_pos (show 0 < 3*c by linarith) this]
  let A := 3*c*(U+T)-(U^2+U*T+T^2)
  have Amin : 6*c*τ-3*τ^2 ≤ A := by
    dsimp [A]
    nlinarith only [mul_nonneg (sub_nonneg.mpr tU) (show 0 ≤ 3*c-U-τ-T by linarith only [tc,Uc,TU]),
      mul_nonneg (sub_nonneg.mpr tT) (show 0 ≤ 3*c-T-2*τ by linarith only [tc,Uc,TU])]
  have invbound : τ^2*g/β ≤ τ^2 := by
    apply (div_le_iff₀ bp).2
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg τ)
  have bracket : 0 ≤ A-(3*c+2*r)*(τ^2*g/β) := by
    have p := mul_le_mul_of_nonneg_left invbound (show 0 ≤ 3*c+2*r by linarith)
    have tb : 0 ≤ τ-τ^2 := by nlinarith [mul_nonneg tp.le (sub_nonneg.mpr ht)]
    nlinarith only [p,Amin,mul_nonneg (show 0 ≤ 3+3*c+2*r by linarith only [hr,hc]) tb,
      mul_nonneg tp.le (show 0 ≤ 3*c-3-2*r by linarith only [hc,hr])]
  have diff : momentBound c r τ β - momentBound c r τ g = (β-g)*(A-(3*c+2*r)*(τ^2*g/β)) := by
    unfold momentBound A U T
    change 3*c*(1+g-(1+r-β)^2-2*τ*r+r^2/β)+1-g^2-3*τ*r^2+2*r^3/β+(1+r-β)^3 -
      (3*c*(1+g-(1+r-g)^2-2*τ*r+r^2/g)+1-g^2-3*τ*r^2+2*r^3/g+(1+r-g)^3) = _
    field_simp [gp.ne',bp.ne']
    rw [rtg]
    ring
  have mono : momentBound c r τ g ≤ momentBound c r τ β := by
    apply sub_nonneg.mp
    rw [diff]
    exact mul_nonneg (sub_nonneg.mpr hb) bracket
  exact ⟨nonneg.trans mono,fun h => (pos h).trans_le mono⟩

theorem momentBound_nonneg {c r τ β : ℝ} (hr : 0 < r) (hrt : r ≤ τ) (ht : τ ≤ 1)
    (hc : 1+r ≤ c) (hb : r/τ ≤ β) (hb' : β ≤ 1+r-τ) :
    0 ≤ momentBound c r τ β := (scalar_comparison hr hrt ht hc hb hb').1

theorem momentBound_pos {c r τ β : ℝ} (hr : 0 < r) (hrt : r ≤ τ) (ht : τ ≤ 1)
    (hc : 1+r ≤ c) (hb : r/τ ≤ β) (hb' : β ≤ 1+r-τ) (hr' : r<1) :
    0 < momentBound c r τ β := (scalar_comparison hr hrt ht hc hb hb').2 hr'

#print axioms momentBound_nonneg
#print axioms momentBound_pos
end PlanarReflection
