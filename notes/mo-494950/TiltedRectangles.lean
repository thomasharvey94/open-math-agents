import Mathlib

/-! Arithmetic certificates for the differential cases in the five-rectangle
obstruction. The global geometric and torus-counting arguments are given in
the companion note. -/
namespace FiveTiltedRectangles

theorem factor_candidates (k h : ℤ) (hk : 0 < k) (hh : 0 ≤ h)
    (ident : h^2=25*k^2-144) : k=3 ∨ k=4 := by
  have hp : 0 < 5*k-h := by
    by_contra! bad
    nlinarith [mul_nonneg (show 0 ≤ h-5*k by omega) (show 0 ≤ h+5*k by omega)]
  have he : (5*k-h)*(5*k+h)=144 := by nlinarith
  have lim : 5*k-h ≤ 12 := by
    by_contra! hx
    nlinarith [mul_nonneg (show 0 ≤ 5*k-h-13 by omega) (show 0 ≤ 5*k+h by omega)]
  generalize hleft : 5*k-h = u at hp lim he
  interval_cases u <;> omega

theorem no_diagonal (p q : ℤ) (hk : p^2+q^2=3 ∨ p^2+q^2=4) :
    2 ∣ p ∧ 2 ∣ q := by
  have hb : p^2+q^2 ≤ 4 := by omega
  have hp : -2 ≤ p ∧ p ≤ 2 := by
    constructor <;> by_contra! h
    · nlinarith [sq_nonneg (p+2),sq_nonneg q]
    · nlinarith [sq_nonneg (p-2),sq_nonneg q]
  have hq : -2 ≤ q ∧ q ≤ 2 := by
    constructor <;> by_contra! h
    · nlinarith [sq_nonneg (q+2),sq_nonneg p]
    · nlinarith [sq_nonneg (q-2),sq_nonneg p]
  obtain ⟨_,_⟩ := hp
  obtain ⟨_,_⟩ := hq
  interval_cases p <;> interval_cases q <;> norm_num at *

theorem torus_counts (g d : ℕ) (hg : 0 < g) (hd : 4 ≤ d)
    (one : g=1 → d ≤ 2)
    (two : g=2 → 2*d ≤ 6)
    (three : g=3 → 4 ≤ 2*(5-d))
    (large : 4 ≤ g → d*g ≤ 12) : False := by
  by_cases h : 4 ≤ g
  · have hmul := Nat.mul_le_mul hd h
    have hb := large h
    omega
  · interval_cases g <;> simp_all <;> omega

end FiveTiltedRectangles

