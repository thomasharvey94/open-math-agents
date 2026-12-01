import Mathlib

/-! Signed paths and their nullity generating series for MathOverflow 40465.
Question by Łukasz Grabowski (CC BY-SA 3.0). -/

namespace SignedPath
open Finset PowerSeries
open scoped PowerSeries
noncomputable section

/-- Equation at internal vertex i+1 of a signed path with m edges. -/
def Harmonic (m : ℕ) (s u : ℕ → ℚ) : Prop :=
  u 0 = 0 ∧ u m = 0 ∧ ∀ i, i + 1 < m →
    (s i + s (i+1))*u (i+1) - s i*u i - s (i+1)*u (i+2) = 0

/-- Every potential satisfying the Dirichlet matrix equation is a unique
scalar multiple on the path of the sequence of partial sums. -/
theorem dirichlet {m : ℕ} (hm : 0 < m) (s u : ℕ → ℚ)
    (hs : ∀ i < m, s i * s i = 1) :
    Harmonic m s u ↔ ∃! c : ℚ,
      (∀ j ≤ m, u j = c * ∑ i ∈ range j, s i) ∧
      c * ∑ i ∈ range m, s i = 0 := by
  constructor
  · rintro ⟨h0, hm0, hrow⟩
    let c := s 0 * (u 1 - u 0)
    have hflux : ∀ i < m, s i * (u (i+1) - u i) = c := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih =>
        have h := ih (by omega)
        have he := hrow i hi
        linarith
    have hdiff (i : ℕ) (hi : i < m) : u (i+1)-u i = c * s i := by
      calc
        _ = (s i*s i)*(u (i+1)-u i) := by rw [hs i hi,one_mul]
        _ = (s i*(u (i+1)-u i))*s i := by ring
        _ = _ := by rw [hflux i hi]
    have hu (j : ℕ) (hj : j ≤ m) : u j = c * ∑ i ∈ range j,s i := by
      induction j with
      | zero => simpa using h0
      | succ j ih =>
        rw [sum_range_succ]
        linarith [hdiff j (by omega), ih (by omega)]
    refine ⟨c, ⟨hu, (hu m le_rfl).symm.trans hm0⟩, ?_⟩
    rintro b ⟨hb,_⟩
    have he := hb 1 (by omega)
    simp only [sum_range_one] at he
    dsimp [c]
    rw [h0,sub_zero,he]
    calc
      b = b * (s 0 * s 0) := by rw [hs 0 hm,mul_one]
      _ = _ := by ring
  · rintro ⟨c, ⟨hu, hfinal⟩, _⟩
    refine ⟨by simpa using hu 0 (by omega), (hu m le_rfl).trans hfinal, ?_⟩
    intro i hi
    have hdiff (j : ℕ) (hj : j < m) : u (j+1)-u j = c * s j := by
      rw [hu (j+1) (by omega), hu j (by omega), sum_range_succ]
      ring
    have hflux (j : ℕ) (hj : j < m) : s j * (u (j+1)-u j) = c := by
      rw [hdiff j hj,← mul_assoc,mul_comm (s j) c,mul_assoc,hs j hj,mul_one]
    linarith [hflux i (by omega), hflux (i+1) hi]

def central : PowerSeries ℚ := PowerSeries.mk fun n => (n.centralBinom : ℚ)

theorem differential : derivative ℚ central =
    C 4 * (derivative ℚ central * X) + C 2 * central := by
  ext n
  rw [map_add,coeff_C_mul,coeff_C_mul,coeff_derivative]
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, mul_zero]
    norm_num [central, coeff_mk, Nat.centralBinom]
  | succ n =>
    have h : ((n+1:ℕ)+1 : ℚ) * (((n+1)+1).centralBinom : ℚ) =
        2 * (2*(n+1:ℕ)+1 : ℚ) * ((n+1).centralBinom : ℚ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ (n+1)
    rw [show coeff (n+1) (derivative ℚ central * X) = coeff n (derivative ℚ central) by simp, coeff_derivative]
    simp only [central,coeff_mk,Nat.cast_add,Nat.cast_one] at *
    linarith

theorem central_algebraic : (1-C 4*X)*central^2 = 1 := by
  apply derivative.ext
  · rw [Derivation.leibniz,derivative_pow,map_sub,derivative_one,Derivation.leibniz,
      derivative_C,derivative_X]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, smul_eq_mul, mul_zero,
      add_zero, mul_one, zero_sub]
    have h := differential
    have hc : (C (4:ℚ) : PowerSeries ℚ) = 4 := map_natCast _ 4
    have hb : (C (2:ℚ) : PowerSeries ℚ) = 2 := map_natCast _ 2
    rw [hc,hb] at h
    rw [hc]
    linear_combination (2*central) * h
  · simp [central,constantCoeff_mk, Nat.centralBinom]

end
end SignedPath
#print axioms SignedPath.dirichlet
#print axioms SignedPath.central_algebraic

