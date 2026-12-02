import Mathlib

/-! Arithmetic part of the cube incidence argument after the local angle and
unfolding lemmas. Corner counts include distinct preimages in one sheet. -/
namespace FiveCubeCorners
open Finset

theorem triangle_incidence (atCone : Fin 8 → ℕ) (atOrdinary : ℕ)
    (positive : ∀ v, 1 ≤ atCone v)
    (rightAngleCount : (univ.filter (fun v => atCone v=1)).card ≤ 5)
    (corners : (∑ v, atCone v) + atOrdinary = 15) : atOrdinary < 5 := by
  classical
  let single := univ.filter (fun v => atCone v=1)
  have bound (i : Fin 8) : 2 ≤ atCone i + (if i∈single then 1 else 0) := by
    have := positive i
    by_cases h : atCone i=1 <;> simp [single,h] <;> omega
  have h := Finset.sum_le_sum (s:=univ) (f:=fun _ : Fin 8 => 2)
    (g:=fun i => atCone i + (if i∈single then 1 else 0)) (fun i _ => bound i)
  simp [Finset.sum_add_distrib] at h
  change single.card ≤ 5 at rightAngleCount
  omega

theorem angle_budget (cone : Fin 8 → ℝ) (ordinary : ℝ)
    (minimum : ∀ i, 1 ≤ cone i) (total : (∑ i,cone i) + ordinary = 10) :
    ordinary ≤ 2 := by
  have h := Finset.sum_le_sum (s:=univ) (f:=fun _ : Fin 8 => (1:ℝ))
    (g:=cone) (fun i _ => minimum i)
  simp at h
  linarith

theorem lattice_triangle_area (a b c d : ℤ) :
    ((|a*d-b*c|:ℤ):ℝ)/2 ≠ 6/5 := by
  intro h
  have he : ((5*|a*d-b*c|:ℤ):ℝ) = 12 := by push_cast at h ⊢; linarith
  have hi : 5*|a*d-b*c| = 12 := by exact_mod_cast he
  omega

theorem lattice_square_chord (a b : ℤ) :
    (((a^2+b^2 : ℤ):ℝ) ≠ 6/5) ∧ (((a^2+b^2:ℤ):ℝ) ≠ 12/5) := by
  constructor <;> intro h
  · have he : ((5*(a^2+b^2):ℤ):ℝ) = 6 := by push_cast at h ⊢; linarith
    have hi : 5*(a^2+b^2) = 6 := by exact_mod_cast he
    omega
  · have he : ((5*(a^2+b^2):ℤ):ℝ) = 12 := by push_cast at h ⊢; linarith
    have hi : 5*(a^2+b^2) = 12 := by exact_mod_cast he
    omega

theorem at_most_six (r e k : ℕ) (euler : e=11+r)
    (degrees : 16+3*r ≤ 2*e) (corners : 5*k ≤ 2*e) : k ≤ 6 := by omega

end FiveCubeCorners

