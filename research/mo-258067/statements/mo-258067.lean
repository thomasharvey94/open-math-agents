import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic

/-! # Computing the stereographic hull on the antipodal tangent plane

Source: https://mathoverflow.net/q/258067. Contributor: @thomasharvey94.
The perspective and pyramid determinant formulas were also given in the public
project discussion by @grp06. Coordinates below are translated by subtracting
the pole. For unit s, x on the sphere and x ≠ s, depth s x is positive. -/
namespace OMA.S_mo_258067

noncomputable section

open Set
open scoped BigOperators

abbrev V (n : ℕ) := Fin n → ℝ
def ip {n : ℕ} (u v : V n) : ℝ := ∑ i, u i*v i
def depth {n : ℕ} (s p : V n) : ℝ := 1-ip s p
def ray {n : ℕ} (s p : V n) : V n := fun i => (2/depth s p)*(p i-s i)
def tangent {n : ℕ} (s p : V n) : V n := fun i => ray s p i + 2*s i
def cross (a b : V 3) : V 3 :=
  ![a 1*b 2 - a 2*b 1, a 2*b 0-a 0*b 2, a 0*b 1-a 1*b 0]
def triangleArea (s x y z : V 3) : ℝ :=
  |ip s (cross (ray s y-ray s x) (ray s z-ray s x))|/2

def hullClaim : Prop := ∀ (n : ℕ) (s : V n) (P : Set (V n)),
  (∀ p ∈ P, 0 < depth s p) →
  ray s '' convexHull ℝ P = convexHull ℝ (ray s '' P)

def determinantClaim : Prop := ∀ (n : ℕ) (s : V n) (p : Fin n → V n),
  Matrix.det (Matrix.of fun i j => ray s (p i) j) =
    (∏ i, 2/depth s (p i)) * Matrix.det (Matrix.of fun i j => p i j-s j)

def areaClaim : Prop := ∀ (s a b c : V 3), ip s s = 1 →
  0 < depth s a → 0 < depth s b → 0 < depth s c →
  triangleArea s a b c =
    2*|ip (a-s) (cross (b-s) (c-s))| / (depth s a*depth s b*depth s c)

def capClaim : Prop :=
  (∀ (n : ℕ) (s c v : V n), ip s v = 0 →
    ray s (c+v) = ray s c + (2/depth s c) • v) ∧
  (∀ (n : ℕ) (s p : V n), ip s s = 1 → ip p p = 1 → 0 < depth s p →
    ip (tangent s p) (tangent s p) = 4*(1+ip s p)/depth s p) ∧
  (∀ (d radius upper offset distance : ℝ), 0 < d → 0 < radius → 0 ≤ distance →
    0 ≤ upper/radius+offset → distance^2*d=4*(2-d) →
    radius*(distance-offset) ≤ upper →
    8/((upper/radius+offset)^2+4) ≤ d)

theorem main : hullClaim ∧ determinantClaim ∧ areaClaim ∧ capClaim := by
  sorry

end
end OMA.S_mo_258067
