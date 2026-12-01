import Mathlib

/-! Secant and wing comparisons used in the planar reflection proof. -/

namespace Bacher.PlanarRoofs

open Set

private theorem ordered_secants {F : ℝ → ℝ} {S : Set ℝ} (hF : ConcaveOn ℝ S F)
    {a b c d : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    (F d - F c) / (d-c) ≤ (F b - F a) / (b-a) := by
  rcases hbc.eq_or_lt with rfl|hbc
  · exact hF.slope_anti_adjacent ha hd hab hcd
  · exact (hF.slope_anti_adjacent hb hd hbc hcd).trans
      (hF.slope_anti_adjacent ha hc hab hbc)

/-- A nonempty exterior wing controls how fast the difference of two concave roofs
can decrease across their common interval. -/
theorem right_wing_slope {F G : ℝ → ℝ} {c p q x y : ℝ}
    (hp : 0 < p) (hq : 0 ≤ q) (hx : -c ≤ x) (hxy : x < y) (hy : y ≤ c)
    (hF : ConcaveOn ℝ (Icc (-c-q) (c+p)) F)
    (hG : ConcaveOn ℝ (Icc (-c-p) (c+q)) G)
    (hend : 0 ≤ F (c+p) + G (-c-p)) :
    (F x-G x) - (F y-G y) ≤ (F c + G (-c))/p * (y-x) := by
  have A := ordered_secants hF (a := x) (b := y) (c := c) (d := c+p)
    (by constructor <;> linarith) (by constructor <;> linarith)
    (by constructor <;> linarith) (by constructor <;> linarith) hxy hy (by linarith)
  have B := ordered_secants hG (a := -c-p) (b := -c) (c := x) (d := y)
    (by constructor <;> linarith) (by constructor <;> linarith)
    (by constructor <;> linarith) (by constructor <;> linarith) (by linarith) hx hxy
  rw [show c+p-c=p by ring] at A
  rw [show -c-(-c-p)=p by ring] at B
  have E : (F (c+p)+G (-c-p))/p ≥ 0 := div_nonneg hend hp.le
  have W : ((F x-G x)-(F y-G y))/(y-x) ≤ (F c+G (-c))/p := by
    rw [show (F x-G x)-(F y-G y)=(G y-G x)-(F y-F x) by ring,sub_div]
    simpa only [add_div,sub_div] using
      (show (G y-G x)/(y-x)-(F y-F x)/(y-x) ≤ (F c+G (-c))/p by
        simp only [add_div,sub_div] at A B E ⊢
        linarith)
  exact (div_le_iff₀ (sub_pos.mpr hxy)).mp W

/-- The opposite nonempty wing bounds the increase of the roof difference. -/
theorem left_wing_slope {F G : ℝ → ℝ} {c p q x y : ℝ}
    (hp : 0 ≤ p) (hq : 0 < q) (hx : -c ≤ x) (hxy : x < y) (hy : y ≤ c)
    (hF : ConcaveOn ℝ (Icc (-c-q) (c+p)) F)
    (hG : ConcaveOn ℝ (Icc (-c-p) (c+q)) G)
    (hend : 0 ≤ F (-c-q) + G (c+q)) :
    (F y-G y) - (F x-G x) ≤ (F (-c) + G c)/q * (y-x) := by
  have h := right_wing_slope (F := G) (G := F) hq hp hx hxy hy hG hF
    (by simpa [add_comm] using hend)
  convert h using 1 <;> ring

/-- A shared roof value at t forces the short wing to narrow at a specific rate. -/
theorem left_wing_width {F G : ℝ → ℝ} {c p q t z : ℝ}
    (hp : 0 ≤ p) (htl : -c ≤ t) (ht : t < c)
    (hz : 0 ≤ z) (hzq : z ≤ q)
    (hF : ConcaveOn ℝ (Icc (-c-q) (c+p)) F)
    (hG : ConcaveOn ℝ (Icc (-c-p) (c+q)) G)
    (hr : G c=0) (hu : F c=1) (hmatch : F t=G t) :
    F (-c-z) + G (c+z) ≤ F (-c)-z/(c-t) := by
  rcases hz.eq_or_lt with rfl|hz
  · simp [hr]
  have A : (1-F t)/(c-t) ≤ (F (-c)-F (-c-z))/z := by
    have h := ordered_secants hF (a := -c-z) (b := -c) (c := t) (d := c)
      (by constructor <;> linarith) (by constructor <;> linarith)
      (by constructor <;> linarith) (by constructor <;> linarith)
      (by linarith) htl ht
    simpa [hu,show -c-(-c-z)=z by ring] using h
  have C : G (c+z)/z ≤ -F t/(c-t) := by
    have h := hG.slope_anti_adjacent (x := t) (y := c) (z := c+z)
      (by constructor <;> linarith) (by constructor <;> linarith) ht (by linarith)
    simpa [hr,hmatch,show c+z-c=z by ring] using h
  have H := (le_div_iff₀ hz).mp A
  have K := (div_le_iff₀ hz).mp C
  rw [sub_div] at H
  rw [neg_div] at K
  rw [show z/(c-t)=(1/(c-t))*z by ring]
  nlinarith only [H,K]

end Bacher.PlanarRoofs
