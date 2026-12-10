import Mathlib

/-!
# Direct two-parameter Lucas–Kanade least squares

Source: https://mathoverflow.net/questions/314057
Credit: @thomasharvey94

Miguel Rueda asks how to solve the tall two-column least-squares problem in
real-time Lucas–Kanade optical flow. The replies by JCK and Federico Poloni
identify the two-column structure and the normal-equation method. Each
sample supplies the spatial image derivatives and the negative temporal
derivative. One pass computes five sums. A fixed-size solve then gives a
minimizer, including for a flat patch or a patch with a single edge direction.
The determinant detects uniqueness. The final inequality bounds motion error
from excess least-squares cost, giving a conditioning certificate. All
statements concern exact real arithmetic. Floating-point error and the fastest
implementation on a particular device depend on the chosen implementation.
-/

namespace OMA.S_mo_314057

structure Sample where
  gx : ℝ
  gy : ℝ
  rhs : ℝ

structure Sums where
  xx : ℝ
  xy : ℝ
  yy : ℝ
  xt : ℝ
  yt : ℝ

def zeroSums : Sums := ⟨0,0,0,0,0⟩

noncomputable def addSample (a : Sums) (s : Sample) : Sums :=
  ⟨a.xx + s.gx^2, a.xy + s.gx*s.gy, a.yy + s.gy^2,
    a.xt + s.gx*s.rhs, a.yt + s.gy*s.rhs⟩

noncomputable def moments (rows : List Sample) : Sums :=
  rows.foldl addSample zeroSums

noncomputable def det (a : Sums) : ℝ := a.xx*a.yy - a.xy^2

noncomputable def motion (a : Sums) : ℝ × ℝ :=
  if det a ≠ 0 then ((a.yy*a.xt-a.xy*a.yt)/det a, (a.xx*a.yt-a.xy*a.xt)/det a)
  else if a.xx ≠ 0 then (a.xt/a.xx, 0)
  else if a.yy ≠ 0 then (0, a.yt/a.yy)
  else (0,0)

noncomputable def loss (rows : List Sample) (v : ℝ × ℝ) : ℝ :=
  (rows.map fun s => (s.gx*v.1+s.gy*v.2-s.rhs)^2).sum

theorem main : ∀ rows : List Sample,
    let a := moments rows
    let v := motion a
    (∀ u, loss rows v ≤ loss rows u) ∧
    ((∀ u, loss rows u = loss rows v → u = v) ↔ 0 < det a) ∧
    ∀ u : ℝ × ℝ,
      det a * ((u.1-v.1)^2 + (u.2-v.2)^2) ≤
      (a.xx+a.yy) * (loss rows u - loss rows v) := by
  sorry

end OMA.S_mo_314057
