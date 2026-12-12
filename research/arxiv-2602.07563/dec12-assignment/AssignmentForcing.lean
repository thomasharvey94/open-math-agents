import Mathlib

namespace Assignment

noncomputable def forcing (q : ℕ → ℂ) (u : ℕ → ℕ → ℂ) (i r : ℕ) :=
  u i r - (if r = 0 then 0 else (q i * (1 - ((r-1:ℕ):ℂ) / (i:ℂ)) * u i (r-1) +
    (1 - q i) * u (i-1) (r-1)))

end Assignment
