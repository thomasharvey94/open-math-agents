import Mathlib

namespace ExponentialKL
noncomputable section

def phase (a w : ℝ) := w + 2*Real.arctan (w/a)
def eigenvalue (a w : ℝ) := 2*a/(a^2+w^2)

theorem phase_strict {a : ℝ} (ha : 0 < a) : StrictMono (phase a) := by
  intro x y h
  have ht := Real.arctan_strictMono (div_lt_div_of_pos_right h ha)
  dsimp [phase]
  linarith

/-- The (n+1)st positive frequency has exactly one branch, including at
potential poles of the tangent characteristic equation. -/
theorem frequency {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∃! w : ℝ, n*Real.pi < w ∧ w < ((n:ℝ)+1)*Real.pi ∧
      phase a w = ((n:ℝ)+1)*Real.pi := by
  let l : ℝ := n*Real.pi
  let u : ℝ := ((n:ℝ)+1)*Real.pi
  have hl : 0 ≤ l := by dsimp [l]; positivity
  have gap : u=l+Real.pi := by dsimp [l,u]; ring
  have hp := Real.pi_pos
  have hlu : l<u := by linarith
  have hlow : phase a l < u := by
    dsimp [phase]
    linarith [Real.arctan_lt_pi_div_two (l/a)]
  have hhigh : u < phase a u := by
    have hu : 0 < u := lt_of_le_of_lt hl hlu
    have h := Real.arctan_pos.mpr (div_pos hu ha)
    dsimp [phase]
    linarith
  have cont : Continuous (phase a) := by unfold phase; fun_prop
  obtain ⟨w,hw,eq⟩ := intermediate_value_Icc hlu.le cont.continuousOn
    (show u ∈ Set.Icc (phase a l) (phase a u) from ⟨hlow.le,hhigh.le⟩)
  have strict := phase_strict ha
  refine ⟨w,⟨strict.lt_iff_lt.mp (eq ▸ hlow),strict.lt_iff_lt.mp (eq ▸ hhigh),eq⟩,?_⟩
  intro y hy
  exact strict.injective (hy.2.2.trans eq.symm)

/-- Strict phase signs certify a frequency bracket and reverse the eigenvalue
endpoints, as used by the rational replay. -/
theorem eigenvalue_enclosure {a l h t w : ℝ} (ha : 0<a) (hl : 0≤l)
    (lower : phase a l < t) (upper : t < phase a h) (root : phase a w=t) :
    eigenvalue a h ≤ eigenvalue a w ∧ eigenvalue a w ≤ eigenvalue a l := by
  have strict := phase_strict ha
  have hlow : l<w := strict.lt_iff_lt.mp (root ▸ lower)
  have hhigh : w<h := strict.lt_iff_lt.mp (root ▸ upper)
  have apos : 0<a^2 := sq_pos_of_pos ha
  have wl : l^2 ≤ w^2 := by nlinarith [sq_nonneg (w-l)]
  have hw : w^2 ≤ h^2 := by nlinarith [sq_nonneg (h-w)]
  unfold eigenvalue
  constructor <;> apply div_le_div_of_nonneg_left (by positivity) (by positivity) <;> linarith

#print axioms frequency
#print axioms eigenvalue_enclosure
end
end ExponentialKL
