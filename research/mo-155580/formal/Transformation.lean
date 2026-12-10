import Mathlib

open Filter Set
open scoped BigOperators Topology

namespace OMA.S_mo_155580

/-- `T i` and `Q i` are the temperature and the i-th mass-flux component along
the i-th coordinate line through the same point, with that point at parameter zero. -/
theorem conservative_transform {n : ℕ} (T Q : Fin n → ℝ → ℝ)
    (a c : Fin n → ℝ) (h H : ℝ → ℝ) (θ k lam lap : ℝ)
    (hLam : 0 < lam) (atPoint : ∀ i, T i 0 = θ)
    (dT : ∀ i, HasDerivAt (T i) (a i) 0) (dQ : ∀ i, HasDerivAt (Q i) (c i) 0)
    (hdiv : (∑ i, c i) = 0) (dh : HasDerivAt h k θ) (dH : HasDerivAt H (k/lam) θ) :
    (lam*lap + (∑ i, deriv (fun s => Q i s * h (T i s)) 0) = 0) ↔
      -lap + (∑ i, deriv (fun s => -(Q i s) * H (T i s)) 0) = 0 := by
  have hg (i : Fin n) : deriv (fun s => Q i s * h (T i s)) 0 =
      c i*h θ + Q i 0*(k*a i) := by
    have dd : HasDerivAt h k (T i 0) := by simpa only [atPoint i] using dh
    have hfun : (fun s => Q i s * h (T i s)) = Q i * (h ∘ T i) := by
      funext s
      rfl
    rw [hfun]
    simpa only [Function.comp_apply, atPoint i] using ((dQ i).mul (dd.comp 0 (dT i))).deriv
  have hG (i : Fin n) : deriv (fun s => -(Q i s * H (T i s))) 0 =
      -(c i*H θ + Q i 0*(k/lam*a i)) := by
    have dd : HasDerivAt H (k/lam) (T i 0) := by simpa only [atPoint i] using dH
    have hfun : (fun s => -(Q i s * H (T i s))) = -(Q i * (H ∘ T i)) := by
      funext s
      rfl
    rw [hfun]
    simpa only [Function.comp_apply, atPoint i] using ((dQ i).mul (dd.comp 0 (dT i))).neg.deriv
  have hdivQH : (∑ i, deriv (fun s => -(Q i s) * H (T i s)) 0) =
      -(∑ i, Q i 0*(k/lam*a i)) := by
    simp only [neg_mul, hG, Finset.sum_neg_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hdiv, zero_mul, zero_add]
  rw [hdivQH]
  simp only [hg, Finset.sum_add_distrib, ← Finset.sum_mul, hdiv, zero_mul, zero_add]
  have he : (∑ i, Q i 0*(k/lam*a i)) = (∑ i, Q i 0*(k*a i))/lam := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he, ← neg_div]
  let W := ∑ i, Q i 0*(k*a i)
  change (lam*lap+W = 0) ↔ -lap + (-W)/lam = 0
  constructor
  · intro hEq
    have hdiv' : (-W)/lam = lap := (div_eq_iff hLam.ne').mpr (by linarith only [hEq])
    rw [hdiv',neg_add_cancel]
  · intro hEq
    have hdiv' : (-W)/lam = lap := by linarith only [hEq]
    have hprod := (div_eq_iff hLam.ne').mp hdiv'
    linarith only [hprod]

noncomputable def steepResidual (t : ℝ) : ℝ := t+3*max (-1) (min t 1)

noncomputable def newtonStep (t : ℝ) : ℝ := t-steepResidual t/deriv steepResidual t

theorem steepResidual_strictMono : StrictMono steepResidual := by
  intro a b h
  unfold steepResidual
  exact add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left
    (max_le_max le_rfl (min_le_min h.le le_rfl)) (by norm_num))

theorem steepResidual_root : steepResidual 0 = 0 := by norm_num [steepResidual]

private theorem steepDeriv_pos {t : ℝ} (ht : 1 < t) : HasDerivAt steepResidual 1 t := by
  have h : HasDerivAt (fun s : ℝ => s+3) 1 t := (hasDerivAt_id t).add_const _
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  have hs' : 1 ≤ s := (show (1 : ℝ) < s from hs).le
  norm_num [steepResidual, min_eq_right hs']

private theorem steepDeriv_neg {t : ℝ} (ht : t < -1) : HasDerivAt steepResidual 1 t := by
  have h : HasDerivAt (fun s : ℝ => s-3) 1 t := (hasDerivAt_id t).sub_const _
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds ht] with s hs
  have hs' : s ≤ -1 := (show s < (-1 : ℝ) from hs).le
  have hs1 : s ≤ 1 := hs'.trans (by norm_num)
  norm_num [steepResidual, min_eq_left hs1, max_eq_left hs']
  ring

theorem newton_two_cycle : newtonStep 3 = -3 ∧ newtonStep (-3) = 3 := by
  unfold newtonStep
  rw [(steepDeriv_pos (by norm_num : (1 : ℝ) < 3)).deriv,
    (steepDeriv_neg (by norm_num : (-3 : ℝ) < -1)).deriv]
  norm_num [steepResidual]

#print axioms conservative_transform
#print axioms newton_two_cycle

end OMA.S_mo_155580
