import Mathlib

open Finset MeasureTheory Set
open scoped BigOperators

namespace MaskRobust

noncomputable def layer (s : ℝ) : ℝ → ℝ := (Ioc 0 s).indicator (fun _ => 1)

lemma layer_int (s : ℝ) : Integrable (layer s) := by
  have hfinite : volume (Ioc (0:ℝ) s) ≠ ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  exact (integrableOn_const (s := Ioc 0 s) (C := (1:ℝ)) hfinite).integrable_indicator measurableSet_Ioc

lemma layer_area (s : ℝ) (hs : 0 ≤ s) : ∫ t, layer s t = s := by
  change (∫ t : ℝ, (Ioc 0 s).indicator (1 : ℝ → ℝ) t) = s
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc_of_le hs, sub_zero]

/-- A coverage inequality for events implies the same inequality for nonnegative
scores dominated by the largest observed score. No independence of the mask is used. -/
theorem layer_bound {I W : Type*} [Fintype I] [Fintype W] [DecidableEq I]
    (obs : W → Finset I) (p : W → ℝ) (hp : ∀ w, 0 ≤ p w) (α : ℝ)
    (hit : ∀ s : Finset I, α*(∑ i, if i∈s then (1:ℝ) else 0) ≤
      ∑ w, if ((obs w) ∩ s).Nonempty then p w else 0)
    (f : I → ℝ) (g : W → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ w, 0 ≤ g w)
    (hobs : ∀ w i, i ∈ obs w → f i ≤ g w) :
    α*(∑ i, f i) ≤ ∑ w, p w*g w := by
  classical
  have hpw (t : ℝ) : α*(∑ i, layer (f i) t) ≤ ∑ w, p w*layer (g w) t := by
    by_cases ht : 0 < t
    · let s := univ.filter (fun i => t ≤ f i)
      have h0 := hit s
      have h1 (i : I) : layer (f i) t = if i∈s then 1 else 0 := by
        simp [s, layer, Set.indicator_apply, ht, Set.mem_Ioc]
      simp_rw [h1]
      apply h0.trans
      apply sum_le_sum
      intro w _
      by_cases hw : ((obs w) ∩ s).Nonempty
      · rw [if_pos hw]
        obtain ⟨i,hi⟩ := hw
        have hi' := Finset.mem_inter.mp hi
        have htg := (Finset.mem_filter.mp hi'.2).2.trans (hobs w i hi'.1)
        simp [layer, ht, Set.mem_Ioc, htg]
      · simp only [if_neg hw]
        by_cases htg : t ≤ g w <;> simp [layer, Set.mem_Ioc, ht, htg, hp w]
    · simp [layer, Set.mem_Ioc, ht]
  have hleft : Integrable (fun t => ∑ i, layer (f i) t) :=
    integrable_finsetSum _ (fun i _ => layer_int (f i))
  have hright (w : W) : Integrable (fun t => p w*layer (g w) t) :=
    (layer_int (g w)).const_mul _
  have hh := integral_mono (hleft.const_mul α) (integrable_finsetSum _ (fun w _ => hright w)) hpw
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => layer_int (f i)),
    integral_finsetSum _ (fun w _ => hright w)] at hh
  simpa only [integral_const_mul, layer_area _ (hf _), layer_area _ (hg _)] using hh

/-- The response probabilities are the original grid, indexed in increasing order. -/
noncomputable def response (i : Fin 100) : ℝ := (99 + 4*(i.val:ℝ))/990

theorem grid_coverage {W : Type*} [Fintype W] (obs : W → Finset (Fin 100))
    (p : W → ℝ) (hp : ∀ w, 0 ≤ p w)
    (hm : ∀ i, ∑ w, (if i ∈ obs w then p w else 0) = response i) (s : Finset (Fin 100)) :
    (1/200:ℝ)*(∑ i, if i∈s then (1:ℝ) else 0) ≤
      ∑ w, if ((obs w) ∩ s).Nonempty then p w else 0 := by
  classical
  by_cases h : s.Nonempty
  · let i := s.max' h
    have hi : i ∈ s := s.max'_mem h
    have hcard : s.card ≤ i.val+1 := by
      have sub : s ⊆ Finset.Iic i := fun j hj => Finset.mem_Iic.mpr (s.le_max' j hj)
      simpa using Finset.card_le_card sub
    have hresp : (s.card:ℝ)/200 ≤ response i := by
      have hb : i.val ≤ 99 := by omega
      dsimp [response]
      have hnat : (s.card:ℝ) ≤ i.val+1 := by exact_mod_cast hcard
      have hmax : (i.val:ℝ) ≤ 99 := by exact_mod_cast hb
      linarith
    calc
      _ = (s.card:ℝ)/200 := by simp [div_eq_mul_inv, mul_comm]
      _ ≤ response i := hresp
      _ = _ := (hm i).symm
      _ ≤ _ := by
        apply sum_le_sum
        intro w _
        by_cases ho : i ∈ obs w
        · have hh : ((obs w) ∩ s).Nonempty := ⟨i,mem_inter.mpr ⟨ho,hi⟩⟩
          simp [ho,hh]
        · by_cases hh : ((obs w) ∩ s).Nonempty <;> simp [ho,hh,hp w]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- The expected residual risk of every finite mask law with the listed marginal
response probabilities is bounded using only its single-observation reductions.
Here `c i` is the covariance of response `i` with the total, and `v` is the
variance of the total. The hypotheses also describe arbitrary finite risk models
having those same first-observation bounds. -/
theorem weighted_grid_risk {W : Type*} [Fintype W] (obs : W → Finset (Fin 100))
    (p : W → ℝ) (hp : ∀ w, 0 ≤ p w) (mass : ∑ w, p w = 1)
    (hm : ∀ i, ∑ w, (if i ∈ obs w then p w else 0) = response i)
    (c : Fin 100 → ℝ) (v : ℝ) (total : ∑ i, c i = v) (risk : W → ℝ)
    (unconditional : ∀ w, risk w ≤ v)
    (single : ∀ w i, i ∈ obs w → risk w ≤ v - c i ^ 2) :
    ∑ w, p w * risk w ≤ 5000 - (10000-v)^2/20000 := by
  classical
  have saved := layer_bound obs p hp (1/200) (grid_coverage obs p hp hm)
    (fun i => c i^2) (fun w => v-risk w) (fun i => sq_nonneg _) (fun w => sub_nonneg.mpr (unconditional w))
    (fun w i hi => by linarith [single w i hi])
  have cs : v^2 ≤ 100 * ∑ i, c i^2 := by
    simpa [total] using (sq_sum_le_card_mul_sum_sq (s := univ) (f := c))
  have expand : (∑ w, p w * (v-risk w)) = v - ∑ w, p w * risk w := by
    simp_rw [mul_sub]; rw [sum_sub_distrib, ← sum_mul, mass, one_mul]
  rw [expand] at saved
  nlinarith only [saved,cs]

end MaskRobust
