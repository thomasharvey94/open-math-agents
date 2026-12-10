import Mathlib
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace PearsonSample

/-- Exact finite iid two-sided Chernoff reduction to the exponential moment of
a single row statistic. No independence is assumed within a row. -/
theorem iid_row_chernoff {E : Type*} [MeasurableSpace E] (P : Measure E)
    [IsProbabilityMeasure P] (Y : E → ℝ) (hY : Measurable Y) {T : ℕ} (hT : 0 < T)
    {a s : ℝ} (hs : 0 ≤ s)
    (hpos : Integrable (fun x => Real.exp (s * Y x)) P)
    (hneg : Integrable (fun x => Real.exp (-s * Y x)) P) :
    (Measure.pi fun _ : Fin T => P).real
      {x | a ≤ |(∑ i, Y (x i)) / T|} ≤
      Real.exp (-s*(T*a)) * (mgf Y P s ^ T + mgf Y P (-s) ^ T) := by
  classical
  let Q := Measure.pi fun _ : Fin T => P
  let F (i : Fin T) (x : Fin T → E) := Y (x i)
  let S := ∑ i : Fin T, F i
  have hi : iIndepFun F Q := iIndepFun_pi (fun _ => hY.aemeasurable)
  have hm (i : Fin T) : Measurable (F i) := hY.comp (measurable_pi_apply i)
  have heval (i : Fin T) : MeasurePreserving (fun x : Fin T → E => x i) Q P :=
    measurePreserving_eval _ i
  have hmgf (u : ℝ) (i : Fin T) : mgf (F i) Q u = mgf Y P u := by
    have hh := mgf_map (Y := fun x : Fin T → E => x i) (X := Y) (t := u)
      ((heval i).measurable.aemeasurable (μ := Q))
      (hY.const_mul u).exp.aestronglyMeasurable
    rw [(heval i).map_eq] at hh
    exact hh.symm
  have htotal (u : ℝ) : mgf S Q u = mgf Y P u ^ T := by
    simpa [S, hmgf] using (hi.mgf_sum (t := u) hm Finset.univ)
  have hint (u : ℝ) (h : Integrable (fun x => Real.exp (u * Y x)) P) :
      Integrable (fun x => Real.exp (u * S x)) Q := by
    exact hi.integrable_exp_mul_sum hm (fun i _ => ((heval i).integrable_comp h.1).mpr h)
  have hup := measure_ge_le_exp_mul_mgf (μ := Q) (X := S) ((T : ℝ)*a) hs (hint s hpos)
  have hdn := measure_le_le_exp_mul_mgf (μ := Q) (X := S) (-((T : ℝ)*a))
    (neg_nonpos.mpr hs) (hint (-s) hneg)
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have inc : {x : Fin T → E | a ≤ |(∑ i, Y (x i))/T|} ⊆
      {x | T*a ≤ S x} ∪ {x | S x ≤ -(T*a)} := by
    intro x hx
    rw [Set.mem_ofPred_eq, abs_div, abs_of_pos ht, le_div_iff₀ ht, le_abs] at hx
    change T*a ≤ S x ∨ S x ≤ -(T*a)
    have heq : S x = ∑ i, Y (x i) := by simp [S,F]
    rw [heq]
    rcases hx with h|h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  apply (measureReal_mono (μ := Q) inc).trans
  apply (measureReal_union_le _ _).trans
  rw [htotal] at hup hdn
  calc
    _ ≤ _ := add_le_add hup hdn
    _ = _ := by rw [neg_neg, mul_neg, ← neg_mul]; ring

end PearsonSample
