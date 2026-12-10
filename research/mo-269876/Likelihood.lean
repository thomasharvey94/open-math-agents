import OMAStatements.S_mo_269876
namespace SignalFit
open Finset
noncomputable section

theorem row_mle {I : Type*} [Fintype I] (c : I → ℕ) (p : I → ℝ)
    (hpos : ∀ i, 0 ≤ p i) (hprob : ∑ i, p i = 1) :
    (∏ i, (p i)^(c i)) ≤ ∏ i, ((c i : ℝ)/(∑ j, (c j : ℝ)))^(c i) := by
  classical
  let S : ℝ := ∑ j, (c j : ℝ)
  have hS : 0 ≤ S := sum_nonneg fun j _ => by positivity
  by_cases h : S=0
  · have hc (i : I) : c i=0 := by
      have hi : (c i : ℝ) ≤ S := single_le_sum (f := fun j => (c j : ℝ)) (fun j _ => by positivity) (mem_univ i)
      exact_mod_cast (by linarith : (c i : ℝ)=0)
    simp [hc]
  have hsp : 0 < S := lt_of_le_of_ne hS (Ne.symm h)
  let r := fun i => (p i) / ((c i : ℝ)/S)
  have hr (i) : 0 ≤ r i := by dsimp [r]; positivity [hpos i]
  have hsum : ∑ i, (c i : ℝ)*(r i-1) ≤ 0 := by
    simp only [mul_sub, mul_one, sum_sub_distrib, sub_nonpos]
    calc
      _ ≤ ∑ i, S*p i := by
        apply sum_le_sum
        intro i _
        by_cases e : c i=0
        · simpa [e] using mul_nonneg hS (hpos i)
        · have e' : (c i : ℝ) ≠ 0 := by exact_mod_cast e
          dsimp [r]
          apply le_of_eq
          field_simp
      _ = S := by rw [← mul_sum,hprob,mul_one]
  have hprod : ∏ i, (r i)^(c i) ≤ 1 := by
    calc
      _ ≤ ∏ i, (Real.exp (r i-1))^(c i) := by
        apply prod_le_prod (fun i _ => pow_nonneg (hr i) _)
        intro i _
        exact pow_le_pow_left₀ (hr i) (by linarith [Real.add_one_le_exp (r i-1)]) _
      _ = Real.exp (∑ i, (c i : ℝ)*(r i-1)) := by
        simp_rw [← Real.exp_nat_mul, Real.exp_sum]
      _ ≤ 1 := by simpa using (Real.exp_le_exp.mpr hsum)
  have hterm (i) : (p i)^(c i) = (((c i : ℝ)/S)^(c i))*((r i)^(c i)) := by
    by_cases e : c i=0
    · simp [e]
    · have e' : (c i : ℝ) ≠ 0 := by exact_mod_cast e
      rw [← mul_pow]
      dsimp [r]
      congr 1
      field_simp
  calc
    _ = (∏ i, ((c i : ℝ)/S)^(c i)) * ∏ i, (r i)^(c i) := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun i _ => hterm i
    _ ≤ _ := by
      simpa using mul_le_mul_of_nonneg_left hprod
        (prod_nonneg (s := univ) (f := fun i => ((c i : ℝ)/S)^(c i)) fun i _ => by positivity)
end
end SignalFit

namespace SignalFit
open Finset OMA.S_mo_269876
noncomputable section

private theorem by_rows {s n : ℕ} (K : Matrix (State s) (State s) ℝ) (x : Trace s n) :
    mass K x = ∏ i, ∏ j, (K i j)^(counts x (i,j)) := by
  calc
    _ = ∏ e : State s × State s, (K e.1 e.2)^(counts x e) := by
      simpa [counts,mass,edge] using
        (prod_fiberwise' (univ : Finset (Fin n)) (edge x) (fun e => K e.1 e.2)).symm
    _ = _ := prod_product _ _ _

/-- The empirical transition table maximizes the conditional path likelihood among all
    time-homogeneous kernels, including when some transition rows were never visited. -/
theorem trace_mle {s n : ℕ} (x : Trace s n) (K : Matrix (State s) (State s) ℝ)
    (hK : isKernel K) : mass K x ≤ mass (empirical x) x := by
  rw [by_rows,by_rows]
  apply prod_le_prod (fun i _ => prod_nonneg fun j _ => pow_nonneg (hK.1 i j) _)
  intro i _
  have hout : ∑ j, counts x (i,j) = outgoing x i := by
    have cs (a b : State s) : counts x (a,b) = ∑ k : Fin n, if x k.castSucc = a ∧ x k.succ = b then 1 else 0 := by
      simp [counts,edge,Prod.mk.injEq,Finset.sum_boole]
    simp_rw [cs]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    by_cases e : x k.castSucc = i <;> simp [e]
  by_cases h : outgoing x i=0
  · have hc (j) : counts x (i,j)=0 := by
      have hi : counts x (i,j) ≤ ∑ t, counts x (i,t) :=
        single_le_sum (fun t _ => Nat.zero_le (counts x (i,t))) (mem_univ j)
      simpa [hout,h] using hi
    simp [hc]
  · have hm := row_mle (fun j => counts x (i,j)) (K i) (hK.1 i) (hK.2 i)
    simpa [empirical,h,← Nat.cast_sum,hout] using hm

end
end SignalFit

#print axioms SignalFit.row_mle
#print axioms SignalFit.trace_mle
