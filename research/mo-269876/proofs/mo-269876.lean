import OMAStatements.S_mo_269876

namespace OMA.S_mo_269876
open Finset MeasureTheory
noncomputable section

private theorem modelProof : modelResults := by
  intro s μ _ K hk hi
  constructor
  · constructor
    · intro i j
      exact integral_nonneg fun t => (hk t).1 i j
    · intro i
      simp only [average]
      rw [← integral_finsetSum _ (fun j _ => hi i j)]
      simp [(hk _).2]
  · intro n x
    exact integral_fintype_prod_eq_prod (fun (k : Fin n) t => K t (x k.castSucc) (x k.succ))

private theorem count_sum {s n : ℕ} (x : Trace s n) (i j : State s) :
    counts x (i,j) = ∑ k : Fin n, if x k.castSucc = i ∧ x k.succ = j then 1 else 0 := by
  simp [counts,edge,Prod.mk.injEq,Finset.sum_boole]

private theorem count_out {s n : ℕ} (x : Trace s n) (i : State s) :
    ∑ j, counts x (i,j) = outgoing x i := by
  simp_rw [count_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  by_cases h : x k.castSucc = i <;> simp [h]

private theorem count_in {s n : ℕ} (x : Trace s n) (j : State s) :
    ∑ i, counts x (i,j) = incoming x j := by
  simp_rw [count_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  by_cases h : x k.succ = j <;> simp [h]

private theorem endpoint {s n : ℕ} (x : Trace s n) (j : State s) :
    incoming x j + (if x 0 = j then 1 else 0) =
      outgoing x j + (if x (Fin.last n) = j then 1 else 0) := by
  let f := fun t : Fin (n+1) => if x t = j then 1 else 0
  have h₁ := Fin.sum_univ_succ f
  have h₂ := Fin.sum_univ_castSucc f
  dsimp [f] at h₁ h₂
  unfold incoming outgoing
  omega

private theorem zero_count {s n : ℕ} (x : Trace s n) {i : State s} (h : outgoing x i = 0)
    (j : State s) : counts x (i,j) = 0 := by
  have hle : counts x (i,j) ≤ ∑ k, counts x (i,k) :=
    single_le_sum (fun k _ => Nat.zero_le (counts x (i,k))) (mem_univ j)
  simpa [count_out,h] using hle

private theorem kernel_emp {s n : ℕ} (x : Trace s n) : isKernel (empirical x) := by
  constructor
  · intro i j
    unfold empirical
    split
    · split <;> positivity
    · positivity
  · intro i
    by_cases h : outgoing x i = 0
    · simp [empirical,h]
    · simp only [empirical,h, if_false]
      rw [← sum_div, ← Nat.cast_sum, count_out, div_self]
      exact_mod_cast h

private theorem hist_delta {s n : ℕ} (x : Trace s n) (_hn : 0 < n) (j : State s) :
    (∑ i, frequency x i * empirical x i j) - frequency x j =
      ((if x (Fin.last n) = j then (1:ℝ) else 0) - (if x 0 = j then (1:ℝ) else 0))/(n:ℝ) := by
  have term (i : State s) : frequency x i * empirical x i j = counts x (i,j)/(n:ℝ) := by
    by_cases h : outgoing x i = 0
    · simp [frequency, empirical, h, zero_count x h j]
    · have ho : (outgoing x i : ℝ) ≠ 0 := by exact_mod_cast h
      simp [frequency,empirical,h]
  simp_rw [term]
  rw [← sum_div, ← Nat.cast_sum, count_in]
  unfold frequency
  rw [← sub_div]
  congr 1
  have e := endpoint x j
  by_cases h : x 0 = j <;> by_cases l : x (Fin.last n) = j <;> simp [h,l] at e ⊢ <;> exact_mod_cast (by omega : (incoming x j : ℤ) - (outgoing x j : ℤ) = _)

private theorem histogramProof : histogramResults := by
  intro s n x hn
  refine ⟨kernel_emp x,hist_delta x hn,?_⟩
  simp_rw [hist_delta x hn]
  by_cases h : x 0 = x (Fin.last n)
  · simp [h]
  · have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have abs_term (j : State s) :
        |((if x (Fin.last n) = j then (1:ℝ) else 0)-(if x 0 = j then 1 else 0))/(n:ℝ)| =
          (if x (Fin.last n)=j then 1/(n:ℝ) else 0)+(if x 0=j then 1/(n:ℝ) else 0) := by
      by_cases a : x (Fin.last n) = j <;> by_cases b : x 0 = j
      · exact False.elim (h (b.trans a.symm))
      all_goals simp [a,b,abs_div,abs_of_pos hn']
    simp_rw [abs_term]
    simp [Finset.sum_add_distrib,h]
    ring

private theorem mass_count {s n : ℕ} (x : Trace s n) (K : Matrix (State s) (State s) ℝ) :
    mass K x = ∏ e : State s × State s, (K e.1 e.2)^(counts x e) := by
  simpa [counts, mass, edge] using
    (prod_fiberwise' (univ : Finset (Fin n)) (edge x) (fun e => K e.1 e.2)).symm

private theorem validationProof : validationResults := by
  intro s n x K _ hx A hA
  have eqmass (y) (hy : y ∈ fiber x) : mass K y = mass K x := by
    have h := (mem_filter.mp hy).2.2
    rw [mass_count,mass_count,h]
  have id (B : Finset (Trace s n)) (hB : B ⊆ fiber x) :
      (∑ y ∈ B, mass K y) = (B.card:ℝ)*mass K x := by
    rw [sum_congr rfl (fun y hy => eqmass y (hB hy))]
    simp
  rw [id A hA,id (fiber x) (by rfl)]
  exact mul_div_mul_right _ _ hx.ne'

end
end OMA.S_mo_269876

theorem OMA.solution : type_of% @OMA.S_mo_269876.main :=
  ⟨OMA.S_mo_269876.modelProof, OMA.S_mo_269876.histogramProof, OMA.S_mo_269876.validationProof⟩
