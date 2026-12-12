import OrderedSurvey

namespace Transect.Survey
open scoped Classical

variable {n : ℕ} (q : Survey (Fin n))

/-- A closed obstruction at H forbids every peak *above* H whenever
both readings are valid and the peak lies in this cut. -/
def Barrier (left : Set (Fin n)) (H : ℝ) (i j : Fin n) : Prop :=
  i ≠ q.origin ∧ j ≠ q.origin ∧
  ((i = j ∧ ((i ∈ left ∧ q.cap i + q.K * (q.length + q.d i q.origin) ≤ H) ∨
             (i ∉ left ∧ q.cap i + q.K * q.d q.origin i ≤ H))) ∨
   (i ∈ left ∧ j ∉ left ∧ q.cap i + q.cap j + q.K * q.d i j ≤ 2 * H))

theorem conflict_of_barrier {left : Set (Fin n)} {H H' : ℝ} {i j : Fin n}
    (h : q.Barrier left H i j) (hlt : H < H') : q.Conflict left H' i j := by
  obtain ⟨hi, hj, h⟩ := h
  refine ⟨hi, hj, ?_⟩
  rcases h with ⟨he, (⟨hl, h⟩ | ⟨hr, h⟩)⟩ | ⟨hl, hr, h⟩
  · exact Or.inl ⟨he, Or.inl ⟨hl, h.trans_lt hlt⟩⟩
  · exact Or.inl ⟨he, Or.inr ⟨hr, h.trans_lt hlt⟩⟩
  · exact Or.inr ⟨hl, hr, by linarith⟩

/-- A certificate of the worst case, with a feasible cut and matching
upper bound from disjoint obstructions at every cut. -/
theorem exact_peak (h : q.Sequential) {faults : ℕ} {H : ℝ}
    (e : Fin (n+1) → Fin (faults+1) → Fin n × Fin n)
    (he : ∀ k a, q.Barrier (initial k) H (e k a).1 (e k a).2)
    (hd : ∀ k a b, a ≠ b → (e k a).1 ≠ (e k b).1 ∧ (e k a).1 ≠ (e k b).2 ∧
      (e k a).2 ≠ (e k b).1 ∧ (e k a).2 ≠ (e k b).2)
    {bad : Finset (Fin n)} (hb : bad.card ≤ faults) {left : Set (Fin n)}
    (hf : q.Fits bad left H) :
    IsGreatest {t | ∃ b : Finset (Fin n), b.card ≤ faults ∧ q.Possible b t} H := by
  refine ⟨⟨bad, hb, q.possible_of_cover ((q.fits_iff_cover bad left H).mp hf)⟩, ?_⟩
  rintro t ⟨b, hcard, hp⟩
  by_contra! hlt
  exact q.exclude h e (fun k => ⟨fun a => q.conflict_of_barrier (he k a) hlt, hd k⟩)
    b hcard hp

#print axioms exact_peak

end Transect.Survey
