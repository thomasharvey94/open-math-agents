import ResilientSites
import Change

/-! A second survey begins a fixed delay after the target time. Each job
completes a specified time after dispatch. We permit drift in either
direction up to a known rate. The original survey uses effective caps. -/

namespace Transect.Survey
open scoped Classical

variable {I J : Type*} [Fintype I] (q : Survey I)

noncomputable def latest (lo hi cap finish : J → ℝ) (T H x : ℝ) (j : J) : ℝ :=
  (H-cap j-q.K*max (x-lo j) (hi j-x))/T-finish j

/-- At each compatible threshold site, more jobs must be available before
their strict deadlines than the number of follow-ups that may fail. -/
theorem dispatch_iff (chosen : Finset J) (lo hi cap finish : J → ℝ)
    (bounds : ∀ j ∈ chosen, lo j ≤ hi j) (hn : ∀ j ∈ chosen, 0 ≤ cap j)
    (hf : ∀ j ∈ chosen, 0 ≤ finish j) (bad : Finset I) (H T delay : ℝ)
    (ht : 0 < T) (hd : 0 ≤ delay) (budget : ℕ) :
    (¬ ∃ p x f, ∃ (site : J → ℝ) (lost : Finset J), x ∈ Set.Icc 0 q.length ∧
      q.Witness bad H p x f ∧ lost ⊆ chosen ∧ lost.card ≤ budget ∧
      ∀ j ∈ chosen, site j ∈ Set.Icc (lo j) (hi j) ∧
        (j ∉ lost → f (site j) ≤ cap j + T * (delay + finish j))) ↔
    ∀ x ∈ Set.Icc 0 q.length,
      (∃ left, q.Ordered left ∧ q.FitsBetween bad left H x x) →
      budget+1 ≤ (chosen.filter (fun j => delay < q.latest lo hi cap finish T H x j)).card := by
  let adjusted (j : J) := cap j + T * (delay + finish j)
  have pos : ∀ j ∈ chosen, 0 ≤ adjusted j :=
    fun j hj => add_nonneg (hn j hj) (mul_nonneg ht.le (add_nonneg hd (hf j hj)))
  have eq (x : ℝ) : q.blockers chosen lo hi adjusted H x =
      chosen.filter (fun j => delay < q.latest lo hi cap finish T H x j) := by
    ext j
    rw [blockers,Finset.mem_filter,Finset.mem_filter,latest,lt_sub_iff_add_lt,lt_div_iff₀ ht]
    unfold adjusted
    constructor
    · rintro ⟨hj,h⟩
      exact ⟨hj,by linarith⟩
    · rintro ⟨hj,h⟩
      exact ⟨hj,by linarith⟩
  rw [q.resilient_iff chosen lo hi adjusted bounds pos bad H budget]
  constructor
  · intro h x hx hx'
    rw [← eq]
    by_contra! count
    exact h ⟨x,hx,hx',by omega⟩
  · rintro h ⟨x,hx,hx',hc⟩
    rw [eq] at hc
    have enough := h x hx hx'
    omega

#print axioms dispatch_iff
end Transect.Survey
