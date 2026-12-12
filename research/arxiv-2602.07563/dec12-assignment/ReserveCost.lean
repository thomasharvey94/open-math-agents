import ReserveStaff

/-! A lower bound for bundles of interventions that can improve multiple pairs
at once. One certificate can price several shortages without double counting. -/
namespace ReserveStaff
open Finset

variable {J W A I : Type} [Finite J] [DecidableEq W]

def enhanced (base : J → Finset W) (gain : A → J → Finset W) (plan : Finset A) (j : J) :=
  base j ∪ plan.biUnion (fun a => gain a j)

/-- A shortage witness may overestimate the current pool of workers. -/
structure Gap (base : J → Finset W) (q : ℕ) where
  jobs : Finset J
  pool : Finset W
  nonempty : jobs.Nonempty
  covers : ∀ j ∈ jobs, base j ⊆ pool
  short : pool.card < jobs.card + q

def Gap.hits {base : J → Finset W} {q : ℕ} (g : Gap base q) (gain : A → J → Finset W)
    (a : A) : Prop := ∃ j ∈ g.jobs, ∃ w ∈ gain a j, w ∉ g.pool

theorem must_hit {base : J → Finset W} {q : ℕ} (gap : Gap base q)
    (gain : A → J → Finset W) (plan : Finset A)
    (ok : Robust (enhanced base gain plan) q) :
    ∃ a ∈ plan, gap.hits gain a := by
  by_contra! h
  have inc : gap.jobs.biUnion (enhanced base gain plan) ⊆ gap.pool := by
    intro w hw
    obtain ⟨j,hj,hmem⟩ := mem_biUnion.mp hw
    rcases mem_union.mp hmem with old | new
    · exact gap.covers j hj old
    obtain ⟨a,ha,added⟩ := mem_biUnion.mp new
    by_contra bad
    exact h a ha ⟨j,hj,w,added,bad⟩
  have room := (robust_iff _ _).mp ok gap.jobs gap.nonempty
  exact gap.short.not_ge (room.trans (card_le_card inc))

/-- Prices can be split across different gaps, provided no action is charged
above its purchase cost and each action that fixes a gap pays its price. -/
theorem cost_floor {base : J → Finset W} {q : ℕ} (gain : A → J → Finset W)
    (cost : A → ℕ) (rows : Finset I) (gap : I → Gap base q)
    (price : I → ℕ) (charge : I → A → ℕ)
    (honest : ∀ a, ∑ i ∈ rows, charge i a ≤ cost a)
    (pays : ∀ i ∈ rows, ∀ a, (gap i).hits gain a → price i ≤ charge i a)
    (plan : Finset A) (ok : Robust (enhanced base gain plan) q) :
    ∑ i ∈ rows, price i ≤ ∑ a ∈ plan, cost a := by
  calc
    _ ≤ ∑ i ∈ rows, ∑ a ∈ plan, charge i a := by
      apply sum_le_sum
      intro i hi
      obtain ⟨a,ha,h⟩ := must_hit (gap i) gain plan ok
      exact (pays i hi a h).trans (single_le_sum (f := charge i) (by intros; omega) ha)
    _ = ∑ a ∈ plan, ∑ i ∈ rows, charge i a := sum_comm
    _ ≤ _ := sum_le_sum fun a _ => honest a

end ReserveStaff
#print axioms ReserveStaff.cost_floor
