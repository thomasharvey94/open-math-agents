import SurveySites

/-! A separate survey may have uncertain positions and its own fault budget.
Each new reading can be anywhere in its window, independently of the others.
A stop can rule out a candidate peak only when every allowed position works. -/

namespace Transect.Survey
open scoped Classical
variable {I J : Type*} [Fintype I] (q : Survey I)

noncomputable def blockers (chosen : Finset J) (lo hi cap : J → ℝ) (H x : ℝ) : Finset J :=
  chosen.filter fun j => cap j + q.K * max (x - lo j) (hi j - x) < H

omit [Fintype I] in
theorem blocks_iff (chosen : Finset J) (lo hi cap : J → ℝ) (H x : ℝ) (j : J) :
    j ∈ q.blockers chosen lo hi cap H x ↔ j ∈ chosen ∧
      hi j - (H - cap j)/q.K < x ∧ x < lo j + (H - cap j)/q.K := by
  rw [blockers, Finset.mem_filter]
  have hk := q.Kpos
  have eq : cap j + q.K * max (x - lo j) (hi j - x) < H ↔
      max (x - lo j) (hi j - x) < (H-cap j)/q.K := by
    rw [lt_div_iff₀ hk]
    constructor <;> intro h <;> linarith
  rw [eq, max_lt_iff]
  constructor
  · rintro ⟨hj,hl,hr⟩
    exact ⟨hj,by linarith,by linarith⟩
  · rintro ⟨hj,hl,hr⟩
    exact ⟨hj,by linarith,by linarith⟩

/-- A peak is possible precisely when one compatible site has no more
blockers than the second survey can lose. There is no independence
assumption on which caps may fail. -/
theorem resilient_iff (chosen : Finset J) (lo hi cap : J → ℝ)
    (bounds : ∀ j ∈ chosen, lo j ≤ hi j) (hn : ∀ j ∈ chosen, 0 ≤ cap j)
    (bad : Finset I) (H : ℝ) (budget : ℕ) :
    (∃ p x f, ∃ (site : J → ℝ) (lost : Finset J), x ∈ Set.Icc 0 q.length ∧
      q.Witness bad H p x f ∧ lost ⊆ chosen ∧ lost.card ≤ budget ∧
      ∀ j ∈ chosen, site j ∈ Set.Icc (lo j) (hi j) ∧ (j ∉ lost → f (site j) ≤ cap j)) ↔
    ∃ x, x ∈ Set.Icc 0 q.length ∧
      (∃ left, q.Ordered left ∧ q.FitsBetween bad left H x x) ∧
      (q.blockers chosen lo hi cap H x).card ≤ budget := by
  constructor
  · rintro ⟨p,x,f,site,lost,hx,w,_,hc,hr⟩
    refine ⟨x,hx,q.fit_of_witness (Set.mem_Icc.mpr ⟨le_rfl,le_rfl⟩) w,?_⟩
    apply le_trans _ hc
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hj, small⟩ := Finset.mem_filter.mp hj
    obtain ⟨⟨hl, hu⟩, valid⟩ := hr j hj
    by_contra outside
    have dist : |x - site j| ≤ max (x - lo j) (hi j - x) := by
      rw [abs_le]
      constructor
      · linarith [le_max_right (x - lo j) (hi j - x)]
      · linarith [le_max_left (x - lo j) (hi j - x)]
    linarith [valid outside, w.2.2.2, w.2.1.2 x (site j),
      le_abs_self (f x - f (site j)),mul_le_mul_of_nonneg_left dist q.Kpos.le]
  · rintro ⟨x,hx,⟨left,_,h⟩,count⟩
    obtain ⟨p,y,hy,hw⟩ := q.witness_of_fit hx.1 le_rfl hx.2 h
    have eq := le_antisymm hy.2 hy.1
    subst y
    let z (j : J) := if hi j - x ≤ x - lo j then lo j else hi j
    refine ⟨p,x,_,z,q.blockers chosen lo hi cap H x,hx,hw,Finset.filter_subset _ _,count,?_⟩
    intro j hj
    constructor
    · have bounds' := bounds j hj
      simp only [z,Set.mem_Icc]
      split <;> exact ⟨by linarith, by linarith⟩
    intro good
    have peak : H ≤ cap j + q.K * max (x - lo j) (hi j - x) :=
      le_of_not_gt fun hlt => good (Finset.mem_filter.mpr ⟨hj,hlt⟩)
    have dist : max (x - lo j) (hi j - x) ≤ |x - z j| := by
      unfold z
      split
      · rename_i h'
        rw [max_eq_left h']
        exact le_abs_self _
      · rename_i h'
        rw [max_eq_right (le_of_not_ge h')]
        linarith [neg_le_abs (x - hi j)]
    refine max_le (hn j hj) ?_
    linarith [mul_le_mul_of_nonneg_left dist q.Kpos.le]

#print axioms blocks_iff
#print axioms resilient_iff
end Transect.Survey
