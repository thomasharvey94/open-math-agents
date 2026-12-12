import RiverBands
import RiverOffers

/-! Direct certificate from the raw seven windows and ten offered follow-ups.
A surviving peak is a threshold breach under at most one bad original
reading and at most r bad follow-ups. The original field is unchanged.
The offers need not report from exact coordinates. -/

namespace Transect.River
open Transect.Plan Transect.Demo Finset
open scoped Classical

set_option maxHeartbeats 1500000

def Survives (r : ℕ) (s : Finset Job) : Prop :=
  ∃ (x : ℝ) (p : Fin 8 → ℝ) (b : Fin 8) (f : ℝ → ℝ)
    (site : Job → ℝ) (lost : Finset Job),
    0 ≤ x ∧ x ≤ 12 ∧ Windows p ∧ q.Regular f ∧ Fits p f b ∧ 6 ≤ f x ∧
    lost ⊆ s ∧ lost.card ≤ r ∧
    ∀ j ∈ s, site j ∈ Set.Icc (low j) (high j) ∧ (j ∉ lost → f (site j) ≤ limit j)

theorem criterion (r : ℕ) (s : Finset Job) :
    Survives r s ↔ ∃ x, Bands x ∧ (s.filter (block x)).card ≤ r := by
  constructor
  · rintro ⟨x,p,b,f,z,lost,hx,hx',hp,hf,hb,hh,_,hc,h⟩
    have compatible : AtSite x := by
      refine ⟨hx,hx',p,b,hp,?_⟩
      intro i hi he
      linarith [hb i hi he,slope hf x (p i)]
    refine ⟨x,locate compatible,le_trans (Finset.card_le_card ?_) hc⟩
    intro j hj
    obtain ⟨hj,small⟩ := Finset.mem_filter.mp hj
    obtain ⟨⟨hl,hu⟩,good⟩ := h j hj
    by_contra outside
    have dist : |x-z j| ≤ max (x-low j) (high j-x) := by
      rw [abs_le]
      constructor
      · linarith [le_max_right (x-low j) (high j-x)]
      · linarith [le_max_left (x-low j) (high j-x)]
    unfold block at small
    linarith [slope hf x (z j),good outside]
  · rintro ⟨x,hx,count⟩
    obtain ⟨hl,hu,p,b,hp,hr⟩ := exists_at hx
    let z (j : Job) := if high j-x ≤ x-low j then low j else high j
    refine ⟨x,p,b,q.tent x 6,z,s.filter (block x),hl,hu,hp,
      q.tent_regular _ _,?_,?_,Finset.filter_subset _ _,count,?_⟩
    · intro i hi he
      change max 0 (6-1*|x-p i|) ≤ cap i
      have hn : 0 ≤ cap i := by unfold cap; split <;> norm_num
      exact max_le hn (by linarith [hr i hi he])
    · norm_num [Survey.tent]
    · intro j hj
      constructor
      · have hz := ordered j
        simp only [z,Set.mem_Icc]
        split <;> exact ⟨by linarith,by linarith⟩
      intro valid
      have peak : 6 ≤ limit j + max (x-low j) (high j-x) :=
        le_of_not_gt fun lt => valid (Finset.mem_filter.mpr ⟨hj,lt⟩)
      have dist : max (x-low j) (high j-x) ≤ |x-z j| := by
        unfold z
        split
        · rename_i h'
          rw [max_eq_left h']
          exact le_abs_self _
        · rename_i h'
          rw [max_eq_right (le_of_not_ge h')]
          linarith [neg_le_abs (x-high j)]
      change max 0 (6-1*|x-z j|) ≤ limit j
      exact max_le (by unfold limit; positivity) (by linarith)

/-- The point function lists the left endpoints of all five bands, including
the three singletons. These are their corresponding right endpoints. -/
def tip : Point → ℕ := ![0,450,600,800,1200]
noncomputable def tipAt (i : Point) : ℝ := (tip i : ℝ)/100

theorem within {x : ℝ} (h : Bands x) : ∃ i, pointAt i ≤ x ∧ x ≤ tipAt i := by
  rcases h with rfl|⟨hl,hu⟩|rfl|⟨hl,hu⟩|rfl
  · exact ⟨0,by norm_num [pointAt,point,tipAt,tip]⟩
  · refine ⟨1,?_⟩
    norm_num [pointAt,point,tipAt,tip]
    constructor <;> linarith
  · exact ⟨2,by norm_num [pointAt,tipAt,show point 2 = 600 by rfl,show tip 2 = 600 by rfl]⟩
  · refine ⟨3,?_⟩
    norm_num [pointAt,tipAt,show point 3 = 750 by rfl,show tip 3 = 800 by rfl]
    constructor <;> linarith
  · exact ⟨4,by norm_num [pointAt,tipAt,show point 4 = 1200 by rfl,show tip 4 = 1200 by rfl]⟩

/-- For this particular menu, any check covering a band's left endpoint
also covers that entire band, including its right endpoint. -/
theorem across (i : Point) (j : Job) {x : ℝ} (hx : pointAt i ≤ x) (hy : x ≤ tipAt i)
    (h : hit i j) : block x j := by
  have fits : ∀ i j, hit i j → bound j + tip i < 600 + lo j := by decide +kernel
  have up : (bound j : ℝ) + tip i < 600 + (lo j : ℝ) := by exact_mod_cast fits i j h
  have down : (bound j : ℝ) + hi j < 600 + (point i : ℝ) := by exact_mod_cast h.1
  unfold pointAt at hx
  unfold tipAt at hy
  unfold block limit low high
  rw [← lt_sub_iff_add_lt',max_lt_iff]
  constructor <;> linarith

theorem finite_test (r : ℕ) (s : Finset Job) : ¬ Survives r s ↔
    ∀ i, r+1 ≤ (s.filter (hit i)).card := by
  constructor
  · intro h i
    have hx : Bands (pointAt i) := by
      fin_cases i <;> norm_num [Bands,pointAt,point]
    have e : s.filter (hit i) = s.filter (block (pointAt i)) := by
      ext j
      simp only [Finset.mem_filter,connects]
    rw [e]
    by_contra! hbad
    exact h ((criterion r s).mpr ⟨pointAt i,hx,by omega⟩)
  · intro h survive
    obtain ⟨x,hx,thin⟩ := (criterion r s).mp survive
    obtain ⟨i,hl,hu⟩ := within hx
    have sub : s.filter (hit i) ⊆ s.filter (block x) := by
      intro j hj
      obtain ⟨hs,goal⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hs,across i j hl hu goal⟩
    have high := (h i).trans (Finset.card_le_card sub)
    omega

def prices (r : ℕ) : Set ℕ := {c | ∃ s, ¬ Survives r s ∧ cost s = c}

theorem sufficient : ¬ Survives 1 purchase := (finite_test 1 purchase).mpr (by decide +kernel)

theorem optimal : IsLeast (prices 1) 31 := by
  refine ⟨⟨purchase,sufficient,total⟩,?_⟩
  rintro _ ⟨s,h,rfl⟩
  exact dual s ((finite_test 1 s).mp h)

def trusted : Finset Job := {0,5,9}
def triple : Finset Job := {0,1,2,3,5,6,7,8,9}

theorem none_lost : IsLeast (prices 0) 14 := by
  refine ⟨⟨trusted,(finite_test 0 trusted).mpr (by decide +kernel),by decide +kernel⟩,?_⟩
  rintro _ ⟨s,h,rfl⟩
  have hc := (finite_test 0 s).mp h
  let w : Point → ℕ := ![4,3,2,1,4]
  let pay : Job → ℕ := fun _ => 0
  have ok : ∀ j, (∑ i, if hit i j then w i else 0) ≤ price j + pay j := by
    unfold w pay
    decide +kernel
  have d := Pricing.dual_bound hit s 1 w price pay hc ok
  rw [show ∑ i,w i = 14 by unfold w; decide +kernel,
    show ∑ j,pay j = 0 by unfold pay; decide +kernel] at d
  unfold cost
  omega

theorem two_lost : IsLeast (prices 2) 50 := by
  refine ⟨⟨triple,(finite_test 2 triple).mpr (by decide +kernel),by decide +kernel⟩,?_⟩
  rintro _ ⟨s,h,rfl⟩
  have hc := (finite_test 2 s).mp h
  let w : Point → ℕ := ![6,3,2,3,5]
  let pay : Job → ℕ := ![2,2,0,0,0,2,0,0,0,1]
  have ok : ∀ j, (∑ i, if hit i j then w i else 0) ≤ price j + pay j := by
    unfold w pay
    decide +kernel
  have d := Pricing.dual_bound hit s 3 w price pay hc ok
  rw [show ∑ i,w i = 19 by unfold w; decide +kernel,
    show ∑ j,pay j = 7 by unfold pay; decide +kernel] at d
  unfold cost
  omega

theorem three_or_more {r : ℕ} (h : 3 ≤ r) (s : Finset Job) : Survives r s := by
  by_contra hn
  have hc := (finite_test r s).mp hn 0
  have sub : s.filter (hit 0) ⊆ univ.filter (hit 0) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩
  have small := Finset.card_le_card sub
  rw [show (univ.filter (hit 0)).card = 3 by decide +kernel] at small
  omega

#print axioms criterion
#print axioms finite_test
#print axioms none_lost
#print axioms optimal
#print axioms two_lost
#print axioms three_or_more
end Transect.River
