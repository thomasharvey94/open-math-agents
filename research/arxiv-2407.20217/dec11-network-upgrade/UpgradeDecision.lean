import Mathlib

/-! Exact decision among the eight recorded six-node profiles. The ten ordinary links
survive independently with probability p and the exceptional link with probability q.
Profile numbers are the one-based positions in profiles.json. -/
namespace UpgradeDecision

inductive Profile | p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8
  deriving DecidableEq, Repr

open Profile

/-- Coefficients count connected subsets of k surviving ordinary links,
k = 4,…,10. All four smaller counts are zero in every profile. -/
private def bern (p c4 c5 c6 c7 c8 c9 c10 : ℝ) : ℝ :=
  c4*p^4*(1-p)^6 + c5*p^5*(1-p)^5 + c6*p^6*(1-p)^4 +
  c7*p^7*(1-p)^3 + c8*p^8*(1-p)^2 + c9*p^9*(1-p) + c10*p^10

def absent : Profile → ℝ → ℝ
  | .p1, p => bern p 0 130 176 116 45 10 1
  | .p2, p => bern p 0 128 176 116 45 10 1
  | .p3, p => bern p 0 120 163 110 44 10 1
  | .p4, p => bern p 0 114 161 110 44 10 1
  | .p5, p => bern p 0 135 177 116 45 10 1
  | .p6, p => bern p 0 130 176 116 45 10 1
  | .p7, p => bern p 0 115 159 109 44 10 1
  | .p8, p => bern p 0 100 146 104 43 10 1

def present : Profile → ℝ → ℝ
  | .p1, p => bern p 94 194 194 118 45 10 1
  | .p2, p => bern p 96 194 194 118 45 10 1
  | .p3, p => bern p 104 207 200 119 45 10 1
  | .p4, p => bern p 110 209 200 119 45 10 1
  | .p5, p => bern p 90 191 193 118 45 10 1
  | .p6, p => bern p 95 192 193 118 45 10 1
  | .p7, p => bern p 110 209 200 119 45 10 1
  | .p8, p => bern p 125 222 205 120 45 10 1

def R (i : Profile) (p q : ℝ) := (1-q)*absent i p + q*present i p
def Best (i : Profile) (p q : ℝ) := ∀ j, R j p q ≤ R i p q

noncomputable def threshold : ℝ := 1 - 1/Real.sqrt 2
noncomputable def q₁ (p : ℝ) := p*(5-4*p)/(2*(2-p^2))
noncomputable def q₃ (p : ℝ) := p*(2-p)*(4*p^2-10*p+7)/((p^2-3*p+3)*(2*p^2-6*p+5))

private def rate : Profile → ℝ → ℝ
  | .p1,u => 2*u^4+10*u^3+11*u^2+6*u+2
  | .p2,u => 2*u^4+8*u^3+11*u^2+6*u+2
  | .p3,u => 2*u^4+8*u^3+7*u^2+3*u+1
  | .p4,u => 2*u^4+4*u^3+5*u^2+3*u+1
  | .p5,u => 14*u^3+13*u^2+6*u+2
  | .p6,u => 10*u^3+12*u^2+6*u+2
  | .p7,u => 6*u^3+6*u^2+2*u+1
  | .p8,_ => 0

private def level : Profile → ℝ → ℝ
  | .p1,p | .p2,p | .p3,p | .p4,p => p*(1-p)^2*(1-2*(1-p)^2)
  | _,_ => 0

private def score (i : Profile) (p q : ℝ) := level i p + (p-q)*rate i (1-p)

private theorem score_model (i : Profile) (p q : ℝ) :
    R i p q = R p8 p q + p^4*(1-p)^2*score i p q := by
  cases i <;> unfold R <;> simp only [absent,present,bern,score,level,rate] <;> ring

private def weakRep : Profile → Profile
  | .p1 | .p2 | .p3 | .p4 => .p1
  | _ => .p5

private def strongRep : Profile → Profile
  | .p1 | .p2 | .p3 | .p4 => .p4
  | _ => .p8

private theorem weak_reduction (i : Profile) {p q : ℝ} (h : q≤p) (hu : 0≤1-p) :
    score i p q ≤ score (weakRep i) p q := by
  have hrate (u : ℝ) (hu : 0≤u) : rate i u ≤ rate (weakRep i) u := by
    cases i <;> simp only [weakRep,rate] <;> apply sub_nonneg.mp <;> ring_nf <;> positivity
  have same : level i p = level (weakRep i) p := by cases i <;> rfl
  unfold score
  rw [same]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hrate _ hu) (sub_nonneg.mpr h))

private theorem strong_reduction (i : Profile) {p q : ℝ} (h : p≤q) (hu : 0≤1-p) :
    score i p q ≤ score (strongRep i) p q := by
  have hrate (u : ℝ) (hu : 0≤u) : rate (strongRep i) u ≤ rate i u := by
    cases i <;> simp only [strongRep,rate] <;> apply sub_nonneg.mp <;> ring_nf <;> positivity
  have same : level i p = level (strongRep i) p := by cases i <;> rfl
  unfold score
  rw [same]
  exact add_le_add le_rfl (mul_le_mul_of_nonpos_left (hrate _ hu) (sub_nonpos.mpr h))

private theorem from_score (w : Profile) {p q : ℝ} (best : ∀ i, score i p q ≤ score w p q) :
    Best w p q := by
  intro i
  rw [score_model i,score_model w]
  gcongr
  exact best i

private theorem best_weak {w : Profile} {p q : ℝ} (h : q≤p) (hu : 0≤1-p)
    (one : score p1 p q ≤ score w p q) (five : score p5 p q ≤ score w p q) :
    Best w p q := by
  apply from_score
  intro i
  apply (weak_reduction i h hu).trans
  cases i <;> first | exact one | exact five

private theorem best_strong {w : Profile} {p q : ℝ} (h : p≤q) (hu : 0≤1-p)
    (four : score p4 p q ≤ score w p q) (eight : score p8 p q ≤ score w p q) :
    Best w p q := by
  apply from_score
  intro i
  apply (strong_reduction i h hu).trans
  cases i <;> first | exact four | exact eight

private def den₁ (p : ℝ) := 2*(2-p^2)
private def den₃ (p : ℝ) := (p^2-3*p+3)*(2*p^2-6*p+5)

private theorem denominators {p : ℝ} (hp : 0<p) (hP : p<1) :
    0 < den₁ p ∧ 0 < den₃ p := by
  let u := 1-p
  have hu : 0<u := sub_pos.mpr hP
  have h₁ : den₁ p = 2*(1+(1-p)*(1+p)) := by unfold den₁; ring
  have h₃ : den₃ p = 2*u^4+4*u^3+5*u^2+3*u+1 := by unfold den₃ u; ring
  rw [h₁,h₃]
  constructor <;> positivity

private theorem crossings {p q : ℝ} (hp : 0<p) (hP : p<1) :
    (q≤q₁ p → score p1 p q ≤ score p5 p q) ∧
    (q₁ p≤q → score p5 p q ≤ score p1 p q) ∧
    (q≤q₃ p → score p8 p q ≤ score p4 p q) ∧
    (q₃ p≤q → score p4 p q ≤ score p8 p q) := by
  obtain ⟨h₁,h₃⟩ := denominators hp hP
  have ident₁ : score p5 p q - score p1 p q =
      (1-p)^2*(p*(5-4*p)-q*den₁ p) := by simp [score,level,rate,den₁]; ring
  have ident₃ : score p4 p q - score p8 p q =
      p*(2-p)*(4*p^2-10*p+7)-q*den₃ p := by simp [score,level,rate,den₃]; ring
  refine ⟨?_,?_,?_,?_⟩ <;> intro h
  · have h' := (le_div_iff₀ h₁).mp h
    exact sub_nonneg.mp (ident₁ ▸ mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h'))
  · have h' := (div_le_iff₀ h₁).mp h
    exact sub_nonpos.mp (ident₁ ▸ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr h'))
  · have h' := (le_div_iff₀ h₃).mp h
    exact sub_nonneg.mp (ident₃ ▸ sub_nonneg.mpr h')
  · have h' := (div_le_iff₀ h₃).mp h
    exact sub_nonpos.mp (ident₃ ▸ sub_nonpos.mpr h')

private theorem transition_order {p : ℝ} (hp : 0<p) (hP : p<1) :
    (p ≤ threshold → p ≤ q₁ p ∧ q₃ p ≤ p) ∧
    (threshold ≤ p → q₁ p ≤ p ∧ p ≤ q₃ p) := by
  obtain ⟨h₁,h₃⟩ := denominators hp hP
  have sqr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have rpos : 0 < Real.sqrt 2 := by positivity
  have half : 1/Real.sqrt 2=Real.sqrt 2/2 := by
    apply (div_eq_iff (ne_of_gt rpos)).2
    nlinarith only [sqr]
  have id₁ : p*(5-4*p)-p*den₁ p=p*(2*(1-p)^2-1) := by unfold den₁; ring
  have id₃ : p*den₃ p-p*(2-p)*(4*p^2-10*p+7)=p*(1-p)^2*(2*(1-p)^2-1) := by
    unfold den₃; ring
  unfold threshold
  rw [half]
  constructor <;> intro h
  · have hsq := mul_self_le_mul_self (show 0 ≤ Real.sqrt 2/2 by positivity)
        (show Real.sqrt 2/2 ≤ 1-p by linarith)
    have c : 0 ≤ 2*(1-p)^2-1 := by nlinarith only [hsq,sqr]
    constructor
    · apply (le_div_iff₀ h₁).2
      linarith only [id₁,mul_nonneg hp.le c]
    · apply (div_le_iff₀ h₃).2
      linarith only [id₃,mul_nonneg (mul_nonneg hp.le (sq_nonneg (1-p))) c]
  · have hsq := mul_self_le_mul_self (show 0≤1-p by linarith)
        (show 1-p ≤ Real.sqrt 2/2 by linarith)
    have c : 2*(1-p)^2-1 ≤ 0 := by nlinarith only [hsq,sqr]
    constructor
    · apply (div_le_iff₀ h₁).2
      linarith only [id₁,mul_nonpos_of_nonneg_of_nonpos hp.le c]
    · apply (le_div_iff₀ h₃).2
      linarith only [id₃,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp.le (sq_nonneg (1-p))) c]

/-- Complete decision table among the eight numbered profiles. Closed comparisons
retain both optimal choices at each boundary. The profile enumeration is a separate
finite combinatorial calculation. -/
theorem optimal_upgrade {p q : ℝ} (hp : 0<p) (hP : p<1) (_hq : 0<q) (_hQ : q<1) :
    (p≤threshold → (q≤p → Best p5 p q) ∧ (p≤q → Best p8 p q)) ∧
    (threshold≤p →
      (q≤q₁ p → Best p5 p q) ∧
      (q₁ p≤q → q≤p → Best p1 p q) ∧
      (p≤q → q≤q₃ p → Best p4 p q) ∧
      (q₃ p≤q → Best p8 p q)) := by
  have hu : 0≤1-p := sub_nonneg.mpr hP.le
  obtain ⟨five,one,four,eight⟩ := crossings (q:=q) hp hP
  obtain ⟨low,high⟩ := transition_order hp hP
  constructor
  · intro h
    obtain ⟨h₁,h₃⟩ := low h
    exact ⟨fun hq => best_weak hq hu (five (hq.trans h₁)) le_rfl,
      fun hq => best_strong hq hu (eight (h₃.trans hq)) le_rfl⟩
  · intro h
    obtain ⟨h₁,h₃⟩ := high h
    exact ⟨fun hq => best_weak (hq.trans h₁) hu (five hq) le_rfl,
      fun hq hqp => best_weak hqp hu le_rfl (one hq),
      fun hpq hq => best_strong hpq hu le_rfl (four hq),
      fun hq => best_strong (h₃.trans hq) hu (eight hq) le_rfl⟩

/-- At equal ordinary and exceptional survival, all four profiles within each
of the two groups tie. The decision table identifies the best group. -/
theorem equal_survival_ties (p : ℝ) :
    R p1 p p = R p2 p p ∧ R p1 p p = R p3 p p ∧ R p1 p p = R p4 p p ∧
    R p5 p p = R p6 p p ∧ R p5 p p = R p7 p p ∧ R p5 p p = R p8 p p := by
  have value (i : Profile) :
      R i p p = R p8 p p + p^4*(1-p)^2*level i p := by
    calc R i p p = _ := score_model i p p
         _ = _ := by simp [score]
  have same {i j : Profile} (h : level i p = level j p) : R i p p = R j p p := by
    calc R i p p = _ := value i
         _ = _ := congrArg (fun s => R p8 p p + p^4*(1-p)^2*s) h
         _ = R j p p := (value j).symm
  exact ⟨same rfl,same rfl,same rfl,same rfl,same rfl,same rfl⟩

theorem threshold_tie (i : Profile) : R i threshold threshold = R p8 threshold threshold := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h : 1 - 2*(1-threshold)^2 = 0 := by
    unfold threshold
    field_simp
    nlinarith only [hs]
  calc R i threshold threshold = _ := score_model i _ _
       _ = _ := by cases i <;> simp [score,level,h]

end UpgradeDecision
