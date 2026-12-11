import Mathlib

/-! Six-terminal reliability comparison for Landgren and Steif, Conjecture 2.
Finite coefficient grouping uses the same connected-subset sum as the LTS statement. -/
namespace SixTerminal
open Finset

theorem group_by_size {m : ℕ} (connected : Finset (Fin m) → Prop)
    [DecidablePred connected] (p : ℝ) :
    (∑ s ∈ (univ : Finset (Fin m)).powerset,
      if connected s then p^s.card*(1-p)^(m-s.card) else 0) =
    ∑ j ∈ range (m+1),
      ((((univ : Finset (Fin m)).powerset.filter (fun s => connected s ∧ s.card=j)).card : ℕ) : ℝ)
        * (p^j*(1-p)^(m-j)) := by
  classical
  symm
  calc
    _ = ∑ j ∈ range (m+1), ∑ s ∈ (univ : Finset (Fin m)).powerset,
        if connected s ∧ s.card=j then p^j*(1-p)^(m-j) else 0 := by
      apply sum_congr rfl
      intro j _
      rw [← sum_filter]
      simp [nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      have hs : s.card ∈ range (m+1) := by
        have H := card_le_univ s
        simpa using H
      by_cases h : connected s
      · simp [h,hs]
      · simp [h]

structure Profile where
  c5 : ℕ
  c6 : ℕ
  c7 : ℕ
  c8 : ℕ
  c9 : ℕ
  c10 : ℕ
  c11 : ℕ
deriving DecidableEq, Repr

def Profile.vals (r : Profile) : Fin 7 → ℕ :=
  ![r.c5,r.c6,r.c7,r.c8,r.c9,r.c10,r.c11]

def high : Profile := ⟨224,370,310,163,55,11,1⟩
def low : Profile := ⟨225,368,309,163,55,11,1⟩

def Below (a b : Profile) : Prop :=
  a.c5≤b.c5 ∧ a.c6≤b.c6 ∧ a.c7≤b.c7 ∧ a.c8≤b.c8 ∧ a.c9≤b.c9 ∧
  a.c10≤b.c10 ∧ a.c11≤b.c11

instance (a b : Profile) : Decidable (Below a b) := inferInstanceAs (Decidable (_ ∧ _))

def basis (i : Fin 7) (p : ℝ) : ℝ := p^(5+i.val)*(1-p)^(6-i.val)
def reliability (a : Profile) (p : ℝ) : ℝ := ∑ i : Fin 7, a.vals i * basis i p

theorem coord_le {a b : Profile} (h : Below a b) (j : Fin 7) : a.vals j ≤ b.vals j := by
  obtain ⟨h5,h6,h7,h8,h9,h10,h11⟩ := h
  fin_cases j <;> assumption

theorem coeff_lt {a b : Profile} (h : Below a b) (ne : a ≠ b) :
    ∃ i : Fin 7, a.vals i < b.vals i := by
  by_contra! hc
  have eq (i : Fin 7) := Nat.le_antisymm (coord_le h i) (hc i)
  apply ne
  cases a
  cases b
  congr <;> first | exact eq 0 | exact eq 1 | exact eq 2 | exact eq 3 | exact eq 4 | exact eq 5 | exact eq 6

theorem basis_pos (i : Fin 7) {p : ℝ} (hp : 0 < p) (hp' : p < 1) : 0 < basis i p :=
  mul_pos (pow_pos hp _) (pow_pos (sub_pos.mpr hp') _)

theorem strictly_dominated {a b : Profile} (h : Below a b) (ne : a ≠ b)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) : reliability a p < reliability b p := by
  obtain ⟨i,hi⟩ := coeff_lt h ne
  apply sum_lt_sum
  · intro j _
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast coord_le h j) (basis_pos j hp hp').le
  · exact ⟨i,mem_univ _,mul_lt_mul_of_pos_right (by exact_mod_cast hi) (basis_pos i hp hp')⟩

theorem difference (p : ℝ) :
    reliability low p - reliability high p = p^5*(1-p)^4*(1-4*p+2*p^2) := by
  simp [reliability,low,high,Profile.vals,basis,Fin.sum_univ_succ]
  ring

noncomputable def crossing : ℝ := 1-Real.sqrt 2/2

theorem crossing_classifies {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    (reliability high p < reliability low p ↔ p < crossing) ∧
    (reliability high p = reliability low p ↔ p = crossing) ∧
    (reliability low p < reliability high p ↔ crossing < p) := by
  have s := Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  have sp := Real.sqrt_pos.mpr (show (0:ℝ)<2 by norm_num)
  have z : 1-4*p+2*p^2 = (crossing-p)*(2+Real.sqrt 2-2*p) := by
    unfold crossing
    nlinarith
  have pos : 0 < p^5*(1-p)^4*(2+Real.sqrt 2-2*p) :=
    mul_pos (mul_pos (pow_pos hp _) (pow_pos (sub_pos.mpr hp') _)) (by linarith)
  have eq : reliability low p - reliability high p =
      (p^5*(1-p)^4*(2+Real.sqrt 2-2*p))*(crossing-p) := by
    rw [difference,z]
    ring
  constructor
  · rw [← sub_pos,eq,mul_pos_iff_of_pos_left pos,sub_pos]
  constructor
  · constructor
    · intro h
      have h0 : p^5*(1-p)^4*(2+Real.sqrt 2-2*p)*(crossing-p)=0 := by linarith
      rcases mul_eq_zero.mp h0 with v|v
      · exact (pos.ne' v).elim
      · linarith
    · intro h
      rw [← h,sub_self,mul_zero] at eq
      linarith
  · constructor
    · intro h
      by_contra! hh
      have q := mul_nonneg pos.le (sub_nonneg.mpr hh)
      linarith
    · intro h
      have q := mul_neg_of_pos_of_neg pos (sub_neg.mpr h)
      linarith
end SixTerminal
