import PriceBound

/-! The ten offers of river.json, listed in order. All lengths and caps
are measured in hundredths. The dual witnesses use five possible sites. -/
namespace Transect.River
open Finset

abbrev Job := Fin 10
abbrev Point := Fin 5

def lo : Job → ℕ := ![0,180,50,400,575,590,760,1000,1070,1190]
def hi : Job → ℕ := ![20,220,100,440,625,610,800,1030,1110,1200]
def bound : Job → ℕ := ![300,300,310,300,300,320,300,310,300,300]
def price : Job → ℕ := ![4,7,6,5,11,6,5,8,5,4]
def rebate : Job → ℕ := ![2,0,0,0,0,0,0,0,0,1]
def point : Point → ℕ := ![0,400,600,750,1200]
def weight : Point → ℕ := ![6,1,4,1,5]
def purchase : Finset Job := {0,1,5,6,8,9}

def hit (i : Point) (j : Job) : Prop :=
  bound j + hi j < 600 + point i ∧ bound j + point i < 600 + lo j

instance (i : Point) : DecidablePred (hit i) := fun j => by unfold hit; infer_instance

def cost (s : Finset Job) := ∑ j ∈ s, price j

theorem dual (s : Finset Job) (hc : ∀ i, 2 ≤ (s.filter (hit i)).card) :
    31 ≤ cost s := by
  have d := Pricing.dual_bound hit s 2 weight price rebate hc (by decide +kernel)
  rw [show ∑ i,weight i = 17 by decide +kernel,show ∑ j,rebate j = 3 by decide +kernel] at d
  unfold cost
  omega

theorem total : cost purchase = 31 := by decide +kernel

noncomputable def low (j : Job) : ℝ := (lo j : ℝ) / 100
noncomputable def high (j : Job) : ℝ := (hi j : ℝ) / 100
noncomputable def limit (j : Job) : ℝ := (bound j : ℝ) / 100
noncomputable def pointAt (i : Point) : ℝ := (point i : ℝ) / 100

theorem ordered (j : Job) : low j ≤ high j := by
  have d : ∀ j, lo j ≤ hi j := by decide
  unfold low high
  exact div_le_div_of_nonneg_right (by exact_mod_cast d j) (by norm_num)

def block (x : ℝ) (j : Job) : Prop := limit j + max (x-low j) (high j-x) < 6

theorem connects (i : Point) (j : Job) : hit i j ↔ block (pointAt i) j := by
  have h1 : bound j + hi j < 600 + point i ↔
      (bound j : ℝ) + hi j < 600 + (point i : ℝ) := by norm_cast
  have h2 : bound j + point i < 600 + lo j ↔
      (bound j : ℝ) + point i < 600 + (lo j : ℝ) := by norm_cast
  unfold hit block pointAt limit high low
  rw [h1,h2]
  conv_rhs => rw [← lt_sub_iff_add_lt',max_lt_iff]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

#print axioms dual
#print axioms total
#print axioms connects
end Transect.River
