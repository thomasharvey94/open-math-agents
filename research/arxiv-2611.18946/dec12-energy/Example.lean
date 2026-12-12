import GridCap
import Optimality
import Robust

/-! # Four one-hour slots, in kWh. This is a synthetic illustration. -/
namespace Storage.Example
noncomputable section
open Finset

def demand : Trace
  | 0 => 4
  | 1 => 10
  | 2 => 2
  | 3 => 8
  | _ => 0

def small : Trace
  | 0 => 1
  | 1 => 2
  | 2 => 0
  | 3 => 2
  | _ => 1

def prices : Trace
  | 0 => 5
  | 1 => 5
  | 2 => 8
  | 3 => 4
  | _ => 7

theorem mean : average demand 4 = 6 := by
  norm_num [average,total,sum_range_succ,demand]

theorem top : high demand 4 = 2 := by
  apply le_antisymm
  · apply sup'_le
    intro i hi
    have lim := mem_range.mp hi
    interval_cases i <;> norm_num [swing,mean,total,sum_range_succ,demand]
  · have e : swing demand 4 2 = 2 := by norm_num [swing,mean,total,sum_range_succ,demand]
    exact e.ge.trans (le_high _ (by decide : 2 ≤ 4))

theorem bottom : low demand 4 = -2 := by
  apply le_antisymm
  · have e : swing demand 4 1 = -2 := by norm_num [swing,mean,total,sum_range_succ,demand]
    exact (low_le _ (by decide : 1 ≤ 4)).trans e.le
  · apply le_inf'
    intro i hi
    have lim := mem_range.mp hi
    interval_cases i <;> norm_num [swing,mean,total,sum_range_succ,demand]

private theorem rates (C D : ℝ) :
    (∀ t, t < 4 → -C ≤ demand t - average demand 4 ∧ demand t - average demand 4 ≤ D)
      ↔ 4 ≤ C ∧ 4 ≤ D := by
  rw [mean]
  constructor
  · intro h
    have a := h 2 (by decide)
    have b := h 1 (by decide)
    norm_num [demand] at a b
    constructor <;> linarith
  · rintro ⟨hC,hD⟩ t ht
    interval_cases t <;> norm_num [demand] <;> constructor <;> linarith

/-- A flat import of 6 across the four slots needs 4 kWh, 4 kW charging
and 4 kW discharging. All three conditions are necessary and sufficient. -/
theorem size_test (B C D : ℝ) :
    (∃ x, Schedule 4 B C D x ∧ Flat 4 demand x) ↔ 4 ≤ C ∧ 4 ≤ D ∧ 4 ≤ B := by
  rw [capacity_iff (by decide),rates,capacity,top,bottom]
  norm_num [and_assoc]

theorem start_test (start : ℝ) :
    (∃ x, Schedule 4 4 4 4 x ∧ x 0 = start ∧ Flat 4 demand x) ↔ start = 2 := by
  rw [starting_band (by decide),rates,top,bottom]
  norm_num
  constructor
  · rintro ⟨l,h⟩; linarith
  · rintro rfl; constructor <;> linarith

theorem certificate : Certificate 4 2 4 4 demand small prices := by
  constructor
  · constructor
    · intro t ht; interval_cases t <;> norm_num [small]
    · intro t ht; interval_cases t <;> norm_num [small,output]
    · norm_num [small]
  all_goals
    intro t ht
    interval_cases t <;> norm_num [prices,demand,grid,output,small]

theorem optimum_score : score 4 demand small = 154 := by
  norm_num [score,sum_range_succ,demand,grid,output,small]

theorem less_capacity (x : Trace) (alt : Schedule 4 2 4 4 x) (init : x 0 = 1) :
    154 ≤ score 4 demand x ∧ 10 ≤ mismatch 4 demand x ∧
      (score 4 demand x = 154 → ∀ i, i ≤ 4 → x i = small i) := by
  have e : x 0 = small 0 := init
  have opt := certificate.optimal alt (Or.inl e)
  rw [optimum_score] at opt
  have formula := alt.score_identity (by decide) demand
  rw [mean] at formula
  norm_num at formula
  exact ⟨opt,by linarith,fun tie => certificate.unique_trace alt e (tie.trans optimum_score.symm)⟩

/-- No grid export. An 8 kW peak is exactly achievable with the smaller battery. -/
theorem peak_test (cap : ℝ) :
    (∃ x, Fits 4 2 4 4 1 demand (fun _ => 0) (fun _ => cap) x) ↔ 8 ≤ cap := by
  constructor
  · rintro ⟨x,s,_,bands⟩
    have u := (bands 1 (by decide)).2
    norm_num [grid,demand,output] at u
    linarith [(s.energy 1 (by decide)).2,(s.energy 2 (by decide)).1]
  · intro h
    refine ⟨small,certificate.feasible,rfl,?_⟩
    intro i hi
    interval_cases i <;> norm_num [grid,demand,output,small] <;> linarith

open Robust

def forecasts (cap : ℝ) : List Slot :=
  [⟨3,5,by norm_num,0,cap⟩,⟨9,11,by norm_num,0,cap⟩,
   ⟨1,3,by norm_num,0,cap⟩,⟨7,9,by norm_num,0,cap⟩]

theorem robust_peak : Viable 2 4 4 1 (forecasts 9) 1 := by
  rw [← plan_iff]
  norm_num [plan,back,forecasts,Interval.contains,max_def,min_def]

theorem robust_needed {cap : ℝ} (works : Viable 2 4 4 1 (forecasts cap) 1) :
    9 ≤ cap := by
  simp only [forecasts,Viable] at works
  obtain ⟨a,_,_,aHi,second⟩ := works.2.2 5 (by norm_num) le_rfl
  obtain ⟨b,⟨_,_,_,gridHi⟩,bLo,_⟩ := second 11 (by norm_num) le_rfl
  linarith

/-- Raising the cap preserves every strategy. -/
private theorem raise_cap {ss : List Slot} {x P : ℝ}
    (fits : ∀ s ∈ ss, s.cap ≤ P) (ok : Viable 2 4 4 1 ss x) :
    Viable 2 4 4 1 (ss.map (fun s => {s with cap := P})) x := by
  induction ss generalizing x with
  | nil => exact ok
  | cons s ss ih =>
    simp only [List.map_cons,Viable] at ok ⊢
    refine ⟨ok.1,ok.2.1,?_⟩
    intro d l h
    obtain ⟨y,⟨a,b,c,e⟩,future⟩ := ok.2.2 d l h
    exact ⟨y,⟨a,b,c,e.trans (fits s (by simp))⟩,
      ih (fun t ht => fits t (List.mem_cons_of_mem _ ht)) future⟩

/-- If every load can change independently by up to 1 kWh after the
preceding dispatch, the least guaranteed cap rises from 8 to 9 kW. -/
theorem robust_test (P : ℝ) : Viable 2 4 4 1 (forecasts P) 1 ↔ 9 ≤ P := by
  constructor
  · exact robust_needed
  · intro hp
    have fits : ∀ s ∈ forecasts 9, s.cap ≤ P := by
      intro s hs
      simp [forecasts] at hs
      rcases hs with rfl|rfl|rfl|rfl <;> exact hp
    exact raise_cap fits robust_peak

end
end Storage.Example
#print axioms Storage.Example.size_test
#print axioms Storage.Example.start_test
#print axioms Storage.Example.less_capacity
#print axioms Storage.Example.peak_test
#print axioms Storage.Example.robust_test

