import ReserveDemo
import ReserveCost

/-! A fully explicit optimal intervention plan for the sample dispatch problem.
Options follow options.json. Job and worker IDs follow ReserveDemo. -/
namespace ReserveStaff.Demo
open Finset

abbrev Job := Fin 4
abbrev Worker := Fin 6
abbrev Action := Fin 8
abbrev RowID := Fin 3

def fee : Action → ℕ := ![3,4,4,9,8,6,13,11]

def offers : Action → List (Job × Worker × ℕ) :=
  ![[(0,1,16)],[(1,2,15)],[(2,3,16)],[(0,4,16)],
    [(0,5,15),(1,5,15)],[(2,5,16)],[(0,3,16),(2,3,16)],[(0,2,15),(1,2,15)]]

def adds (m : ℕ) (a : Action) (j : Job) : Finset Worker :=
  ((offers a).filterMap fun (k,w,d) => if k = j ∧ d ≤ m then some w else none).toFinset

def Works (m : ℕ) (p : Finset Action) := Robust (enhanced (onTime m) (adds m) p) 1

def spend (p : Finset Action) := ∑ a ∈ p, fee a

def demands : RowID → Finset Job := ![{0},{2},{0,1}]
def pools : RowID → Finset Worker := ![{0},{2},{0,1}]
def prices : RowID → ℕ := ![3,4,4]

-- If a single-job shortage has disappeared, use the two-job shortage at price zero.
def which (m : ℕ) (i : RowID) : RowID :=
  if (i = 0 ∧ 18 ≤ m) ∨ (i = 1 ∧ 17 ≤ m) then 2 else i

def amount (m : ℕ) (i : RowID) := if which m i = i then prices i else 0

def debit (m : ℕ) (i : RowID) (a : Action) : ℕ :=
  if ∃ j ∈ demands (which m i), ∃ w ∈ adds m a j, w ∉ pools (which m i)
  then amount m i else 0

theorem opt (m c : ℕ) (chosen : Finset Action)
    (valid : ∀ i : RowID, ∀ j ∈ demands (which m i), onTime m j ⊆ pools (which m i))
    (honest : ∀ a, ∑ i : RowID, debit m i a ≤ fee a)
    (priced : ∑ i : RowID, amount m i = c)
    (paid : spend chosen = c)
    (room : ∀ s ∈ (univ : Finset Job).powerset, s = ∅ ∨
      s.card + 1 ≤ (s.biUnion (enhanced (onTime m) (adds m) chosen)).card) :
    Works m chosen ∧ spend chosen = c ∧ ∀ plan, Works m plan → c ≤ spend plan := by
  refine ⟨(robust_iff _ _).mpr ?_,paid,?_⟩
  · intro s h
    exact (room s (mem_powerset.mpr (subset_univ s))).resolve_left h.ne_empty
  · have ne : ∀ i, (demands i).Nonempty := by decide +kernel
    have low : ∀ i, (pools i).card < (demands i).card + 1 := by decide +kernel
    let gap : RowID → Gap (onTime m) 1 := fun i =>
      ⟨demands (which m i),pools (which m i),ne _,valid i,low _⟩
    intro plan h
    rw [← priced]
    apply cost_floor (adds m) fee univ gap (amount m) (debit m) honest _ plan h
    intro i _ a hit
    unfold debit
    rw [if_pos (show ∃ j ∈ demands (which m i), ∃ w ∈ adds m a j, w ∉ pools (which m i) from hit)]

set_option maxHeartbeats 2000000 in
theorem fast : Works 16 {0,1,2} ∧ spend {0,1,2} = 11 ∧
    ∀ plan, Works 16 plan → 11 ≤ spend plan := by
  apply opt <;> decide +kernel

set_option maxHeartbeats 2000000 in
theorem middle : Works 17 {0,1} ∧ spend {0,1} = 7 ∧
    ∀ plan, Works 17 plan → 7 ≤ spend plan := by
  apply opt <;> decide +kernel

set_option maxHeartbeats 2000000 in
theorem modest : Works 18 {1} ∧ spend {1} = 4 ∧
    ∀ plan, Works 18 plan → 4 ≤ spend plan := by
  apply opt <;> decide +kernel

theorem tooFast (m : ℕ) (early : m ≤ 15) (p : Finset Action) : ¬ Works m p := by
  have original : onTime m 2 ⊆ ({2} : Finset Worker) := by
    intro w hw
    have chk : onTime 15 2 ⊆ ({2} : Finset Worker) := by decide +kernel
    apply chk
    simp only [onTime,mem_filter,mem_univ,true_and] at hw ⊢
    cases e : times 2 w with
    | none => simp [e] at hw
    | some t =>
      simp [e] at hw
      simpa using hw.trans early
  have no : ∀ a, adds m a 2 = ∅ := by
    intro a
    have h : ¬ 16 ≤ m := by omega
    fin_cases a <;> simp [adds,offers,h]
  intro ok
  have step := (robust_iff _ _).mp ok {2} (singleton_nonempty _)
  have e : (p.biUnion fun a => adds m a 2) = ∅ := by ext; simp [no]
  simp [enhanced,e] at step
  have count := card_le_card original
  rw [card_singleton] at count
  omega

end ReserveStaff.Demo
#print axioms ReserveStaff.Demo.fast
#print axioms ReserveStaff.Demo.middle
#print axioms ReserveStaff.Demo.modest
#print axioms ReserveStaff.Demo.tooFast
