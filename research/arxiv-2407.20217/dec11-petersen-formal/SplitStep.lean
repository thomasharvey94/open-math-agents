import SplitChoice

namespace OMA.S_arxiv_2407_20217.Split
open Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def shift (v : V) (p : V × V) : Option V × Option V :=
  if p.1 = v then (none, some p.2) else (some p.1, none)

def splitNet (G : Net V E) (v : V) (a b : E) : Net (Option V) (Option E)
  | none => (some v, none)
  | some i => if i = a ∨ i = b then shift v (G i) else (some (G i).1,some (G i).2)

def trace (S : Finset (Option V)) := univ.filter (fun v : V => some v ∈ S)

@[simp] theorem trace_mem {x : V} {S : Finset (Option V)} : x ∈ trace S ↔ some x ∈ S := by
  simp [trace]

private theorem shifted {p : V × V} {v : V} (touch : p.1 = v ∨ p.2 = v)
    (S : Finset (Option V)) :
    cost S (shift v p).1 (shift v p).2 + 2*cost S (some v) none*cost (trace S) p.1 p.2 =
      cost (trace S) p.1 p.2 + cost S (some v) none := by
  by_cases left : p.1 = v
  · simp only [shift,left,if_true,cost,trace_mem]
    split_ifs <;> first | decide | tauto
  · have right := touch.resolve_left left
    simp only [shift,if_neg left,cost,trace_mem,right]
    split_ifs <;> first | decide | tauto

variable {G : Net V E} {v : V} {a b : E}

theorem boundary_eq (safe : Safe G v a b) (S : Finset (Option V)) :
    let t := cost S (some v) none
    let c := fun i => cost (trace S) (G i).1 (G i).2
    boundary (splitNet G v a b) S + 2*t*(c a+c b) = boundary G (trace S) + 3*t := by
  let t := cost S (some v) none
  let c := fun i => cost (trace S) (G i).1 (G i).2
  let d := fun i => cost S (splitNet G v a b i).1 (splitNet G v a b i).2
  have da : d (some a) + 2*t*c a = c a+t := by
    simpa only [d,splitNet,true_or,if_true] using shifted safe.left S
  have db : d (some b) + 2*t*c b = c b+t := by
    simpa only [d,splitNet,or_true,if_true] using shifted safe.right S
  have tail : ∑ i ∈ (univ.erase a).erase b, d (some i) = ∑ i ∈ (univ.erase a).erase b, c i := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨ib,hi⟩ := mem_erase.mp hi
    simp [d,c,splitNet,ib,(mem_erase.mp hi).1,cost]
  change (∑ i, d i) + 2*t*(c a+c b) = (∑ i, c i) + 3*t
  rw [Fintype.sum_option,← add_sum_erase univ _ (mem_univ a),
    ← add_sum_erase (univ.erase a) _ (mem_erase.mpr ⟨safe.diff.symm,mem_univ _⟩),tail,
    ← add_sum_erase univ c (mem_univ a),
    ← add_sum_erase (univ.erase a) c (mem_erase.mpr ⟨safe.diff.symm,mem_univ _⟩)]
  change t + _ + _ = _
  linarith only [da,db]

theorem split_strong (strong : Strong G) (safe : Safe G v a b) :
    Strong (splitNet G v a b) := by
  intro S occupied proper
  have eq := boundary_eq safe S
  dsimp only at eq
  have aa : cost (trace S) (G a).1 (G a).2 ≤ 1 := by unfold cost; split <;> decide
  have bb : cost (trace S) (G b).1 (G b).2 ≤ 1 := by unfold cost; split <;> decide
  have low : boundary G (trace S) = 0 ∨ 3 ≤ boundary G (trace S) := by
    by_cases emp : trace S = ∅
    · left; simp [boundary,emp,cost]
    by_cases all : trace S = univ
    · left; simp [boundary,all,cost]
    exact Or.inr (strong (trace S) (nonempty_iff_ne_empty.mpr emp) all)
  by_cases same : some v ∈ S ↔ none ∈ S
  · rw [show cost S (some v) none = 0 by simp [cost,same]] at eq
    have nonempty : (trace S).Nonempty := by
      obtain ⟨x,hx⟩ := occupied
      cases x with
      | none => exact ⟨v,trace_mem.mpr (same.mpr hx)⟩
      | some i => exact ⟨i,trace_mem.mpr hx⟩
    have notall : trace S ≠ univ := by
      intro all
      have any (i : V) : some i ∈ S := trace_mem.mp (by rw [all]; simp)
      apply proper
      apply eq_univ_of_forall
      rintro (_|i)
      · exact same.mp (any v)
      · exact any i
    have := strong _ nonempty notall
    omega
  rw [show cost S (some v) none = 1 by simp [cost,same]] at eq
  have ca : cost (trace S) (G a).1 (G a).2 ≤ boundary G (trace S) :=
    single_le_sum (f:=fun i => cost (trace S) (G i).1 (G i).2) (fun _ _ => Nat.zero_le _) (mem_univ a)
  have cb : cost (trace S) (G b).1 (G b).2 ≤ boundary G (trace S) :=
    single_le_sum (f:=fun i => cost (trace S) (G i).1 (G i).2) (fun _ _ => Nat.zero_le _) (mem_univ b)
  by_contra! bad
  have small : boundary G (trace S) = 3 := by omega
  have one : cost (trace S) (G a).1 (G a).2 = 1 := by omega
  have two : cost (trace S) (G b).1 (G b).2 = 1 := by omega
  by_cases inside : v ∈ trace S
  · have flip (x y) : cost (trace S)ᶜ x y = cost (trace S) x y := by
      simp only [cost,mem_compl]
      split_ifs <;> first | rfl | tauto
    have three : boundary G (trace S)ᶜ = 3 := by simpa only [boundary,flip] using small
    exact safe.avoid _ (notMem_compl.mpr inside) three (by rw [flip,one]) (by rw [flip,two])
  exact safe.avoid _ inside small one two

end OMA.S_arxiv_2407_20217.Split
#print axioms OMA.S_arxiv_2407_20217.Split.split_strong
