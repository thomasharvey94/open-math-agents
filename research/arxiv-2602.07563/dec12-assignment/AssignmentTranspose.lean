import AssignFlux

namespace Assignment.Flux
noncomputable section
open Finset

variable {k i m n : ℕ} {z : ℂ} {L T : ℕ → ℕ → ℂ}

private theorem before (i : ℕ) (f : ℕ → ℂ) :
    (∑ j ∈ range (i+1), if j < i then f j else 0) = ∑ j ∈ range i, f j := by
  rw [sum_range_succ,if_neg (lt_irrefl _),add_zero]
  exact sum_congr rfl (fun j hj => if_pos (mem_range.mp hj))

private theorem after (i : ℕ) (f : ℕ → ℂ) :
    (∑ j ∈ range (i+1), if 0 < j then f (j-1) else 0) = ∑ j ∈ range i, f j := by
  rw [sum_range_succ']
  simp

def flow (k m : ℕ) (z : ℂ) (L T : ℕ → ℕ → ℂ) (i : ℕ) :=
  (∑ j ∈ range (i+1), V k m z L T i j) + ∑ j ∈ range (i+1), D k z L T i j

theorem row (a : Table k m n z L) (b : Table k n m z T)
    (km : k ≤ m) (kn : k ≤ n) (ik : i ≤ k) :
    (if i = 0 then T k k else flow k m z L T (i-1)) =
      (if i < k then flow k m z L T i else L k k) := by
  have e := sum_congr (s₁:=range (i+1)) rfl (fun j hj =>
    (enter (T:=T) a km (Nat.le_of_lt_succ (mem_range.mp hj)) ik).symm.trans
    (leave b km kn (Nat.le_of_lt_succ (mem_range.mp hj)) ik))
  simp only [sum_add_distrib,before] at e
  rw [after i (fun j => H k n z L T i j + D k z L T (i-1) j), sum_add_distrib] at e
  have endpt : (∑ j ∈ range (i+1), if j = k then L k k else 0) =
      if i = k then L k k else 0 := by
    simp [mem_range,show k < i+1 ↔ i=k by omega]
  rw [endpt] at e
  have src : (∑ _j ∈ range (i+1), if i = 0 then T k k else 0) =
      if i = 0 then T k k else 0 := by
    by_cases h : i = 0
    · simp [h]
    · simp [h]
  rw [src] at e
  have out : (∑ j ∈ range (i+1), if i < k then V k m z L T i j + D k z L T i j else 0) =
      if i < k then flow k m z L T i else 0 := by
    by_cases h : i < k <;> simp [h,flow,sum_add_distrib]
  rw [out] at e
  have prev : (∑ j ∈ range i, V k m z L T (i-1) j) + (∑ j ∈ range i, D k z L T (i-1) j)
      + (if i=0 then T k k else 0) = (if i=0 then T k k else flow k m z L T (i-1)) := by
    cases i <;> simp [flow]
  rw [← prev]
  rcases ik.eq_or_lt with eq|lt
  · rw [if_neg (by omega : ¬i < k),if_pos eq] at e
    rw [if_neg (by omega : ¬i < k)]
    linear_combination e
  · rw [if_pos lt,if_neg lt.ne] at e
    rw [if_pos lt]
    linear_combination e

end
end Assignment.Flux

namespace Assignment
theorem Table.transpose {k m n : ℕ} {z : ℂ} {L T : ℕ → ℕ → ℂ}
    (a : Table k m n z L) (b : Table k n m z T) (km : k ≤ m) (kn : k ≤ n) :
    L k k = T k k := by
  have ind (i : ℕ) (hi : i ≤ k) :
      T k k = if i < k then Flux.flow k m z L T i else L k k := by
    induction i with
    | zero => simpa using Flux.row a b km kn hi
    | succ i ih =>
      have old := ih (by omega)
      rw [if_pos (show i < k by omega)] at old
      exact old.trans (by simpa using Flux.row a b km kn hi)
  simpa using (ind k le_rfl).symm
end Assignment
#print axioms Assignment.Table.transpose
