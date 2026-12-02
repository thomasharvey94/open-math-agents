import Mathlib

/-!
# Exact bounded shortest-path search for a warehouse with shared capacities

Source: https://mathoverflow.net/questions/255507 (karu, CC BY-SA 3.0).
The finite search below certifies the same optimization problem that Dijkstra
solves more efficiently. Edge weights are natural numbers; common denominators
clear rational costs. A mover may revisit any permitted shelf arbitrarily.
-/
namespace WarehouseSearch
open List Finset

def run {S : Type*} (edge : S → S → Prop) (goal : S → Prop) (s : S) : List S → Prop
  | [] => goal s
  | t::ts => edge s t ∧ run edge goal t ts

def weight {S : Type*} (w : S → S → ℕ) (s : S) : List S → ℕ
  | [] => 0
  | t::ts => w s t + weight w t ts

private theorem suffix_run {S : Type*} (edge : S → S → Prop) (goal : S → Prop)
    (w : S → S → ℕ) (s t : S) (l : List S) (h : t∈s::l) (hr : run edge goal s l) :
    ∃ q, run edge goal t q ∧ (t::q).Sublist (s::l) ∧ weight w t q ≤ weight w s l := by
  induction l generalizing s with
  | nil =>
    have e : t=s := by simpa using h
    subst t; exact ⟨[],hr,List.Sublist.refl _,le_rfl⟩
  | cons z l ih =>
    rcases List.mem_cons.mp h with rfl|hn
    · exact ⟨_,hr,List.Sublist.refl _,le_rfl⟩
    · obtain ⟨q,hq,hs,hw⟩ := ih z hn hr.2
      exact ⟨q,hq,hs.cons _,by simp only [weight]; omega⟩

private theorem erase_cycles {S : Type*} (edge : S → S → Prop) (goal : S → Prop)
    (w : S → S → ℕ) (s : S) (l : List S) (h : run edge goal s l) :
    ∃ q, run edge goal s q ∧ (s::q).Nodup ∧ weight w s q ≤ weight w s l := by
  classical
  induction l generalizing s with
  | nil => exact ⟨[],h,by simp,le_rfl⟩
  | cons t l ih =>
    obtain ⟨q,hq,hn,hw⟩ := ih t h.2
    by_cases hs : s∈t::q
    · obtain ⟨r,hr,hsub,hle⟩ := suffix_run edge goal w t s q hs hq
      exact ⟨r,hr,hn.sublist hsub,by simp only [weight]; omega⟩
    · exact ⟨t::q,⟨h.1,hq⟩,List.nodup_cons.mpr ⟨hs,hn⟩,Nat.add_le_add_left hw _⟩

def costs {S : Type*} [Fintype S] (edge : S → S → Prop) [DecidableRel edge]
    (goal : S → Prop) [DecidablePred goal] (w : S → S → ℕ) : ℕ → S → Finset ℕ
  | 0,s => if goal s then {0} else ∅
  | k+1,s => (if goal s then {0} else ∅) ∪ Finset.univ.biUnion (fun t =>
      if edge s t then (costs edge goal w k t).image (fun z => w s t+z) else ∅)

theorem mem_costs {S : Type*} [Fintype S] (edge : S → S → Prop) [DecidableRel edge]
    (goal : S → Prop) [DecidablePred goal] (w : S → S → ℕ) (k : ℕ) (s : S) (c : ℕ) :
    c ∈ costs edge goal w k s ↔ ∃ l : List S, l.length≤k ∧ run edge goal s l ∧ weight w s l=c := by
  induction k generalizing s c with
  | zero =>
    by_cases h : goal s <;> simp [costs,h,run,weight,eq_comm]
  | succ k ih =>
    have base : c ∈ (if goal s then ({0}:Finset ℕ) else ∅) ↔ goal s ∧ c=0 := by
      by_cases h : goal s <;> simp [h]
    have step (t:S) : c ∈ (if edge s t then
        (costs edge goal w k t).image (fun z => w s t+z) else ∅) ↔
        edge s t ∧ ∃ z∈costs edge goal w k t, w s t+z=c := by
      by_cases h : edge s t <;> simp [h]
    simp only [costs,Finset.mem_union,base,Finset.mem_biUnion,Finset.mem_univ,true_and,step]
    constructor
    · rintro (⟨hg,rfl⟩|⟨t,he,z,hz,rfl⟩)
      · exact ⟨[],by simp,hg,rfl⟩
      · obtain ⟨l,hl,hr,rfl⟩ := (ih t z).mp hz
        exact ⟨t::l,by simpa,⟨he,hr⟩,rfl⟩
    · rintro ⟨l,hl,hr,hc⟩
      cases l with
      | nil => exact Or.inl ⟨hr,hc.symm⟩
      | cons t l => exact Or.inr ⟨t,hr.1,weight w t l,(ih _ _).mpr ⟨l,by simpa using hl,hr.2,rfl⟩,hc⟩

/-- Every successful route is dominated by a route considered by the search;
every reported cost is the cost of a genuine successful route. -/
theorem finite_exact {S : Type*} [Fintype S] (edge : S → S → Prop) [DecidableRel edge]
    (goal : S → Prop) [DecidablePred goal] (w : S → S → ℕ) (s : S) (budget : ℕ) :
    (∃ l, run edge goal s l ∧ weight w s l≤budget) ↔
      ∃ c∈costs edge goal w (Fintype.card S) s, c≤budget := by
  constructor
  · rintro ⟨l,hr,hb⟩
    obtain ⟨q,hq,hn,hw⟩ := erase_cycles edge goal w s l hr
    have hbound : q.length ≤ Fintype.card S := by
      classical
      have hcard := Finset.card_le_univ (s::q).toFinset
      rw [List.toFinset_card_of_nodup hn,List.length_cons] at hcard
      omega
    exact ⟨_,(mem_costs edge goal w _ _ _).mpr ⟨q,hbound,hq,rfl⟩,hw.trans hb⟩
  · rintro ⟨c,hc,hb⟩
    obtain ⟨q,_,hq,rfl⟩ := (mem_costs edge goal w _ _ _).mp hc
    exact ⟨q,hq,hb⟩

abbrev State (n b : ℕ) := (Fin n → Fin 3) × Option (Fin b)

structure Layout (n b : ℕ) where
  sites : Fin n → Fin 3 → Fin b
  size : Fin n → ℕ
  capacity : Fin b → ℕ
  dist : Fin b → Fin b → ℕ
  perMove : ℕ
  perDistance : ℕ

def fits {n b} (I : Layout n b) (x : Fin n → Fin 3) : Prop :=
  ∀ j : Fin b, (∑ i, if I.sites i (x i)=j then I.size i else 0) ≤ I.capacity j

def legal {n b} (I : Layout n b) (s t : State n b) : Prop :=
  fits I t.1 ∧ ∃ (i : Fin n) (q : Fin 3),
    I.sites i (s.1 i) ≠ I.sites i q ∧
    t.1=Function.update s.1 i q ∧ t.2=some (I.sites i q)

def finished {n b} (I : Layout n b) (s : State n b) : Prop :=
  ∀ i, I.sites i (s.1 i)=I.sites i 1

def fee {n b} (I : Layout n b) (s t : State n b) :=
  I.perMove + I.perDistance * ∑ i, if s.1 i=t.1 i then 0 else
    (s.2.elim 0 (fun p => I.dist p (I.sites i (s.1 i)))) + I.dist (I.sites i (s.1 i)) (I.sites i (t.1 i))

instance {n b} (I : Layout n b) : DecidableRel (legal I) := fun s t => by
  unfold legal fits; infer_instance
instance {n b} (I : Layout n b) : DecidablePred (finished I) := fun s => by
  unfold finished; infer_instance

def search {n b} (I : Layout n b) (s : State n b) :=
  costs (legal I) (finished I) (fee I) (3^n*(b+1)) s

theorem warehouse_exact {n b} (I : Layout n b) (s : State n b) (B : ℕ) :
    (∃ l, run (legal I) (finished I) s l ∧ weight (fee I) s l ≤ B) ↔
      ∃ c∈search I s,c≤B := by
  simpa [search,State] using finite_exact (legal I) (finished I) (fee I) s B

end WarehouseSearch

#print axioms WarehouseSearch.warehouse_exact
