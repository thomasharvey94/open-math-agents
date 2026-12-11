import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-! For the upstream 15 labeled Petersen edges, a single natural-number word
holds one reachability bit for each of the 32,768 deletion sets. The graph
interpretation, the exact histogram and both finite checks are kernel verified. -/

namespace OMA.S_arxiv_2407_20217

abbrev PetersenVertex := Bool × ZMod 5
abbrev PetersenEdge := Fin 3 × ZMod 5

def petersenEdge (e : PetersenEdge) : PetersenVertex × PetersenVertex :=
  if e.1 = 0 then ((false, e.2), (false, e.2 + 1))
  else if e.1 = 1 then ((true, e.2), (true, e.2 + 2))
  else ((false, e.2), (true, e.2))

def Endpoints {V : Type} (e : V × V) (a b : V) : Prop :=
  e = (a, b) ∨ e = (b, a)

namespace PetersenCounts
open Finset

variable {E : Type*} [DecidableEq E]

/-- Position in a truth table. A one digit represents a deleted edge. -/
def code : List E → Finset E → ℕ
  | [], _ => 0
  | e::es, S => code es S + if e ∈ S then 2^es.length else 0

theorem code_lt (es : List E) (S : Finset E) : code es S < 2^es.length := by
  induction es with
  | nil => simp [code]
  | cons e es ih =>
    simp only [code,List.length_cons,pow_succ]
    split <;> omega

theorem code_insert_of_notMem (es : List E) (e : E) (h : e∉es) (S : Finset E) :
    code es (insert e S) = code es S := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    simp only [List.mem_cons,not_or] at h
    simp [code,Ne.symm h.1,ih h.2]

@[simp] theorem code_empty (es : List E) : code es ∅ = 0 := by
  induction es <;> simp_all [code]

def full (d : ℕ) := 2^(2^d)-1

/-- Concatenate the two halves of a truth table. -/
def join (d low high : ℕ) := 2^(2^d)*high + low%(2^(2^d))

private theorem join_low (d low high i : ℕ) (hi : i < 2^d) :
    (join d low high).testBit i = low.testBit i := by
  rw [join,Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by positivity))]
  simp [hi]

private theorem join_high (d low high i : ℕ) :
    (join d low high).testBit (i+2^d) = high.testBit i := by
  rw [join,Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by positivity))]
  simp

def wire : List E → E → ℕ
  | [], _ => 0
  | a::es, e => if a=e then full es.length else let w := wire es e; join es.length w w

theorem wire_test (es : List E) (e : E) (he : e∈es) (S : Finset E) :
    (wire es e).testBit (code es S) = decide (e∉S) := by
  induction es with
  | nil => simp at he
  | cons a es ih =>
    by_cases ha : a=e
    · subst a
      simp only [wire,full,code]
      have hh := code_lt es S
      by_cases hs : e∈S <;> simp [hs,hh]
    · have hin : e∈es := (List.mem_cons.mp he).resolve_left (Ne.symm ha)
      simp only [wire,if_neg ha,code]
      by_cases hs : a∈S
      · simpa [hs,join_high] using ih hin
      · simpa [hs,join_low _ _ _ _ (code_lt es S)] using ih hin

/-- Number of set bits of weight k. Splitting the top digit corresponds to
keeping or deleting the next edge. Bits above the indexed range are ignored. -/
def tally : ℕ → ℕ → ℕ → ℕ
  | _, 0, w => if w.testBit 0 then 1 else 0
  | 0, _+1, _ => 0
  | d+1, k+1, w => if d < k then 0 else
      tally d (k+1) (w % 2^(2^d)) + tally d k (w >>> 2^d)

theorem tally_eq (es : List E) (hn : es.Nodup) (k w : ℕ) :
    tally es.length k w =
      ∑ S ∈ es.toFinset.powersetCard k, if w.testBit (code es S) then 1 else 0 := by
  induction es generalizing k w with
  | nil =>
    cases k with
    | zero => simp [tally,code]
    | succ k =>
      have h : (∅ : Finset E).powersetCard (k+1) = ∅ := powersetCard_eq_empty.mpr (by simp)
      simp [tally,h]
  | cons e es ih =>
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hn
    have hf : e∉es.toFinset := by simpa using hne
    cases k with
    | zero => simp only [tally,powersetCard_zero,sum_singleton,code_empty]
    | succ k =>
      simp only [List.length_cons,tally,List.toFinset_cons]
      split
      next bad =>
        have bound : (insert e es.toFinset).card < k+1 := by
          rw [card_insert_of_notMem hf,List.toFinset_card_of_nodup hnd]
          omega
        simp [powersetCard_eq_empty.mpr bound]
      rw [powersetCard_succ_insert hf k]
      have disj : Disjoint (es.toFinset.powersetCard (k+1))
          ((es.toFinset.powersetCard k).image (insert e)) := by
        apply disjoint_left.mpr
        intro A hA hB
        obtain ⟨B,_,rfl⟩ := mem_image.mp hB
        exact hf ((mem_powersetCard.mp hA).1 (mem_insert_self e B))
      rw [sum_union disj,sum_image]
      · rw [ih hnd,ih hnd]
        congr 1
        · apply sum_congr rfl
          intro S hS
          have hs : e∉S := fun h => hf ((mem_powersetCard.mp hS).1 h)
          simp [code,hs,code_lt]
        · apply sum_congr rfl
          intro S _
          simp [Nat.testBit_shiftRight,code,code_insert_of_notMem es e hne,Nat.add_comm]
      · intro A hA B hB h
        have ha : e∉A := fun hin => hf ((mem_powersetCard.mp hA).1 hin)
        have hb : e∉B := fun hin => hf ((mem_powersetCard.mp hB).1 hin)
        simpa [ha,hb] using congrArg (fun A : Finset E => A.erase e) h

def edges : List PetersenEdge :=
  [(0,0),(0,1),(0,2),(0,3),(0,4),
   (1,0),(1,1),(1,2),(1,3),(1,4),
   (2,0),(2,1),(2,2),(2,3),(2,4)]

def vertices : List PetersenVertex :=
  [(false,0),(false,1),(false,2),(false,3),(false,4),
   (true,0),(true,1),(true,2),(true,3),(true,4)]

private theorem all_edges : ∀ e, e ∈ edges := by decide +kernel
private theorem all_vertices : ∀ v, v ∈ vertices := by decide +kernel
private theorem edges_nodup : edges.Nodup := by decide +kernel

def index (v : PetersenVertex) : ℕ := (if v.1 then 5 else 0) + v.2.val
def store (f : PetersenVertex → ℕ) : Array ℕ := (vertices.map f).toArray
def read (r : Array ℕ) (v : PetersenVertex) : ℕ := r[index v]?.getD 0
private theorem read_store (f : PetersenVertex → ℕ) (v : PetersenVertex) :
    read (store f) v = f v := by
  have h : ∀ u, vertices[index u]? = some u := by decide +kernel
  simp [read,store,h]

def root : PetersenVertex := (false,0)
def adj (S : Finset PetersenEdge) (u v : PetersenVertex) : Prop :=
  ∃ e ∉ S, Endpoints (petersenEdge e) u v
def path (S : Finset PetersenEdge) := Relation.ReflTransGen (adj S)

def spread (R : PetersenVertex → ℕ) (v : PetersenVertex) : List PetersenEdge → ℕ
  | [] => R v
  | e::es =>
    spread R v es |||
      (if (petersenEdge e).1 = v then R (petersenEdge e).2 &&& wire edges e
       else if (petersenEdge e).2 = v then R (petersenEdge e).1 &&& wire edges e else 0)

def reach : ℕ → Array ℕ
  | 0 => store (fun v => if v = root then full edges.length else 0)
  | t+1 => let old := reach t; store (fun v => spread (read old) v edges)

private theorem spread_sound (S : Finset PetersenEdge) (R : PetersenVertex → ℕ)
    (sound : ∀ v, (R v).testBit (code edges S) = true → path S root v)
    (v : PetersenVertex) (es : List PetersenEdge)
    (h : (spread R v es).testBit (code edges S) = true) : path S root v := by
  induction es with
  | nil => exact sound v h
  | cons e es ih =>
    rw [spread,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with prev|he
    · exact ih prev
    · split at he
      next ha =>
        rw [Nat.testBit_and,Bool.and_eq_true,wire_test edges e (all_edges e),decide_eq_true_eq] at he
        apply (sound _ he.1).tail
        exact ⟨e,he.2,Or.inr (Prod.ext ha rfl)⟩
      next =>
        split at he
        next hb =>
          rw [Nat.testBit_and,Bool.and_eq_true,wire_test edges e (all_edges e),decide_eq_true_eq] at he
          apply (sound _ he.1).tail
          exact ⟨e,he.2,Or.inl (Prod.ext rfl hb)⟩
        next => simp at he

private theorem reach_sound (t : ℕ) (S : Finset PetersenEdge) (v : PetersenVertex)
    (h : (read (reach t) v).testBit (code edges S) = true) : path S root v := by
  induction t generalizing v with
  | zero =>
    rw [reach,read_store] at h
    split at h
    next he => subst v; exact .refl
    next => simp at h
  | succ t ih =>
    rw [reach,read_store] at h
    exact spread_sound S _ ih v edges h

def allWord (r : Array ℕ) : ℕ :=
  vertices.foldr (fun v w => read r v &&& w) (full edges.length)

private theorem allWord_test (r : Array ℕ) (S : Finset PetersenEdge) :
    (allWord r).testBit (code edges S) = true ↔
    ∀ v, (read r v).testBit (code edges S) = true := by
  have loop (vs : List PetersenVertex) :
      (vs.foldr (fun v w => read r v &&& w) (full edges.length)).testBit (code edges S) = true ↔
      ∀ v ∈ vs, (read r v).testBit (code edges S) = true := by
    induction vs with
    | nil => simp [full,code_lt]
    | cons a vs ih => simp [ih]
  rw [allWord,loop]
  exact ⟨fun h v => h v (all_vertices v),fun h v _ => h v⟩

def finalRow := reach 9
def word := allWord finalRow

/-- A terminal row is closed: for any surviving edge, its two ends have
identical reachability bits. This check also certifies that nine rounds suffice. -/
def closed (r : Array ℕ) : Bool := edges.all fun e =>
  (read r (petersenEdge e).1 &&& wire edges e) == (read r (petersenEdge e).2 &&& wire edges e)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem final_check : closed finalRow = true ∧ read finalRow root = full edges.length := by
  decide +kernel

private instance (S : Finset PetersenEdge) : Std.Symm (adj S) where
  symm a b := by
    rintro ⟨e,he,h|h⟩
    · exact ⟨e,he,Or.inr h⟩
    · exact ⟨e,he,Or.inl h⟩

/-- The bit for a deleted edge set is true exactly when all ten vertices
remain mutually reachable along the upstream labeled edges. -/
theorem word_iff (S : Finset PetersenEdge) :
    word.testBit (code edges S) = true ↔ ∀ a b, path S a b := by
  rw [word,allWord_test]
  constructor
  · intro h a b
    have pa := reach_sound 9 S a (h a)
    have pb := reach_sound 9 S b (h b)
    exact (Relation.ReflTransGen.stdSymm.symm _ _ pa).trans pb
  · intro conn v
    have walk := conn root v
    induction walk with
    | refl =>
      rw [final_check.2,full,Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (code_lt edges S)
    | @tail a b _ step ih =>
      obtain ⟨e,he,hep⟩ := step
      have ce := List.all_eq_true.mp final_check.1 e (all_edges e)
      have bits := congrArg (fun w : ℕ => w.testBit (code edges S)) (beq_iff_eq.mp ce)
      simp only [Nat.testBit_and,wire_test edges e (all_edges e),decide_eq_true he,Bool.and_true] at bits
      rcases hep with hep|hep <;> rw [hep] at bits
      · exact bits ▸ ih
      · exact bits.symm ▸ ih

noncomputable def connectedDeletions (k : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset PetersenEdge).powersetCard k).filter
    (fun S => ∀ a b, path S a b) |>.card

theorem tally_connected (k : ℕ) : tally 15 k word = connectedDeletions k := by
  have complete : edges.toFinset = Finset.univ := eq_univ_of_forall (fun e => by simpa using all_edges e)
  have h := tally_eq edges edges_nodup k word
  rw [complete] at h
  change tally edges.length k word = _
  rw [h]
  classical
  unfold connectedDeletions
  rw [card_filter]
  apply sum_congr rfl
  intro S _
  by_cases h : ∀ a b, path S a b
  · rw [if_pos ((word_iff S).mpr h),if_pos h]
  · rw [if_neg ((word_iff S).not.mpr h),if_neg h]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
private theorem numerical_check :
    (List.range 16).map (fun k => tally 15 k word) =
      [1,15,105,445,1230,2172,2000,0,0,0,0,0,0,0,0,0] := by decide +kernel

theorem petersen_connected_deletion_vector :
    (List.range 16).map connectedDeletions =
      [1,15,105,445,1230,2172,2000,0,0,0,0,0,0,0,0,0] := by
  simpa only [tally_connected] using numerical_check

/-- Lookup for any deletion count, including counts above the number of edges. -/
theorem connectedDeletions_lookup (k : ℕ) :
    connectedDeletions k = ([1,15,105,445,1230,2172,2000] : List ℕ).getD k 0 := by
  by_cases hk : k < 16
  · have entry := congrArg (fun l : List ℕ => l[k]?) petersen_connected_deletion_vector
    simp only [List.getElem?_map,List.getElem?_range hk,Option.map_some] at entry
    interval_cases k <;> exact Option.some.inj entry
  · classical
    have hcard : (univ : Finset PetersenEdge).card = 15 := by decide +kernel
    have empty : (univ : Finset PetersenEdge).powersetCard k = ∅ :=
      powersetCard_eq_empty.mpr (by omega)
    rw [connectedDeletions,empty]
    have len : ([1,15,105,445,1230,2172,2000] : List ℕ).length ≤ k := by simp; omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none len]

end PetersenCounts
end OMA.S_arxiv_2407_20217

#print axioms OMA.S_arxiv_2407_20217.PetersenCounts.petersen_connected_deletion_vector
