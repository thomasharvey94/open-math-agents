import SixSimpleData
import PetersenCounts
import ThreeSites

namespace OMA.S_arxiv_2407_20217.SixSimple
open Finset
open PetersenCounts (tally code code_lt full wire wire_test tally_eq)

def edges : List (Fin 11) := [0,1,2,3,4,5,6,7,8,9,10]
def vertices : List (Fin 6) := [0,1,2,3,4,5]
private theorem all_edges : ∀ e, e ∈ edges := by decide
private theorem all_vertices : ∀ v, v ∈ vertices := by decide
private theorem edges_nodup : edges.Nodup := by decide

def store (f : Fin 6 → ℕ) : Array ℕ := (vertices.map f).toArray
def read (r : Array ℕ) (v : Fin 6) : ℕ := r[v.val]?.getD 0
private theorem read_store (f : Fin 6 → ℕ) (v : Fin 6) : read (store f) v = f v := by
  have h : ∀ u : Fin 6, vertices[u.val]? = some u := by decide
  simp [read,store,h]

def live (e : Fin 11) := full edges.length ^^^ wire edges e
private theorem live_test (e : Fin 11) (S : Finset (Fin 11)) :
    (live e).testBit (code edges S) = decide (e∈S) := by
  rw [live,Nat.testBit_xor,wire_test edges e (all_edges e)]
  by_cases h : e ∈ S <;> simp [full,code_lt,h]

def root : Fin 6 := 0
variable (G : MultiGraph 6 11)
def adj (S : Finset (Fin 11)) (u v : Fin 6) : Prop :=
  ∃ e ∈ S, Endpoints (G e) u v
def path (S : Finset (Fin 11)) := Relation.ReflTransGen (adj G S)

def spread (R : (Fin 6) → ℕ) (v : (Fin 6)) : List (Fin 11) → ℕ
  | [] => R v
  | e::es =>
    spread R v es |||
      (if (G e).1 = v then R (G e).2 &&& live e
       else if (G e).2 = v then R (G e).1 &&& live e else 0)

def reach : ℕ → Array ℕ
  | 0 => store (fun v => if v = root then full edges.length else 0)
  | t+1 => let old := reach t; store (fun v => spread G (read old) v edges)

private theorem spread_sound (S : Finset (Fin 11)) (R : (Fin 6) → ℕ)
    (sound : ∀ v, (R v).testBit (code edges S) = true → path G S root v)
    (v : (Fin 6)) (es : List (Fin 11))
    (h : (spread G R v es).testBit (code edges S) = true) : path G S root v := by
  induction es with
  | nil => exact sound v h
  | cons e es ih =>
    rw [spread,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with prev|he
    · exact ih prev
    · split at he
      next ha =>
        rw [Nat.testBit_and,Bool.and_eq_true,live_test e,decide_eq_true_eq] at he
        apply (sound _ he.1).tail
        exact ⟨e,he.2,Or.inr (Prod.ext ha rfl)⟩
      next =>
        split at he
        next hb =>
          rw [Nat.testBit_and,Bool.and_eq_true,live_test e,decide_eq_true_eq] at he
          apply (sound _ he.1).tail
          exact ⟨e,he.2,Or.inl (Prod.ext rfl hb)⟩
        next => simp at he

private theorem reach_sound (t : ℕ) (S : Finset (Fin 11)) (v : (Fin 6))
    (h : (read (reach G t) v).testBit (code edges S) = true) : path G S root v := by
  induction t generalizing v with
  | zero =>
    rw [reach,read_store] at h
    split at h
    next he => subst v; exact .refl
    next => simp at h
  | succ t ih =>
    rw [reach,read_store] at h
    exact spread_sound G S _ ih v edges h

def allWord (r : Array ℕ) : ℕ :=
  vertices.foldr (fun v w => read r v &&& w) (full edges.length)

private theorem allWord_test (r : Array ℕ) (S : Finset (Fin 11)) :
    (allWord r).testBit (code edges S) = true ↔
    ∀ v, (read r v).testBit (code edges S) = true := by
  have loop (vs : List (Fin 6)) :
      (vs.foldr (fun v w => read r v &&& w) (full edges.length)).testBit (code edges S) = true ↔
      ∀ v ∈ vs, (read r v).testBit (code edges S) = true := by
    induction vs with
    | nil => simp [full,code_lt]
    | cons a vs ih => simp [ih]
  rw [allWord,loop]
  exact ⟨fun h v => h v (all_vertices v),fun h v _ => h v⟩

def finalRow := reach G 5
def word := allWord (finalRow G)

/-- A terminal row is closed: for any surviving edge, its two ends have
identical reachability bits. This check also certifies that five rounds suffice. -/
def closed (r : Array ℕ) : Bool := edges.all fun e =>
  (read r (G e).1 &&& live e) == (read r (G e).2 &&& live e)

private instance (S : Finset (Fin 11)) : Std.Symm (adj G S) where
  symm a b := by
    rintro ⟨e,he,h|h⟩
    · exact ⟨e,he,Or.inr h⟩
    · exact ⟨e,he,Or.inl h⟩

/-- The bit for a survivor set is true exactly when all six vertices
remain mutually reachable along the upstream labeled edges. -/
theorem word_iff (final_check : closed G (finalRow G) = true ∧ read (finalRow G) root = full edges.length) (S : Finset (Fin 11)) :
    (word G).testBit (code edges S) = true ↔ ∀ a b, path G S a b := by
  rw [word,allWord_test]
  constructor
  · intro h a b
    have pa := reach_sound G 5 S a (h a)
    have pb := reach_sound G 5 S b (h b)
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
      simp only [Nat.testBit_and,live_test e,decide_eq_true he,Bool.and_true] at bits
      rcases hep with hep|hep <;> rw [hep] at bits
      · exact bits ▸ ih
      · exact bits.symm ▸ ih


theorem tally_connected (hc : closed G (finalRow G) = true ∧ read (finalRow G) root = full edges.length)
    (k : ℕ) : tally 11 k (word G) = ThreeSites.count G k := by
  have complete : edges.toFinset = Finset.univ := eq_univ_of_forall (fun e => by simpa using all_edges e)
  have h := tally_eq edges edges_nodup k (word G)
  rw [complete] at h
  change tally edges.length k (word G) = _
  rw [h]
  classical
  unfold ThreeSites.count
  rw [card_filter]
  apply sum_congr rfl
  intro S _
  have eq : (word G).testBit (code edges S) = true ↔ ConnectedWith G S := word_iff G hc S
  exact if_congr eq rfl rfl

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem tested (s : Shape) :
    (closed (rep s) (finalRow (rep s)) = true ∧ read (finalRow (rep s)) root = full edges.length) ∧
    (List.range 12).map (fun k => tally 11 k (word (rep s))) = profile s := by
  fin_cases s <;> decide +kernel

theorem profile_checked (s : Shape) (k : ℕ) (hk : k ≤ 11) :
    ThreeSites.count (rep s) k = (profile s).getD k 0 := by
  have hist := (tested s).2
  simp only [tally_connected (rep s) (tested s).1] at hist
  have atK := congrArg (fun l : List ℕ => l[k]?) hist
  simp only [List.getElem?_map,List.getElem?_range (by omega : k < 12),Option.map_some] at atK
  simp [List.getD_eq_getElem?_getD, ← atK]

end OMA.S_arxiv_2407_20217.SixSimple
#print axioms OMA.S_arxiv_2407_20217.SixSimple.profile_checked
