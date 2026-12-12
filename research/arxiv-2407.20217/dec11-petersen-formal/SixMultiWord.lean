import SixSimpleCounts

namespace OMA.S_arxiv_2407_20217.SixMulti
open Finset SixSimple
open PetersenCounts (code wire wire_test tally tally_eq full)

abbrev Link := Fin 11
abbrev State := Finset Link
abbrev Network := MultiGraph 6 11

/-- Give the physical link e the endpoints of f, preserving both independent labels. -/
def duplicate (G : Network) (e f : Link) : Network := fun i => if i=e then G f else G i

def reroute (e f : Link) (S : State) : State :=
  if e ∈ S then insert f (S.erase e) else S

theorem reroute_eq (e f : Link) (S : State) :
    reroute e f S = S.image (fun i => if i=e then f else i) := by
  ext j
  unfold reroute
  rw [mem_image]
  split
  next h =>
    rw [mem_insert,mem_erase]
    constructor
    · rintro (rfl|⟨hne,hj⟩)
      · exact ⟨e,h,if_pos rfl⟩
      · exact ⟨j,hj,if_neg hne⟩
    · rintro ⟨i,hi,rfl⟩
      split
      · exact Or.inl rfl
      · exact Or.inr ⟨by assumption,hi⟩
  next h =>
    constructor
    · intro hj
      exact ⟨j,hj,if_neg (show j ≠ e from fun eq => h (eq ▸ hj))⟩
    · rintro ⟨i,hi,rfl⟩
      exact (if_neg (show i ≠ e from fun eq => h (eq ▸ hi))).symm ▸ hi

theorem duplicate_conn (G : Network) (e f : Link) (S : State) :
    ConnectedWith (duplicate G e f) S ↔ ConnectedWith G (reroute e f S) := by
  let p := fun i : Link => if i=e then f else i
  have eq (i) : duplicate G e f i = G (p i) := by simp [duplicate,p,apply_ite G]
  have adjEq (a b) : (∃ i ∈ S, Endpoints (duplicate G e f i) a b) ↔
      ∃ i ∈ reroute e f S, Endpoints (G i) a b := by
    rw [reroute_eq]
    simp_rw [eq]
    exact (Finset.exists_mem_image (f:=p) (s:=S) (p:=fun i => Endpoints (G i) a b)).symm
  unfold ConnectedWith
  simp_rw [adjEq]

theorem code_add (es : List Link) (f : Link) (S : State) (hf : f ∉ S) :
    code es (insert f S) = code es S + code es {f} := by
  induction es with
  | nil => rfl
  | cons i es ih =>
    by_cases h : i=f
    · subst i
      simp [code,hf,ih,Nat.add_assoc]
    · simp [code,h,ih,Nat.add_right_comm]

def delta (e : Link) := code edges {e}
def off (e : Link) := wire edges e
def on (e : Link) := full edges.length ^^^ off e

theorem off_test (e : Link) (S : State) :
    (off e).testBit (code edges S) = decide (e ∉ S) :=
  wire_test edges e ((by decide : ∀ i, i ∈ edges) e) S

theorem on_test (e : Link) (S : State) :
    (on e).testBit (code edges S) = decide (e ∈ S) := by
  rw [on,Nat.testBit_xor,off_test]
  by_cases h : e ∈ S <;> simp [full,PetersenCounts.code_lt,h]

/-- Pull back a truth table by forcing f on. -/
def activate (w : ℕ) (f : Link) : ℕ := (w &&& on f) ||| ((w >>> delta f) &&& off f)

theorem activate_test (w : ℕ) (f : Link) (S : State) :
    (activate w f).testBit (code edges S) = w.testBit (code edges (insert f S)) := by
  simp only [activate,Nat.testBit_or,Nat.testBit_and,on_test,off_test,Nat.testBit_shiftRight]
  by_cases hf : f ∈ S
  · simp [hf]
  · simp [hf,code_add edges f S hf,delta,Nat.add_comm]

/-- Pull back any truth table by replacing the physical link e with a copy of f. -/
def changeWord (w : ℕ) (e f : Link) :=
  (w &&& off e) ||| ((activate w f <<< delta e) &&& on e)

theorem changeWord_test (w : ℕ) (e f : Link) (S : State) :
    (changeWord w e f).testBit (code edges S) = w.testBit (code edges (reroute e f S)) := by
  simp only [changeWord,Nat.testBit_or,Nat.testBit_and,on_test,off_test]
  by_cases h : e ∈ S
  · have eq : code edges S = code edges (S.erase e) + delta e := by
      simpa [insert_erase h,delta] using code_add edges e (S.erase e) (notMem_erase _ _)
    simp [h,reroute,eq,Nat.testBit_shiftLeft,activate_test]
  · simp [h,reroute]

def Represents (G : Network) (w : ℕ) : Prop :=
  ∀ S, w.testBit (code edges S) = true ↔ ConnectedWith G S

theorem Represents.duplicate_word {G : Network} {w : ℕ} (hw : Represents G w) (e f : Link) :
    Represents (duplicate G e f) (changeWord w e f) := by
  intro S
  rw [changeWord_test,hw,duplicate_conn]

theorem Represents.count {G : Network} {w : ℕ} (hw : Represents G w) (k : ℕ) :
    ThreeSites.count G k = tally 11 k w := by
  classical
  have complete : edges.toFinset = Finset.univ := by decide
  have h := tally_eq edges (by decide) k w
  rw [complete] at h
  change _ = tally edges.length k w
  rw [h,ThreeSites.count,card_filter]
  apply sum_congr rfl
  intro S _
  exact if_congr (hw S).symm rfl rfl

end OMA.S_arxiv_2407_20217.SixMulti
#print axioms OMA.S_arxiv_2407_20217.SixMulti.Represents.duplicate_word

