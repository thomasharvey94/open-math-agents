import Construct

namespace OMA.S_arxiv_2407_20217.PositiveChains

namespace Operating

variable {length : PetersenEdge → ℕ} (up : PetersenEdge → ℕ → Prop)

/-- Operating physical links join consecutive positions in the same corridor. -/
def Step (length : PetersenEdge → ℕ) (up : PetersenEdge → ℕ → Prop)
    (x y : RawVertex length) : Prop :=
  ∃ e j, j < length e ∧ up e j ∧
    Endpoints (chainVertex length e j, chainVertex length e (j+1)) x y

def Intact (length : PetersenEdge → ℕ) (up : PetersenEdge → ℕ → Prop) (e : PetersenEdge) :=
  ∀ j < length e, up e j

def KernelStep (length : PetersenEdge → ℕ) (up : PetersenEdge → ℕ → Prop)
    (x y : PetersenVertex) : Prop :=
  ∃ e, Intact length up e ∧ Endpoints (petersenEdge e) x y

def SingleBreak (length : PetersenEdge → ℕ) (up : PetersenEdge → ℕ → Prop) : Prop :=
  ∀ e i j, i < length e → j < length e → ¬ up e i → ¬ up e j → i = j

abbrev AllReach {α : Type} (r : α → α → Prop) :=
  ∀ a b, Relation.ReflTransGen r a b

private theorem reversePath {α : Type} {r : α → α → Prop}
    (flip : ∀ {x y}, r x y → r y x) {x y} (h : Relation.ReflTransGen r x y) :
    Relation.ReflTransGen r y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact (Relation.ReflTransGen.single (flip h)).trans ih

private theorem step_flip {x y} (s : Step length up x y) : Step length up y x := by
  obtain ⟨e, j, hj, live, h⟩ := s
  exact ⟨e, j, hj, live, h.symm⟩

private theorem walk (e : PetersenEdge) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ length e)
    (live : ∀ j, a ≤ j → j < b → up e j) :
    Relation.ReflTransGen (Step length up) (chainVertex length e a) (chainVertex length e b) := by
  induction b with
  | zero => have : a = 0 := by omega
            subst a
            exact .refl
  | succ b ih =>
    by_cases same : a = b+1
    · subst a
      exact .refl
    · have ab : a ≤ b := by omega
      exact (ih ab (by omega) (fun j hj hj' => live j hj (by omega))).tail
        ⟨e,b,by omega,live b ab (by omega), Or.inl rfl⟩

theorem allReach_of_criterion (hpos : ∀ e, 0 < length e)
    (single : SingleBreak length up) (kernel : AllReach (KernelStep length up)) :
    AllReach (Step length up) := by
  classical
  let R := Relation.ReflTransGen (Step length up)
  have corridor (e) (h : Intact length up e) :
      R (.inl (petersenEdge e).1) (.inl (petersenEdge e).2) := by
    simpa [chainVertex, Nat.ne_of_gt (hpos e)] using
      walk up e 0 (length e) (by omega) le_rfl (fun j _ hj => h j hj)
  have back {x y} : R x y → R y x := reversePath (step_flip up)
  have orig (x y : PetersenVertex) : R (.inl x) (.inl y) := by
    have h := kernel x y
    induction h with
    | refl => exact .refl
    | tail _ s ih =>
      obtain ⟨e, he, ab | ba⟩ := s
      · simpa [ab] using ih.trans (show R (.inl _) (.inl _) from by simpa [ab] using corridor e he)
      · exact ih.trans (back (by simpa [ba] using corridor e he))
  let root : PetersenVertex := (false,0)
  have all (x : RawVertex length) : R (.inl root) x := by
    rcases x with x | ⟨e,j⟩
    · exact orig root x
    · have hj := j.isLt
      by_cases pre : ∀ k < j.val+1, up e k
      · have p := walk (length := length) up e 0 (j.val+1) (by omega) (by omega) (fun k _ hk => pre k hk)
        apply (orig root (petersenEdge e).1).trans
        simpa [chainVertex,hj] using p
      · push Not at pre
        obtain ⟨k, hk, missing⟩ := pre
        have p := walk up e (j.val+1) (length e) (by omega) le_rfl (fun i low hi => by
          by_contra h
          have := single e k i (by omega) hi missing h
          omega)
        apply (orig root (petersenEdge e).2).trans
        apply back
        simpa [chainVertex,hj,Nat.ne_of_gt (hpos e)] using p
  exact fun a b => (back (all a)).trans (all b)

/-- Extend kernel values to internal relay positions using a prescribed value on each chain. -/
private def extend {α : Type} (base : PetersenVertex → α)
    (fibre : PetersenEdge → ℕ → α) : RawVertex length → α
  | .inl v => base v
  | .inr ⟨e,j⟩ => fibre e (j.val+1)

private theorem extend_at {α : Type} {base : PetersenVertex → α} {fibre : PetersenEdge → ℕ → α}
    (left : ∀ e, base (petersenEdge e).1 = fibre e 0)
    (right : ∀ e, base (petersenEdge e).2 = fibre e (length e))
    (e : PetersenEdge) (j : ℕ) (hj : j ≤ length e) :
    extend base fibre (chainVertex length e j) = fibre e j := by
  unfold chainVertex
  split
  · rename_i h
    subst j
    exact left e
  · split
    · change fibre e (j-1+1) = fibre e j
      congr 1
      omega
    · have : j = length e := by omega
      subst j
      exact right e

private theorem colour_constant {α : Type} {base : PetersenVertex → α}
    {fibre : PetersenEdge → ℕ → α}
    (left : ∀ e, base (petersenEdge e).1 = fibre e 0)
    (right : ∀ e, base (petersenEdge e).2 = fibre e (length e))
    (same : ∀ e j, j < length e → up e j → fibre e j = fibre e (j+1))
    (connected : AllReach (Step length up)) (a b : RawVertex length) :
    extend base fibre a = extend base fibre b := by
  have h := connected a b
  induction h with
  | refl => rfl
  | tail _ s ih =>
    obtain ⟨e,j,hj,live,ab|ba⟩ := s
    · cases ab
      exact ih.trans ((extend_at left right e j (by omega)).trans
        ((same e j hj live).trans (extend_at left right e (j+1) (by omega)).symm))
    · cases ba
      exact ih.trans ((extend_at left right e (j+1) (by omega)).trans
        ((same e j hj live).symm.trans (extend_at left right e j (by omega)).symm))

theorem singleBreak_of_allReach (connected : AllReach (Step length up)) :
    SingleBreak length up := by
  intro e i j hi hj failI failJ
  have impossible (a b : ℕ) (hab : a < b) (bound : b < length e)
      (fa : ¬ up e a) (fb : ¬ up e b) : False := by
    let base : PetersenVertex → Prop := fun _ => False
    let fibre : PetersenEdge → ℕ → Prop := fun d k => d = e ∧ a < k ∧ k ≤ b
    have left (d) : base (petersenEdge d).1 = fibre d 0 := by simp [base,fibre]
    have right (d) : base (petersenEdge d).2 = fibre d (length d) := by
      by_cases hd : d = e
      · subst d
        simp [base,fibre, Nat.not_le.mpr bound]
      · simp [base,fibre,hd]
    have same (d k) (_hk : k < length d) (live : up d k) : fibre d k = fibre d (k+1) := by
      by_cases hd : d = e
      · subst d
        have hka : k ≠ a := fun h => fa (h ▸ live)
        have hkb : k ≠ b := fun h => fb (h ▸ live)
        apply propext
        simp only [fibre, true_and]
        omega
      · simp [fibre,hd]
    have eq := colour_constant up left right same connected
      (.inl (petersenEdge e).1) (chainVertex length e (a+1))
    rw [extend_at left right e (a+1) (by omega)] at eq
    have yes : fibre e (a+1) := ⟨rfl,by omega,by omega⟩
    exact Eq.mpr eq yes
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact impossible i j lt hj failI failJ
  · exact impossible j i gt hi failJ failI

theorem kernel_of_allReach (connected : AllReach (Step length up)) :
    AllReach (KernelStep length up) := by
  classical
  intro a b
  let base := Relation.ReflTransGen (KernelStep length up) a
  let fibre : PetersenEdge → ℕ → Prop := fun e j =>
    if ∀ k < j, up e k then base (petersenEdge e).1 else base (petersenEdge e).2
  have left (e) : base (petersenEdge e).1 = fibre e 0 := by simp [fibre]
  have right (e) : base (petersenEdge e).2 = fibre e (length e) := by
    by_cases h : ∀ k < length e, up e k
    · simp only [fibre, if_pos h]
      apply propext
      constructor
      · intro reach
        exact reach.tail ⟨e,h,Or.inr rfl⟩
      · intro reach
        exact reach.tail ⟨e,h,Or.inl rfl⟩
    · simp [fibre,h]
  have same (e j) (_hj : j < length e) (live : up e j) : fibre e j = fibre e (j+1) := by
    have iff : (∀ k < j+1, up e k) ↔ ∀ k < j, up e k := by
      constructor
      · exact fun h k hk => h k (by omega)
      · intro h k hk
        by_cases eq : k = j
        · simpa [eq] using live
        · exact h k (by omega)
    simp only [fibre, iff]
  have eq := colour_constant up left right same connected (.inl a) (.inl b)
  exact Eq.mp eq (show base a from .refl)

theorem connectivity_iff (hpos : ∀ e, 0 < length e) :
    AllReach (Step length up) ↔ SingleBreak length up ∧ AllReach (KernelStep length up) :=
  ⟨fun h => ⟨singleBreak_of_allReach up h, kernel_of_allReach up h⟩,
    fun h => allReach_of_criterion up hpos h.1 h.2⟩

/-- For a physical failure set, valid positions are operating precisely off that set. -/
def upAfter (failed : Finset (NewEdge length)) (e : PetersenEdge) (j : ℕ) : Prop :=
  ∀ hj : j < length e, (⟨e,⟨j,hj⟩⟩ : NewEdge length) ∉ failed

theorem singleBreak_iff_injOn (failed : Finset (NewEdge length)) :
    SingleBreak length (upAfter failed) ↔ Set.InjOn Sigma.fst (failed : Set (NewEdge length)) := by
  constructor
  · intro h x hx y hy heq
    obtain ⟨e,i⟩ := x
    obtain ⟨f,j⟩ := y
    change e = f at heq
    subst f
    have hval := h e i.val j.val i.isLt j.isLt (fun hi => hi i.isLt hx) (fun hj => hj j.isLt hy)
    exact congrArg (fun t : Fin (length e) => (⟨e,t⟩ : NewEdge length)) (Fin.ext hval)
  · intro h e i j hi hj fi fj
    have mi : (⟨e,⟨i,hi⟩⟩ : NewEdge length) ∈ failed := by
      by_contra nm
      exact fi (fun _ => nm)
    have mj : (⟨e,⟨j,hj⟩⟩ : NewEdge length) ∈ failed := by
      by_contra nm
      exact fj (fun _ => nm)
    have eq := h mi mj rfl
    exact congrArg (fun t : NewEdge length => t.2.val) eq

theorem intact_iff (failed : Finset (NewEdge length)) (e : PetersenEdge) :
    Intact length (upAfter failed) e ↔ e ∉ failed.image Sigma.fst := by
  constructor
  · intro h hx
    obtain ⟨⟨d,j⟩,hj,he⟩ := Finset.mem_image.mp hx
    change d = e at he
    subst d
    exact h j.val j.isLt j.isLt hj
  · intro h j hj _ mem
    exact h (Finset.mem_image.mpr ⟨⟨e,⟨j,hj⟩⟩,mem,rfl⟩)

private theorem allReach_map {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    (v : α ≃ β) (mapStep : ∀ x y, r x y → s (v x) (v y)) (h : AllReach r) : AllReach s := by
  intro a b
  obtain ⟨x,rfl⟩ := v.surjective a
  obtain ⟨y,rfl⟩ := v.surjective b
  have path := h x y
  induction path with
  | refl => exact .refl
  | tail _ t ih => exact ih.tail (mapStep _ _ t)

/-- Exact graph criterion on the project's labeled graph and an arbitrary physical failure set. -/
theorem connectedWith_graphOfLabels_iff (hpos : ∀ e, 0 < length e) {n m : ℕ}
    (vertex : RawVertex length ≃ Fin n) (edge : NewEdge length ≃ Fin m)
    (failed : Finset (NewEdge length)) :
    ConnectedWith (graphOfLabels length vertex edge) (Finset.univ \ failed.map edge.toEmbedding) ↔
      Set.InjOn Sigma.fst (failed : Set (NewEdge length)) ∧
      AllReach (fun x y => ∃ e ∉ failed.image Sigma.fst, Endpoints (petersenEdge e) x y) := by
  classical
  let S := Finset.univ \ failed.map edge.toEmbedding
  let s (x y : Fin n) := ∃ i ∈ S, Endpoints (graphOfLabels length vertex edge i) x y
  have steps (x y) : Step length (upAfter failed) x y ↔ s (vertex x) (vertex y) := by
    constructor
    · rintro ⟨e,j,hj,live,inc⟩
      let i : NewEdge length := ⟨e,⟨j,hj⟩⟩
      refine ⟨edge i, by simpa [S,i] using live hj, ?_⟩
      unfold graphOfLabels
      rw [Equiv.symm_apply_apply]
      simpa [i,Endpoints] using inc
    · rintro ⟨i,hi,inc⟩
      obtain ⟨⟨e,j⟩,rfl⟩ := edge.surjective i
      have oper : (⟨e,j⟩ : NewEdge length) ∉ failed := by simpa [S] using hi
      refine ⟨e,j.val,j.isLt,(fun _ => oper),?_⟩
      unfold graphOfLabels at inc
      rw [Equiv.symm_apply_apply] at inc
      simpa [Endpoints] using inc
  have equiv : AllReach (Step length (upAfter failed)) ↔ AllReach s := by
    refine ⟨allReach_map vertex (fun x y => (steps x y).1), allReach_map vertex.symm ?_⟩
    intro a b h
    apply (steps _ _).2
    simpa using h
  change AllReach s ↔ _
  rw [← equiv, connectivity_iff _ hpos, singleBreak_iff_injOn]
  have kernel : KernelStep length (upAfter failed) =
      (fun x y => ∃ e ∉ failed.image Sigma.fst, Endpoints (petersenEdge e) x y) := by
    funext x y
    simp only [KernelStep, intact_iff]
  rw [kernel]

#print axioms connectivity_iff
#print axioms connectedWith_graphOfLabels_iff

end Operating
end OMA.S_arxiv_2407_20217.PositiveChains
