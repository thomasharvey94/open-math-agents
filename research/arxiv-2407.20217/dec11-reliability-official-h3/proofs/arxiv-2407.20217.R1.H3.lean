import OMAReductions.R_arxiv_2407_20217_R1

-- Credit: @thomasharvey94

namespace OMA.S_arxiv_2407_20217
open scoped BigOperators

namespace PositiveChains

theorem card_newEdge (length : PetersenEdge → ℕ) :
    Fintype.card (NewEdge length) = ∑ e, length e := by
  simp [NewEdge, Fintype.card_sigma]

theorem card_rawVertex (length : PetersenEdge → ℕ) (hpos : ∀ e, 0 < length e) :
    Fintype.card (RawVertex length) = (∑ e, length e) - 5 := by
  have total : (∑ e, (length e - 1)) + 15 = ∑ e, length e := by
    calc
      _ = (∑ e, (length e - 1)) + ∑ _ : PetersenEdge, 1 := by
        congr 1
      _ = ∑ e, (length e - 1 + 1) := Finset.sum_add_distrib.symm
      _ = _ := Finset.sum_congr rfl fun e _ => by have := hpos e; omega
  have card : Fintype.card PetersenVertex = 10 := by decide
  simp only [RawVertex, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, card]
  omega

def graphOfLabels (length : PetersenEdge → ℕ) {n m : ℕ}
    (vertex : RawVertex length ≃ Fin n) (edge : NewEdge length ≃ Fin m) :
    MultiGraph n m := fun i =>
  let a := edge.symm i
  (vertex (chainVertex length a.1 a.2.val), vertex (chainVertex length a.1 (a.2.val + 1)))

/-- Paths through every interior relay, including the endpoints of each full corridor. -/
theorem connected_graphOfLabels (length : PetersenEdge → ℕ) (hpos : ∀ e, 0 < length e)
    {n m : ℕ} (vertex : RawVertex length ≃ Fin n) (edge : NewEdge length ≃ Fin m) :
    ConnectedWith (graphOfLabels length vertex edge) Finset.univ := by
  let Step (a b : Fin n) := ∃ i ∈ (Finset.univ : Finset (Fin m)),
    Endpoints (graphOfLabels length vertex edge i) a b
  let Reach := Relation.ReflTransGen Step
  have backward {a b} (hab : Reach a b) : Reach b a := by
    induction hab with
    | refl => exact .refl
    | tail _ step ih =>
      obtain ⟨i, hi, hor⟩ := step
      exact (Relation.ReflTransGen.single (show Step _ _ from ⟨i, hi, hor.symm⟩)).trans ih
  have chain (e : PetersenEdge) (j : ℕ) (hj : j ≤ length e) :
      Reach (vertex (.inl (petersenEdge e).1)) (vertex (chainVertex length e j)) := by
    induction j with
    | zero => simpa [chainVertex] using (Relation.ReflTransGen.refl (r := Step)
                  (a := vertex (.inl (petersenEdge e).1)))
    | succ j ih =>
      let a : NewEdge length := ⟨e, ⟨j, by omega⟩⟩
      apply Relation.ReflTransGen.tail (ih (by omega))
      refine ⟨edge a, Finset.mem_univ _, Or.inl ?_⟩
      unfold graphOfLabels
      rw [Equiv.symm_apply_apply]
  have kernel (e : PetersenEdge) :
      Reach (vertex (.inl (petersenEdge e).1)) (vertex (.inl (petersenEdge e).2)) := by
    simpa [chainVertex, Nat.ne_of_gt (hpos e)] using chain e (length e) le_rfl
  let root := vertex (.inl (false,0))
  have outerStep (i : ZMod 5) :
      Reach (vertex (.inl (false,i))) (vertex (.inl (false,i+1))) := by
    simpa [petersenEdge] using kernel (0,i)
  have outer (i : ZMod 5) : Reach root (vertex (.inl (false,i))) := by
    have h1 := outerStep 0
    have h2 := h1.trans (outerStep 1)
    have h3 := h2.trans (outerStep 2)
    have h4 := h3.trans (outerStep 3)
    fin_cases i <;> first | exact .refl | exact h1 | exact h2 | exact h3 | exact h4
  have original (v : PetersenVertex) : Reach root (vertex (.inl v)) := by
    rcases v with ⟨b,i⟩
    cases b with
    | false => exact outer i
    | true =>
      apply (outer i).trans
      simpa [petersenEdge] using kernel (2,i)
  have all (v : RawVertex length) : Reach root (vertex v) := by
    rcases v with v | ⟨e,i⟩
    · exact original v
    · apply (original (petersenEdge e).1).trans
      have hi := i.isLt
      simpa [chainVertex, hi] using chain e (i.val+1) (by omega)
  intro a b
  obtain ⟨x,rfl⟩ := vertex.surjective a
  obtain ⟨y,rfl⟩ := vertex.surjective b
  exact (backward (all x)).trans (all y)

end PositiveChains
end OMA.S_arxiv_2407_20217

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


end Operating
end OMA.S_arxiv_2407_20217.PositiveChains

namespace OMA.S_arxiv_2407_20217.ChainCount

open scoped BigOperators

variable {E : Type*} [DecidableEq E] (length : E → ℕ)

abbrev Link := Σ e : E, Fin (length e)
abbrev Choice (S : Finset E) := (e : S) → Fin (length e)

def support (failed : Finset (Link length)) : Finset E := failed.image Sigma.fst

def singleBreaks (failed : Finset (Link length)) : Prop :=
  Set.InjOn Sigma.fst (↑failed : Set (Link length))

def materialize {S : Finset E} (c : Choice length S) : Finset (Link length) :=
  Finset.univ.image fun e : S => (⟨e.1,c e⟩ : Link length)

theorem mem_materialize {S : Finset E} (c : Choice length S) (a : Link length) :
    a ∈ materialize length c ↔ ∃ e : S, (⟨e.1,c e⟩ : Link length) = a := by
  simp [materialize]

theorem support_materialize {S : Finset E} (c : Choice length S) :
    support length (materialize length c) = S := by
  ext e
  simp only [support, Finset.mem_image, mem_materialize]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact i.2
  · intro h
    exact ⟨_,⟨⟨e,h⟩,rfl⟩,rfl⟩

theorem singleBreaks_materialize {S : Finset E} (c : Choice length S) :
    singleBreaks length (materialize length c) := by
  intro a ha b hb hab
  obtain ⟨i,rfl⟩ := (mem_materialize length c a).mp ha
  obtain ⟨j,rfl⟩ := (mem_materialize length c b).mp hb
  have hij : i = j := Subtype.ext hab
  subst j
  rfl

private theorem exists_choice {T : Finset (Link length)} {S : Finset E}
    (hs : support length T = S) (i : S) :
    ∃ j : Fin (length i.1), (⟨i.1,j⟩ : Link length) ∈ T := by
  have hi : i.val ∈ support length T := hs ▸ i.property
  obtain ⟨⟨a,j⟩,hm,he⟩ := Finset.mem_image.mp hi
  change a = i.1 at he
  subst a
  exact ⟨j,hm⟩

noncomputable def readChoice {T : Finset (Link length)} {S : Finset E}
    (hs : support length T = S) : Choice length S :=
  fun i => Classical.choose (exists_choice length hs i)

theorem readChoice_mem {T : Finset (Link length)} {S : Finset E}
    (hs : support length T = S) (i : S) :
    (⟨i.1,readChoice length hs i⟩ : Link length) ∈ T :=
  Classical.choose_spec (exists_choice length hs i)

theorem materialize_readChoice {T : Finset (Link length)} {S : Finset E}
    (hs : support length T = S) (hu : singleBreaks length T) :
    materialize length (readChoice length hs) = T := by
  ext a
  rw [mem_materialize]
  constructor
  · rintro ⟨i,rfl⟩
    exact readChoice_mem length hs i
  · intro ha
    have hmem : a.1 ∈ S := hs ▸ Finset.mem_image_of_mem Sigma.fst ha
    let i : S := ⟨a.1,hmem⟩
    exact ⟨i,hu (readChoice_mem length hs i) ha rfl⟩

theorem materialize_injective {S : Finset E} : Function.Injective (materialize length (S:=S)) := by
  intro c d h
  funext i
  have hm : (⟨i.1,c i⟩ : Link length) ∈ materialize length d :=
    h ▸ (mem_materialize length c _).mpr ⟨i,rfl⟩
  obtain ⟨j,hj⟩ := (mem_materialize length d _).mp hm
  have hji : j = i := Subtype.ext (congrArg Sigma.fst hj)
  subst j
  exact (eq_of_heq (Sigma.mk.inj hj).2).symm

/-- Choosing one physical link on each specified chain is a bijection onto the
actual failed-link sets with that support and at most one break per chain. -/
noncomputable def fiberEquiv (S : Finset E) : Choice length S ≃
    {T : Finset (Link length) // support length T = S ∧ singleBreaks length T} where
  toFun c := ⟨materialize length c,support_materialize length c,singleBreaks_materialize length c⟩
  invFun T := readChoice length T.property.1
  left_inv c := materialize_injective length
    (materialize_readChoice length (support_materialize length c) (singleBreaks_materialize length c))
  right_inv T := Subtype.ext (materialize_readChoice length T.property.1 T.property.2)

theorem card_choice (S : Finset E) : Fintype.card (Choice length S) = ∏ e ∈ S, length e := by
  simp [Choice, Fintype.card_pi, Finset.prod_attach]

private def forgetSupport (A : Finset (Finset E)) :
    (Σ S : A, {T : Finset (Link length) // support length T = S.1 ∧ singleBreaks length T}) ≃
      {T : Finset (Link length) // support length T ∈ A ∧ singleBreaks length T} where
  toFun x := ⟨x.2.1, by rw [x.2.property.1]; exact x.1.property, x.2.property.2⟩
  invFun T := ⟨⟨support length T.1,T.property.1⟩,⟨T.1,rfl,T.property.2⟩⟩
  left_inv := by
    rintro ⟨⟨S,hS⟩,⟨T,heq,hu⟩⟩
    change support length T = S at heq
    subst S
    rfl
  right_inv _ := rfl

noncomputable def familyEquiv (A : Finset (Finset E)) :
    (Σ S : A, Choice length S.1) ≃
      {T : Finset (Link length) // support length T ∈ A ∧ singleBreaks length T} :=
  (Equiv.sigmaCongrRight fun S : A => fiberEquiv length S.1).trans (forgetSupport length A)

variable [Fintype E]

noncomputable def failures (A : Finset (Finset E)) : Finset (Finset (Link length)) := by
  classical
  exact Finset.univ.powerset.filter fun T => support length T ∈ A ∧ singleBreaks length T

theorem mem_failures (A : Finset (Finset E)) (T : Finset (Link length)) :
    T ∈ failures length A ↔ support length T ∈ A ∧ singleBreaks length T := by
  classical
  simp [failures]

/-- Sum the products of physical chain lengths over any allowed family of broken chains. -/
theorem card_failures (A : Finset (Finset E)) :
    (failures length A).card = ∑ S ∈ A, ∏ e ∈ S, length e := by
  classical
  calc
    _ = Fintype.card (failures length A) := (Fintype.card_coe _).symm
    _ = Fintype.card {T : Finset (Link length) // support length T ∈ A ∧ singleBreaks length T} :=
      Fintype.card_congr (Equiv.subtypeEquivRight (mem_failures length A))
    _ = Fintype.card (Σ S : A, Choice length S.1) := Fintype.card_congr (familyEquiv length A).symm
    _ = _ := by
      rw [Fintype.card_sigma]
      simp only [card_choice]
      exact Finset.sum_attach A (fun S => ∏ e ∈ S, length e)

/-- In particular a specified set of broken chains gives exactly a product, even
when one length is zero (impossible) or the specified set is empty. -/
theorem card_one_support (S : Finset E) :
    (failures length {S}).card = ∏ e ∈ S, length e := by
  simp [card_failures]

omit [Fintype E] in
theorem card_support {T : Finset (Link length)} (h : singleBreaks length T) :
    (support length T).card = T.card := Finset.card_image_of_injOn h

noncomputable def admissibleFailures (k : ℕ) (allowed : Finset E → Prop) :
    Finset (Finset (Link length)) := by
  classical
  exact Finset.univ.powerset.filter fun T =>
    T.card = k ∧ singleBreaks length T ∧ allowed (support length T)

open Classical in
/-- The rank-k cographic polynomial when allowed S means that removing S leaves
the kernel connected. The left side counts sets of distinct physical links. -/
theorem card_admissibleFailures (k : ℕ) (allowed : Finset E → Prop) :
    (admissibleFailures length k allowed).card =
      ∑ S ∈ ((Finset.univ : Finset E).powersetCard k).filter allowed, ∏ e ∈ S, length e := by
  classical
  let A := ((Finset.univ : Finset E).powersetCard k).filter allowed
  suffices heq : admissibleFailures length k allowed = failures length A by rw [heq,card_failures]
  ext T
  have hm : T ∈ admissibleFailures length k allowed ↔
      T.card = k ∧ singleBreaks length T ∧ allowed (support length T) := by
    simp [admissibleFailures]
  rw [hm,mem_failures]
  simp only [A, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨hc,hu,ha⟩
    exact ⟨⟨(card_support length hu).trans hc,ha⟩,hu⟩
  · rintro ⟨⟨hc,ha⟩,hu⟩
    exact ⟨(card_support length hu).symm.trans hc,hu,ha⟩

open Classical in
/-- Apply the enumeration once connectivity of an actual network has been
characterized by one break per chain and an allowed broken-chain support. -/
theorem count_of_connectivity_iff (k : ℕ) (connected : Finset (Link length) → Prop)
    (allowed : Finset E → Prop)
    (h : ∀ T, connected T ↔ singleBreaks length T ∧ allowed (support length T)) :
    (((Finset.univ : Finset (Link length)).powersetCard k).filter connected).card =
      ∑ S ∈ ((Finset.univ : Finset E).powersetCard k).filter allowed, ∏ e ∈ S, length e := by
  classical
  rw [← card_admissibleFailures length k allowed]
  congr 1
  ext T
  simp [admissibleFailures,h]

end OMA.S_arxiv_2407_20217.ChainCount

namespace OMA.S_arxiv_2407_20217

open Classical in
/-- Regroup the original reliability definition by failed physical labels. The
hypothesis counts connected outcomes of each size and is independent of p. -/
theorem reliability_of_failure_counts {E : Type*} [Fintype E] [DecidableEq E] {n m : ℕ}
    (G : MultiGraph n m) (edge : E ≃ Fin m) (coeff : ℕ → ℕ)
    (counts : ∀ k, (((Finset.univ : Finset E).powersetCard k).filter
      (fun T => ConnectedWith G (Finset.univ \ T.map edge.toEmbedding))).card = coeff k)
    (p : ℝ) : reliability G p = ∑ k ∈ Finset.range (m+1),
      (coeff k : ℝ) * p^(m-k) * (1-p)^k := by
  classical
  let live (T : Finset (E)) : Finset (Fin m) := Finset.univ \ T.map edge.toEmbedding
  let good (T : Finset (E)) := ConnectedWith G (live T)
  let weight (k : ℕ) := p^(m-k) * (1-p)^k
  have total : Fintype.card (E) = m := by simpa using Fintype.card_congr edge
  have cardLive (T) : (live T).card = m-T.card := by
    simp [live,Finset.card_sdiff_of_subset]
  calc
    _ = ∑ T ∈ (Finset.univ : Finset (E)).powerset,
          if good T then weight T.card else 0 := by
      unfold reliability
      symm
      apply Finset.sum_bij (fun T _ => live T)
      · intro T _
        simp
      · intro T _ U _ eq
        change (T.map edge.toEmbedding)ᶜ = (U.map edge.toEmbedding)ᶜ at eq
        exact Finset.map_injective _ (compl_injective eq)
      · intro S _
        refine ⟨Sᶜ.map edge.symm.toEmbedding, by simp, ?_⟩
        change ((Sᶜ.map edge.symm.toEmbedding).map edge.toEmbedding)ᶜ = S
        have pair : (Sᶜ.map edge.symm.toEmbedding).map edge.toEmbedding = Sᶜ := by
          ext x
          simp
        rw [pair, compl_compl]
      · intro T _
        have bound : T.card ≤ m := (Finset.card_le_univ T).trans_eq total
        have cancel : m - (m-T.card) = T.card := by omega
        change (if good T then weight T.card else 0) =
          (if good T then p^(live T).card * (1-p)^(m-(live T).card) else 0)
        rw [cardLive, cancel]
    _ = _ := by
      rw [Finset.sum_powerset _ (fun T => if good T then weight T.card else 0)]
      rw [Finset.card_univ, total]
      apply Finset.sum_congr rfl
      intro k _
      let F := (Finset.univ : Finset (E)).powersetCard k
      calc
        _ = ∑ T ∈ F, if good T then weight k else 0 := by
          apply Finset.sum_congr rfl
          intro T hT
          rw [(Finset.mem_powersetCard.mp hT).2]
        _ = ((F.filter good).card : ℝ) * weight k := by
          rw [← Finset.sum_filter]
          simp
        _ = _ := by
          have h : (F.filter good).card = coeff k :=
            by apply counts
          rw [h]
          simp only [weight, mul_assoc]

end OMA.S_arxiv_2407_20217

namespace OMA.S_arxiv_2407_20217.PositiveChains

open scoped BigOperators
open Operating

/-- A broken set of original corridors is admissible if the other corridors still connect all original vertices. -/
def KernelSurvives (broken : Finset PetersenEdge) : Prop :=
  AllReach (fun x y => ∃ e ∉ broken, Endpoints (petersenEdge e) x y)

/-- The weighted deletion coefficient, with one choice for every physical position in a broken corridor. -/
noncomputable def deletionCoefficient (length : PetersenEdge → ℕ) (k : ℕ) : ℕ := by
  classical
  exact ∑ S ∈ ((Finset.univ : Finset PetersenEdge).powersetCard k).filter KernelSurvives,
    ∏ e ∈ S, length e

open Classical in
theorem count_connected_failures {length : PetersenEdge → ℕ} (hpos : ∀ e, 0 < length e)
    {n m : ℕ} (vertex : RawVertex length ≃ Fin n) (edge : NewEdge length ≃ Fin m) (k : ℕ) :
    (((Finset.univ : Finset (NewEdge length)).powersetCard k).filter (fun T =>
      ConnectedWith (graphOfLabels length vertex edge) (Finset.univ \ T.map edge.toEmbedding))).card =
        deletionCoefficient length k :=
  ChainCount.count_of_connectivity_iff length k _ KernelSurvives
    (connectedWith_graphOfLabels_iff hpos vertex edge)

/-- Actual all-terminal reliability of the labeled graph, grouped by the number of failed physical links. -/
theorem reliability_graphOfLabels {length : PetersenEdge → ℕ} (hpos : ∀ e, 0 < length e)
    {n m : ℕ} (vertex : RawVertex length ≃ Fin n) (edge : NewEdge length ≃ Fin m) (p : ℝ) :
    reliability (graphOfLabels length vertex edge) p =
      ∑ k ∈ Finset.range (m+1), (deletionCoefficient length k : ℝ) * p^(m-k) * (1-p)^k := by
  exact reliability_of_failure_counts _ edge _ (count_connected_failures hpos vertex edge) p

end OMA.S_arxiv_2407_20217.PositiveChains

namespace OMA.S_arxiv_2407_20217.PositiveChains

open scoped BigOperators
open Operating

/-- Loops and repeated endpoints are allowed among the available labeled edges. -/
theorem card_vertices_le_operating_edges {V E : Type} [Fintype V] [Nonempty V]
    (available : Finset E) (ends : E → V × V)
    (connected : AllReach (fun x y => ∃ e ∈ available, Endpoints (ends e) x y)) :
    Fintype.card V ≤ available.card + 1 := by
  classical
  let unordered (p : V × V) := Sym2.mk p.1 p.2
  let Q := available.image (fun e => unordered (ends e))
  let G := SimpleGraph.fromEdgeSet (↑Q : Set (Sym2 V))
  have lift {x y : V} (h : ∃ e ∈ available, Endpoints (ends e) x y) :
      Sym2.ToRel (↑Q : Set (Sym2 V)) x y := by
    obtain ⟨e, he, eq | eq⟩ := h
    · exact Finset.mem_image.mpr ⟨e,he,congrArg unordered eq⟩
    · exact Finset.mem_image.mpr ⟨e,he,(congrArg unordered eq).trans Sym2.eq_swap⟩
  have hG : G.Connected := by
    constructor
    intro x y
    change (SimpleGraph.fromEdgeSet (↑Q : Set (Sym2 V))).Reachable x y
    rw [SimpleGraph.reachable_fromEdgeSet_eq_reflTransGen_toRel]
    have path := connected x y
    induction path with
    | refl => exact .refl
    | tail _ step ih => exact ih.tail (lift step)
  have subset : G.edgeFinset ⊆ Q := by
    intro q hq
    have hm : q ∈ G.edgeSet := by simpa using hq
    have hd : q ∈ (↑Q : Set (Sym2 V)) \ Sym2.diagSet := by
      simpa only [G,SimpleGraph.edgeSet_fromEdgeSet] using hm
    exact hd.1
  calc
    Fintype.card V ≤ G.edgeFinset.card+1 := by
      simpa only [Nat.card_eq_fintype_card, ← G.edgeFinset_card] using
        hG.card_vert_le_card_edgeSet_add_one
    _ ≤ Q.card+1 := Nat.add_le_add_right (Finset.card_le_card subset) _
    _ ≤ available.card+1 := Nat.add_le_add_right Finset.card_image_le _

theorem kernelSurvives_card_le {broken : Finset PetersenEdge} (h : KernelSurvives broken) :
    broken.card ≤ 6 := by
  have all : AllReach (fun x y => ∃ e ∈ brokenᶜ, Endpoints (petersenEdge e) x y) := by
    simpa [KernelSurvives,Finset.mem_compl] using h
  have count := card_vertices_le_operating_edges brokenᶜ petersenEdge all
  have v : Fintype.card PetersenVertex = 10 := by decide
  have e : Fintype.card PetersenEdge = 15 := by decide
  rw [v,Finset.card_compl,e] at count
  omega

theorem deletionCoefficient_eq_zero {k : ℕ} (hk : 6 < k) (length : PetersenEdge → ℕ) :
    deletionCoefficient length k = 0 := by
  classical
  unfold deletionCoefficient
  apply Finset.sum_eq_zero
  intro S hS
  obtain ⟨card,connected⟩ := Finset.mem_filter.mp hS
  have bound := kernelSurvives_card_le connected
  have size := (Finset.mem_powersetCard.mp card).2
  omega

/-- Exactly seven coefficients suffice, irrespective of the size or labels of the positive subdivision. -/
theorem reliability_seven {length : PetersenEdge → ℕ} (hpos : ∀ e, 0 < length e)
    {n m : ℕ} (vertex : RawVertex length ≃ Fin n) (edge : NewEdge length ≃ Fin m) (p : ℝ) :
    reliability (graphOfLabels length vertex edge) p =
      ∑ k ∈ Finset.range 7, (deletionCoefficient length k : ℝ) * p^(m-k) * (1-p)^k := by
  have total : m = ∑ e, length e := by
    have c : Fintype.card (NewEdge length) = m := by simpa using Fintype.card_congr edge
    exact c.symm.trans (card_newEdge length)
  have lower : (15 : ℕ) ≤ m := by
    rw [total]
    calc
      (15 : ℕ) = ∑ _ : PetersenEdge, 1 := by decide
      _ ≤ _ := Finset.sum_le_sum fun e _ => hpos e
  rw [reliability_graphOfLabels hpos vertex edge]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k _ h
  have hk : 6 < k := by simp only [Finset.mem_range] at h; omega
  simp [deletionCoefficient_eq_zero hk]

end OMA.S_arxiv_2407_20217.PositiveChains

open OMA.S_arxiv_2407_20217 OMA.S_arxiv_2407_20217.PositiveChains in
theorem OMA.solution : OMA.R_arxiv_2407_20217_R1.H3 := by
  intro n x hpos hsum
  let v : RawVertex x ≃ Fin n := Fintype.equivFinOfCardEq (by
    rw [card_rawVertex x hpos, hsum, Nat.add_sub_cancel])
  let e : NewEdge x ≃ Fin (n+5) := Fintype.equivFinOfCardEq ((card_newEdge x).trans hsum)
  refine ⟨graphOfLabels x v e, connected_graphOfLabels x hpos v e, ?_⟩
  intro p
  rw [reliability_seven hpos v e]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only [deletionCoefficient,KernelSurvives,Operating.AllReach]
  congr!
