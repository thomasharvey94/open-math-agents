import OMAReductions.R_arxiv_2407_20217_R1

-- Credit: @thomasharvey94

/- Structural reduction of all-terminal reliability. See Landgren and Steif,
   arXiv:2407.20217, sections 2 and 5. The label reconstruction is explicit. -/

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

end PositiveChains
end OMA.S_arxiv_2407_20217

namespace OMA.S_arxiv_2407_20217.PositiveChains.Operating

abbrev AllReach {α : Type} (r : α → α → Prop) :=
  ∀ a b, Relation.ReflTransGen r a b

end OMA.S_arxiv_2407_20217.PositiveChains.Operating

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

end OMA.S_arxiv_2407_20217.PositiveChains

namespace OMA.S_arxiv_2407_20217.GeneralChains
open PositiveChains.Operating (AllReach)

abbrev Kernel := PetersenEdge → PetersenVertex × PetersenVertex
variable (K : Kernel)

def KernelSurvives (broken : Finset PetersenEdge) : Prop :=
  AllReach (fun x y => ∃ e ∉ broken, Endpoints (K e) x y)

noncomputable def deletionCoefficient (length : PetersenEdge → ℕ) (k : ℕ) : ℕ := by
  classical
  exact ∑ S ∈ ((Finset.univ : Finset PetersenEdge).powersetCard k).filter (KernelSurvives K),
    ∏ e ∈ S, length e

def ToleratesTwo (K : Kernel) := ∀ S : Finset PetersenEdge, S.card ≤ 2 → KernelSurvives K S

end OMA.S_arxiv_2407_20217.GeneralChains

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

namespace OMA.S_arxiv_2407_20217.Network
open Finset
variable {n m : ℕ} {G : MultiGraph n m} {S T : Finset (Fin m)}

abbrev Path (G : MultiGraph n m) (S : Finset (Fin m)) :=
  Relation.ReflTransGen (fun x y => ∃ i ∈ S, Endpoints (G i) x y)

theorem backwards {x y} (h : Path G S x y) : Path G S y x := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨i,hi,ends⟩ := step
    exact (Relation.ReflTransGen.single ⟨i,hi,ends.elim Or.inr Or.inl⟩).trans ih

theorem extend_path {a b} (sub : S ⊆ T) (h : Path G S a b) : Path G T a b := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨i,hi,ends⟩ := step
    exact ih.tail ⟨i,sub hi,ends⟩

theorem extend_connected (sub : S ⊆ T) (h : ConnectedWith G S) : ConnectedWith G T :=
  fun a b => extend_path sub (h a b)

private theorem crossing (conn : ConnectedWith G S) (A : Finset (Fin n)) (a : Fin n)
    (ha : a ∈ A) (proper : A ≠ univ) :
    ∃ u ∈ A, ∃ v ∉ A, ∃ i ∈ S, Endpoints (G i) u v := by
  by_contra! closed
  apply proper
  apply eq_univ_of_forall
  intro b
  have h := conn a b
  induction h with
  | refl => exact ha
  | tail _ step ih =>
    obtain ⟨i,hi,ends⟩ := step
    by_contra hv
    exact closed _ ih _ hv i hi ends

/-- Grow a connected set one terminal at a time, keeping only the link by
which each new terminal was reached. Loops and repeated endpoints are allowed. -/
theorem spanning_links (root : Fin n) (conn : ConnectedWith G S) :
    ∃ T ⊆ S, ConnectedWith G T ∧ T.card + 1 ≤ n := by
  classical
  suffices ∀ fuel (A : Finset (Fin n)) (B : Finset (Fin m)), n ≤ A.card + fuel →
      root ∈ A → B ⊆ S → B.card+1 ≤ A.card → (∀ v ∈ A, Path G B root v) →
      ∃ T ⊆ S, ConnectedWith G T ∧ T.card + 1 ≤ n by
    apply this n {root} ∅ (by simp) (by simp) (empty_subset _) (by simp)
    intro v hv
    obtain rfl := mem_singleton.mp hv
    exact .refl
  intro fuel
  induction fuel with
  | zero =>
    intro A B size _ sub budget reach
    have eq : A = univ := eq_of_subset_of_card_le (subset_univ A) (by simpa using size)
    subst A
    exact ⟨B,sub,fun x y => (backwards (reach x (mem_univ _))).trans (reach y (mem_univ _)),
      by simpa using budget⟩
  | succ fuel ih =>
    intro A B size hr sub budget reach
    by_cases full : A = univ
    · subst A
      exact ⟨B,sub,fun x y => (backwards (reach x (mem_univ _))).trans (reach y (mem_univ _)),
        by simpa using budget⟩
    obtain ⟨u,hu,v,hv,i,hi,ends⟩ := crossing conn A root hr full
    refine ih (insert v A) (insert i B) ?_ (mem_insert_of_mem hr) (insert_subset hi sub) ?_ ?_
    · rw [card_insert_of_notMem hv]; omega
    · rw [card_insert_of_notMem hv]
      have upper := card_insert_le i B
      omega
    · intro w hw
      rcases mem_insert.mp hw with rfl|old
      · exact (extend_path (subset_insert i B) (reach u hu)).tail ⟨i,mem_insert_self _ _,ends⟩
      · exact extend_path (subset_insert i B) (reach w old)

/-- At least one labeled link is redundant even at the minimal cyclic budget. -/
theorem spare_link (hn : 0 < n) (budget : n ≤ m) (conn : ConnectedWith G univ) :
    ∃ i, ConnectedWith G (univ.erase i) := by
  obtain ⟨T,_,works,small⟩ := spanning_links ⟨0,hn⟩ conn
  have spare : ∃ i : Fin m, i ∉ T := by
    by_contra! all
    have card : T.card = m := by rw [eq_univ_of_forall all]; simp
    omega
  obtain ⟨i,hi⟩ := spare
  refine ⟨i,extend_connected ?_ works⟩
  intro j hj
  exact mem_erase.mpr ⟨fun h => hi (h ▸ hj),mem_univ _⟩

end OMA.S_arxiv_2407_20217.Network

namespace OMA.S_arxiv_2407_20217.Network
open Finset
variable {n m : ℕ}

def collapse (G : MultiGraph n m) (e : Fin m) (x : Fin n) :=
  if x = (G e).1 then (G e).2 else x

/-- Contract e, then reuse its freed site to put e and f in series on
the former route of f. The physical labels are retained. -/
def move (G : MultiGraph n m) (e f i : Fin m) :=
  if i = e then ((G e).1, collapse G e (G f).1)
  else if i = f then ((G e).1, collapse G e (G f).2)
  else (collapse G e (G i).1, collapse G e (G i).2)

variable {G : MultiGraph n m} {S T : Finset (Fin m)} {e f : Fin m}

theorem step_path (i : Fin m) (hi : i ∈ S) :
    Path G S (G i).1 (G i).2 :=
  .single ⟨i,hi,Or.inl (Prod.eta _).symm⟩

private theorem transfer (hne : e ≠ f) (conn : ConnectedWith G S)
    (kept : ∀ i ∈ S, i ≠ e → i ∈ T) (both : f ∈ S → e ∈ T)
    (attach : e ∈ T ∨ f ∈ T) : ConnectedWith (move G e f) T := by
  let c := collapse G e
  let H := move G e f
  have first (he : e ∈ T) : Path H T (G e).1 (c (G f).1) := by
    simpa [H,c,move] using (step_path (G:=H) e he)
  have second (hf : f ∈ T) : Path H T (G e).1 (c (G f).2) := by
    simpa [H,c,move,hne.symm] using (step_path (G:=H) f hf)
  have project (i : Fin m) (hi : i ∈ S) : Path H T (c (G i).1) (c (G i).2) := by
    by_cases ie : i = e
    · subst i
      have same : c (G e).1 = c (G e).2 := by simp [c,collapse]
      rw [same]
    have live := kept i hi ie
    by_cases other : i = f
    · subst i
      exact (backwards (first (both hi))).trans (second live)
    · simpa only [H,c,move,if_neg ie,if_neg other] using (step_path (G:=H) i live)
  have backbone (a b) : Path H T (c a) (c b) := by
    have path := conn a b
    induction path with
    | refl => exact .refl
    | tail _ step ih =>
      obtain ⟨i,hi,ends⟩ := step
      have link := project i hi
      rcases ends with h|h <;> rw [h] at link
      · exact ih.trans link
      · exact ih.trans (backwards link)
  have enter (a) : Path H T a (c a) := by
    by_cases ha : a = (G e).1
    · subst a
      rcases attach with he|hf
      · exact (first he).trans (backbone _ _)
      · exact (second hf).trans (backbone _ _)
    · have eq : c a = a := if_neg ha
      rw [eq]
  exact fun a b => ((enter a).trans (backbone a b)).trans (backwards (enter b))

theorem move_connected (hne : e ≠ f) (he : e ∈ S) (conn : ConnectedWith G S) :
    ConnectedWith (move G e f) S :=
  transfer hne conn (fun _ h _ => h) (fun _ => he) (Or.inl he)

theorem move_spare (hne : e ≠ f) (conn : ConnectedWith G (univ.erase f)) :
    ConnectedWith (move G e f) (univ.erase e) :=
  transfer hne conn (fun _ _ h => mem_erase.mpr ⟨h,mem_univ _⟩)
    (fun h => (notMem_erase f _ h).elim) (Or.inr (mem_erase.mpr ⟨hne.symm,mem_univ _⟩))

end OMA.S_arxiv_2407_20217.Network

namespace OMA.S_arxiv_2407_20217.CutShift
open Finset

variable {n m : ℕ}

/-- A coloring constant along each working link. -/
def Respects (G : MultiGraph n m) (S : Finset (Fin m)) (c : Fin n → Bool) :=
  ∀ i ∈ S, c (G i).1 = c (G i).2

theorem connected_iff (G : MultiGraph n m) (S : Finset (Fin m)) :
    ConnectedWith G S ↔ ∀ c, Respects G S c → ∀ x y, c x = c y := by
  classical
  constructor
  · intro h c edge x y
    have path := h x y
    induction path with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨i,hi,hdir | hrev⟩ := step
      · exact ih.trans (by simpa only [hdir] using edge i hi)
      · exact ih.trans (by simpa only [hrev] using (edge i hi).symm)
  · intro h x y
    let R := fun a b => ∃ i ∈ S, Endpoints (G i) a b
    let c := fun v => decide (Relation.ReflTransGen R x v)
    have edge : Respects G S c := by
      intro i hi
      apply decide_eq_decide.mpr
      constructor
      · exact fun p => p.tail ⟨i,hi,Or.inl (Prod.eta _).symm⟩
      · exact fun p => p.tail ⟨i,hi,Or.inr (Prod.eta _).symm⟩
    have base : c x = true := decide_eq_true (Relation.ReflTransGen.refl)
    exact of_decide_eq_true ((h c edge y x).trans base)

/-- A two-way cut with exactly the two named crossing labels. The vertex
sets need not be individually connected. -/
structure PairCut (G : MultiGraph n m) (e f : Fin m) where
  distinct : e ≠ f
  side : Fin n → Bool
  first : side (G e).1 ≠ side (G e).2
  second : side (G f).1 ≠ side (G f).2
  internal : ∀ i, i ≠ e → i ≠ f → side (G i).1 = side (G i).2

theorem cut_of_bond {G : MultiGraph n m} {e f : Fin m}
    (without_e : ConnectedWith G (univ.erase e)) (without_f : ConnectedWith G (univ.erase f))
    (both : ¬ ConnectedWith G ((univ.erase e).erase f)) : Nonempty (PairCut G e f) := by
  rw [connected_iff] at both
  push Not at both
  obtain ⟨c,edges,x,y,ne⟩ := both
  have diff : e ≠ f := by
    rintro rfl
    exact ne ((connected_iff _ _).mp without_e c (by simpa using edges) x y)
  refine ⟨⟨diff,c,?_,?_,?_⟩⟩
  · intro same
    apply ne
    apply (connected_iff _ _).mp without_f c _ x y
    intro i hi
    by_cases h : i=e
    · exact h.symm ▸ same
    · exact edges i (mem_erase.mpr ⟨(mem_erase.mp hi).1,mem_erase.mpr ⟨h,mem_univ _⟩⟩)
  · intro same
    apply ne
    apply (connected_iff _ _).mp without_e c _ x y
    intro i hi
    by_cases h : i=f
    · exact h.symm ▸ same
    · exact edges i (mem_erase.mpr ⟨h,hi⟩)
  · exact fun i hi hj => edges i (by simp [hi,hj])

def flip (side c : Fin n → Bool) (x : Fin n) := xor (side x) (c x)

theorem flip_pair {side c : Fin n → Bool} {a b : Fin n}
    (across : side a ≠ side b) (different : c a ≠ c b) : flip side c a = flip side c b := by
  unfold flip
  revert across different
  cases side a <;> cases side b <;> cases c a <;> cases c b <;> decide

theorem flip_unequal {side c : Fin n → Bool} {a b : Fin n}
    (across : side a ≠ side b) (same : c a = c b) : flip side c a ≠ flip side c b := by
  unfold flip
  rw [same]
  revert across
  cases side a <;> cases side b <;> cases c b <;> decide

def PairCut.reverse {G : MultiGraph n m} {e f : Fin m} (cut : PairCut G e f) :
    PairCut G f e := ⟨cut.distinct.symm,cut.side,cut.second,cut.first,
      fun i h k => cut.internal i k h⟩

private theorem substitute_crossing {G : MultiGraph n m} {e f : Fin m} (cut : PairCut G e f)
    {S : Finset (Fin m)} (he : e ∉ S) (hf : f ∉ S)
    (connected : ConnectedWith G (insert e S)) : ConnectedWith G (insert f S) := by
  rw [connected_iff] at connected ⊢
  intro c edges
  by_cases equal : c (G e).1 = c (G e).2
  · apply connected c
    intro i hi
    rcases mem_insert.mp hi with rfl | h
    · exact equal
    · exact edges i (mem_insert_of_mem h)
  · have changed : Respects G (insert e S) (flip cut.side c) := by
      intro i hi
      rcases mem_insert.mp hi with rfl | h
      · exact flip_pair cut.first equal
      · have internal := cut.internal i (fun eq => he (eq ▸ h)) (fun eq => hf (eq ▸ h))
        unfold flip
        rw [internal,edges i (mem_insert_of_mem h)]
    have difference := flip_unequal cut.second (edges f (mem_insert_self _ _))
    exact (difference (connected _ changed _ _)).elim

theorem crossing_iff {G : MultiGraph n m} {e f : Fin m} (cut : PairCut G e f)
    {S : Finset (Fin m)} (he : e ∉ S) (hf : f ∉ S) :
    ConnectedWith G (insert e S) ↔ ConnectedWith G (insert f S) :=
  ⟨substitute_crossing cut he hf,substitute_crossing cut.reverse hf he⟩

theorem cannot_drop_both {G : MultiGraph n m} {e f : Fin m} (cut : PairCut G e f)
    {S : Finset (Fin m)} (he : e ∉ S) (hf : f ∉ S) : ¬ConnectedWith G S := by
  intro h
  apply cut.first
  apply (connected_iff _ _).mp h cut.side
  exact fun i hi => cut.internal i (fun eq => he (eq ▸ hi)) (fun eq => hf (eq ▸ hi))

end OMA.S_arxiv_2407_20217.CutShift

namespace OMA.S_arxiv_2407_20217.CutShift
open Network Finset
variable {n m : ℕ} {G H : MultiGraph n m} {e f i j : Fin m}

def Robust (G : MultiGraph n m) := ∀ e, ConnectedWith G (univ.erase e)

def Bond (G : MultiGraph n m) (i j : Fin m) :=
  i ≠ j ∧ ¬ConnectedWith G ((univ.erase i).erase j)

def SameStates (G H : MultiGraph n m) := ∀ S, ConnectedWith G S ↔ ConnectedWith H S

theorem SameStates.robust (h : SameStates G H) (r : Robust G) : Robust H :=
  fun i => (h _).mp (r i)

theorem SameStates.bond (h : SameStates G H) (i j) : Bond G i j ↔ Bond H i j :=
  and_congr Iff.rfl (h _).not

theorem Bond.cut (r : Robust G) (ij : Bond G i j) : Nonempty (PairCut G i j) :=
  cut_of_bond (r i) (r j) ij.2

theorem Bond.symm (h : Bond G i j) : Bond G j i :=
  ⟨h.1.symm,by rw [Finset.erase_right_comm]; exact h.2⟩

/-- Taking the symmetric difference of two cuts which share a link gives
the third cut. This characterizes the series classes of a bridgeless graph. -/
theorem Bond.trans_of_ne (r : Robust G) (left : Bond G i f) (right : Bond G f j)
    (ne : i ≠ j) : Bond G i j := by
  obtain ⟨a⟩ := left.cut r
  obtain ⟨b⟩ := right.cut r
  let d := flip a.side b.side
  have diff : d (G i).1 ≠ d (G i).2 := by
    apply flip_unequal a.first
    exact b.internal i left.1 ne
  refine ⟨ne,fun conn => diff ((connected_iff _ _).mp conn d ?_ _ _)⟩
  intro z hz
  have zj := (mem_erase.mp hz).1
  have zi := (mem_erase.mp (mem_erase.mp hz).2).1
  by_cases h : z=f
  · subst z
    exact flip_pair a.second b.first
  · unfold d flip
    rw [a.internal z zi h,b.internal z h zj]

end OMA.S_arxiv_2407_20217.CutShift

namespace OMA.S_arxiv_2407_20217.CutShift
open Network Finset
variable {n m : ℕ} {G : MultiGraph n m} {S : Finset (Fin m)}

def Forest (G : MultiGraph n m) (S : Finset (Fin m)) :=
  ∀ e ∈ S, ¬ Path G (S.erase e) (G e).1 (G e).2

theorem invariant {α : Type} {a b : Fin n} (tag : Fin n → α)
    (fixed : ∀ e ∈ S, tag (G e).1 = tag (G e).2) (p : Path G S a b) : tag a = tag b := by
  induction p with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨i,hi,eq|eq⟩ := step
    · exact ih.trans (by simpa only [eq] using fixed i hi)
    · exact ih.trans (by simpa only [eq] using (fixed i hi).symm)

theorem one_link {e : Fin m} (he : e ∈ S) : Path G S (G e).1 (G e).2 :=
  .single ⟨e,he,Or.inl (Prod.eta _).symm⟩

private theorem merge_image (tag : Fin n → Fin n) (a b : Fin n) (ne : tag a ≠ tag b) :
    univ.image (fun x => if tag x = tag a then tag b else tag x) =
    (univ.image tag).erase (tag a) := by
  ext v
  constructor
  · intro hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    split_ifs
    · exact mem_erase.mpr ⟨ne.symm,mem_image_of_mem tag (mem_univ b)⟩
    · exact mem_erase.mpr ⟨by assumption,mem_image_of_mem tag (mem_univ x)⟩
  · intro hv
    obtain ⟨diff,hv⟩ := mem_erase.mp hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨x,hx,if_neg diff⟩

/-- Contracting a forest removes exactly one vertex per discarded link. -/
theorem component_labels (forest : Forest G S) :
    ∃ tag : Fin n → Fin n, (∀ a b, tag a = tag b ↔ Path G S a b) ∧
      (univ.image tag).card + S.card = n := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨id,?_,by simp⟩
    intro x y
    constructor
    · intro eq
      change x=y at eq
      subst y
      exact .refl
    · exact invariant id (by simp)
  | @insert e T he ih =>
    have old : Forest G T := by
      intro i hi path
      apply forest i (mem_insert_of_mem hi)
      exact extend_path (erase_subset_erase i (subset_insert e T)) path
    obtain ⟨tag,rel,size⟩ := ih old
    let a := (G e).1
    let b := (G e).2
    have ne : tag a ≠ tag b := by
      intro eq
      apply forest e (mem_insert_self _ _)
      rw [erase_insert he]
      exact (rel a b).mp eq
    let next (x : Fin n) := if tag x = tag a then tag b else tag x
    have st (x y : Fin n) (eq : tag x = tag y) : Path G (insert e T) x y :=
      extend_path (subset_insert e T) ((rel x y).mp eq)
    have step : Path G (insert e T) a b := one_link (mem_insert_self e T)
    refine ⟨next,?_,?_⟩
    · intro x y
      constructor
      · intro eq
        unfold next at eq
        by_cases hx : tag x = tag a <;> by_cases hy : tag y = tag a <;>
          simp only [if_pos, hx, hy] at eq
        · exact st x y (hx.trans hy.symm)
        · exact ((st x a hx).trans step).trans (st b y eq)
        · exact (st x b eq).trans (backwards ((st y a hy).trans step))
        · exact st x y eq
      · apply invariant next
        intro i hi
        rcases mem_insert.mp hi with rfl|h
        · change next a = next b
          simp [next]
        · have eq := (rel _ _).mpr (one_link (G:=G) h)
          unfold next
          rw [eq]
    · unfold next
      rw [merge_image tag a b ne,card_erase_of_mem (mem_image_of_mem tag (mem_univ a)),
        card_insert_of_notMem he]
      have pos := card_pos.mpr (show (univ.image tag).Nonempty from
        ⟨tag a,mem_image_of_mem tag (mem_univ a)⟩)
      omega

end OMA.S_arxiv_2407_20217.CutShift

namespace OMA.S_arxiv_2407_20217.CutShift
open Network Finset
variable {n m : ℕ} {G : MultiGraph n m} {i j : Fin m}

/-- Keep just the least label in each series class, including singletons. -/
noncomputable def roots (G : MultiGraph n m) : Finset (Fin m) := by
  classical
  exact univ.filter (fun e => ∀ f, f < e → ¬ Bond G f e)

theorem mem_roots : i ∈ roots G ↔ ∀ f, f < i → ¬ Bond G f i := by
  classical
  simp [roots]

theorem distinct_classes (hi : i ∈ roots G) (hj : j ∈ roots G) : ¬Bond G i j := by
  intro pair
  rcases lt_or_gt_of_ne pair.1 with lt|gt
  · exact mem_roots.mp hj i lt pair
  · exact mem_roots.mp hi j gt pair.symm

theorem exists_root (r : Robust G) (i : Fin m) :
    ∃ f ∈ roots G, f=i ∨ Bond G f i := by
  classical
  let F := univ.filter (fun t => t=i ∨ Bond G t i)
  have hi : i ∈ F := mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩
  obtain ⟨f,hf,least⟩ := exists_min_image F id ⟨i,hi⟩
  have same := (mem_filter.mp hf).2
  refine ⟨f,mem_roots.mpr ?_,same⟩
  intro t lt tf
  apply lt.not_ge
  apply least t
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_cases ne : t=i
  · exact Or.inl ne
  · exact Or.inr (same.elim (fun eq => eq ▸ tf) (fun pair => tf.trans_of_ne r pair ne))

theorem discarded_forest (r : Robust G) : Forest G (roots G)ᶜ := by
  intro e he path
  obtain ⟨f,hf,eq|pair⟩ := exists_root r e
  · exact mem_compl.mp he (eq ▸ hf)
  obtain ⟨cut⟩ := pair.cut r
  apply cut.second
  apply invariant cut.side _ path
  intro i hi
  have h := mem_erase.mp hi
  exact cut.internal i (fun eq => mem_compl.mp h.2 (eq.symm ▸ hf)) h.1

/-- With discarded links contracted, deleting any two remaining labels
keeps every terminal connected. Allow repeated indices for a single failure. -/
theorem roots_survive_two (r : Robust G) (hi : i ∈ roots G) (hj : j ∈ roots G) :
    ConnectedWith G ((univ.erase i).erase j) := by
  by_cases eq : i=j
  · subst j
    simpa using r i
  · exact by_contra fun bad => distinct_classes hi hj ⟨eq,bad⟩

noncomputable def Incidences (G : MultiGraph n m) (tag : Fin n → Fin n) (v : Fin n) :=
  (roots G).filter (fun i => tag (G i).1 = v ∨ tag (G i).2 = v)

theorem escape {tag : Fin n → Fin n} {S : Finset (Fin m)} {v : Fin n}
    (fixed : ∀ i ∈ (roots G)ᶜ, tag (G i).1 = tag (G i).2)
    (hv : v ∈ univ.image tag) (many : 1 < (univ.image tag).card)
    (conn : ConnectedWith G S) : ∃ i ∈ S, i ∈ Incidences G tag v := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  let c (y : Fin n) := decide (tag y = tag x)
  by_contra! blocked
  have internal : Respects G S c := by
    intro i hi
    by_cases root : i ∈ roots G
    · have bad := blocked i hi
      simp [Incidences,root] at bad
      simp [c,bad.1,bad.2]
    · unfold c
      rw [fixed i (mem_compl.mpr root)]
  have joined := (connected_iff _ _).mp conn c internal
  have small : univ.image tag ⊆ {tag x} := by
    intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    simpa [c] using joined y x
  exact many.not_ge (by simpa using card_le_card small)

theorem three_incident {tag : Fin n → Fin n} {v : Fin n} (r : Robust G)
    (positive : 0 < m) (fixed : ∀ i ∈ (roots G)ᶜ, tag (G i).1 = tag (G i).2)
    (hv : v ∈ univ.image tag) (many : 1 < (univ.image tag).card) :
    3 ≤ (Incidences G tag v).card := by
  obtain ⟨i,_,hi⟩ := escape fixed hv many (r ⟨0,positive⟩)
  obtain ⟨j,hj',hj⟩ := escape fixed hv many (r i)
  have ji := (mem_erase.mp hj').1
  have two := roots_survive_two r (mem_filter.mp hi).1 (mem_filter.mp hj).1
  obtain ⟨k,hk',hk⟩ := escape fixed hv many two
  have kj := (mem_erase.mp hk').1
  have ki := (mem_erase.mp (mem_erase.mp hk').2).1
  have sub : ({k,j,i} : Finset (Fin m)) ⊆ Incidences G tag v := by
    exact insert_subset hk (insert_subset hj (singleton_subset_iff.mpr hi))
  simpa [kj,ki,ji] using card_le_card sub

theorem incidence_bound (G : MultiGraph n m) (tag : Fin n → Fin n) :
    ∑ v ∈ univ.image tag, (Incidences G tag v).card ≤ 2 * (roots G).card := by
  let V := univ.image tag
  calc
    _ = ∑ v ∈ V, ∑ i ∈ roots G, if tag (G i).1 = v ∨ tag (G i).2 = v then 1 else 0 := by
      simp only [V,Incidences,sum_boole,Nat.cast_id]
    _ = ∑ i ∈ roots G, ∑ v ∈ V, if tag (G i).1 = v ∨ tag (G i).2 = v then 1 else 0 :=
      sum_comm
    _ ≤ ∑ _i ∈ roots G, 2 := by
      apply sum_le_sum
      intro i _
      simp only [sum_boole,Nat.cast_id]
      have sub : V.filter (fun v => tag (G i).1 = v ∨ tag (G i).2 = v) ⊆
          {tag (G i).1,tag (G i).2} := by
        intro v hv
        exact mem_insert.mpr ((mem_filter.mp hv).2.imp Eq.symm (fun h => mem_singleton.mpr h.symm))
      apply (card_le_card sub).trans
      exact (card_insert_le _ _).trans (by simp)
    _ = _ := by simp [Nat.mul_comm]

/-- At surplus five, the resulting contracted graph needs at most ten
vertices and fifteen edges, even for networks containing loops. -/
theorem core_bound (r : Robust G) (surplus : m = n + 5) :
    ∃ tag : Fin n → Fin n,
      (∀ a b, tag a = tag b ↔ Path G (roots G)ᶜ a b) ∧
      (roots G).card = (univ.image tag).card + 5 ∧
      (univ.image tag).card ≤ 10 ∧ (roots G).card ≤ 15 := by
  obtain ⟨tag,rel,size⟩ := component_labels (discarded_forest r)
  have small : (roots G).card ≤ m := by simpa using card_le_univ (roots G)
  rw [card_compl,Fintype.card_fin] at size
  have eq : (roots G).card = (univ.image tag).card + 5 := by omega
  refine ⟨tag,rel,eq,?_⟩
  by_cases many : 1 < (univ.image tag).card
  · have fixed : ∀ i ∈ (roots G)ᶜ, tag (G i).1 = tag (G i).2 :=
      fun i hi => (rel _ _).mpr (one_link hi)
    have bound : 3 * (univ.image tag).card ≤ 2 * (roots G).card := by
      calc
        _ = ∑ _v ∈ univ.image tag, 3 := by simp [Nat.mul_comm]
        _ ≤ ∑ v ∈ univ.image tag, (Incidences G tag v).card :=
          sum_le_sum (fun _ hv => three_incident r (by omega) fixed hv many)
        _ ≤ _ := incidence_bound G tag
    omega
  · omega

end OMA.S_arxiv_2407_20217.CutShift

namespace OMA.S_arxiv_2407_20217.CutShift
open Network Finset
variable {n m : ℕ} {G : MultiGraph n m} {i j : Fin m}

def Related (G : MultiGraph n m) (i j : Fin m) := i = j ∨ Bond G i j

theorem Related.symm (h : Related G i j) : Related G j i :=
  h.imp Eq.symm Bond.symm

theorem Related.trans {k : Fin m} (r : Robust G) (a : Related G i j) (b : Related G j k) :
    Related G i k := by
  rcases a with rfl|a
  · exact b
  rcases b with rfl|b
  · exact Or.inr a
  by_cases eq : i=k
  · exact Or.inl eq
  · exact Or.inr (a.trans_of_ne r b eq)

noncomputable def leader (r : Robust G) (i : Fin m) : Fin m :=
  Classical.choose (exists_root r i)

theorem leader_root (r : Robust G) (i : Fin m) : leader r i ∈ roots G :=
  (Classical.choose_spec (exists_root r i)).1

theorem leader_related (r : Robust G) (i : Fin m) : Related G (leader r i) i :=
  (Classical.choose_spec (exists_root r i)).2

theorem leader_fixed (r : Robust G) (hi : i ∈ roots G) : leader r i = i :=
  (leader_related r i).resolve_right (distinct_classes (leader_root r i) hi)

theorem leader_iff (r : Robust G) : leader r i = leader r j ↔ Related G i j := by
  constructor
  · intro same
    have hj := leader_related r j
    rw [← same] at hj
    exact (leader_related r i).symm.trans r hj
  · intro same
    have both := ((leader_related r i).trans r same).trans r (leader_related r j).symm
    exact both.resolve_right (distinct_classes (leader_root r i) (leader_root r j))

theorem replace_failure {T : Finset (Fin m)} (cut : PairCut G i j)
    (hi : i ∉ T) (hj : j ∉ T) :
    ConnectedWith G (insert i T)ᶜ ↔ ConnectedWith G (insert j T)ᶜ := by
  let S := (insert i (insert j T))ᶜ
  have swap := crossing_iff cut (S:=S) (by simp [S]) (by simp [S])
  have a : insert i S = (insert j T)ᶜ := by
    ext t
    by_cases ti : t=i
    · subst t
      simp [S,cut.distinct,hi]
    · simp [S,ti]
  have b : insert j S = (insert i T)ᶜ := by
    ext t
    by_cases tj : t=j
    · subst t
      simp [S,cut.distinct.symm,hj]
    · simp [S,tj]
  rw [a,b] at swap
  exact swap.symm

theorem single_failure (r : Robust G) (D : Finset (Fin m)) (conn : ConnectedWith G Dᶜ) :
    Set.InjOn (leader r) ↑D := by
  intro i hi j hj same
  rcases (leader_iff r).mp same with eq|pair
  · exact eq
  obtain ⟨cut⟩ := pair.cut r
  exact (cannot_drop_both cut (fun h => mem_compl.mp h hi) (fun h => mem_compl.mp h hj) conn).elim

private theorem project_aux (r : Robust G) (D : Finset (Fin m)) (inj : Set.InjOn (leader r) ↑D)
    (P : Finset (Fin m)) (sub : P ⊆ roots G) (sep : ∀ i ∈ D, leader r i ∉ P) :
    ConnectedWith G (D ∪ P)ᶜ ↔ ConnectedWith G (D.image (leader r) ∪ P)ᶜ := by
  induction D using Finset.induction_on generalizing P with
  | empty => simp
  | @insert i D hi ih =>
    have li := leader_root r i
    have lp := sep i (mem_insert_self _ _)
    have ip : i ∉ P := by
      intro h
      exact lp ((leader_fixed r (sub h)).symm ▸ h)
    have ld : leader r i ∉ D := by
      intro h
      have same : leader r i = i :=
        inj (mem_insert_of_mem h) (mem_insert_self _ _) (leader_fixed r li)
      exact hi (same ▸ h)
    have replace : ConnectedWith G (insert i (D ∪ P))ᶜ ↔
        ConnectedWith G (insert (leader r i) (D ∪ P))ᶜ := by
      rcases leader_related r i with eq|pair
      · rw [eq]
      obtain ⟨cut⟩ := pair.symm.cut r
      exact replace_failure cut (by simp [hi,ip]) (by simp [ld,lp])
    have rest : Set.InjOn (leader r) ↑D :=
      fun _ ha _ hb => inj (mem_insert_of_mem ha) (mem_insert_of_mem hb)
    have sep' : ∀ j ∈ D, leader r j ∉ insert (leader r i) P := by
      intro j hj hj'
      rcases mem_insert.mp hj' with eq|h
      · have ji : j=i := inj (mem_insert_of_mem hj) (mem_insert_self _ _) eq
        exact hi (ji ▸ hj)
      · exact sep j (mem_insert_of_mem hj) h
    have pass := ih rest (insert (leader r i) P) (insert_subset li sub) sep'
    rw [union_insert,union_insert] at pass
    rw [insert_union,image_insert,insert_union]
    exact replace.trans pass

/-- Move every physical failure onto its representative. Two failures
in the same series class always disconnect the network. -/
theorem project_failures (r : Robust G) (D : Finset (Fin m)) :
    ConnectedWith G Dᶜ ↔ Set.InjOn (leader r) ↑D ∧
      ConnectedWith G (D.image (leader r))ᶜ := by
  have eq (inj : Set.InjOn (leader r) ↑D) :
      ConnectedWith G Dᶜ ↔ ConnectedWith G (D.image (leader r))ᶜ := by
    simpa using project_aux r D inj ∅ (empty_subset _) (by simp)
  constructor
  · intro conn
    have inj := single_failure r D conn
    exact ⟨inj,(eq inj).mp conn⟩
  · exact fun h => (eq h.1).mpr h.2

end OMA.S_arxiv_2407_20217.CutShift

namespace OMA.S_arxiv_2407_20217.CutShift
open Network Finset
variable {n m : ℕ} {G : MultiGraph n m}

def CoreStep (G : MultiGraph n m) (tag : Fin n → Fin n) (P : Finset (Fin m))
    (u v : Fin n) := ∃ i ∈ roots G, i ∉ P ∧ Endpoints (tag (G i).1,tag (G i).2) u v

/-- All-terminal connectivity on just the components and the retained
labels, with P the set of failed representatives. -/
def CoreConnected (G : MultiGraph n m) (tag : Fin n → Fin n) (P : Finset (Fin m)) :=
  ∀ u ∈ univ.image tag, ∀ v ∈ univ.image tag, Relation.ReflTransGen (CoreStep G tag P) u v

theorem core_iff {tag : Fin n → Fin n} (rel : ∀ a b, tag a = tag b ↔ Path G (roots G)ᶜ a b)
    {P : Finset (Fin m)} (sub : P ⊆ roots G) :
    ConnectedWith G Pᶜ ↔ CoreConnected G tag P := by
  constructor
  · intro conn u hu v hv
    obtain ⟨a,_,rfl⟩ := mem_image.mp hu
    obtain ⟨b,_,rfl⟩ := mem_image.mp hv
    have p := conn a b
    induction p with
    | refl => exact .refl
    | @tail x y _ step ih =>
      specialize ih (mem_univ x) (mem_image_of_mem tag (mem_univ x))
      obtain ⟨i,hi,ends⟩ := step
      by_cases root : i ∈ roots G
      · refine ih.tail ⟨i,root,mem_compl.mp hi,?_⟩
        rcases ends with eq|eq
        · exact Or.inl (by rw [eq])
        · exact Or.inr (by rw [eq])
      · have eq := (rel x y).mpr (.single ⟨i,mem_compl.mpr root,ends⟩)
        rwa [← eq]
  · intro conn a b
    have fibre {x y} (eq : tag x = tag y) : Path G Pᶜ x y :=
      extend_path (fun _ h => mem_compl.mpr (fun h' => mem_compl.mp h (sub h'))) ((rel x y).mp eq)
    have lift {v : Fin n} (p : Relation.ReflTransGen (CoreStep G tag P) (tag a) v) :
        ∃ x, tag x = v ∧ Path G Pᶜ a x := by
      induction p with
      | refl => exact ⟨a,rfl,.refl⟩
      | tail _ step ih =>
        obtain ⟨x,hx,reach⟩ := ih
        obtain ⟨i,_,hi,dir|rev⟩ := step
        · obtain ⟨h1,h2⟩ := Prod.mk.inj dir
          exact ⟨_,h2,(reach.trans (fibre (hx.trans h1.symm))).trans
            (one_link (mem_compl.mpr hi))⟩
        · obtain ⟨h1,h2⟩ := Prod.mk.inj rev
          exact ⟨_,h1,(reach.trans (fibre (hx.trans h2.symm))).trans
            (backwards (one_link (mem_compl.mpr hi)))⟩
    obtain ⟨x,hx,p⟩ := lift (conn _ (mem_image_of_mem tag (mem_univ a))
      _ (mem_image_of_mem tag (mem_univ b)))
    exact p.trans (fibre hx)

theorem retained_labels (r : Robust G) (D : Finset (Fin m)) : D.image (leader r) ⊆ roots G := by
  intro j hj
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  exact leader_root r i

theorem core_survives_two (r : Robust G) {tag : Fin n → Fin n}
    (rel : ∀ a b, tag a = tag b ↔ Path G (roots G)ᶜ a b)
    {i j : Fin m} (hi : i ∈ roots G) (hj : j ∈ roots G) : CoreConnected G tag {i,j} := by
  apply (core_iff rel (insert_subset hi (singleton_subset_iff.mpr hj))).mp
  have eq : ({i,j} : Finset (Fin m))ᶜ = (univ.erase i).erase j := by
    ext k
    simp [and_comm]
  rw [eq]
  exact roots_survive_two r hi hj

/-- A complete all-terminal test for any physical failure set. After
checking that no series class failed twice, test the compressed graph,
which has at most ten vertices and fifteen edges at surplus five. -/
theorem compress (r : Robust G) (surplus : m = n + 5) :
    ∃ tag : Fin n → Fin n,
      (roots G).card = (univ.image tag).card + 5 ∧
      (univ.image tag).card ≤ 10 ∧ (roots G).card ≤ 15 ∧
      (∀ i ∈ roots G, ∀ j ∈ roots G, CoreConnected G tag {i,j}) ∧
      (∀ D : Finset (Fin m), ConnectedWith G Dᶜ ↔
        Set.InjOn (leader r) ↑D ∧ CoreConnected G tag (D.image (leader r))) := by
  obtain ⟨tag,rel,size,v,e⟩ := core_bound r surplus
  refine ⟨tag,size,v,e,fun _ hi _ hj => core_survives_two r rel hi hj,?_⟩
  intro D
  rw [project_failures r D,core_iff rel (retained_labels r D)]

end OMA.S_arxiv_2407_20217.CutShift

namespace OMA.S_arxiv_2407_20217.CutShift
open Finset Network ChainCount
variable {n m : ℕ} {G : MultiGraph n m} (r : Robust G)

noncomputable def route (i : Fin m) : ↥(roots G) := ⟨leader r i,leader_root r i⟩

noncomputable def width (e : ↥(roots G)) := Fintype.card {i // route r i = e}

theorem width_pos (e : ↥(roots G)) : 0 < width r e :=
  Fintype.card_pos_iff.mpr ⟨⟨e.val,Subtype.ext (leader_fixed r e.property)⟩⟩

noncomputable def physical : Link (width r) ≃ Fin m :=
  (Equiv.sigmaCongrRight (fun e : ↥(roots G) =>
    (Fintype.equivFin {i // route r i = e}).symm)).trans (Equiv.sigmaFiberEquiv (route r))

theorem width_sum : ∑ e, width r e = m := by
  have size := Fintype.card_congr (physical r)
  simpa [Link,Fintype.card_sigma] using size

theorem representative (a : Link (width r)) : leader r (physical r a) = a.1.val := by
  obtain ⟨e,k⟩ := a
  exact congrArg Subtype.val (((Fintype.equivFin {i // route r i = e}).symm k).property)

def allowed (G : MultiGraph n m) (tag : Fin n → Fin n) (A : Finset ↥(roots G)) :=
  CoreConnected G tag (A.image Subtype.val)

open Classical in
noncomputable def coreCoeff (tag : Fin n → Fin n) (k : ℕ) : ℕ :=
  ∑ A ∈ ((univ : Finset ↥(roots G)).powersetCard k).filter (allowed G tag),
    ∏ e ∈ A, width r e

variable (tag : Fin n → Fin n)
    (test : ∀ D : Finset (Fin m), ConnectedWith G Dᶜ ↔
      Set.InjOn (leader r) ↑D ∧ CoreConnected G tag (D.image (leader r)))

include test in
theorem core_test (T : Finset (Link (width r))) :
    ConnectedWith G (univ \ T.map (physical r).toEmbedding) ↔
      singleBreaks (width r) T ∧ allowed G tag (support (width r) T) := by
  let D := T.map (physical r).toEmbedding
  change ConnectedWith G Dᶜ ↔ _
  have eq : D.image (leader r) = (support (width r) T).image Subtype.val := by
    unfold D support
    rw [map_eq_image,image_image,image_image]
    apply image_congr
    intro a _
    exact representative r a
  rw [test,eq]
  apply and_congr_left
  intro _
  constructor
  · intro h a ha b hb same
    have link : physical r a = physical r b := h (mem_map_of_mem _ ha) (mem_map_of_mem _ hb)
      (by simp [representative,same])
    exact (physical r).injective link
  · intro h i hi j hj same
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hj
    simp only [Equiv.toEmbedding_apply,representative] at same
    rw [h ha hb (Subtype.ext same)]

open Classical in
include test in
theorem core_count (k : ℕ) :
    (((univ : Finset (Link (width r))).powersetCard k).filter
      (fun T => ConnectedWith G (univ \ T.map (physical r).toEmbedding))).card =
      coreCoeff r tag k :=
  count_of_connectivity_iff (width r) k _ (allowed G tag) (core_test r tag test)

include test in
theorem core_formula (surplus : m = n + 5) (p : ℝ) :
    reliability G p = ∑ k ∈ range 7, (coreCoeff r tag k : ℝ) * p^(m-k) * (1-p)^k := by
  classical
  have cells : 0 < n := Nat.zero_lt_of_lt (G ⟨0,by omega⟩).1.isLt
  rw [reliability_of_failure_counts G (physical r) _ (core_count r tag test) p]
  symm
  apply sum_subset (range_mono (by omega))
  intro k _ hk
  have big : 6 < k := by simp only [mem_range] at hk; omega
  have zero : coreCoeff r tag k = 0 := by
    rw [← core_count r tag test,card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro T ht
    obtain ⟨size,conn⟩ := mem_filter.mp ht
    have len := (mem_powersetCard.mp size).2
    have live : n ≤ (univ \ T.map (physical r).toEmbedding).card + 1 := by
      let _ : Nonempty (Fin n) := ⟨⟨0,cells⟩⟩
      simpa using PositiveChains.card_vertices_le_operating_edges _ G conn
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_map,len] at live
    have cap : k ≤ m := by
      have h := card_le_univ T
      rwa [len,Fintype.card_congr (physical r),Fintype.card_fin] at h
    omega
  simp [zero]

theorem small_core_polynomial (surplus : m = n + 5) :
    ∃ tag : Fin n → Fin n,
      (roots G).card = (univ.image tag).card + 5 ∧
      (univ.image tag).card ≤ 10 ∧ (roots G).card ≤ 15 ∧
      (∀ i ∈ roots G, ∀ j ∈ roots G, CoreConnected G tag {i,j}) ∧
      (∀ p : ℝ, reliability G p =
        ∑ k ∈ range 7, (coreCoeff r tag k : ℝ) * p^(m-k) * (1-p)^k) := by
  obtain ⟨c,size,v,e,good,h⟩ := compress r surplus
  exact ⟨c,size,v,e,good,core_formula r c h surplus⟩

end OMA.S_arxiv_2407_20217.CutShift

namespace OMA.S_arxiv_2407_20217.Network
open Finset
variable {n m : ℕ} {G : MultiGraph n m} {e f : Fin m}

def Bridge (G : MultiGraph n m) (e : Fin m) : Prop :=
  ¬ConnectedWith G (univ.erase e)

theorem Bridge.required (cut : Bridge G e) {S} (works : ConnectedWith G S) : e ∈ S := by
  by_contra missing
  apply cut
  apply extend_connected _ works
  exact fun i hi => mem_erase.mpr ⟨fun eq => missing (eq ▸ hi),mem_univ i⟩

open Classical in
/-- A law on physical working states may include shared risks and deterministic links. -/
noncomputable def service (G : MultiGraph n m) (law : Finset (Fin m) → ℝ) :=
  ∑ S ∈ (univ : Finset (Fin m)).powerset, if ConnectedWith G S then law S else 0

theorem service_gain {H : MultiGraph n m}
    (preserve : ∀ S, ConnectedWith G S → ConnectedWith H S)
    (witness : Finset (Fin m)) (old : ¬ ConnectedWith G witness) (new : ConnectedWith H witness)
    (law : Finset (Fin m) → ℝ) (positive : ∀ S, 0 ≤ law S) :
    law witness ≤ service H law - service G law := by
  classical
  unfold service
  rw [← sum_sub_distrib]
  let gain (S) := (if ConnectedWith H S then law S else 0) - (if ConnectedWith G S then law S else 0)
  have nonnegative (S) : 0 ≤ gain S := by
    by_cases ok : ConnectedWith G S
    · simp [gain,ok,preserve S ok]
    · by_cases repaired : ConnectedWith H S <;> simp [gain,ok,repaired,positive]
  have h := single_le_sum (f:=gain) (s:=(univ : Finset (Fin m)).powerset)
    (fun S _ => nonnegative S) (show witness ∈ (univ : Finset (Fin m)).powerset by simp)
  rw [show gain witness = law witness by simp [gain,old,new]] at h
  exact h

/-- One spare link allows a bridge to be moved onto a redundant route. Every
previously working state still works. Losing just that bridge now also works. -/
theorem bridge_states (cut : Bridge G e) (spare : ConnectedWith G (univ.erase f)) :
    (∀ S, ConnectedWith G S → ConnectedWith (move G e f) S) ∧
    ConnectedWith (move G e f) (univ.erase e) := by
  have ne : e ≠ f := fun h => cut (h.symm ▸ spare)
  exact ⟨fun _ old => move_connected ne (cut.required old) old,move_spare ne spare⟩

theorem bridge_gain (cut : Bridge G e) (spare : ConnectedWith G (univ.erase f))
    (law : Finset (Fin m) → ℝ) (positive : ∀ S, 0 ≤ law S) :
    law (univ.erase e) ≤ service (move G e f) law - service G law :=
  service_gain (bridge_states cut spare).1 _ cut (bridge_states cut spare).2 law positive

/-- A single design strictly improves the entire open interval. Only a cycle somewhere in the network is needed. -/
theorem bridge_improvement (size : n ≤ m) (conn : ConnectedWith G univ) (cut : Bridge G e) :
    ∃ H : MultiGraph n m, ConnectedWith H univ ∧
      ∀ p : ℝ, 0 < p → p < 1 → reliability G p < reliability H p := by
  classical
  have hn : 0 < n := Nat.zero_lt_of_lt (G e).1.isLt
  obtain ⟨f,spare⟩ := spare_link hn size conn
  obtain ⟨preserve,gain⟩ := bridge_states cut spare
  refine ⟨move G e f,preserve _ conn,?_⟩
  intro p hp hp'
  let law (S : Finset (Fin m)) := p^S.card * (1-p)^(m-S.card)
  have pos (S) : 0 < law S := mul_pos (pow_pos hp _) (pow_pos (sub_pos.mpr hp') _)
  exact sub_pos.mp (lt_of_lt_of_le (pos _) (bridge_gain cut spare law (fun S => (pos S).le)))

end OMA.S_arxiv_2407_20217.Network

namespace OMA.S_arxiv_2407_20217.PairDesign
open Finset CutShift Network
variable {n m : ℕ} {G : MultiGraph n m}

open Classical in
noncomputable def successful (G : MultiGraph n m) (k : ℕ) :=
  ((univ : Finset (Fin m)).powersetCard k).filter (fun D => ConnectedWith G Dᶜ)

@[simp] theorem success {k : ℕ} {D : Finset (Fin m)} :
    D ∈ successful G k ↔ D.card = k ∧ ConnectedWith G Dᶜ := by
  classical
  simp [successful]

open Classical in
theorem label_count {E : Type} [Fintype E] [DecidableEq E] (G : MultiGraph n m)
    (e : E ≃ Fin m) (k : ℕ) :
    (successful G k).card = (((univ : Finset E).powersetCard k).filter
      (fun T => ConnectedWith G (univ \ T.map e.toEmbedding))).card := by
  classical
  symm
  apply card_bij (fun T _ => T.map e.toEmbedding)
  · intro T ht
    obtain ⟨h,ok⟩ := mem_filter.mp ht
    exact success.mpr ⟨(card_map _).trans (mem_powersetCard.mp h).2,ok⟩
  · exact fun _ _ _ _ eq => map_injective _ eq
  · intro S hs
    obtain ⟨size,ok⟩ := success.mp hs
    have back : (S.map e.symm.toEmbedding).map e.toEmbedding = S := by ext; simp
    refine ⟨S.map e.symm.toEmbedding,mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _,by rw [card_map,size]⟩,?_⟩,back⟩
    rw [back]
    exact ok

end OMA.S_arxiv_2407_20217.PairDesign

namespace OMA.S_arxiv_2407_20217.CutShift
open Finset Network
variable {n m : ℕ} {G : MultiGraph n m} {tag : Fin n → Fin n}

/-- A maximal-size quotient. Every link lies in a series class and the
contraction of all nonrepresentatives has ten vertices. -/
structure FullCore (G : MultiGraph n m) (tag : Fin n → Fin n) : Prop where
  robust : Robust G
  rel : ∀ a b, tag a = tag b ↔ Path G (roots G)ᶜ a b
  verts : (univ.image tag).card = 10
  edges : (roots G).card = 15

theorem full_of_fifteen (r : Robust G) (size : m = n+5) (full : (roots G).card = 15) :
    ∃ tag, FullCore G tag := by
  obtain ⟨tag,rel,count,_⟩ := core_bound r size
  exact ⟨tag,r,rel,by omega,full⟩

noncomputable def star (G : MultiGraph n m) (tag : Fin n → Fin n) (v : Fin n) :=
  (univ : Finset ↥(roots G)).filter (fun e : ↥(roots G) => tag (G e).1 = v ∨ tag (G e).2 = v)

noncomputable def ports (G : MultiGraph n m) (tag : Fin n → Fin n) (v : Fin n) :=
  ∑ e : ↥(roots G), ((if tag (G e).1 = v then 1 else 0) + (if tag (G e).2 = v then 1 else 0) : ℕ)

theorem star_image (G : MultiGraph n m) (tag : Fin n → Fin n) (v : Fin n) :
    (star G tag v).image Subtype.val = Incidences G tag v := by
  ext e
  simp [star,Incidences,and_comm]

variable (h : FullCore G tag)
include h

theorem FullCore.fixed {e : Fin m} (he : e ∈ (roots G)ᶜ) : tag (G e).1 = tag (G e).2 :=
  (h.rel _ _).mpr (one_link he)

theorem FullCore.degree {v : Fin n} (hv : v ∈ univ.image tag) :
    (star G tag v).card = 3 ∧ ports G tag v = 3 := by
  have lower (u) (hu : u ∈ univ.image tag) : 3 ≤ (star G tag u).card := by
    have pos : 0 < m := by
      have bound : (roots G).card ≤ m := by simpa using card_le_univ (roots G)
      rw [h.edges] at bound
      omega
    have a := three_incident h.robust pos (fun _ hi => h.fixed hi) hu (by rw [h.verts]; decide)
    rwa [← star_image,card_image_of_injective _ Subtype.val_injective] at a
  have upper (u) : (star G tag u).card ≤ ports G tag u := by
    unfold star ports
    calc
      _ = ∑ i : ↥(roots G), if tag (G i).1 = u ∨ tag (G i).2 = u then 1 else 0 := by
        simp only [sum_boole,Nat.cast_id]
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        split_ifs <;> grind
  have total : ∑ u ∈ univ.image tag, ports G tag u = 30 := by
    unfold ports
    rw [sum_comm]
    have eq (i : ↥(roots G)) :
        ∑ u ∈ univ.image tag, ((if tag (G i).1 = u then 1 else 0) +
          (if tag (G i).2 = u then 1 else 0) : ℕ) = 2 := by
      rw [sum_add_distrib]
      simp [mem_image_of_mem tag (mem_univ _)]
    simp only [eq,sum_const,card_univ,Fintype.card_coe,h.edges]
    decide
  have ceil : ports G tag v ≤ 3 := by
    by_contra! bad
    have lt : (∑ _u ∈ univ.image tag, 3) < ∑ u ∈ univ.image tag, ports G tag u :=
      sum_lt_sum (fun u hu => (lower u hu).trans (upper u)) ⟨v,hv,bad⟩
    simp [total,h.verts] at lt
  exact ⟨le_antisymm ((upper _).trans ceil) (lower _ hv),
    le_antisymm ceil ((lower _ hv).trans (upper _))⟩

theorem FullCore.star_fails {v : Fin n} (hv : v ∈ univ.image tag) :
    ¬allowed G tag (star G tag v) := by
  intro ok
  unfold allowed at ok
  rw [star_image] at ok
  have path := (core_iff h.rel (filter_subset _ _)).mpr ok
  obtain ⟨i,live,inc⟩ := escape (fun _ hi => h.fixed hi) hv (by rw [h.verts]; decide) path
  exact mem_compl.mp live inc

theorem FullCore.different : Set.InjOn (star G tag) ↑(univ.image tag) := by
  intro u hu v hv same
  by_contra ne
  have inc (i : Fin m) (hi : i ∈ roots G) :
      (tag (G i).1 = u ∨ tag (G i).2 = u) ↔ (tag (G i).1 = v ∨ tag (G i).2 = v) := by
    have a := congrArg (fun S => (⟨i,hi⟩ : ↥(roots G)) ∈ S) same
    simpa [star] using Iff.of_eq a
  let color (x : Fin n) := decide (tag x = u ∨ tag x = v)
  have fixed : Respects G univ color := by
    intro i _
    unfold color
    by_cases hi : i ∈ roots G
    · apply decide_eq_decide.mpr
      have alt := inc i hi
      grind
    · rw [h.fixed (mem_compl.mpr hi)]
  have full : ConnectedWith G univ := by
    obtain ⟨i,_⟩ := card_pos.mp (show 0 < (roots G).card by rw [h.edges]; decide)
    exact extend_connected (subset_univ _) (h.robust i)
  have all := (connected_iff _ _).mp full color fixed
  obtain ⟨x,_,hx⟩ := mem_image.mp hu
  have sub : univ.image tag ⊆ {u,v} := by
    intro w hw
    obtain ⟨y,_,rfl⟩ := mem_image.mp hw
    simpa [color,hx] using all y x
  have := card_le_card sub
  simp [ne,h.verts] at this

theorem FullCore.twice (i : ↥(roots G)) :
    ((univ.image tag).filter (fun v => i ∈ star G tag v)).card = 2 := by
  let V := univ.image tag
  let hit (j : ↥(roots G)) := V.filter (fun v => j ∈ star G tag v)
  have upper (j) : (hit j).card ≤ 2 := by
    have sub : hit j ⊆ {tag (G j).1,tag (G j).2} := by
      intro v hv
      have x := (mem_filter.mp (mem_filter.mp hv).2).2
      exact mem_insert.mpr (x.imp Eq.symm (fun e => mem_singleton.mpr e.symm))
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
  have eq : (∑ j, (hit j).card) = ∑ _j : ↥(roots G), 2 := by
    calc
      _ = ∑ j, ∑ v ∈ V, if j ∈ star G tag v then 1 else 0 := by
        simp only [hit,sum_boole,Nat.cast_id]
      _ = ∑ v ∈ V, (star G tag v).card := by
        rw [sum_comm]
        apply sum_congr rfl
        intro v _
        have all : univ.filter (fun i => i ∈ star G tag v) = star G tag v := by ext; simp
        simp only [sum_boole,Nat.cast_id,all]
      _ = ∑ _v ∈ V, 3 := sum_congr rfl fun _ hv => (h.degree hv).1
      _ = _ := by simp [V,h.verts,h.edges]
  apply le_antisymm (upper i)
  by_contra! bad
  exact (sum_lt_sum (fun j _ => upper j) ⟨i,mem_univ _,bad⟩).ne eq

end OMA.S_arxiv_2407_20217.CutShift

namespace OMA.S_arxiv_2407_20217.CutShift
open Finset GeneralChains
variable {n m : ℕ} {G : MultiGraph n m} {tag : Fin n → Fin n}

def Cubic (K : Kernel) :=
  (∀ v, (univ.filter (fun i => (K i).1 = v)).card +
    (univ.filter (fun i => (K i).2 = v)).card = 3) ∧ ToleratesTwo K

namespace FullCore
variable (h : FullCore G tag)

noncomputable def vertex (h : FullCore G tag) : PetersenVertex ≃ ↥(univ.image tag) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_coe,h.verts]; decide)

noncomputable def edge (h : FullCore G tag) : PetersenEdge ≃ ↥(roots G) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_coe,h.edges]; decide)

noncomputable def code (h : FullCore G tag) (x : Fin n) : PetersenVertex :=
  if hx : x ∈ univ.image tag then h.vertex.symm ⟨x,hx⟩ else (true,0)

theorem decode {x : Fin n} (hx : x ∈ univ.image tag) : (h.vertex (h.code x)).val = x := by
  simp [code,hx]

theorem encode (a : PetersenVertex) : h.code (h.vertex a).val = a := by
  simp [code,(h.vertex a).property]

noncomputable def graph (h : FullCore G tag) : Kernel := fun i =>
  (h.code (tag (G (h.edge i)).1), h.code (tag (G (h.edge i)).2))

theorem decoded (i) :
    ((h.vertex (h.graph i).1).val,(h.vertex (h.graph i).2).val) =
      (tag (G (h.edge i)).1,tag (G (h.edge i)).2) := by
  unfold graph
  exact Prod.ext (h.decode (mem_image_of_mem _ (mem_univ _))) (h.decode (mem_image_of_mem _ (mem_univ _)))

theorem regular (v : PetersenVertex) :
    (univ.filter (fun i => (h.graph i).1 = v)).card +
      (univ.filter (fun i => (h.graph i).2 = v)).card = 3 := by
  let u := (h.vertex v).val
  have eq (x : Fin n) : h.code (tag x) = v ↔ tag x = u := by
    constructor
    · intro a
      rw [← h.decode (mem_image_of_mem tag (mem_univ x)),a]
    · intro a
      rw [a]
      exact h.encode v
  have deg := (h.degree (h.vertex v).property).2
  unfold ports at deg
  rw [← Equiv.sum_comp h.edge] at deg
  simp only [sum_add_distrib,sum_boole,Nat.cast_id] at deg
  simpa only [graph,eq,u] using deg

noncomputable def lossSet (h : FullCore G tag) (B : Finset PetersenEdge) :=
  (B.map h.edge.toEmbedding).image Subtype.val

theorem in_loss (B : Finset PetersenEdge) (i : PetersenEdge) :
    (h.edge i).val ∈ h.lossSet B ↔ i ∈ B := by
  simp [lossSet]

private theorem project (B : Finset PetersenEdge) :
    CoreConnected G tag (h.lossSet B) → KernelSurvives h.graph B := by
  intro ok a b
  let R (u v : PetersenVertex) := ∃ i ∉ B, Endpoints (h.graph i) u v
  have lift {x y} (path : Relation.ReflTransGen (CoreStep G tag (h.lossSet B)) x y) :
      Relation.ReflTransGen R (h.code x) (h.code y) := by
    induction path with
    | refl => exact .refl
    | tail _ step ih =>
      apply ih.tail
      obtain ⟨e,he,up,ends⟩ := step
      let i := h.edge.symm ⟨e,he⟩
      have eq : h.edge i = ⟨e,he⟩ := h.edge.apply_symm_apply _
      have alive : i ∉ B := fun bad => up (by simpa only [eq] using (h.in_loss B i).mpr bad)
      refine ⟨i,alive,?_⟩
      unfold graph
      rw [eq]
      rcases ends with dir|rev
      · exact Or.inl (congrArg (Prod.map h.code h.code) dir)
      · exact Or.inr (congrArg (Prod.map h.code h.code) rev)
  simpa only [h.encode] using lift (ok _ (h.vertex a).property _ (h.vertex b).property)

theorem survives_iff (B : Finset PetersenEdge) :
    KernelSurvives h.graph B ↔ CoreConnected G tag (h.lossSet B) := by
  refine ⟨?_,h.project B⟩
  intro ok u hu v hv
  let d := fun x => (h.vertex x).val
  have lift {x y} (path : Relation.ReflTransGen
      (fun a b => ∃ i ∉ B, Endpoints (h.graph i) a b) x y) :
      Relation.ReflTransGen (CoreStep G tag (h.lossSet B)) (d x) (d y) := by
    induction path with
    | refl => exact .refl
    | tail _ step ih =>
      obtain ⟨i,up,ends⟩ := step
      apply ih.tail
      refine ⟨_,(h.edge i).property,mt (h.in_loss B i).mp up,?_⟩
      rw [← h.decoded i]
      rcases ends with dir|rev
      · exact Or.inl (congrArg (Prod.map d d) dir)
      · exact Or.inr (congrArg (Prod.map d d) rev)
  simpa only [d,h.decode hu,h.decode hv] using lift (ok (h.code u) (h.code v))

theorem cubic : Cubic h.graph := by
  classical
  refine ⟨h.regular,?_⟩
  intro B size
  apply (h.survives_iff B).mpr
  let P := h.lossSet B
  have small : P.card ≤ 2 := card_image_le.trans (by rw [card_map]; exact size)
  have sub : P ⊆ roots G := by
    intro i hi
    obtain ⟨e,_,rfl⟩ := mem_image.mp hi
    exact e.property
  apply (core_iff h.rel sub).mp
  rcases lt_or_eq_of_le small with less|two
  · by_cases empty : P = ∅
    · rw [empty,compl_empty]
      exact Network.extend_connected (subset_univ _) (h.robust (h.edge (0,0)).val)
    · have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
      obtain ⟨i,eq⟩ := card_eq_one.mp (show P.card = 1 by omega)
      have same : Pᶜ = univ.erase i := by ext; simp [eq]
      rw [same]
      exact h.robust i
  · obtain ⟨i,j,_,eq⟩ := card_eq_two.mp two
    have same : Pᶜ = (univ.erase i).erase j := by ext; simp [eq,and_comm]
    rw [same]
    exact roots_survive_two h.robust (sub (by simp [eq])) (sub (by simp [eq]))

end FullCore
end OMA.S_arxiv_2407_20217.CutShift

namespace OMA.S_arxiv_2407_20217.CutShift
open GeneralChains Finset PairDesign Network
open scoped Topology
variable {n m : ℕ} {G : MultiGraph n m} {tag : Fin n → Fin n}

namespace FullCore
variable (h : FullCore G tag)

noncomputable def lengths (h : FullCore G tag) (e : PetersenEdge) := width h.robust (h.edge e)

theorem length_sum : ∑ e, h.lengths e = m := by
  unfold lengths
  rw [Equiv.sum_comp h.edge,width_sum]

theorem label_test (D : Finset (Fin m)) :
    ConnectedWith G Dᶜ ↔ Set.InjOn (leader h.robust) ↑D ∧
      CoreConnected G tag (D.image (leader h.robust)) := by
  rw [project_failures h.robust D,core_iff h.rel (retained_labels h.robust D)]

theorem reindex (k : ℕ) :
    deletionCoefficient h.graph h.lengths k = coreCoeff h.robust tag k := by
  classical
  unfold deletionCoefficient coreCoeff
  apply sum_bij (fun B _ => B.map h.edge.toEmbedding)
  · intro B hb
    obtain ⟨size,ok⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map,(mem_powersetCard.mp size).2]⟩,
      (h.survives_iff _).mp ok⟩
  · exact fun _ _ _ _ eq => map_injective _ eq
  · intro A ha
    obtain ⟨size,ok⟩ := mem_filter.mp ha
    have back : (A.map h.edge.symm.toEmbedding).map h.edge.toEmbedding = A := by ext; simp
    refine ⟨A.map h.edge.symm.toEmbedding,mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _,by rw [card_map,(mem_powersetCard.mp size).2]⟩,?_⟩,back⟩
    apply (h.survives_iff _).mpr
    unfold lossSet
    rw [back]
    exact ok
  · intro B _
    rw [prod_map]
    rfl

theorem exact_count (k : ℕ) :
    (successful G k).card = deletionCoefficient h.graph h.lengths k := by
  rw [label_count G (physical h.robust),core_count h.robust tag h.label_test,h.reindex]

theorem polynomial (surplus : m = n + 5) (p : ℝ) :
    reliability G p = ∑ k ∈ range 7,
      (deletionCoefficient h.graph h.lengths k : ℝ)*p^(m-k)*(1-p)^k := by
  simp only [h.reindex]
  exact core_formula h.robust tag h.label_test surplus p

end FullCore

end OMA.S_arxiv_2407_20217.CutShift

namespace OMA.S_arxiv_2407_20217.Split
open Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
abbrev Net (V E : Type) := E → V × V

def cost (S : Finset V) (a b : V) : ℕ := if a ∈ S ↔ b ∈ S then 0 else 1
def boundary (G : Net V E) (S : Finset V) := ∑ i, cost S (G i).1 (G i).2
def Strong (G : Net V E) := ∀ S : Finset V, S.Nonempty → S ≠ univ → 3 ≤ boundary G S
def ends (v a b : V) : ℕ := (if a=v then 1 else 0) + (if b=v then 1 else 0)
def degree (G : Net V E) (v : V) := ∑ i, ends v (G i).1 (G i).2
def Touch (G : Net V E) (v : V) (i : E) := (G i).1 = v ∨ (G i).2 = v

variable {G : Net V E} {v : V}

theorem total_degree (G : Net V E) : ∑ v, degree G v = 2 * Fintype.card E := by
  unfold degree ends
  rw [sum_comm]
  simp [sum_add_distrib,Nat.mul_comm]

theorem crowded (G : Net V E) (size : Fintype.card E = Fintype.card V + 5)
    (small : Fintype.card V < 10) : ∃ v, 4 ≤ degree G v := by
  by_contra! bad
  have h : (∑ v, degree G v) ≤ ∑ _v : V, 3 := sum_le_sum fun v _ => Nat.le_of_lt_succ (bad v)
  rw [total_degree,sum_const,card_univ,smul_eq_mul] at h
  omega

theorem submodular (G : Net V E) (S T : Finset V) :
    boundary G (S ∪ T) + boundary G (S ∩ T) ≤ boundary G S + boundary G T := by
  unfold boundary
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [cost,mem_union,mem_inter]
  by_cases a : (G i).1 ∈ S <;> by_cases b : (G i).2 ∈ S <;>
    by_cases c : (G i).1 ∈ T <;> by_cases d : (G i).2 ∈ T <;> simp [a,b,c,d]

structure Safe (G : Net V E) (v : V) (a b : E) : Prop where
  diff : a ≠ b
  left : Touch G v a
  right : Touch G v b
  avoid : ∀ S, v ∉ S → boundary G S = 3 →
    cost S (G a).1 (G a).2 = 1 → cost S (G b).1 (G b).2 ≠ 1

private theorem other (busy : 4 ≤ degree G v) (a : E) : ∃ b, a ≠ b ∧ Touch G v b := by
  by_contra! bad
  have two : degree G v ≤ ∑ i, if i = a then 2 else 0 := by
    apply sum_le_sum
    intro i _
    by_cases h : i = a
    · simp only [h,ends,if_true]
      split_ifs <;> decide
    · have absent := bad i (Ne.symm h)
      unfold Touch at absent
      simp [ends,h,not_or.mp absent]
  simp at two
  omega

/-- The largest size-three cut shore avoiding v and crossing a given
incident label contains all such shores. This includes parallel links. -/
private theorem envelope (strong : Strong G) (a : E) (ha : Touch G v a)
    (existsCut : ∃ S, v ∉ S ∧ boundary G S = 3 ∧ cost S (G a).1 (G a).2 = 1) :
    ∃ M, v ∉ M ∧ boundary G M = 3 ∧ cost M (G a).1 (G a).2 = 1 ∧
      ∀ T, v ∉ T → boundary G T = 3 → cost T (G a).1 (G a).2 = 1 → T ⊆ M := by
  classical
  let family := univ.filter (fun S : Finset V =>
    v ∉ S ∧ boundary G S = 3 ∧ cost S (G a).1 (G a).2 = 1)
  obtain ⟨A,hA⟩ := existsCut
  obtain ⟨M,hM,maximal⟩ := exists_max_image family card
    (show family.Nonempty from ⟨A,mem_filter.mpr ⟨mem_univ _,hA⟩⟩)
  obtain ⟨out,three,cross⟩ := (mem_filter.mp hM).2
  refine ⟨M,out,three,cross,?_⟩
  intro T vt bt ct
  have vu : v ∉ M ∪ T := by simp [out,vt]
  have vi : v ∉ M ∩ T := by simp [out]
  have both : (M ∩ T).Nonempty ∧ cost (M ∪ T) (G a).1 (G a).2 = 1 := by
    rcases ha with l|r
    · have x : (G a).2 ∈ M := by simpa [cost,l,out] using cross
      have y : (G a).2 ∈ T := by simpa [cost,l,vt] using ct
      exact ⟨⟨_,mem_inter.mpr ⟨x,y⟩⟩,by simp [cost,l,out,vt,x]⟩
    · have x : (G a).1 ∈ M := by simpa [cost,r,out] using cross
      have y : (G a).1 ∈ T := by simpa [cost,r,vt] using ct
      exact ⟨⟨_,mem_inter.mpr ⟨x,y⟩⟩,by simp [cost,r,out,vt,x]⟩
  have low := strong _ both.1 (fun eq => vi (eq.symm ▸ mem_univ _))
  have enough : (M ∪ T).Nonempty :=
    both.1.mono (fun i hi => mem_union_left _ (mem_inter.mp hi).1)
  have up := strong _ enough (fun eq => vu (eq.symm ▸ mem_univ _))
  have equality : boundary G (M ∪ T) = 3 := by
    have := submodular G M T
    omega
  have size := maximal (M ∪ T) (mem_filter.mpr ⟨mem_univ _,vu,equality,both.2⟩)
  have eq : M = M ∪ T := eq_of_subset_of_card_le subset_union_left size
  exact fun i hi => eq.symm ▸ mem_union_right M hi

theorem safe_pair (strong : Strong G) (busy : 4 ≤ degree G v) :
    ∃ a b, Safe G v a b := by
  classical
  have has : Nonempty E := by
    by_contra h
    have empty : (univ : Finset E) = ∅ := eq_empty_of_forall_notMem fun i _ => h ⟨i⟩
    simp [degree,empty] at busy
  obtain ⟨i⟩ := has
  obtain ⟨a,_,ha⟩ := other busy i
  obtain ⟨b,ab,hb⟩ := other busy a
  by_cases ok : Safe G v a b
  · exact ⟨a,b,ok⟩
  have witness : ∃ S, v ∉ S ∧ boundary G S = 3 ∧ cost S (G a).1 (G a).2 = 1 := by
    by_contra! bad
    exact ok ⟨ab,ha,hb,fun S out three cross => (bad S out three cross).elim⟩
  obtain ⟨M,vm,bm,am,all⟩ := envelope strong a ha witness
  have free : ∃ j, Touch G v j ∧ cost M (G j).1 (G j).2 ≠ 1 := by
    by_contra! bad
    have d : degree G v ≤ boundary G M := by
      apply sum_le_sum
      intro j _
      by_cases t : Touch G v j
      · have h := bad j t
        rw [h]
        unfold ends
        split_ifs <;> first | decide | simp_all [cost]
      · simp [ends,not_or.mp t]
    omega
  obtain ⟨j,hj,no⟩ := free
  refine ⟨a,j,fun e => no (e ▸ am),ha,hj,?_⟩
  intro T vt bt ct crosses
  have inc := all T vt bt ct
  apply no
  rcases hj with l|r
  · have x : (G j).2 ∈ T := by simpa [cost,l,vt] using crosses
    simp [cost,l,vm,inc x]
  · have x : (G j).1 ∈ T := by simpa [cost,r,vt] using crosses
    simp [cost,r,vm,inc x]

end OMA.S_arxiv_2407_20217.Split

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

namespace OMA.S_arxiv_2407_20217.Split
open Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def Working (G : Net V E) (D : Finset E) :=
  ∀ a b, Relation.ReflTransGen (fun u v => ∃ i ∉ D, Endpoints (G i) u v) a b

def Closed (G : Net V E) (D : Finset E) (S : Finset V) :=
  ∀ i ∉ D, (G i).1 ∈ S ↔ (G i).2 ∈ S

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
theorem working_iff (G : Net V E) (D : Finset E) :
    Working G D ↔ ∀ S : Finset V, Closed G D S → ∀ a b, a ∈ S ↔ b ∈ S := by
  classical
  constructor
  · intro ok S closed a b
    have path := ok a b
    induction path with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨i,hi,dir|rev⟩ := step
      · exact ih.trans (by simpa [dir] using closed i hi)
      · exact ih.trans (by simpa [rev] using (closed i hi).symm)
  · intro test a b
    let R := fun u v => ∃ i ∉ D, Endpoints (G i) u v
    let S := univ.filter (fun x => Relation.ReflTransGen R a x)
    have closed : Closed G D S := by
      intro i hi
      simp only [S,mem_filter,mem_univ,true_and]
      constructor
      · exact fun p => p.tail ⟨i,hi,Or.inl (Prod.eta _).symm⟩
      · exact fun p => p.tail ⟨i,hi,Or.inr (Prod.eta _).symm⟩
    exact (mem_filter.mp ((test S closed a b).mp
      (mem_filter.mpr ⟨mem_univ _,Relation.ReflTransGen.refl⟩))).2

def cut (G : Net V E) (S : Finset V) :=
  univ.filter (fun i => ¬((G i).1 ∈ S ↔ (G i).2 ∈ S))

omit [Fintype V] [DecidableEq E] in
theorem boundary_card (G : Net V E) (S : Finset V) : boundary G S = (cut G S).card := by
  unfold boundary cut
  calc
    _ = ∑ i, if ¬((G i).1 ∈ S ↔ (G i).2 ∈ S) then 1 else 0 := by
      apply sum_congr rfl
      intro i _
      simp [cost]
    _ = _ := by simp only [sum_boole,Nat.cast_id]

omit [DecidableEq E] in
theorem strong_iff (G : Net V E) : Strong G ↔ ∀ D : Finset E, D.card ≤ 2 → Working G D := by
  constructor
  · intro strong D small
    rw [working_iff]
    intro S closed a b
    by_cases empty : S = ∅
    · simp [empty]
    by_cases full : S = univ
    · simp [full]
    have sub : cut G S ⊆ D := by
      intro i hi
      exact by_contra fun out => (mem_filter.mp hi).2 (closed i out)
    have big := strong S (nonempty_iff_ne_empty.mpr empty) full
    rw [boundary_card] at big
    exact (Nat.not_lt.mpr ((card_le_card sub).trans small) big).elim
  · intro ok S occupied proper
    rw [boundary_card]
    by_contra! small
    have closed : Closed G (cut G S) S := by
      intro i hi
      by_contra cross
      exact hi (mem_filter.mpr ⟨mem_univ _,cross⟩)
    obtain ⟨v,hv⟩ := occupied
    have same := (working_iff _ _).mp (ok _ (by omega)) S closed
    exact proper (eq_univ_of_forall fun w => (same v w).mp hv)

theorem exactly_three {G : Net V E} (strong : Strong G)
    (nv : Fintype.card V = 10) (ne : Fintype.card E = 15) (v : V) : degree G v = 3 := by
  have low (u : V) : 3 ≤ degree G u := by
    have diff : ({u} : Finset V) ≠ univ := by
      intro h
      have eq := congrArg Finset.card h
      simp [nv] at eq
    apply (strong {u} (singleton_nonempty _) diff).trans
    apply sum_le_sum
    intro i _
    simp only [cost,ends,mem_singleton]
    split_ifs <;> grind
  apply le_antisymm _ (low v)
  by_contra! big
  have lt : (∑ _ : V, 3) < ∑ w, degree G w := sum_lt_sum (fun w _ => low w) ⟨v,mem_univ _,big⟩
  simp [total_degree,nv,ne] at lt

end OMA.S_arxiv_2407_20217.Split

namespace OMA.S_arxiv_2407_20217.Split
open Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Net V E} {v : V} {a b : E}

def inc (E : Type) : E ↪ Option E := ⟨some,fun _ _ h => Option.some.inj h⟩

def back (v : V) : Option V → V
  | none => v
  | some x => x

omit [Fintype V] in
theorem collapse (safe : Safe G v a b) (i : E) :
    Prod.map (back v) (back v) (splitNet G v a b (some i)) = G i := by
  by_cases chosen : i=a ∨ i=b
  · have touch : Touch G v i := by
      rcases chosen with rfl|rfl
      · exact safe.left
      · exact safe.right
    by_cases left : (G i).1 = v
    · simp [splitNet,chosen,shift,left,back]
      rw [← left]
    · simp [splitNet,chosen,shift,left,back]
      rw [← touch.resolve_left left]
  · simp [splitNet,chosen,back]

/-- With the auxiliary edge intact, contracting it recovers the old
network for every physical failure pattern. -/
theorem contract (safe : Safe G v a b) (D : Finset E) :
    Working G D ↔ Working (splitNet G v a b) (D.map (inc E)) := by
  classical
  rw [working_iff,working_iff]
  have live (i) : some i ∈ D.map (inc E) ↔ i ∈ D := by
    change inc E i ∈ D.map (inc E) ↔ _
    simp
  have fst (i) : back v (splitNet G v a b (some i)).1 = (G i).1 :=
    congrArg Prod.fst (collapse safe i)
  have snd (i) : back v (splitNet G v a b (some i)).2 = (G i).2 :=
    congrArg Prod.snd (collapse safe i)
  constructor
  · intro test S closed x y
    have both : some v ∈ S ↔ none ∈ S := closed none (by simp [inc])
    have mem (z : Option V) : back v z ∈ trace S ↔ z ∈ S := by
      cases z with
      | none => exact trace_mem.trans both
      | some i => exact trace_mem
    have ok : Closed G D (trace S) := by
      intro i hi
      rw [← fst i,← snd i,mem,mem]
      exact closed _ (mt (live i).mp hi)
    exact (mem x).symm.trans ((test _ ok _ _).trans (mem y))
  · intro test S closed x y
    let T := univ.filter (fun z => back v z ∈ S)
    have good : Closed (splitNet G v a b) (D.map (inc E)) T := by
      rintro (_|i) hi
      · simp only [T,splitNet,mem_filter,mem_univ,true_and]
        exact Iff.rfl
      · simpa only [T,mem_filter,mem_univ,true_and,fst,snd] using closed i (mt (live i).mpr hi)
    have h := test T good (some x) (some y)
    simp only [T,mem_filter,mem_univ,true_and] at h
    exact h

end OMA.S_arxiv_2407_20217.Split

namespace OMA.S_arxiv_2407_20217.Split
open Finset
variable {V E W F : Type} [Fintype E] [Fintype F]

open Classical in
noncomputable def coeff (G : Net V E) (x : E → ℕ) (k : ℕ) : ℕ :=
  ∑ S ∈ ((univ : Finset E).powersetCard k).filter (Working G), ∏ i ∈ S, x i

/-- Extend the index set by zero-length labels, or just relabel it.
The old labels identify the same successful failure patterns. -/
theorem weight_transfer (G : Net V E) (H : Net W F) (x : E → ℕ) (y : F → ℕ)
    (e : E ↪ F) (weights : ∀ i, y (e i) = x i)
    (outside : ∀ j, (∀ i, e i ≠ j) → y j = 0)
    (test : ∀ D : Finset E, Working G D ↔ Working H (D.map e)) (k : ℕ) :
    coeff G x k = coeff H y k := by
  classical
  let A := ((univ : Finset E).powersetCard k).filter (Working G)
  let B := ((univ : Finset F).powersetCard k).filter (Working H)
  let emb : Finset E ↪ Finset F := ⟨fun D => D.map e, map_injective e⟩
  have sub : A.map emb ⊆ B := by
    intro D hd
    obtain ⟨U,hu,rfl⟩ := mem_map.mp hd
    obtain ⟨size,ok⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      (card_map e).trans (mem_powersetCard.mp size).2⟩,(test U).mp ok⟩
  have zero (D : Finset F) (hd : D ∈ B) (missing : D ∉ A.map emb) :
      ∏ i ∈ D, y i = 0 := by
    by_contra nonzero
    let U := univ.filter (fun i => e i ∈ D)
    have eq : U.map e = D := by
      ext j
      constructor
      · intro hj
        obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
        exact (mem_filter.mp hi).2
      · intro hj
        by_contra absent
        apply nonzero
        apply prod_eq_zero hj
        apply outside
        rintro i rfl
        exact absent (mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩)
    obtain ⟨size,ok⟩ := mem_filter.mp hd
    apply missing
    refine mem_map.mpr ⟨U,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩,eq⟩
    · have hh : (U.map e).card = k := eq.symm ▸ (mem_powersetCard.mp size).2
      rwa [card_map] at hh
    · exact (test U).mpr (eq.symm ▸ ok)
  change (∑ D ∈ A, ∏ i ∈ D, x i) = ∑ D ∈ B, ∏ j ∈ D, y j
  rw [← sum_subset sub zero,sum_map]
  apply sum_congr rfl
  intro D _
  change _ = ∏ i ∈ D.map e, y i
  rw [prod_map]
  simp_rw [weights]

variable [Fintype V] [Fintype W]
omit [Fintype E] [Fintype F] in
theorem rename_working (G : Net V E) (H : Net W F) (v : V ≃ W) (e : E ≃ F)
    (agree : ∀ i, H (e i) = (v (G i).1,v (G i).2)) (D : Finset E) :
    Working G D ↔ Working H (D.map e.toEmbedding) := by
  classical
  rw [working_iff,working_iff]
  constructor
  · intro test S closed a b
    let T := univ.filter (fun z => v z ∈ S)
    have good : Closed G D T := by
      intro i hi
      have ne : e i ∉ D.map e.toEmbedding := by simpa using hi
      simpa [T,agree] using closed (e i) ne
    simpa [T] using test T good (v.symm a) (v.symm b)
  · intro test S closed a b
    let T := univ.filter (fun z => v.symm z ∈ S)
    have good : Closed H (D.map e.toEmbedding) T := by
      intro j
      obtain ⟨i,rfl⟩ := e.surjective j
      intro hi
      have ne : i ∉ D := by simpa using hi
      simpa [T,agree] using closed i ne
    simpa [T] using test T good (v a) (v b)

end OMA.S_arxiv_2407_20217.Split

namespace OMA.S_arxiv_2407_20217.Split
open Finset GeneralChains CutShift
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A weighted representation on exactly the candidate types used in H1. -/
def Model (G : Net V E) (x : E → ℕ) (K : Kernel) (y : PetersenEdge → ℕ) :=
  Cubic K ∧ (∑ i, y i) = (∑ i, x i) ∧
    (∀ k, deletionCoefficient K y k = coeff G x k) ∧
    ((∀ i, 0 < y i) → (∀ i, 0 < x i) ∧ Fintype.card V = 10)

theorem ten (G : Net V E) (x : E → ℕ) (strong : Strong G)
    (nv : Fintype.card V = 10) (ne : Fintype.card E = 15) :
    ∃ K y, Model G x K y := by
  classical
  let v : V ≃ PetersenVertex := Fintype.equivOfCardEq (by rw [nv]; decide)
  let e : E ≃ PetersenEdge := Fintype.equivOfCardEq (by rw [ne]; decide)
  let K : Kernel := fun j => (v (G (e.symm j)).1, v (G (e.symm j)).2)
  let y (j) := x (e.symm j)
  have eq (i) : K (e i) = (v (G i).1,v (G i).2) := by simp [K]
  have weights (i) : y (e i) = x i := by simp [y]
  have test := rename_working G K v e eq
  refine ⟨K,y,⟨?_,?_⟩,Equiv.sum_comp e.symm x,?_,?_⟩
  · intro u
    obtain ⟨w,rfl⟩ := v.surjective u
    have deg := exactly_three strong nv ne w
    have d : 3 = ∑ i, ends (v w) (K i).1 (K i).2 := by
      rw [← Equiv.sum_comp e]
      simpa [degree,ends,eq] using deg.symm
    simpa only [ends,sum_add_distrib,sum_boole,Nat.cast_id] using d.symm
  · intro B small
    have back : (B.map e.symm.toEmbedding).map e.toEmbedding = B := by ext; simp
    have ok := (strong_iff G).mp strong (B.map e.symm.toEmbedding) (by simpa using small)
    have lifted := (test _).mp ok
    rw [back] at lifted
    exact lifted
  · intro k
    have same := weight_transfer G K x y e.toEmbedding weights
      (fun j out => (out (e.symm j) (e.apply_symm_apply _)).elim) test k
    exact same.symm
  · intro pos
    exact ⟨fun i => by rw [← weights]; exact pos _,nv⟩

end OMA.S_arxiv_2407_20217.Split

namespace OMA.S_arxiv_2407_20217.Split
open Finset GeneralChains CutShift

def extend {E : Type} (x : E → ℕ) : Option E → ℕ
  | none => 0
  | some i => x i

private theorem growAux (fuel : ℕ) :
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : Net V E) (x : E → ℕ), Strong G → Fintype.card E = Fintype.card V + 5 →
      Fintype.card V + fuel = 10 → ∃ K y, Model G x K y := by
  induction fuel with
  | zero =>
    intro V E _ _ _ _ G x strong size count
    exact ten G x strong (by omega) (by omega)
  | succ fuel ih =>
    intro V E _ _ _ _ G x strong size count
    obtain ⟨v,busy⟩ := crowded G size (by omega)
    obtain ⟨a,b,safe⟩ := safe_pair strong busy
    have total : ∑ i, extend x i = ∑ i, x i := by
      rw [Fintype.sum_option]
      simp [extend]
    obtain ⟨K,y,cubic,ysum,counts,positive⟩ :=
      ih (Option V) (Option E) (splitNet G v a b) (extend x) (split_strong strong safe)
        (by simp only [Fintype.card_option]; omega) (by simp only [Fintype.card_option]; omega)
    refine ⟨K,y,cubic,ysum.trans total,?_,?_⟩
    · intro k
      rw [counts]
      symm
      apply weight_transfer G _ x _ (inc E) (fun _ => rfl) _ (contract safe)
      rintro (_|i) out
      · rfl
      · exact (out i rfl).elim
    · intro all
      exact ((Nat.lt_irrefl 0) ((positive all).1 none)).elim

/-- A three-edge-connected multigraph of excess five admits a cubic
expansion with exactly the same weighted deletion counts. A proper
expansion has at least one zero-length edge. -/
theorem expansion {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Net V E) (x : E → ℕ) (strong : Strong G) (size : Fintype.card E = Fintype.card V + 5)
    (small : Fintype.card V ≤ 10) : ∃ K y, Model G x K y :=
  growAux (10-Fintype.card V) V E G x strong size (by omega)

end OMA.S_arxiv_2407_20217.Split

namespace OMA.S_arxiv_2407_20217.CutShift
open Finset Network Split
variable {n m : ℕ} {G : MultiGraph n m} {tag : Fin n → Fin n}

noncomputable def point (tag : Fin n → Fin n) (x : Fin n) : ↥(univ.image tag) :=
  ⟨tag x,mem_image_of_mem _ (mem_univ _)⟩

noncomputable def reduced (G : MultiGraph n m) (tag : Fin n → Fin n) :
    Net ↥(univ.image tag) ↥(roots G) :=
  fun i => (point tag (G i).1,point tag (G i).2)

theorem quotient_test (G : MultiGraph n m) (tag : Fin n → Fin n) (D : Finset ↥(roots G)) :
    Working (reduced G tag) D ↔ allowed G tag D := by
  classical
  have lost (i : ↥(roots G)) : i.val ∈ D.image Subtype.val ↔ i ∈ D := by simp
  constructor
  · intro ok a ha b hb
    have lift (x y : ↥(univ.image tag))
        (path : Relation.ReflTransGen (fun u v => ∃ e ∉ D, Endpoints (reduced G tag e) u v) x y) :
        Relation.ReflTransGen (CoreStep G tag (D.image Subtype.val)) x.val y.val := by
      induction path with
      | refl => exact .refl
      | tail _ step ih =>
        obtain ⟨i,hi,ends⟩ := step
        apply ih.tail
        refine ⟨_,i.property,mt (lost i).mp hi,?_⟩
        rcases ends with dir|rev
        · exact Or.inl (congrArg (Prod.map Subtype.val Subtype.val) dir)
        · exact Or.inr (congrArg (Prod.map Subtype.val Subtype.val) rev)
    exact lift ⟨a,ha⟩ ⟨b,hb⟩ (ok _ _)
  · intro ok
    rw [working_iff]
    intro S closed x y
    have consistent {a b : Fin n}
        (path : Relation.ReflTransGen (CoreStep G tag (D.image Subtype.val)) a b) :
        a ∈ S.image Subtype.val ↔ b ∈ S.image Subtype.val := by
      induction path with
      | refl => rfl
      | tail _ step ih =>
        obtain ⟨i,hi,out,ends⟩ := step
        let j : ↥(roots G) := ⟨i,hi⟩
        have rel := closed j (mt (lost j).mpr out)
        have mem (z) : tag z ∈ S.image Subtype.val ↔ point tag z ∈ S := by
          change (point tag z).val ∈ S.image Subtype.val ↔ _
          simp
        have joined : tag (G i).1 ∈ S.image Subtype.val ↔ tag (G i).2 ∈ S.image Subtype.val :=
          (mem _).trans (rel.trans (mem _).symm)
        apply ih.trans
        rcases ends with dir|rev
        · obtain ⟨l,r⟩ := Prod.mk.inj dir
          rw [← l,← r]
          exact joined
        · obtain ⟨l,r⟩ := Prod.mk.inj rev
          rw [← l,← r]
          exact joined.symm
    simpa using consistent (ok x.val x.property y.val y.property)

theorem reduced_strong (r : Robust G) (nonempty : 0 < m)
    (rel : ∀ a b, tag a = tag b ↔ Path G (roots G)ᶜ a b) :
    Strong (reduced G tag) := by
  rw [strong_iff]
  intro D small
  rw [quotient_test]
  let P := D.image Subtype.val
  have cap : P.card ≤ 2 := card_image_le.trans small
  have sub : P ⊆ roots G := by
    intro i hi
    obtain ⟨e,_,rfl⟩ := mem_image.mp hi
    exact e.property
  apply (core_iff rel sub).mp
  rcases lt_or_eq_of_le cap with less|two
  · by_cases empty : P = ∅
    · rw [empty,compl_empty]
      exact extend_connected (subset_univ _) (r ⟨0,nonempty⟩)
    · have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
      obtain ⟨i,eq⟩ := card_eq_one.mp (show P.card = 1 by omega)
      have same : Pᶜ = univ.erase i := by ext; simp [eq]
      rw [same]
      exact r i
  · obtain ⟨i,j,_,eq⟩ := card_eq_two.mp two
    have same : Pᶜ = (univ.erase i).erase j := by ext; simp [eq,and_comm]
    rw [same]
    exact roots_survive_two r (sub (by simp [eq])) (sub (by simp [eq]))

end OMA.S_arxiv_2407_20217.CutShift

namespace OMA.S_arxiv_2407_20217.CutShift
open Finset Network GeneralChains PairDesign

variable {n m : ℕ} {G : MultiGraph n m}

theorem split_coeff (r : Robust G) (tag : Fin n → Fin n) (k : ℕ) :
    Split.coeff (reduced G tag) (width r) k = coreCoeff r tag k := by
  classical
  unfold Split.coeff coreCoeff
  congr 1
  ext D
  simp only [mem_filter,quotient_test]

/-- Compress first, then expand vertices. Every coefficient agrees with
the physical failure count, even when some auxiliary lengths are zero.
If all lengths are positive the quotient already had fifteen edges, so
the more specific FullCore labeling can be used in the equality case. -/
theorem distill (r : Robust G) (surplus : m = n+5) :
    ∃ (K : Kernel) (x : PetersenEdge → ℕ), Cubic K ∧ (∑ i,x i) = m ∧
      (∀ k, (successful G k).card = deletionCoefficient K x k) ∧
      (∀ p : ℝ, reliability G p = ∑ k ∈ range 7, (deletionCoefficient K x k : ℝ)*p^(m-k)*(1-p)^k) ∧
      ((∀ i, 0 < x i) → ∃ (tag : Fin n → Fin n) (h : FullCore G tag),
        K = h.graph ∧ x = h.lengths) := by
  classical
  obtain ⟨tag,rel,size,v,_⟩ := core_bound r surplus
  by_cases full : (roots G).card = 15
  · let h : FullCore G tag := ⟨r,rel,by omega,full⟩
    exact ⟨h.graph,h.lengths,h.cubic,h.length_sum,h.exact_count,h.polynomial surplus,
      fun _ => ⟨tag,h,rfl,rfl⟩⟩
  have strong := reduced_strong r (by omega) rel
  obtain ⟨K,x,cubic,total,counts,pos⟩ :=
    Split.expansion (reduced G tag) (width r) strong
      (by simpa only [Fintype.card_coe] using size) (by simpa only [Fintype.card_coe] using v)
  have test (D : Finset (Fin m)) :
      ConnectedWith G Dᶜ ↔ Set.InjOn (leader r) ↑D ∧ CoreConnected G tag (D.image (leader r)) := by
    rw [project_failures r D,core_iff rel (retained_labels r D)]
  have same (k : ℕ) : deletionCoefficient K x k = coreCoeff r tag k :=
    (counts k).trans (split_coeff r tag k)
  refine ⟨K,x,cubic,total.trans (width_sum r),?_,?_,?_⟩
  · intro k
    rw [same,label_count G (physical r),core_count r tag test]
  · intro p
    simp only [same]
    exact core_formula r tag test surplus p
  · intro good
    have ten := (pos good).2
    rw [Fintype.card_coe] at ten
    omega

/-- All connected networks, with the strict bridge improvement as the
other branch of the reduction. -/
theorem all_layouts (conn : ConnectedWith G univ) (surplus : m = n+5) :
    (∃ J : MultiGraph n m, ConnectedWith J univ ∧
      ∀ p : ℝ, 0 < p → p < 1 → reliability G p < reliability J p) ∨
    ∃ (K : Kernel) (x : PetersenEdge → ℕ), Cubic K ∧ (∑ i,x i) = m ∧
      (∀ k, (successful G k).card = deletionCoefficient K x k) ∧
      (∀ p : ℝ, reliability G p = ∑ k ∈ range 7, (deletionCoefficient K x k : ℝ)*p^(m-k)*(1-p)^k) ∧
      ((∀ i, 0 < x i) → ∃ (tag : Fin n → Fin n) (h : FullCore G tag),
        K = h.graph ∧ x = h.lengths) := by
  by_cases r : Robust G
  · exact Or.inr (distill r surplus)
  unfold Robust at r
  push Not at r
  obtain ⟨i,cut⟩ := r
  obtain ⟨J,hJ,better⟩ := bridge_improvement (e:=i) (by omega) conn cut
  exact Or.inl ⟨J,hJ,better⟩

end OMA.S_arxiv_2407_20217.CutShift

namespace OMA.S_arxiv_2407_20217.Assemble

/-- A trail runs through each link of S exactly once. -/
def Trail {n m : ℕ} (G : MultiGraph n m) (S : Finset (Fin m)) (a b : Fin n) : Prop :=
  ∃ (vs : ℕ → Fin n) (es : Fin S.card ≃ ↥S), vs 0 = a ∧ vs S.card = b ∧
    ∀ j : Fin S.card, Endpoints (G (es j)) (vs j.val) (vs (j.val+1))

end OMA.S_arxiv_2407_20217.Assemble

namespace OMA.S_arxiv_2407_20217.Assemble
open Network Finset
variable {n m : ℕ} {G : MultiGraph n m} {S : Finset (Fin m)} {a b : Fin n}

private theorem first_link (p : Path G S a b) :
    a = b ∨ ∃ i ∈ S, ∃ z, Endpoints (G i) a z ∧ Path G (S.erase i) z b := by
  induction p with
  | refl => exact .inl rfl
  | @tail u w _ step ih =>
    obtain ⟨j,hj,ends⟩ := step
    rcases ih with rfl|⟨i,hi,z,inc,rest⟩
    · exact .inr ⟨j,hj,w,ends,.refl⟩
    by_cases eq : j=i
    · subst j
      have one : a = w ∨ z = w := by unfold Endpoints at inc ends; grind
      rcases one with h|h
      · exact .inl h
      · exact .inr ⟨i,hi,z,inc,by rw [h]⟩
    exact .inr ⟨i,hi,z,inc,rest.tail ⟨j,mem_erase.mpr ⟨eq,hj⟩,ends⟩⟩

private theorem prepend {z : Fin n} {i : Fin m} (hi : i ∉ S)
    (ends : Endpoints (G i) a z) (h : Trail G S z b) : Trail G (insert i S) a b := by
  obtain ⟨vs,es,start,finish,edges⟩ := h
  let next (j : Fin S.card) : ↥(insert i S) := ⟨es j,mem_insert_of_mem (es j).property⟩
  let f : Fin (S.card+1) → ↥(insert i S) := Fin.cons ⟨i,mem_insert_self _ _⟩ next
  have onto : Function.Surjective f := by
    rintro ⟨e,he⟩
    rcases mem_insert.mp he with rfl|old
    · exact ⟨0,rfl⟩
    obtain ⟨j,hj⟩ := es.surjective ⟨e,old⟩
    exact ⟨j.succ,Subtype.ext (by simp [f,next,hj])⟩
  have sizes : Fintype.card (Fin (S.card+1)) = Fintype.card ↥(insert i S) := by
    rw [Fintype.card_fin,Fintype.card_coe,card_insert_of_notMem hi]
  let equiv := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨onto,sizes⟩)
  let seq : ℕ → Fin n := fun k => Nat.casesOn k a vs
  have chain (j : Fin (S.card+1)) :
      Endpoints (G (equiv j)) (seq j.val) (seq (j.val+1)) := by
    change Endpoints (G (f j)) _ _
    cases j using Fin.cases with
    | zero => change Endpoints (G i) a (vs 0); rw [start]; exact ends
    | succ j =>
      simp only [f,Fin.cons_succ,next,Fin.val_succ]
      exact edges j
  unfold Trail
  rw [card_insert_of_notMem hi]
  exact ⟨seq,equiv,rfl,finish,chain⟩

theorem trail_of_path (p : Path G S a b) : ∃ T ⊆ S, Trail G T a b := by
  classical
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    rcases first_link p with rfl|⟨i,hi,z,ends,rest⟩
    · refine ⟨∅,empty_subset _,fun _ => a,Fintype.equivOfCardEq
        (by rw [Fintype.card_fin,Fintype.card_coe]),rfl,rfl,?_⟩
      intro j
      exact (Nat.not_lt_zero _ j.isLt).elim
    obtain ⟨T,sub,h⟩ := ih (S.erase i) (erase_ssubset hi) rest
    exact ⟨insert i T,insert_subset hi (sub.trans (erase_subset _ _)),
      prepend (fun e => notMem_erase _ _ (sub e)) ends h⟩

theorem Trail.path (h : Trail G S a b) : Path G S a b := by
  obtain ⟨vs,es,rfl,rfl,edges⟩ := h
  suffices ∀ k, k ≤ S.card → Path G S (vs 0) (vs k) from this S.card le_rfl
  intro k
  induction k with
  | zero => exact fun _ => .refl
  | succ k ih =>
    intro hk
    exact (ih (by omega)).tail ⟨_,(es ⟨k,hk⟩).property,edges ⟨k,hk⟩⟩

end OMA.S_arxiv_2407_20217.Assemble

namespace OMA.S_arxiv_2407_20217.Assemble
open PositiveChains

theorem Trail.symm {n m : ℕ} {G : MultiGraph n m} {S : Finset (Fin m)} {a b : Fin n}
    (h : Trail G S a b) : Trail G S b a := by
  obtain ⟨vs,es,left,right,steps⟩ := h
  refine ⟨fun k => vs (S.card-k),Fin.revPerm.trans es,by simpa using right,by simpa using left,?_⟩
  intro j
  have index : (Fin.revPerm j).val = S.card-(j.val+1) := by
    simp [Fin.rev]
  have next : (Fin.revPerm j).val+1 = S.card-j.val := by omega
  have reversed := (steps (Fin.revPerm j)).symm
  rw [next,index] at reversed
  exact reversed

/-- If every physical link lies on one of the specified routes, then their
ordered edge lists and intermediate sites give bijections of the original
labels. Repetitions are ruled out by the link budget and connectivity. -/
theorem join {n : ℕ} (_hn : 10 ≤ n) (G : MultiGraph n (n+5)) (conn : ConnectedWith G Finset.univ)
    (x : PetersenEdge → ℕ) (pos : ∀ i, 0 < x i) (sumx : ∑ i, x i = n+5)
    (node : PetersenVertex → Fin n) (S : PetersenEdge → Finset (Fin (n+5)))
    (sizes : ∀ i, (S i).card = x i) (cover : ∀ j, ∃ i, j ∈ S i)
    (paths : ∀ i, Trail G (S i) (node (petersenEdge i).1) (node (petersenEdge i).2)) :
    ∃ (w : RawVertex x ≃ Fin n) (j : NewEdge x ≃ Fin (n+5)),
      ∀ i, Endpoints (G (j i)) (w (chainVertex x i.1 i.2.val)) (w (chainVertex x i.1 (i.2.val+1))) := by
  classical
  unfold Trail at paths
  choose vs es data using paths
  let label (i : NewEdge x) : Fin (n+5) :=
    (es i.1 ⟨i.2.val,by rw [sizes]; exact i.2.isLt⟩).val
  have onto : Function.Surjective label := by
    intro j
    obtain ⟨e,he⟩ := cover j
    obtain ⟨k,hk⟩ := (es e).surjective ⟨j,he⟩
    refine ⟨⟨e,⟨k.val,by rw [← sizes]; exact k.isLt⟩⟩,?_⟩
    exact congrArg Subtype.val hk
  have bij : Function.Bijective label :=
    (Fintype.bijective_iff_surjective_and_card label).mpr ⟨onto,by rw [card_newEdge,sumx,Fintype.card_fin]⟩
  let site : RawVertex x → Fin n := Sum.elim node (fun z => vs z.1 (z.2.val+1))
  have aligned (e : PetersenEdge) (k : ℕ) (hk : k ≤ x e) :
      site (chainVertex x e k) = vs e k := by
    by_cases zero : k = 0
    · subst k
      exact (data e).1.symm
    by_cases last : k = x e
    · have endpoint := (data e).2.1
      rw [sizes] at endpoint
      simpa [chainVertex,site,last,(pos e).ne'] using endpoint.symm
    have middle : k-1 < x e-1 := by omega
    simp [chainVertex,site,zero,middle,show k-1+1=k by omega]
  have ends (i : NewEdge x) :
      Endpoints (G (label i)) (site (chainVertex x i.1 i.2.val))
        (site (chainVertex x i.1 (i.2.val+1))) := by
    rw [aligned _ _ i.2.isLt.le,aligned _ _ i.2.isLt]
    exact (data i.1).2.2 ⟨i.2.val,by rw [sizes]; exact i.2.isLt⟩
  have all : Function.Surjective site := by
    intro z
    let root : RawVertex x := .inl (false,0)
    have path := conn (site root) z
    induction path with
    | refl => exact ⟨root,rfl⟩
    | tail _ step _ =>
      obtain ⟨j,_,h⟩ := step
      obtain ⟨i,rfl⟩ := onto j
      rcases h with dir|rev <;> rcases ends i with forward|backward
      · exact ⟨_,congrArg Prod.snd (forward.symm.trans dir)⟩
      · exact ⟨_,congrArg Prod.snd (backward.symm.trans dir)⟩
      · exact ⟨_,congrArg Prod.fst (forward.symm.trans rev)⟩
      · exact ⟨_,congrArg Prod.fst (backward.symm.trans rev)⟩
  have siteBij : Function.Bijective site :=
    (Fintype.bijective_iff_surjective_and_card site).mpr ⟨all,by
      rw [card_rawVertex x pos,sumx,Nat.add_sub_cancel,Fintype.card_fin]⟩
  exact ⟨Equiv.ofBijective site siteBij,Equiv.ofBijective label bij,ends⟩

end OMA.S_arxiv_2407_20217.Assemble

namespace OMA.S_arxiv_2407_20217.CutShift
open Finset GeneralChains Assemble Network
variable {n m : ℕ} {G : MultiGraph n m} {tag : Fin n → Fin n}

noncomputable def family (r : Robust G) (i : ↥(roots G)) :=
  univ.filter (fun j => leader r j = i.val)

theorem family_size (r : Robust G) (i : ↥(roots G)) :
    (family r i).card = width r i := by
  classical
  let f : ↥(family r i) → {j // route r j = i} :=
    fun j => ⟨j.val,Subtype.ext (mem_filter.mp j.property).2⟩
  have bij : Function.Bijective f := by
    constructor
    · intro j k eq
      have hv := congrArg Subtype.val eq
      exact Subtype.ext hv
    · intro j
      exact ⟨⟨j.val,mem_filter.mpr ⟨mem_univ _,congrArg Subtype.val j.property⟩⟩,rfl⟩
  have size := Fintype.card_congr (Equiv.ofBijective f bij)
  rwa [Fintype.card_coe] at size

def Routed (h : FullCore G tag) :=
  ∃ node : ↥(univ.image tag) → Fin n,
    ∀ i : ↥(roots G), Trail G (family h.robust i)
      (node (point tag (G i).1)) (node (point tag (G i).2))

def Liftable (G : MultiGraph n m) (K : Kernel) (x : PetersenEdge → ℕ) :=
  ∀ (v : Equiv.Perm PetersenVertex) (e : Equiv.Perm PetersenEdge),
    (∀ i, Endpoints (petersenEdge (e i)) (v (K i).1) (v (K i).2)) → (∀ i, 0 < x i) →
    let y := x ∘ e.symm
    ∃ (w : RawVertex y ≃ Fin n) (j : NewEdge y ≃ Fin m),
      ∀ i, Endpoints (G (j i)) (w (chainVertex y i.1 i.2.val)) (w (chainVertex y i.1 (i.2.val+1)))

theorem FullCore.liftable {J : MultiGraph n (n+5)} (h : FullCore J tag) (hn : 10 ≤ n)
    (conn : ConnectedWith J univ) (runs : Routed h) : Liftable J h.graph h.lengths := by
  classical
  intro v e matchEnds pos
  obtain ⟨node,paths⟩ := runs
  let y := h.lengths ∘ e.symm
  let base := fun u => node (h.vertex (v.symm u))
  let S := fun i => family h.robust (h.edge (e.symm i))
  have sum : ∑ i, y i = n+5 := (Equiv.sum_comp e.symm h.lengths).trans h.length_sum
  refine Assemble.join hn J conn y (fun _ => pos _) sum base S
    (fun i => family_size _ _) ?_ ?_
  · intro j
    let z := route h.robust j
    refine ⟨e (h.edge.symm z),?_⟩
    simp [S,family,z,route]
  · intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    have left : base (v (h.graph j).1) = node (point tag (J (h.edge j)).1) := by
      simp only [base,Equiv.symm_apply_apply]
      exact congrArg node (Subtype.ext (congrArg Prod.fst (h.decoded j)))
    have right : base (v (h.graph j).2) = node (point tag (J (h.edge j)).2) := by
      simp only [base,Equiv.symm_apply_apply]
      exact congrArg node (Subtype.ext (congrArg Prod.snd (h.decoded j)))
    unfold S
    rw [e.symm_apply_apply]
    rcases matchEnds j with dir|rev
    · rw [dir]
      simp only [left,right]
      exact paths _
    · rw [rev]
      simp only [left,right]
      exact (paths _).symm

/-- A positive expansion needs no auxiliary edge, hence has a full
quotient. Recovering its routes suffices for the label clause of H1. -/
theorem finish_h1 {J : MultiGraph n (n+5)} (hn : 10 ≤ n) (conn : ConnectedWith J univ)
    (routes : ∀ {f : Fin n → Fin n} (h : FullCore J f), Routed h) :
    (∃ H : MultiGraph n (n+5), ConnectedWith H univ ∧
      ∀ p : ℝ, 0 < p → p < 1 → reliability J p < reliability H p) ∨
    ∃ (K : Kernel) (x : PetersenEdge → ℕ), Cubic K ∧ (∑ i, x i) = n+5 ∧
      (∀ p : ℝ, reliability J p = ∑ k ∈ range 7,
        (deletionCoefficient K x k : ℝ)*p^(n+5-k)*(1-p)^k) ∧ Liftable J K x := by
  rcases all_layouts conn rfl with better|⟨K,x,cubic,size,_,poly,full⟩
  · exact Or.inl better
  refine Or.inr ⟨K,x,cubic,size,poly,?_⟩
  intro v e matched pos
  obtain ⟨f,h,rfl,rfl⟩ := full pos
  exact h.liftable hn conn (routes h) v e matched pos

end OMA.S_arxiv_2407_20217.CutShift

namespace OMA.S_arxiv_2407_20217.CutShift.FullCore
open Finset Network

variable {n m : ℕ} {G : MultiGraph n m} {tag : Fin n → Fin n}

def incident (G : MultiGraph n m) (x : Fin n) : Finset (Fin m) :=
  univ.filter (fun i => (G i).1 = x ∨ (G i).2 = x)

@[simp] theorem mem_incident {i : Fin m} {x : Fin n} :
    i ∈ incident G x ↔ (G i).1 = x ∨ (G i).2 = x := by simp [incident]

def branches (G : MultiGraph n m) : Finset (Fin n) :=
  univ.filter (fun x => 3 ≤ (incident G x).card)

@[simp] theorem mem_branches {x : Fin n} :
    x ∈ branches G ↔ 3 ≤ (incident G x).card := by simp [branches]

theorem total_degree (G : MultiGraph n m) :
    ∑ x, (incident G x).card ≤ 2*m := by
  calc
    _ = ∑ x : Fin n, ∑ i : Fin m, if (G i).1 = x ∨ (G i).2 = x then 1 else 0 := by
      simp only [incident,sum_boole,Nat.cast_id]
    _ = ∑ i : Fin m, ∑ x : Fin n, if (G i).1 = x ∨ (G i).2 = x then 1 else 0 :=
      sum_comm
    _ ≤ ∑ _i : Fin m, 2 := by
      apply sum_le_sum
      intro i _
      simp only [sum_boole,Nat.cast_id]
      have sub : univ.filter (fun x => (G i).1 = x ∨ (G i).2 = x) ⊆ {(G i).1,(G i).2} := by
        intro x hx
        exact mem_insert.mpr ((mem_filter.mp hx).2.imp Eq.symm (fun h => mem_singleton.mpr h.symm))
      exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
    _ = _ := by simp [Nat.mul_comm]

variable (h : FullCore G tag)
include h

/-- Every label outside the core belongs to a forest, so identifying its
ends removes exactly one vertex. This also recovers the edge budget. -/
theorem surplus : m = n+5 := by
  obtain ⟨alt,rel,size⟩ := component_labels (discarded_forest h.robust)
  let f (v) (hv : v ∈ univ.image tag) := Classical.choose (mem_image.mp hv)
  have ff (v) (hv : v ∈ univ.image tag) : tag (f v hv) = v :=
    (Classical.choose_spec (mem_image.mp hv)).2
  have eq : (univ.image tag).card = (univ.image alt).card := by
    apply card_bij (fun v hv => alt (f v hv))
    · exact fun _ _ => mem_image_of_mem alt (mem_univ _)
    · intro a ha b hb same
      have tags := (h.rel _ _).mpr ((rel _ _).mp same)
      rwa [ff a ha,ff b hb] at tags
    · intro z hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      refine ⟨tag x,mem_image_of_mem tag (mem_univ x),?_⟩
      exact (rel _ _).mpr ((h.rel _ _).mp (ff _ (mem_image_of_mem tag (mem_univ x))))
  rw [← eq,h.verts,card_compl,Fintype.card_fin,h.edges] at size
  have bound : (roots G).card ≤ m := by simpa using card_le_univ (roots G)
  rw [h.edges] at bound
  omega

theorem leave {S : Finset (Fin m)} (x : Fin n) (conn : ConnectedWith G S) :
    ∃ i ∈ S, i ∈ incident G x := by
  by_contra! none
  let c (y : Fin n) := decide (y = x)
  have fixed : Respects G S c := by
    intro i hi
    have non := none i hi
    simp at non
    simp [c,non.1,non.2]
  have all := (connected_iff _ _).mp conn c fixed
  have sub : univ.image tag ⊆ {tag x} := by
    intro u hu
    obtain ⟨y,_,rfl⟩ := mem_image.mp hu
    have same : y=x := by simpa [c] using all y x
    simp [same]
  have bad := card_le_card sub
  simp [h.verts] at bad

theorem min_degree (x : Fin n) : 2 ≤ (incident G x).card := by
  have pos : 0 < m := by rw [h.surplus]; omega
  obtain ⟨i,_,hi⟩ := h.leave x (h.robust ⟨0,pos⟩)
  obtain ⟨j,hj',hj⟩ := h.leave x (h.robust i)
  exact one_lt_card.mpr ⟨j,hj,i,hi,(mem_erase.mp hj').1⟩

theorem same_at_two {i j : Fin m} {x : Fin n} (small : (incident G x).card ≤ 2)
    (hi : i ∈ incident G x) (hj : j ∈ incident G x) :
    leader h.robust i = leader h.robust j := by
  by_cases ne : i = j
  · rw [ne]
  have eq : ({i,j} : Finset (Fin m)) = incident G x :=
    eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hj)) (by simpa [ne] using small)
  apply (leader_iff h.robust).mpr
  refine Or.inr ⟨ne,fun conn => ?_⟩
  obtain ⟨k,hk,here⟩ := h.leave x conn
  rw [← eq] at here
  simp at hk here
  grind

theorem branch_lower (x : Fin n) :
    2 + (if x ∈ branches G then 1 else 0) ≤ (incident G x).card := by
  split_ifs with hx
  · exact mem_branches.mp hx
  · exact h.min_degree x

theorem few_branches : (branches G).card ≤ 10 := by
  have lower := sum_le_sum (s := univ) (fun x _ => h.branch_lower x)
  have upper := lower.trans (total_degree G)
  have all : univ.filter (fun x => x ∈ branches G) = branches G := by ext; simp
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum_boole,all,
    Nat.cast_id,h.surplus] at upper
  omega

end OMA.S_arxiv_2407_20217.CutShift.FullCore

namespace OMA.S_arxiv_2407_20217.CutShift.FullCore
open Finset Network
variable {n m : ℕ} {G : MultiGraph n m} {tag : Fin n → Fin n}

theorem ends_incident {x y : Fin n} {i : Fin m} (ends : Endpoints (G i) x y) :
    i ∈ incident G x ∧ i ∈ incident G y := by
  rcases ends with eq|eq <;> simp [eq]

theorem port_at {v : Fin n} {i : ↥(roots G)} (hi : i ∈ star G tag v) :
    ∃ x, tag x = v ∧ i.val ∈ incident G x := by
  rcases (mem_filter.mp hi).2 with ha|hb
  · exact ⟨_,ha,mem_incident.mpr (Or.inl rfl)⟩
  · exact ⟨_,hb,mem_incident.mpr (Or.inr rfl)⟩

variable (h : FullCore G tag)
include h

/-- A fibre with no branch vertex would have only one class of links,
yet its three ports belong to three different series classes. -/
theorem has_branch (v : ↥(univ.image tag)) : ∃ x ∈ branches G, tag x = v.val := by
  by_contra! none
  have small (x) (hx : tag x = v.val) : (incident G x).card ≤ 2 := by
    by_contra! big
    exact none x (mem_branches.mpr big) hx
  have plenty : 1 < (star G tag v.val).card := by rw [(h.degree v.property).1]; decide
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp plenty
  obtain ⟨x,hx,ix⟩ := port_at hi
  obtain ⟨y,hy,jy⟩ := port_at hj
  have spread {z : Fin n} (path : Network.Path G (roots G)ᶜ x z) :
      ∀ k ∈ incident G z, leader h.robust i.val = leader h.robust k := by
    induction path with
    | refl => exact fun _ hk => h.same_at_two (small x hx) ix hk
    | @tail a b old step ih =>
      intro k hk
      obtain ⟨t,ht,ends⟩ := step
      have both := ends_incident ends
      have hb : tag b = v.val := ((h.rel _ _).mpr (old.tail ⟨t,ht,ends⟩)).symm.trans hx
      exact (ih t both.1).trans (h.same_at_two (small b hb) both.2 hk)
  have same := spread ((h.rel _ _).mp (hx.trans hy.symm)) j.val jy
  rw [leader_fixed h.robust i.property,leader_fixed h.robust j.property] at same
  exact ne (Subtype.ext same)

noncomputable def node (h : FullCore G tag) (v : ↥(univ.image tag)) :=
  Classical.choose (h.has_branch v)

theorem tag_node (v : ↥(univ.image tag)) : tag (h.node v) = v.val :=
  (Classical.choose_spec (h.has_branch v)).2

theorem branch_node (v : ↥(univ.image tag)) : h.node v ∈ branches G :=
  (Classical.choose_spec (h.has_branch v)).1

theorem node_injective : Function.Injective h.node := by
  intro v w same
  exact Subtype.ext ((h.tag_node v).symm.trans ((congrArg tag same).trans (h.tag_node w)))

theorem all_branches : univ.image h.node = branches G := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    exact h.branch_node v
  · rw [card_image_of_injective _ h.node_injective,card_univ,Fintype.card_coe,h.verts]
    exact h.few_branches

theorem eq_node {x : Fin n} (hx : x ∈ branches G) : x = h.node (point tag x) := by
  rw [← h.all_branches] at hx
  obtain ⟨v,_,rfl⟩ := mem_image.mp hx
  have same : point tag (h.node v) = v := Subtype.ext (h.tag_node v)
  rw [same]

theorem degree_two {x : Fin n} (hx : x ≠ h.node (point tag x)) : (incident G x).card = 2 := by
  have upper := mt (fun big => h.eq_node (mem_branches.mpr big)) hx
  have lower := h.min_degree x
  omega

theorem same_leader {i j : Fin m} {x : Fin n} (hx : x ≠ h.node (point tag x))
    (hi : (G i).1 = x ∨ (G i).2 = x) (hj : (G j).1 = x ∨ (G j).2 = x) :
    leader h.robust i = leader h.robust j :=
  h.same_at_two (h.degree_two hx).le (mem_incident.mpr hi) (mem_incident.mpr hj)

/-- Follow the tree inside a fibre from its branch to any port. Each
intermediate vertex has degree two, hence every step is in the port's class. -/
theorem arm {i : Fin m} (x : Fin n) (hi : (G i).1 = x ∨ (G i).2 = x) :
    Network.Path G ((roots G)ᶜ.filter (fun j => leader h.robust j = leader h.robust i))
      (h.node (point tag x)) x := by
  let v := point tag x
  have reach := (h.rel _ _).mp (show tag (h.node v) = tag x from h.tag_node v)
  suffices go : ∀ y, Network.Path G (roots G)ᶜ (h.node v) y →
      ∀ k ∈ incident G y, Network.Path G
        ((roots G)ᶜ.filter (fun j => leader h.robust j = leader h.robust k)) (h.node v) y from
    go x reach i (mem_incident.mpr hi)
  intro y p
  induction p with
  | refl => exact fun _ _ => .refl
  | @tail a b old step ih =>
    intro k hk
    by_cases eq : b = h.node v
    · rw [eq]
    obtain ⟨t,ht,ends⟩ := step
    have both := ends_incident ends
    have pt : point tag b = v := Subtype.ext
      (((h.rel _ _).mpr (old.tail ⟨t,ht,ends⟩)).symm.trans (h.tag_node v))
    have ne : b ≠ h.node (point tag b) := by rwa [pt]
    have same := h.same_leader ne (mem_incident.mp both.2) (mem_incident.mp hk)
    have prev := ih t both.1
    rw [same] at prev
    exact prev.tail ⟨t,mem_filter.mpr ⟨ht,same⟩,ends⟩

end OMA.S_arxiv_2407_20217.CutShift.FullCore

namespace OMA.S_arxiv_2407_20217.CutShift.FullCore
open Finset Network
variable {n m : ℕ} {G : MultiGraph n m} {tag : Fin n → Fin n}
variable (h : FullCore G tag)
include h

theorem root_separates (i : ↥(roots G)) : tag (G i).1 ≠ tag (G i).2 := by
  intro eq
  have sub : (univ.image tag).filter (fun v => i ∈ star G tag v) ⊆ {tag (G i).2} := by
    intro v hv
    have hit := (mem_filter.mp (mem_filter.mp hv).2).2
    rw [eq] at hit
    exact mem_singleton.mpr (hit.elim Eq.symm Eq.symm)
  have bad := card_le_card sub
  simp [h.twice i] at bad

theorem nonroot_of_other (i : ↥(roots G)) {k : Fin m}
    (hk : leader h.robust k = i.val) (ne : k ≠ i.val) : k ∈ (roots G)ᶜ := by
  exact mem_compl.mpr (fun root => ne ((leader_fixed h.robust root).symm.trans hk))

theorem must_use (i : ↥(roots G)) {S : Finset (Fin m)}
    (sub : S ⊆ univ.filter (fun j => leader h.robust j = i.val))
    (path : Network.Path G S (h.node (point tag (G i).1)) (h.node (point tag (G i).2))) :
    i.val ∈ S := by
  by_contra hi
  have eq := invariant tag (fun k hk => h.fixed (h.nonroot_of_other i
    (mem_filter.mp (sub hk)).2 (fun e => hi (e ▸ hk)))) path
  rw [h.tag_node,h.tag_node] at eq
  exact h.root_separates i eq

/-- Removing the representative and any other link of its class cannot
separate two branch vertices. All the other classes still link their own
branch vertices, and the quotient stays connected without this class. -/
theorem branch_side (i : ↥(roots G)) {j : Fin m} (hj : leader h.robust j = i.val)
    (cut : PairCut G i.val j) (x y : Fin n) :
    cut.side (h.node (point tag x)) = cut.side (h.node (point tag y)) := by
  let c (z) := cut.side (h.node (point tag z))
  have internal : Respects G (univ.erase i.val) c := by
    intro k hk
    have ki := (mem_erase.mp hk).1
    by_cases root : k ∈ roots G
    · have different : leader h.robust k ≠ i.val := by rwa [leader_fixed h.robust root]
      have on_arm (a : Fin n) (ha : (G k).1 = a ∨ (G k).2 = a) : c a = cut.side a := by
        apply invariant cut.side _ (h.arm a ha)
        intro t ht
        have lt := (mem_filter.mp ht).2
        exact cut.internal t
          (fun e => different (lt.symm.trans (e.symm ▸ leader_fixed h.robust i.property)))
          (fun e => different (lt.symm.trans (e.symm ▸ hj)))
      rw [on_arm _ (Or.inl rfl),on_arm _ (Or.inr rfl)]
      exact cut.internal k ki (fun e => different (e.symm ▸ hj))
    · have same : point tag (G k).1 = point tag (G k).2 :=
        Subtype.ext (h.fixed (mem_compl.mpr root))
      unfold c
      rw [same]
  exact (connected_iff _ _).mp (h.robust i.val) c internal x y

/-- Any path between the two branch vertices using only this class must
use every link in it. This conclusion applies even to paths with repeats. -/
theorem covers (i : ↥(roots G)) {S : Finset (Fin m)}
    (sub : S ⊆ univ.filter (fun j => leader h.robust j = i.val)) (hi : i.val ∈ S)
    (path : Network.Path G S (h.node (point tag (G i).1)) (h.node (point tag (G i).2))) :
    S = univ.filter (fun j => leader h.robust j = i.val) := by
  apply Subset.antisymm sub
  intro j hj
  by_contra absent
  have ne : i.val ≠ j := fun eq => absent (eq ▸ hi)
  have lj := (mem_filter.mp hj).2
  have pair := ((leader_iff h.robust).mp ((leader_fixed h.robust i.property).trans lj.symm)).resolve_left ne
  obtain ⟨cut⟩ := pair.cut h.robust
  let d (x : Fin n) := decide (tag x = tag (G i).1)
  have across : d (G i).1 ≠ d (G i).2 := by simp [d,(h.root_separates i).symm]
  have fixed : Respects G S (flip d cut.side) := by
    intro k hk
    by_cases eq : k=i.val
    · subst k
      exact flip_pair across cut.first
    have tags := h.fixed (h.nonroot_of_other i (mem_filter.mp (sub hk)).2 eq)
    have same := cut.internal k eq (fun e => absent (e ▸ hk))
    unfold flip d
    rw [tags,same]
  have diff : d (h.node (point tag (G i).1)) ≠ d (h.node (point tag (G i).2)) := by
    unfold d
    rw [h.tag_node,h.tag_node]
    exact across
  exact flip_unequal diff (h.branch_side i lj cut _ _) (invariant _ fixed path)

end OMA.S_arxiv_2407_20217.CutShift.FullCore

namespace OMA.S_arxiv_2407_20217.CutShift
open Finset Network Assemble

/-- Recover every chain as a trail, using the original link and site labels. -/
theorem FullCore.routed {n m : ℕ} {G : MultiGraph n m} {tag : Fin n → Fin n}
    (h : FullCore G tag) : Routed h := by
  refine ⟨h.node,?_⟩
  intro i
  have sub : ((roots G)ᶜ.filter (fun j => leader h.robust j = leader h.robust i.val)) ⊆
      family h.robust i := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.trans (leader_fixed h.robust i.property)⟩
  have p1 := extend_path sub (h.arm (i:=i.val) (G i).1 (Or.inl rfl))
  have p2 := extend_path sub (h.arm (i:=i.val) (G i).2 (Or.inr rfl))
  have via : Network.Path G (family h.robust i) (G i).1 (G i).2 :=
    .single ⟨i.val,mem_filter.mpr ⟨mem_univ _,leader_fixed h.robust i.property⟩,
      Or.inl (Prod.eta _).symm⟩
  obtain ⟨T,inc,walk⟩ := trail_of_path ((p1.trans via).trans (backwards p2))
  have needed := h.must_use i inc walk.path
  have same : T = family h.robust i := h.covers i inc needed walk.path
  rw [← same]
  exact walk

end OMA.S_arxiv_2407_20217.CutShift

open OMA.S_arxiv_2407_20217 OMA.S_arxiv_2407_20217.CutShift in
theorem OMA.solution : OMA.R_arxiv_2407_20217_R1.H1 := by
  intro n hn G conn
  rcases finish_h1 hn conn (fun h => h.routed) with improve|⟨K,x,regular,size,poly,labels⟩
  · exact Or.inl improve
  refine Or.inr ⟨K,x,⟨regular.1,regular.2⟩,size,?_,labels⟩
  intro p
  rw [poly p]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only [GeneralChains.deletionCoefficient,GeneralChains.KernelSurvives,
    PositiveChains.Operating.AllReach]
  congr!
