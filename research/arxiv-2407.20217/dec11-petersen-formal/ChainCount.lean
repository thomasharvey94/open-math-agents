import Mathlib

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

#print axioms OMA.S_arxiv_2407_20217.ChainCount.card_admissibleFailures
#print axioms OMA.S_arxiv_2407_20217.ChainCount.count_of_connectivity_iff
