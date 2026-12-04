import OMAStatements.S_mo_323735

-- Source: ilia, https://mathoverflow.net/questions/323735 (CC BY-SA 4.0).
-- Credit: @thomasharvey94

noncomputable section
open OMA.S_mo_323735
namespace ProvenanceProof

theorem all_stages {m n k} (p : LogGraph m k) (h : LogGraph n k) (f : Fin m → Fin n) :
    Embeds p h f ↔ ∀ i, stageOK p h f i := by
  constructor
  · rintro ⟨hinj,htag,harc⟩ i
    exact ⟨htag i, fun j hj hsame => hj.ne (hinj hsame),
      fun j _ key => ⟨harc j i key, harc i j key⟩⟩
  · intro ok
    refine ⟨?_, fun i => (ok i).1, ?_⟩
    · intro i j eq
      rcases lt_trichotomy i j with lt | same | gt
      · exact False.elim ((ok j).2.1 i lt eq)
      · exact same
      · exact False.elim ((ok i).2.1 j gt eq.symm)
    · intro i j key
      rcases le_total i j with h | h
      · exact ((ok j).2.2 i h key).1
      · exact ((ok i).2.2 j h key).2

theorem in_pool {m n k} (p : LogGraph m k) (h : LogGraph n k) {f : Fin m → Fin n}
    (he : Embeds p h f) (i : Fin m) (s : Probe m k) (hs : justified p i s) :
    f i ∈ pool p h f i s := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, he.2.1 i, ?_⟩
  cases s with
  | tagOnly => trivial
  | loopAt key => exact lt_of_lt_of_le hs (he.2.2 i i key)
  | fromEarlier j key => exact lt_of_lt_of_le hs.2 (he.2.2 j i key)
  | toEarlier j key => exact lt_of_lt_of_le hs.2 (he.2.2 i j key)

theorem trace_unique {m n d} (pick : Picker m n d) (hc : Causal pick)
    {f g : Fin m → Fin n} {w} (hf : w ∈ traces pick f) (hg : w ∈ traces pick g) : f = g := by
  have F (i : Fin m) : pick f i (w i) = some (f i) := by
    simpa [tickets] using Fintype.mem_piFinset.mp hf i
  have G (i : Fin m) : pick g i (w i) = some (g i) := by
    simpa [tickets] using Fintype.mem_piFinset.mp hg i
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    exact Option.some.inj ((F i).symm.trans ((hc f g i ih (w i)).trans (G i)))

theorem count_and_hit {m n k d} (p : LogGraph m k) (h : LogGraph n k)
    (pick : Picker m n d) (width : (Fin m → Fin n) → Fin m → ℕ) (cap : Fin m → ℕ)
    (hc : Causal pick)
    (hb : ∀ f ∈ embeddings p h, ∀ i, (tickets pick f i).card * width f i = d)
    (hcap : ∀ f ∈ embeddings p h, ∀ i, width f i ≤ cap i) :
    (∀ f ∈ embeddings p h, (traces pick f).card * (∏ i, width f i) = d^m) ∧
    (∑ f ∈ embeddings p h, (traces pick f).card * (∏ i, width f i)) =
      (embeddings p h).card*d^m ∧
    (embeddings p h).card*d^m ≤ ((embeddings p h).biUnion (traces pick)).card * (∏ i, cap i) := by
  classical
  have weight (f) (hf : f ∈ embeddings p h) :
      (traces pick f).card * (∏ i, width f i) = d^m := by
    unfold traces
    rw [Fintype.card_piFinset, ← Finset.prod_mul_distrib]
    simp [hb f hf]
  have tally : (∑ f ∈ embeddings p h, (traces pick f).card * ∏ i, width f i) =
      (embeddings p h).card*d^m := by
    calc
      _ = ∑ _f ∈ embeddings p h, d^m := Finset.sum_congr rfl weight
      _ = _ := by simp
  refine ⟨weight, tally, ?_⟩
  have hd : ((embeddings p h) : Set (Fin m → Fin n)).PairwiseDisjoint (traces pick) := by
    intro f hf g hg hne
    exact Finset.disjoint_left.mpr (fun _ a b => hne (trace_unique pick hc a b))
  rw [← tally, Finset.card_biUnion hd, Finset.sum_mul]
  exact Finset.sum_le_sum (fun f hf => Nat.mul_le_mul_left _ (Finset.prod_le_prod' (fun i _ => hcap f hf i)))


theorem indexed_search {m n k d} (p : LogGraph m k) (h : LogGraph n k)
    (select : (Fin m → Fin n) → Fin m → Probe m k) (pick : Picker m n d)
    (cap : Fin m → ℕ) (hc : Causal pick)
    (hj : ∀ f i, justified p i (select f i))
    (huniform : ∀ f i v, v ∈ pool p h f i (select f i) →
      (Finset.univ.filter (fun z => pick f i z = some v)).card *
        (pool p h f i (select f i)).card = d)
    (hcap : ∀ f i, (pool p h f i (select f i)).card ≤ cap i) :
    (∀ f, Embeds p h f ↔ ∀ i, stageOK p h f i) ∧
    (∀ f ∈ embeddings p h, (traces pick f).card * (∏ i, (pool p h f i (select f i)).card) = d^m) ∧
    (∑ f ∈ embeddings p h, (traces pick f).card * (∏ i, (pool p h f i (select f i)).card)) =
      (embeddings p h).card*d^m ∧
    (embeddings p h).card*d^m ≤ ((embeddings p h).biUnion (traces pick)).card * (∏ i, cap i) := by
  classical
  refine ⟨all_stages p h, count_and_hit p h pick (fun f i => (pool p h f i (select f i)).card)
    cap hc ?_ (fun f _ i => hcap f i)⟩
  intro f hf i
  have he : Embeds p h f := (Finset.mem_filter.mp hf).2
  exact huniform f i (f i) (in_pool p h he i _ (hj f i))


end ProvenanceProof

theorem OMA.solution : type_of% @OMA.S_mo_323735.main := by
  exact @ProvenanceProof.indexed_search
