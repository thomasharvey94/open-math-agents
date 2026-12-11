import TriangleTypes

namespace OMA.S_arxiv_2407_20217.ThreeSites

def loops {m} (G : MultiGraph 3 m) : Finset (Fin m) :=
  Finset.univ.filter fun i => (G i).1=(G i).2

private theorem cover (x : Fin 3 × Fin 3) :
    x.1=x.2 ∨ Endpoints x 0 1 ∨ Endpoints x 0 2 ∨ Endpoints x 1 2 := by
  unfold Endpoints
  decide +revert

private theorem exclusive : ∀ x : Fin 3 × Fin 3,
    (x.1=x.2 → ¬ Endpoints x 0 1 ∧ ¬ Endpoints x 0 2 ∧ ¬ Endpoints x 1 2) ∧
    (Endpoints x 0 1 → ¬ Endpoints x 0 2 ∧ ¬ Endpoints x 1 2) ∧
    (Endpoints x 0 2 → ¬ Endpoints x 1 2) := by
  unfold Endpoints
  decide

private theorem isolated {m} {G : MultiGraph 3 m} {S : Finset (Fin m)}
    (v w : Fin 3) (hne : v ≠ w)
    (h : ∀ i ∈ S, ∀ a b, Endpoints (G i) a b → (a = v ↔ b = v)) :
    ¬ ConnectedWith G S := by
  intro good
  have invariant {x y : Fin 3}
      (p : Relation.ReflTransGen (fun a b => ∃ i ∈ S, Endpoints (G i) a b) x y) :
      x = v ↔ y = v := by
    induction p with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨i,hi,ends⟩ := step
      exact ih.trans (h i hi _ _ ends)
  exact hne ((invariant (good v w)).mp rfl).symm

private theorem isolated_of_subset {m} (G : MultiGraph 3 m) (S : Finset (Fin m))
    (a b v : Fin 3) (ha : a ≠ v) (hb : b ≠ v)
    (hs : S ⊆ loops G ∪ bundle G a b) : ¬ ConnectedWith G S := by
  apply isolated v a ha.symm
  intro i hi u w h
  obtain hl|he := Finset.mem_union.mp (hs hi)
  · have eq := (Finset.mem_filter.mp hl).2
    rcases h with h|h <;> rw [h] at eq
    · simp only at eq
      rw [eq]
    · simp only at eq
      rw [eq]
  · have hpair := mem_bundle.mp he
    rcases hpair with hpair|hpair <;> rw [hpair] at h <;>
      rcases h with h|h <;> cases h <;> simp [ha,hb]

private theorem connected_from_pairs {m} (G : MultiGraph 3 m) (S : Finset (Fin m))
    (hab : (∃ i ∈ S, Endpoints (G i) 0 1) ∧ (∃ i ∈ S, Endpoints (G i) 0 2) ∨
      (∃ i ∈ S, Endpoints (G i) 0 1) ∧ (∃ i ∈ S, Endpoints (G i) 1 2) ∨
      (∃ i ∈ S, Endpoints (G i) 0 2) ∧ (∃ i ∈ S, Endpoints (G i) 1 2)) :
    ConnectedWith G S := by
  let Step (a b : Fin 3) := ∃ i ∈ S, Endpoints (G i) a b
  let Reach := Relation.ReflTransGen Step
  have backward {a b : Fin 3} (h : Step a b) : Step b a := by
    obtain ⟨i,hi,h⟩ := h
    exact ⟨i,hi,h.symm⟩
  have star (v a b : Fin 3) (enum : ∀ i : Fin 3, i=v ∨ i=a ∨ i=b)
      (h1 : Step v a) (h2 : Step v b) : ConnectedWith G S := by
    intro x y
    have toV (i) : Reach i v := by
      rcases enum i with rfl|rfl|rfl
      · exact .refl
      · exact .single (backward h1)
      · exact .single (backward h2)
    have fromV (i) : Reach v i := by
      rcases enum i with rfl|rfl|rfl
      · exact .refl
      · exact .single h1
      · exact .single h2
    exact (toV x).trans (fromV y)
  rcases hab with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
  · exact star 0 1 2 (by decide) h1 h2
  · exact star 1 0 2 (by decide) (backward h1) h2
  · exact star 2 0 1 (by decide) (backward h1) (backward h2)

theorem connected_iff_three {m} (G : MultiGraph 3 m) (S : Finset (Fin m)) :
    ConnectedWith G S ↔ ¬ S ⊆ loops G ∪ bundle G 0 1 ∧
      ¬ S ⊆ loops G ∪ bundle G 0 2 ∧ ¬ S ⊆ loops G ∪ bundle G 1 2 := by
  constructor
  · intro hc
    exact ⟨fun h => isolated_of_subset G S 0 1 2 (by decide) (by decide) h hc,
      fun h => isolated_of_subset G S 0 2 1 (by decide) (by decide) h hc,
      fun h => isolated_of_subset G S 1 2 0 (by decide) (by decide) h hc⟩
  · rintro ⟨hA,hB,hC⟩
    let Live (a b : Fin 3) := ∃ i ∈ S, Endpoints (G i) a b
    have step (i : Fin m) (hi : i ∈ S) :
        i ∈ loops G ∨ (i ∈ bundle G 0 1 ∧ Live 0 1) ∨
        (i ∈ bundle G 0 2 ∧ Live 0 2) ∨ (i ∈ bundle G 1 2 ∧ Live 1 2) := by
      rcases cover (G i) with hl|ha|hb|hc
      · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩)
      · exact .inr (.inl ⟨mem_bundle.mpr ha,i,hi,ha⟩)
      · exact .inr (.inr (.inl ⟨mem_bundle.mpr hb,i,hi,hb⟩))
      · exact .inr (.inr (.inr ⟨mem_bundle.mpr hc,i,hi,hc⟩))
    apply connected_from_pairs
    change Live 0 1 ∧ Live 0 2 ∨ Live 0 1 ∧ Live 1 2 ∨ Live 0 2 ∧ Live 1 2
    have coverA : Live 0 2 ∨ Live 1 2 := by
      by_contra! h
      apply hA
      intro i hi
      rcases step i hi with xl|⟨xa,-⟩|⟨-,xb⟩|⟨-,xc⟩
      · exact Finset.mem_union_left _ xl
      · exact Finset.mem_union_right _ xa
      · exact (h.1 xb).elim
      · exact (h.2 xc).elim
    have coverB : Live 0 1 ∨ Live 1 2 := by
      by_contra! h
      apply hB
      intro i hi
      rcases step i hi with xl|⟨-,xa⟩|⟨xb,-⟩|⟨-,xc⟩
      · exact Finset.mem_union_left _ xl
      · exact (h.1 xa).elim
      · exact Finset.mem_union_right _ xb
      · exact (h.2 xc).elim
    have coverC : Live 0 1 ∨ Live 0 2 := by
      by_contra! h
      apply hC
      intro i hi
      rcases step i hi with xl|⟨-,xa⟩|⟨-,xb⟩|⟨xc,-⟩
      · exact Finset.mem_union_left _ xl
      · exact (h.1 xa).elim
      · exact (h.2 xb).elim
      · exact Finset.mem_union_right _ xc
    exact (show ∀ A B C : Prop, (B ∨ C) → (A ∨ C) → (A ∨ B) →
      (A ∧ B ∨ A ∧ C ∨ B ∧ C) from fun _ _ _ _ _ _ => by tauto) _ _ _ coverA coverB coverC

open Classical in
noncomputable def count {n m} (G : MultiGraph n m) (k : ℕ) :=
  (((Finset.univ : Finset (Fin m)).powersetCard k).filter (ConnectedWith G)).card

private theorem double_subset {α : Type} [DecidableEq α] {S L A B : Finset α}
    (d : Disjoint A B) (ha : S ⊆ L ∪ A) (hb : S ⊆ L ∪ B) : S ⊆ L := by
  intro i hi
  rcases Finset.mem_union.mp (ha hi) with hl|xa
  · exact hl
  rcases Finset.mem_union.mp (hb hi) with hl|xb
  · exact hl
  exact (Finset.disjoint_left.mp d xa xb).elim

private theorem indicator_identity (con a b c l : Prop) [Decidable con] [Decidable a] [Decidable b]
    [Decidable c] [Decidable l] (hcon : con ↔ ¬a ∧ ¬b ∧ ¬c) (hl : l → a ∧ b ∧ c)
    (hab : a → b → l) (hac : a → c → l) (hbc : b → c → l) :
    (if con then 1 else 0) + (if a then 1 else 0) +
      (if b then 1 else 0) + (if c then 1 else 0) = 1 + (if l then 1 else 0) +
        (if l then 1 else 0 : ℕ) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases h : l <;>
    simp_all

private theorem subset_sum {m} (k : ℕ) (U : Finset (Fin m)) :
    (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, if S ⊆ U then 1 else 0) =
      U.card.choose k := by
  have eq : (((Finset.univ : Finset (Fin m)).powersetCard k).filter fun S => S ⊆ U) =
      U.powersetCard k := by
    ext S
    simp [and_comm]
  simp [eq]

private theorem disjoints {m} (G : MultiGraph 3 m) :
    Disjoint (loops G) (bundle G 0 1) ∧ Disjoint (loops G) (bundle G 0 2) ∧
    Disjoint (loops G) (bundle G 1 2) ∧ Disjoint (bundle G 0 1) (bundle G 0 2) ∧
    Disjoint (bundle G 0 1) (bundle G 1 2) ∧ Disjoint (bundle G 0 2) (bundle G 1 2) := by
  simp only [Finset.disjoint_left,loops,Finset.mem_filter,Finset.mem_univ,true_and,mem_bundle]
  exact ⟨fun i x => ((exclusive (G i)).1 x).1,
         fun i x => ((exclusive (G i)).1 x).2.1,
         fun i x => ((exclusive (G i)).1 x).2.2,
         fun i x => ((exclusive (G i)).2.1 x).1,
         fun i x => ((exclusive (G i)).2.1 x).2,
         fun i => (exclusive (G i)).2.2⟩

theorem total_bundles {m} (G : MultiGraph 3 m) :
    (loops G).card + (bundle G 0 1).card + (bundle G 0 2).card + (bundle G 1 2).card = m := by
  obtain ⟨la,lb,lc,ab,ac,bc⟩ := disjoints G
  have eq : loops G ∪ bundle G 0 1 ∪ bundle G 0 2 ∪ bundle G 1 2 = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    simpa [loops,mem_bundle,or_assoc] using cover (G i)
  have h := congrArg Finset.card eq
  simpa [Finset.card_union_of_disjoint,la,lb,lc,ab,ac,bc,Nat.add_assoc] using h

/-- Inclusive count of k-survivor states, using the three ways to isolate a site.
Their pairwise intersections consist of states in which only loops survive. -/
theorem count_identity {m} (G : MultiGraph 3 m) (k : ℕ) :
    count G k + ((loops G).card + (bundle G 0 1).card).choose k +
      ((loops G).card + (bundle G 0 2).card).choose k +
      ((loops G).card + (bundle G 1 2).card).choose k =
      m.choose k + (loops G).card.choose k + (loops G).card.choose k := by
  classical
  obtain ⟨la,lb,lc,ab,ac,bc⟩ := disjoints G
  let L := loops G
  let A := bundle G 0 1
  let B := bundle G 0 2
  let C := bundle G 1 2
  have point (S : Finset (Fin m)) : (if ConnectedWith G S then 1 else 0) +
      (if S ⊆ L ∪ A then 1 else 0) + (if S ⊆ L ∪ B then 1 else 0) +
      (if S ⊆ L ∪ C then 1 else 0) = 1 + (if S ⊆ L then 1 else 0) +
      (if S ⊆ L then 1 else 0 : ℕ) := by
    exact indicator_identity (ConnectedWith G S) (S ⊆ L ∪ A) (S ⊆ L ∪ B) (S ⊆ L ∪ C)
      (S ⊆ L) (connected_iff_three _ _) (fun hl => ⟨hl.trans Finset.subset_union_left,
      hl.trans Finset.subset_union_left,hl.trans Finset.subset_union_left⟩)
      (double_subset ab) (double_subset ac) (double_subset bc)
  have sum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin m)).powersetCard k)
    rfl (fun S _ => point S)
  simp only [Finset.sum_add_distrib,subset_sum,Finset.sum_const,Finset.card_powersetCard,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at sum
  simpa only [count,Finset.sum_boole,Nat.cast_id,L,A,B,C,Finset.card_union_of_disjoint la,
    Finset.card_union_of_disjoint lb,Finset.card_union_of_disjoint lc] using sum

private def score (l a b c k : ℕ) : ℕ :=
  ((8 : ℕ).choose k + l.choose k + l.choose k) -
    ((l+a).choose k + (l+b).choose k + (l+c).choose k)

private def balancedSizes (a b c : ℕ) : Prop :=
  (a=2 ∧ b=3 ∧ c=3) ∨ (a=3 ∧ b=2 ∧ c=3) ∨ (a=3 ∧ b=3 ∧ c=2)

private instance (a b c : ℕ) : Decidable (balancedSizes a b c) := by
  unfold balancedSizes
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem arithmetic : ∀ a b c : Fin 9, a.val+b.val+c.val ≤ 8 →
    (∀ k : Fin 9, score (8-a.val-b.val-c.val) a b c k ≤ score 0 3 3 2 k) ∧
    (¬ balancedSizes a b c → score (8-a.val-b.val-c.val) a b c 2 < score 0 3 3 2 2) := by
  decide

private theorem score_actual (G : MultiGraph 3 8) (k : ℕ) :
    count G k = score (loops G).card (bundle G 0 1).card
      (bundle G 0 2).card (bundle G 1 2).card k := by
  have := count_identity G k
  unfold score
  omega

private def target : MultiGraph 3 8 := fun i =>
  if i.val < 3 then (0,1) else if i.val < 6 then (0,2) else (1,2)

private theorem target_counts (k : ℕ) : count target k = score 0 3 3 2 k := by
  rw [score_actual]
  congr 1

private theorem target_connected : ConnectedWith target Finset.univ := by
  apply connected_from_pairs
  exact .inl ⟨⟨0,Finset.mem_univ _,Or.inl rfl⟩,⟨3,Finset.mem_univ _,Or.inl rfl⟩⟩

/-- The general grouping identity here uses the fixed-cardinality powerset so the
counts produced by the combinatorial certificate coincide directly with its terms. -/
theorem reliability_by_surviving_count {n m} (G : MultiGraph n m) (p : ℝ) :
    reliability G p = ∑ k ∈ Finset.range (m+1), (count G k : ℝ) * (p^k * (1-p)^(m-k)) := by
  classical
  let A := (Finset.univ : Finset (Fin m)).powerset
  let w := fun k : ℕ => p^k * (1-p)^(m-k)
  have grouped (k : ℕ) : (count G k : ℝ) * w k =
      ∑ S ∈ A, if S.card = k ∧ ConnectedWith G S then w k else 0 := by
    rw [← Finset.sum_filter]
    have eq : A.filter (fun S => S.card = k ∧ ConnectedWith G S) =
        ((Finset.univ : Finset (Fin m)).powersetCard k).filter (ConnectedWith G) := by
      ext S
      simp [A]
    simp [eq,count,nsmul_eq_mul]
  change (∑ S ∈ A, if ConnectedWith G S then w S.card else 0) = _
  change _ = ∑ k ∈ Finset.range (m+1), (count G k : ℝ) * w k
  simp_rw [grouped]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  have hcard : S.card < m+1 := by simpa using Nat.lt_succ_of_le (Finset.card_le_univ S)
  by_cases h : ConnectedWith G S <;> simp [h,Finset.mem_range,hcard]

/-- Any eight-link graph with unbalanced unordered endpoint multiplicities loses
strictly for two survivors and weakly at every other number of surviving links. -/
theorem count_dominance (G : MultiGraph 3 8) (hb : ¬ BundleSizes G) :
    (∀ k ≤ 8, count G k ≤ count target k) ∧ count G 2 < count target 2 := by
  let a := (bundle G 0 1).card
  let b := (bundle G 0 2).card
  let c := (bundle G 1 2).card
  have total : (loops G).card+a+b+c = 8 := total_bundles G
  have bound := arithmetic ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ (by dsimp; omega)
  change (∀ k : Fin 9, score (8-a-b-c) a b c k ≤ score 0 3 3 2 k) ∧
    (¬ balancedSizes a b c → score (8-a-b-c) a b c 2 < score 0 3 3 2 2) at bound
  have hloop : 8-a-b-c = (loops G).card := by omega
  rw [hloop] at bound
  constructor
  · intro k hk
    rw [score_actual,target_counts]
    exact bound.1 ⟨k,by omega⟩
  · rw [score_actual,target_counts]
    exact bound.2 hb

theorem three_witness (G : MultiGraph 3 8) (hbad : ¬ BundleSizes G) :
    ∃ H : MultiGraph 3 8, ConnectedWith H Finset.univ ∧
      (∀ k ≤ 8, count G k ≤ count H k) ∧ count G 2 < count H 2 :=
  ⟨target,target_connected,count_dominance G hbad⟩

theorem optimal_bundle_sizes (p : ℝ) (hp : 0 < p) (hp' : p < 1) (G : MultiGraph 3 8)
    (best : ∀ H : MultiGraph 3 8, ConnectedWith H Finset.univ →
      reliability H p ≤ reliability G p) : BundleSizes G := by
  by_contra hb
  obtain ⟨le,lt⟩ := count_dominance G hb
  apply (best target target_connected).not_gt
  rw [reliability_by_surviving_count,reliability_by_surviving_count]
  apply Finset.sum_lt_sum
  · intro k hk
    have hlt := Finset.mem_range.mp hk
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le k (by omega)) (by positivity)
  · exact ⟨2,by decide, mul_lt_mul_of_pos_right (by exact_mod_cast lt) (by positivity)⟩

private theorem template_counts (G : MultiGraph 3 8) (h : BundleSizes G) (k : ℕ) :
    count G k = count target k := by
  rw [score_actual,target_counts]
  have ht := total_bundles G
  rcases h with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;>
    rw [a,b,c] at ht ⊢ <;>
    have hz : (loops G).card=0 := by omega
  all_goals rw [hz] <;> simp only [score,Nat.zero_add] <;> omega

/-- The complete characterization for all interior operating probabilities, including
the attainability of every labeling and orientation with these multiplicities. -/
theorem optimal_iff_bundle_sizes (p : ℝ) (hp : 0 < p) (hp' : p < 1) (G : MultiGraph 3 8) :
    (∀ H : MultiGraph 3 8, ConnectedWith H Finset.univ → reliability H p ≤ reliability G p)
      ↔ BundleSizes G := by
  refine ⟨optimal_bundle_sizes p hp hp' G,?_⟩
  intro h H _
  rw [reliability_by_surviving_count,reliability_by_surviving_count]
  apply Finset.sum_le_sum
  intro k hk
  rw [template_counts G h]
  have hlt := Finset.mem_range.mp hk
  have hcount : count H k ≤ count target k := by
    by_cases hH : BundleSizes H
    · exact (template_counts H hH k).le
    · exact (count_dominance H hH).1 k (by omega)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (by positivity)

/-- Number of connected states indexed by the exact number of surviving physical links. -/
theorem certified_profile (G : MultiGraph 3 8) (h : BundleSizes G) (k : Fin 9) :
    count G k = (![0,0,21,54,70,56,28,8,1] : Fin 9 → ℕ) k := by
  rw [template_counts G h,target_counts]
  exact (show ∀ j : Fin 9, score 0 3 3 2 j = (![0,0,21,54,70,56,28,8,1] : Fin 9 → ℕ) j
    from by decide) k

end OMA.S_arxiv_2407_20217.ThreeSites

#print axioms OMA.S_arxiv_2407_20217.ThreeSites.optimal_bundle_sizes
#print axioms OMA.S_arxiv_2407_20217.ThreeSites.optimal_iff_bundle_sizes
#print axioms OMA.S_arxiv_2407_20217.ThreeSites.certified_profile
