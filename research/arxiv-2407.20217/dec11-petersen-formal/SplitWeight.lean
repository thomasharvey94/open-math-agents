import CutBoundary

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
#print axioms OMA.S_arxiv_2407_20217.Split.weight_transfer
