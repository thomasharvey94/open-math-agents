import StrictRating

namespace OMA.S_arxiv_2407_20217.LinkImportance

/-- For a finite nonempty menu of permitted designs there is an attained rating
threshold. At or above it some layout meets the service target. Below it none
can. This permits geographic or procurement constraints through the menu. -/
theorem design_threshold {n m} (hn : 2 ≤ n) (allowed : Finset (MultiGraph n m))
    (nonempty : allowed.Nonempty) (connected : ∀ G ∈ allowed, ConnectedWith G Finset.univ)
    (target : ℝ) (valid : target ∈ Set.Icc 0 1) :
    ∃ r ∈ Set.Icc (0:ℝ) 1, ∃ best ∈ allowed, reliability best r = target ∧
      (∀ p ∈ Set.Icc (0:ℝ) 1, r ≤ p ↔ ∃ G ∈ allowed, target ≤ reliability G p) ∧
      ∀ p : Fin m → ℝ, (∀ i, r ≤ p i ∧ p i ≤ 1) → target ≤ availability best p := by
  classical
  let rating (G : MultiGraph n m) : ℝ :=
    if h : G ∈ allowed then ((unique_rating G hn (connected G h) target valid).exists).choose else 0
  have spec (G) (h : G ∈ allowed) : rating G ∈ Set.Icc (0:ℝ) 1 ∧ reliability G (rating G) = target := by
    simpa only [rating,dif_pos h] using ((unique_rating G hn (connected G h) target valid).exists).choose_spec
  obtain ⟨best,hbest,least⟩ := allowed.exists_min_image rating nonempty
  obtain ⟨hr,hvalue⟩ := spec best hbest
  refine ⟨rating best,hr,best,hbest,hvalue,?_,?_⟩
  · intro p hp
    constructor
    · intro enough
      refine ⟨best,hbest,?_⟩
      rw [← hvalue]
      exact (strict_rating best hn (connected best hbest)).monotoneOn hr hp enough
    · rintro ⟨G,hG,attains⟩
      have h := spec G hG
      apply (least G hG).trans
      by_contra! short
      have worse := strict_rating G hn (connected G hG) hp h.1 short
      linarith [h.2]
  · intro p meets
    rw [← hvalue]
    exact guaranteed_by_rating best _ p hr.1 meets

end OMA.S_arxiv_2407_20217.LinkImportance

#print axioms OMA.S_arxiv_2407_20217.LinkImportance.design_threshold
