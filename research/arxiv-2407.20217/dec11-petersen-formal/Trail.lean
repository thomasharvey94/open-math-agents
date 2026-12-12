import NetworkStatement

namespace OMA.S_arxiv_2407_20217.Assemble

/-- A trail runs through each link of S exactly once. -/
def Trail {n m : ℕ} (G : MultiGraph n m) (S : Finset (Fin m)) (a b : Fin n) : Prop :=
  ∃ (vs : ℕ → Fin n) (es : Fin S.card ≃ ↥S), vs 0 = a ∧ vs S.card = b ∧
    ∀ j : Fin S.card, Endpoints (G (es j)) (vs j.val) (vs (j.val+1))

end OMA.S_arxiv_2407_20217.Assemble
