import NetworkStatement

namespace OMA.S_arxiv_2407_20217.ThreeSites

def bundle {m : ℕ} (G : MultiGraph 3 m) (a b : Fin 3) : Finset (Fin m) :=
  Finset.univ.filter fun i => decide (G i = (a,b) ∨ G i = (b,a))

theorem mem_bundle {m : ℕ} {G : MultiGraph 3 m} {i : Fin m} {a b : Fin 3} :
    i ∈ bundle G a b ↔ Endpoints (G i) a b := by simp [bundle,Endpoints]

def BundleSizes (G : MultiGraph 3 8) : Prop :=
  let a := (bundle G 0 1).card
  let b := (bundle G 0 2).card
  let c := (bundle G 1 2).card
  (a=2 ∧ b=3 ∧ c=3) ∨ (a=3 ∧ b=2 ∧ c=3) ∨ (a=3 ∧ b=3 ∧ c=2)

end OMA.S_arxiv_2407_20217.ThreeSites
