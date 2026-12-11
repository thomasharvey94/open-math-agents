import NetworkStatement

namespace OMA.S_arxiv_2407_20217
open scoped BigOperators

/-- A relabeling of an undirected multigraph permits independent reversal of each edge. -/
structure MultiGraphRelabel {n m n' m' : ℕ} (G : MultiGraph n m) (H : MultiGraph n' m') where
  vertex : Fin n ≃ Fin n'
  edge : Fin m ≃ Fin m'
  ends : ∀ i a b, Endpoints (G i) a b ↔ Endpoints (H (edge i)) (vertex a) (vertex b)

namespace MultiGraphRelabel

variable {n m n' m' : ℕ} {G : MultiGraph n m} {H : MultiGraph n' m'}

/-- Construct a relabeling by checking only the recorded two endpoints of each edge. -/
def ofEndpoints (v : Fin n ≃ Fin n') (e : Fin m ≃ Fin m')
    (h : ∀ i, Endpoints (H (e i)) (v (G i).1) (v (G i).2)) : MultiGraphRelabel G H where
  vertex := v
  edge := e
  ends := by
    intro i a b
    cases hxy : G i with
    | mk x y =>
      have h' := h i
      rw [hxy] at h'
      rcases h' with left | right
      · simp [Endpoints, left]
      · simp [Endpoints, right, and_comm, or_comm]

def symm (f : MultiGraphRelabel G H) : MultiGraphRelabel H G where
  vertex := f.vertex.symm
  edge := f.edge.symm
  ends := fun j a b => by
    simpa using (f.ends (f.edge.symm j) (f.vertex.symm a) (f.vertex.symm b)).symm

theorem connectedWith_transport (f : MultiGraphRelabel G H)
    {S : Finset (Fin m)} {T : Finset (Fin m')} (edges : ∀ i, i ∈ S ↔ f.edge i ∈ T)
    (connected : ConnectedWith G S) : ConnectedWith H T := by
  intro a b
  obtain ⟨x, rfl⟩ := f.vertex.surjective a
  obtain ⟨y, rfl⟩ := f.vertex.surjective b
  have path := connected x y
  induction path with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨i, hi, incident⟩ := step
    exact ih.tail ⟨f.edge i, (edges i).1 hi, (f.ends i _ _).1 incident⟩

theorem connectedWith_iff (f : MultiGraphRelabel G H) (S : Finset (Fin m)) :
    ConnectedWith G S ↔ ConnectedWith H (S.map f.edge.toEmbedding) := by
  constructor
  · exact f.connectedWith_transport (fun i => by simp)
  · exact f.symm.connectedWith_transport (fun j => by simp [symm])

theorem connectedWith_univ_iff (f : MultiGraphRelabel G H) :
    ConnectedWith G Finset.univ ↔ ConnectedWith H Finset.univ := by
  simpa using f.connectedWith_iff Finset.univ

theorem reliability_eq (f : MultiGraphRelabel G H) (p : ℝ) :
    reliability G p = reliability H p := by
  classical
  have hm : m = m' := by simpa using Fintype.card_congr f.edge
  unfold reliability
  apply Finset.sum_bij (fun S _ => S.map f.edge.toEmbedding)
  · intro S _
    simp
  · intro S _ T _ h
    exact Finset.map_injective _ h
  · intro T _
    refine ⟨T.map f.edge.symm.toEmbedding, by simp, ?_⟩
    ext i
    simp
  · intro S _
    rw [← f.connectedWith_iff S]
    simp [hm]

theorem balancedWeakSubdivision_transport (f : MultiGraphRelabel G H)
    (h : BalancedWeakSubdivision G) : BalancedWeakSubdivision H := by
  obtain ⟨length, vertex, edge, balanced, forest, onto, identifications, incidence⟩ := h
  refine ⟨length, f.vertex ∘ vertex, edge.trans f.edge, balanced, forest,
    f.vertex.surjective.comp onto, ?_, ?_⟩
  · intro a b
    simpa using identifications a b
  · intro e
    exact (f.ends (edge e) _ _).1 (incidence e)

theorem balancedWeakSubdivision_iff (f : MultiGraphRelabel G H) :
    BalancedWeakSubdivision G ↔ BalancedWeakSubdivision H :=
  ⟨f.balancedWeakSubdivision_transport, f.symm.balancedWeakSubdivision_transport⟩

end MultiGraphRelabel

end OMA.S_arxiv_2407_20217

#print axioms OMA.S_arxiv_2407_20217.MultiGraphRelabel.ofEndpoints
#print axioms OMA.S_arxiv_2407_20217.MultiGraphRelabel.connectedWith_iff
#print axioms OMA.S_arxiv_2407_20217.MultiGraphRelabel.reliability_eq
#print axioms OMA.S_arxiv_2407_20217.MultiGraphRelabel.balancedWeakSubdivision_iff
