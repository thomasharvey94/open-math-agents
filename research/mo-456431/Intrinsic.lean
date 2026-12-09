import Mesh

namespace MeshContact

open OMA.S_mo_456431

/-- A weighted graph Laplacian. The fixed edge rule can encode the adjacency and
may additionally depend on each edge length. -/
noncomputable def laplacian {n : ℕ} (V : Fin n → Point) (w : Fin n → Fin n → ℝ → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (if i=j then ∑ k, w i k (dist (V i) (V k)) else 0) - w i j (dist (V i) (V j))

theorem laplacian_translate {n : ℕ} (V : Fin n → Point) (w : Fin n → Fin n → ℝ → ℝ)
    (t : Point) : laplacian (fun i => V i+t) w = laplacian V w := by
  ext i j; simp [laplacian, dist_add_right]

/-- A decision rule on two intrinsic matrices cannot classify all world-space
poses of one nonempty bounded surface. In particular S may be the embedded
triangle surface of V, with adjacency encoded in w. -/
theorem no_laplacian_test {n : ℕ} (V : Fin n → Point) (w : Fin n → Fin n → ℝ → ℝ)
    (S : Set Point) (K : ℝ) (hn : S.Nonempty) (hb : ∀ x ∈ S, ‖x‖ ≤ K) :
    ¬ ∃ test : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → Prop,
      ∀ t : Point, test (laplacian V w) (laplacian (fun i => V i+t) w) ↔
        (S ∩ ((fun x => x+t) '' S)).Nonempty := by
  rintro ⟨test,h⟩
  obtain ⟨t,_,hsep,_⟩ := translation_obstruction S K hn hb
  have hz := h 0
  simp only [add_zero, Set.image_id', Set.inter_self] at hz
  have pos := hz.mpr hn
  have ht := h t
  rw [laplacian_translate] at ht
  obtain ⟨p,hp,hq⟩ := ht.mp pos
  exact Set.disjoint_left.mp hsep hp hq

end MeshContact

#print axioms MeshContact.no_laplacian_test
