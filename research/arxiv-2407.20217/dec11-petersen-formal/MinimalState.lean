import NetworkStatement

namespace OMA.S_arxiv_2407_20217
open Finset

theorem connected_state_nonempty {n m : ℕ} (hn : 2 ≤ n) {G : MultiGraph n m}
    {S : Finset (Fin m)} (c : ConnectedWith G S) : S.Nonempty := by
  by_contra hx
  have empty := not_nonempty_iff_eq_empty.mp hx
  have eq (a b : Fin n) : a = b := by
    have path := c a b
    induction path with
    | refl => rfl
    | tail _ step _ =>
      obtain ⟨i,hi,_⟩ := step
      simp [empty] at hi
  have bad := congrArg Fin.val (eq ⟨0,by omega⟩ ⟨1,by omega⟩)
  contradiction

theorem exists_minimal_connected {n m} (G : MultiGraph n m) (conn : ConnectedWith G univ) :
    ∃ S : Finset (Fin m), ConnectedWith G S ∧ ∀ i ∈ S, ¬ ConnectedWith G (S.erase i) := by
  classical
  let A := (univ : Finset (Fin m)).powerset.filter (ConnectedWith G)
  have full : univ ∈ A := by simp [A,conn]
  obtain ⟨S,hs,minimal⟩ := A.exists_min_image Finset.card ⟨univ,full⟩
  refine ⟨S,(mem_filter.mp hs).2,?_⟩
  intro i hi h
  have lower := minimal _ (show S.erase i∈A from by simp [A,h])
  exact (not_lt_of_ge lower) (card_erase_lt_of_mem hi)

end OMA.S_arxiv_2407_20217
