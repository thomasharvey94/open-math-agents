import SpanningLinks

namespace OMA.S_arxiv_2407_20217.Network
open Finset
variable {n m : ℕ}

def collapse (G : MultiGraph n m) (e : Fin m) (x : Fin n) :=
  if x = (G e).1 then (G e).2 else x

/-- Contract e, then reuse its freed site to put e and f in series on
the former route of f. The physical labels are retained. -/
def move (G : MultiGraph n m) (e f i : Fin m) :=
  if i = e then ((G e).1, collapse G e (G f).1)
  else if i = f then ((G e).1, collapse G e (G f).2)
  else (collapse G e (G i).1, collapse G e (G i).2)

variable {G : MultiGraph n m} {S T : Finset (Fin m)} {e f : Fin m}

theorem step_path (i : Fin m) (hi : i ∈ S) :
    Path G S (G i).1 (G i).2 :=
  .single ⟨i,hi,Or.inl (Prod.eta _).symm⟩

private theorem transfer (hne : e ≠ f) (conn : ConnectedWith G S)
    (kept : ∀ i ∈ S, i ≠ e → i ∈ T) (both : f ∈ S → e ∈ T)
    (attach : e ∈ T ∨ f ∈ T) : ConnectedWith (move G e f) T := by
  let c := collapse G e
  let H := move G e f
  have first (he : e ∈ T) : Path H T (G e).1 (c (G f).1) := by
    simpa [H,c,move] using (step_path (G:=H) e he)
  have second (hf : f ∈ T) : Path H T (G e).1 (c (G f).2) := by
    simpa [H,c,move,hne.symm] using (step_path (G:=H) f hf)
  have project (i : Fin m) (hi : i ∈ S) : Path H T (c (G i).1) (c (G i).2) := by
    by_cases ie : i = e
    · subst i
      have same : c (G e).1 = c (G e).2 := by simp [c,collapse]
      rw [same]
    have live := kept i hi ie
    by_cases other : i = f
    · subst i
      exact (backwards (first (both hi))).trans (second live)
    · simpa only [H,c,move,if_neg ie,if_neg other] using (step_path (G:=H) i live)
  have backbone (a b) : Path H T (c a) (c b) := by
    have path := conn a b
    induction path with
    | refl => exact .refl
    | tail _ step ih =>
      obtain ⟨i,hi,ends⟩ := step
      have link := project i hi
      rcases ends with h|h <;> rw [h] at link
      · exact ih.trans link
      · exact ih.trans (backwards link)
  have enter (a) : Path H T a (c a) := by
    by_cases ha : a = (G e).1
    · subst a
      rcases attach with he|hf
      · exact (first he).trans (backbone _ _)
      · exact (second hf).trans (backbone _ _)
    · have eq : c a = a := if_neg ha
      rw [eq]
  exact fun a b => ((enter a).trans (backbone a b)).trans (backwards (enter b))

theorem move_connected (hne : e ≠ f) (he : e ∈ S) (conn : ConnectedWith G S) :
    ConnectedWith (move G e f) S :=
  transfer hne conn (fun _ h _ => h) (fun _ => he) (Or.inl he)

theorem move_spare (hne : e ≠ f) (conn : ConnectedWith G (univ.erase f)) :
    ConnectedWith (move G e f) (univ.erase e) :=
  transfer hne conn (fun _ _ h => mem_erase.mpr ⟨h,mem_univ _⟩)
    (fun h => (notMem_erase f _ h).elim) (Or.inr (mem_erase.mpr ⟨hne.symm,mem_univ _⟩))

end OMA.S_arxiv_2407_20217.Network

#print axioms OMA.S_arxiv_2407_20217.Network.move_spare
