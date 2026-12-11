import BridgeRemoval

namespace OMA.S_arxiv_2407_20217.Network
open Finset
variable {n m : ℕ} {G H : MultiGraph n m} {e f : Fin m} {B : Finset (Fin m)}

/-- When the same nonbridge hosts several reroutings, a second simultaneous
bridge outage cannot be repaired by this policy. -/
def Batch (G H : MultiGraph n m) (f : Fin m) (B : Finset (Fin m)) : Prop :=
  ∀ S, ConnectedWith H S ↔ ConnectedWith G S ∨
    ∃ i ∈ B, i ∉ S ∧ f ∈ S ∧ ConnectedWith G (insert i (S.erase f))

theorem Batch.preserve (h : Batch G H f B) (S) (ok : ConnectedWith G S) :
    ConnectedWith H S := (h S).mpr (.inl ok)

theorem Batch.cut (h : Batch G H f B) (old : Bridge G e) (outside : e ∉ B) :
    Bridge H e := by
  intro works
  rcases (h _).mp works with same|⟨i,hi,missing,_⟩
  · exact old same
  · exact missing (mem_erase.mpr ⟨fun eq => outside (eq ▸ hi),mem_univ i⟩)

private theorem added (h : Batch G H f B) (old : Bridge G e) (outside : e ∉ B)
    (spare : ConnectedWith G (univ.erase f)) (S) :
    (ConnectedWith (move H e f) S ∧ ¬ConnectedWith H S) ↔
      e ∉ S ∧ f ∈ S ∧ ConnectedWith G (insert e (S.erase f)) := by
  have conn := extend_connected (subset_univ _) (h.preserve _ spare)
  have ne : e ≠ f := fun eq => old (eq.symm ▸ spare)
  rw [rescued conn (h.cut old outside) ne, h]
  simp [ne.symm]

theorem Batch.insert_move (h : Batch G H f B) (old : Bridge G e) (outside : e ∉ B)
    (spare : ConnectedWith G (univ.erase f)) :
    Batch G (move H e f) f (insert e B) := by
  intro S
  have keep := (bridge_states (h.cut old outside) (h.preserve _ spare)).1 S
  have step := added h old outside spare S
  have split : ConnectedWith (move H e f) S ↔ ConnectedWith H S ∨
      (e ∉ S ∧ f ∈ S ∧ ConnectedWith G (insert e (S.erase f))) := by
    constructor
    · intro ok
      by_cases prev : ConnectedWith H S
      · exact .inl prev
      · exact .inr (step.mp ⟨ok,prev⟩)
    · exact fun ok => ok.elim keep (fun t => (step.mpr t).1)
  rw [split,h]
  simp only [exists_mem_insert]
  rw [or_assoc]; exact or_congr Iff.rfl or_comm

private theorem gain_step (h : Batch G H f B) (old : Bridge G e) (outside : e ∉ B)
    (spare : ConnectedWith G (univ.erase f)) (law : Finset (Fin m) → ℝ) :
    service (move H e f) law - service H law =
      service (move G e f) law - service G law := by
  classical
  have conn := extend_connected (subset_univ _) spare
  have ne : e ≠ f := fun eq => old (eq.symm ▸ spare)
  unfold service
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro S _
  have keep := (bridge_states (h.cut old outside) (h.preserve _ spare)).1 S
  have orig := (bridge_states old spare).1 S
  have agree := (added h old outside spare S).trans (rescued conn old ne).symm
  split_ifs <;> first | (solve | ring) | tauto

/-- The service gains from putting any subset of bridges onto a common host
add exactly for every joint failure law, without assuming independence. -/
theorem shared_host (G : MultiGraph n m) (f : Fin m)
    (spare : ConnectedWith G (univ.erase f)) (B : Finset (Fin m)) (sub : B ⊆ bridges G) :
    ∃ H, Batch G H f B ∧ bridges H = bridges G \ B ∧
      ∀ law, service H law - service G law =
        ∑ e ∈ B, (service (move G e f) law - service G law) := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨G,by simp [Batch],by simp,by simp⟩
  | @insert e B outside ih =>
    obtain ⟨H,h,_,sum⟩ := ih (fun i hi => sub (mem_insert_of_mem hi))
    have old := (mem_bridges _ _).mp (sub (mem_insert_self e B))
    have next := h.insert_move old outside spare
    refine ⟨move H e f,next,?_,?_⟩
    · ext i
      rw [mem_sdiff,mem_bridges,mem_bridges]
      constructor
      · intro cut
        refine ⟨fun ok => cut (next.preserve _ ok),fun hi => cut ((next _).mpr (.inr ?_))⟩
        have notf : i ≠ f := fun eq => (mem_bridges _ _).mp (sub hi) (eq.symm ▸ spare)
        refine ⟨i,hi,notMem_erase _ _,mem_erase.mpr ⟨notf.symm,mem_univ _⟩,?_⟩
        rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨notf,mem_univ _⟩)]
        exact spare
      · exact fun c => next.cut c.1 c.2
    · intro law
      rw [sum_insert outside,← sum law,← gain_step h old outside spare law]
      ring

end OMA.S_arxiv_2407_20217.Network

#print axioms OMA.S_arxiv_2407_20217.Network.shared_host
