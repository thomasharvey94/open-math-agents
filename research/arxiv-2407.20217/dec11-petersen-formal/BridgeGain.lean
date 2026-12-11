import MoveLink
import SmallDominance
import LinkImportance
import SurvivorLaw

namespace OMA.S_arxiv_2407_20217.Network
open Finset
variable {n m : ℕ} {G : MultiGraph n m} {e f : Fin m}

def Bridge (G : MultiGraph n m) (e : Fin m) : Prop :=
  ¬ConnectedWith G (univ.erase e)

theorem Bridge.required (cut : Bridge G e) {S} (works : ConnectedWith G S) : e ∈ S := by
  by_contra missing
  apply cut
  apply extend_connected _ works
  exact fun i hi => mem_erase.mpr ⟨fun eq => missing (eq ▸ hi),mem_univ i⟩

open Classical in
/-- A law on physical working states may include shared risks and deterministic links. -/
noncomputable def service (G : MultiGraph n m) (law : Finset (Fin m) → ℝ) :=
  ∑ S ∈ (univ : Finset (Fin m)).powerset, if ConnectedWith G S then law S else 0

theorem service_gain {H : MultiGraph n m}
    (preserve : ∀ S, ConnectedWith G S → ConnectedWith H S)
    (witness : Finset (Fin m)) (old : ¬ ConnectedWith G witness) (new : ConnectedWith H witness)
    (law : Finset (Fin m) → ℝ) (positive : ∀ S, 0 ≤ law S) :
    law witness ≤ service H law - service G law := by
  classical
  unfold service
  rw [← sum_sub_distrib]
  let gain (S) := (if ConnectedWith H S then law S else 0) - (if ConnectedWith G S then law S else 0)
  have nonnegative (S) : 0 ≤ gain S := by
    by_cases ok : ConnectedWith G S
    · simp [gain,ok,preserve S ok]
    · by_cases repaired : ConnectedWith H S <;> simp [gain,ok,repaired,positive]
  have h := single_le_sum (f:=gain) (s:=(univ : Finset (Fin m)).powerset)
    (fun S _ => nonnegative S) (show witness ∈ (univ : Finset (Fin m)).powerset by simp)
  rw [show gain witness = law witness by simp [gain,old,new]] at h
  exact h

/-- One spare link allows a bridge to be moved onto a redundant route. Every
previously working state still works. Losing just that bridge now also works. -/
theorem bridge_states (cut : Bridge G e) (spare : ConnectedWith G (univ.erase f)) :
    (∀ S, ConnectedWith G S → ConnectedWith (move G e f) S) ∧
    ConnectedWith (move G e f) (univ.erase e) := by
  have ne : e ≠ f := fun h => cut (h.symm ▸ spare)
  exact ⟨fun _ old => move_connected ne (cut.required old) old,move_spare ne spare⟩

theorem bridge_gain (cut : Bridge G e) (spare : ConnectedWith G (univ.erase f))
    (law : Finset (Fin m) → ℝ) (positive : ∀ S, 0 ≤ law S) :
    law (univ.erase e) ≤ service (move G e f) law - service G law :=
  service_gain (bridge_states cut spare).1 _ cut (bridge_states cut spare).2 law positive

/-- A single design strictly improves the entire open interval and dominates
the connected survivor counts. Only a cycle somewhere in the network is needed. -/
theorem bridge_improvement (size : n ≤ m) (conn : ConnectedWith G univ) (cut : Bridge G e) :
    ∃ H : MultiGraph n m, ConnectedWith H univ ∧ SmallDominance.better G H ∧
      ∀ p : ℝ, 0 < p → p < 1 → reliability G p < reliability H p := by
  classical
  have hn : 0 < n := Nat.zero_lt_of_lt (G e).1.isLt
  obtain ⟨f,spare⟩ := spare_link hn size conn
  obtain ⟨preserve,gain⟩ := bridge_states cut spare
  refine ⟨move G e f,preserve _ conn,SmallDominance.better_of_state_inclusion _ _ preserve
    ⟨_,gain,cut⟩,?_⟩
  intro p hp hp'
  let law (S : Finset (Fin m)) := p^S.card * (1-p)^(m-S.card)
  have pos (S) : 0 < law S := mul_pos (pow_pos hp _) (pow_pos (sub_pos.mpr hp') _)
  exact sub_pos.mp (lt_of_lt_of_le (pos _) (bridge_gain cut spare law (fun S => (pos S).le)))

theorem bridge_independent (cut : Bridge G e) (spare : ConnectedWith G (univ.erase f))
    (p : Fin m → ℝ) (valid : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    (1-p e) * (∏ i ∈ univ.erase e, p i) ≤
      LinkImportance.availability (move G e f) p - LinkImportance.availability G p := by
  classical
  let law (S : Finset (Fin m)) := ∏ j, (if j ∈ S then p j else 1-p j)
  have nonneg (S) : 0 ≤ law S :=
    prod_nonneg fun j _ => by split_ifs <;> have := valid j <;> linarith
  have one : law (univ.erase e) = (1-p e) * (∏ i ∈ univ.erase e, p i) := by
    unfold law
    rw [← mul_prod_erase univ _ (mem_univ e),if_neg (notMem_erase _ _)]
    congr 1
    exact prod_congr rfl fun j hj => if_pos hj
  rw [← one]
  exact bridge_gain cut spare law nonneg

end OMA.S_arxiv_2407_20217.Network

#print axioms OMA.S_arxiv_2407_20217.Network.bridge_improvement
#print axioms OMA.S_arxiv_2407_20217.Network.bridge_independent
