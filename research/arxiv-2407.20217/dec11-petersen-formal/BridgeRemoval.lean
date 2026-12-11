import BridgeStates

namespace OMA.S_arxiv_2407_20217.Network
open Finset
variable {n m : ℕ}

open Classical in
noncomputable def bridges (G : MultiGraph n m) := univ.filter (Bridge G)

@[simp] theorem mem_bridges (G : MultiGraph n m) (i : Fin m) :
    i ∈ bridges G ↔ Bridge G i := by classical simp [bridges]

theorem strictly_fewer {G : MultiGraph n m} {e f : Fin m}
    (cut : Bridge G e) (spare : ConnectedWith G (univ.erase f)) :
    (bridges (move G e f)).card < (bridges G).card := by
  have sub : bridges (move G e f) ⊆ (bridges G).erase e := by
    intro i hi
    obtain ⟨old,ne⟩ := no_new_bridges cut spare i ((mem_bridges _ _).mp hi)
    exact mem_erase.mpr ⟨ne,(mem_bridges _ _).mpr old⟩
  exact (card_le_card sub).trans_lt (card_erase_lt_of_mem ((mem_bridges G e).mpr cut))

/-- Using a fixed spare label at every step, reroute all single points of
failure. Every currently working link state is preserved by the sequence.
Each moved label becomes a new series segment on the chosen route. -/
theorem protect_all (G : MultiGraph n m) (f : Fin m)
    (spare : ConnectedWith G (univ.erase f)) :
    ∃ H : MultiGraph n m, (∀ S, ConnectedWith G S → ConnectedWith H S) ∧
      ∀ e, ConnectedWith H (univ.erase e) := by
  classical
  suffices ∀ fuel (J : MultiGraph n m), (bridges J).card ≤ fuel → ConnectedWith J (univ.erase f) →
      ∃ H : MultiGraph n m, (∀ S, ConnectedWith J S → ConnectedWith H S) ∧
        ∀ e, ConnectedWith H (univ.erase e) from this _ G (le_refl _) spare
  intro fuel
  induction fuel with
  | zero =>
    intro J count _
    refine ⟨J,fun _ h => h,?_⟩
    intro e
    by_contra fails
    have positive := card_pos.mpr (show (bridges J).Nonempty from ⟨e,(mem_bridges J e).mpr fails⟩)
    omega
  | succ fuel ih =>
    intro J budget hf
    by_cases done : ∀ e, ConnectedWith J (univ.erase e)
    · exact ⟨J,fun _ h => h,done⟩
    push Not at done
    obtain ⟨e,cut⟩ := done
    have next := (bridge_states (G:=J) (e:=e) cut hf).1
    have smaller := strictly_fewer (G:=J) (e:=e) cut hf
    obtain ⟨H,preserves,robust⟩ := ih (move J e f) (by omega) (next _ hf)
    exact ⟨H,fun S h => preserves S (next S h),robust⟩

/-- Simultaneously gain the entire probability mass of outages that lose
exactly one of the old bridges. No independence assumption is required. -/
theorem full_gain (G H : MultiGraph n m)
    (preserve : ∀ S, ConnectedWith G S → ConnectedWith H S)
    (robust : ∀ e, ConnectedWith H (univ.erase e))
    (law : Finset (Fin m) → ℝ) (positive : ∀ S, 0 ≤ law S) :
    ∑ e ∈ bridges G, law (univ.erase e) ≤ service H law - service G law := by
  classical
  let gap (S : Finset (Fin m)) :=
    (if ConnectedWith H S then law S else 0) - (if ConnectedWith G S then law S else 0)
  let missing (i : Fin m) := univ.erase i
  have inj : Function.Injective missing := by
    intro i j same
    by_contra ne
    have inside : i ∈ missing j := mem_erase.mpr ⟨ne,mem_univ _⟩
    rw [← same] at inside
    exact notMem_erase _ _ inside
  unfold service
  rw [← sum_sub_distrib]
  calc
    _ = ∑ S ∈ (bridges G).image missing, gap S := by
      rw [sum_image inj.injOn]
      apply sum_congr rfl
      intro i hi
      have fail : ¬ConnectedWith G (univ.erase i) := (mem_bridges G i).mp hi
      simp [gap,missing,fail,robust]
    _ ≤ ∑ S ∈ (univ : Finset (Fin m)).powerset, gap S := by
      apply sum_le_sum_of_subset_of_nonneg (fun S _ => mem_powerset.mpr (subset_univ _))
      intro S _ _
      by_cases ok : ConnectedWith G S
      · simp [gap,ok,preserve S ok]
      · by_cases new : ConnectedWith H S <;> simp [gap,ok,new,positive]

end OMA.S_arxiv_2407_20217.Network

#print axioms OMA.S_arxiv_2407_20217.Network.protect_all
#print axioms OMA.S_arxiv_2407_20217.Network.full_gain
