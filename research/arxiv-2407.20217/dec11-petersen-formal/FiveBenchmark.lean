import FivePartitions
import FiveLink

namespace OMA.S_arxiv_2407_20217.FiveSites

open ThreeSites

def profile : Fin 11 → ℕ := ![0,0,0,0,125,222,205,120,45,10,1]
def target : MultiGraph 5 10 := pair

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem target_table : ∀ k : Fin 11,
    profile k + (∑ j : Fin 15, (inside (mult target) (bipMask j)).choose k) +
      6 * (∑ j : Fin 10, (inside (mult target) (2^j.val)).choose k) =
    (10 : ℕ).choose k + 2 * (∑ j : Fin 25, (inside (mult target) (triMask j)).choose k) +
      24 * (inside (mult target) 0).choose k := by decide

theorem benchmark (k : Fin 11) : count target k = profile k := by
  have h := count_identity target k
  have b := target_table k
  omega

theorem target_connected : ConnectedWith target Finset.univ := by
  by_contra h
  have zero : count target 10 = 0 := by
    classical
    unfold count
    have eq : (Finset.univ : Finset (Fin 10)).powersetCard 10 = {Finset.univ} := by
      simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin 10))
    simp [eq,h]
  have pos := benchmark 10
  exact (by decide : (0 : ℕ) ≠ 1) (zero.symm.trans pos)

theorem universal_upper (H : MultiGraph 5 10) (k : ℕ) : count H k ≤ (10 : ℕ).choose k := by
  classical
  simpa [count] using Finset.card_filter_le (((Finset.univ : Finset (Fin 10)).powersetCard k)) (ConnectedWith H)

private def separates (X : Finset (Fin 11)) (B : Finset (Fin 5)) : Prop :=
  B.Nonempty ∧ B ≠ Finset.univ ∧ ∀ p : Fin 5 × Fin 5, kind p ∈ X → (p.1 ∈ B ↔ p.2 ∈ B)

attribute [local instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype
private instance (X B) : Decidable (separates X B) := by unfold separates; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem small_cut : ∀ X : Finset (Fin 11), X.card ≤ 3 → ∃ B : Finset (Fin 5), separates X B := by decide

theorem low_zero (G : MultiGraph 5 10) (k : ℕ) (hk : k ≤ 3) : count G k = 0 := by
  classical
  unfold count
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro S hS
  obtain ⟨base,conn⟩ := Finset.mem_filter.mp hS
  have card := (Finset.mem_powersetCard.mp base).2
  have small := Finset.card_image_le (f := kind ∘ G) (s := S)
  obtain ⟨B,⟨a,ha⟩,proper,closed⟩ := small_cut (S.image (kind ∘ G)) (by omega)
  apply proper
  apply Finset.eq_univ_of_forall
  intro b
  have path := conn a b
  induction path with
  | refl => exact ha
  | tail _ step ih =>
    obtain ⟨i,hi,ends⟩ := step
    have eq := closed (G i) (Finset.mem_image_of_mem _ hi)
    rcases ends with eq'|eq' <;> rw [eq'] at eq
    · exact eq.mp ih
    · exact eq.mpr ih

end OMA.S_arxiv_2407_20217.FiveSites
