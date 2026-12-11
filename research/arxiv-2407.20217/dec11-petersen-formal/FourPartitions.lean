import FourTypes
import ThreeSites

namespace OMA.S_arxiv_2407_20217.FourSites

def bipMask : Fin 7 → ℕ := ![56,38,21,11,33,18,12]

def permits (mask : ℕ) : Finset (Fin 7) :=
  Finset.univ.filter fun e => e=6 ∨ mask.testBit e.val = true

private def neutral (B : Finset (Fin 4)) (e : Fin 7) : Bool :=
  if h : e.val < 6 then
    decide ((pair ⟨e.val,h⟩).1 ∈ B ↔ (pair ⟨e.val,h⟩).2 ∈ B)
  else true

attribute [local instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype

private theorem neutral_kind : ∀ (B : Finset (Fin 4)) (p : Fin 4 × Fin 4),
    neutral B (kind p) = true ↔ (p.1 ∈ B ↔ p.2 ∈ B) := by decide

private def Good (X : Finset (Fin 7)) : Prop :=
  ∀ B : Finset (Fin 4), B.Nonempty → B ≠ Finset.univ → ¬ ∀ e ∈ X, neutral B e = true

private instance (X) : Decidable (Good X) := by unfold Good; infer_instance

private theorem connected_iff_support {m} (G : MultiGraph 4 m) (S : Finset (Fin m)) :
    ConnectedWith G S ↔ Good (S.image (kind ∘ G)) := by
  classical
  let R := fun x y => ∃ i ∈ S, Endpoints (G i) x y
  constructor
  · intro conn B nonempty proper closed
    obtain ⟨a,ha⟩ := nonempty
    apply proper
    apply Finset.eq_univ_of_forall
    intro b
    have path := conn a b
    induction path with
    | refl => exact ha
    | tail _ step ih =>
      obtain ⟨i,hi,ends⟩ := step
      have h := (neutral_kind B (G i)).mp (closed _ (Finset.mem_image_of_mem _ hi))
      rcases ends with h'|h' <;> rw [h'] at h
      · exact h.mp ih
      · exact h.mpr ih
  · intro test a b
    let B := Finset.univ.filter fun x => Relation.ReflTransGen R a x
    have mem (x) : x ∈ B ↔ Relation.ReflTransGen R a x := by simp [B]
    by_contra fail
    have proper : B ≠ Finset.univ := fun h => fail ((mem b).mp (by simp [h]))
    apply test B ⟨a,(mem a).mpr .refl⟩ proper
    rintro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    apply (neutral_kind B (G i)).mpr
    rw [mem,mem]
    constructor
    · exact fun h => h.tail ⟨i,hi,Or.inl (Prod.eta _).symm⟩
    · exact fun h => h.tail ⟨i,hi,Or.inr (Prod.eta _).symm⟩

private def allowed (mask : ℕ) (X : Finset (Fin 7)) : ℕ :=
  if X ⊆ permits mask then 1 else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Exhaust the 128 possible surviving supports. The seven bipartitions have
Möbius coefficient -1, six three-block partitions +2, and the loop-only support -6. -/
private theorem partition_identity : ∀ X : Finset (Fin 7),
    (if Good X then 1 else 0) + (∑ j : Fin 7, allowed (bipMask j) X) + 6 * allowed 0 X =
    1 + 2 * ∑ j : Fin 6, allowed (2^j.val) X := by decide

def inside (c : Fin 7 → ℕ) (mask : ℕ) := ∑ e ∈ permits mask, c e

private theorem subset_sum {m} (k : ℕ) (U : Finset (Fin m)) :
    (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, if S ⊆ U then 1 else 0) =
      U.card.choose k := by
  have eq : (((Finset.univ : Finset (Fin m)).powersetCard k).filter fun S => S ⊆ U) =
      U.powersetCard k := by ext S; simp [and_comm]
  simp [eq]

private theorem allowed_sum {m} (G : MultiGraph 4 m) (k mask : ℕ) :
    (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, allowed mask (S.image (kind ∘ G))) =
    (inside (mult G) mask).choose k := by
  let U := Finset.univ.filter fun i => kind (G i) ∈ permits mask
  have eq (S : Finset (Fin m)) : S.image (kind ∘ G) ⊆ permits mask ↔ S ⊆ U := by
    simp [U,Finset.subset_iff]
  have card : U.card = inside (mult G) mask :=
    (Finset.sum_card_fiberwise_eq_card_filter Finset.univ (permits mask) (kind ∘ G)).symm
  simpa [allowed,eq,←card] using subset_sum k U

theorem sum_mult {m} (G : MultiGraph 4 m) : ∑ e, mult G e = m := by
  simpa [mult] using Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ (kind ∘ G)

theorem count_identity {m} (G : MultiGraph 4 m) (k : ℕ) :
    ThreeSites.count G k + (∑ j : Fin 7, (inside (mult G) (bipMask j)).choose k) +
      6 * (inside (mult G) 0).choose k =
    m.choose k + 2 * ∑ j : Fin 6, (inside (mult G) (2^j.val)).choose k := by
  classical
  let F := (Finset.univ : Finset (Fin m)).powersetCard k
  let X (S : Finset (Fin m)) := S.image (kind ∘ G)
  have sum := Finset.sum_congr (s₁:=F) rfl fun S _ => partition_identity (X S)
  have phase {n : ℕ} (π : Fin n → ℕ) :
      (∑ S ∈ F, ∑ j, allowed (π j) (X S)) = ∑ j, (inside (mult G) (π j)).choose k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => allowed_sum G k _
  have conn (S : Finset (Fin m)) : (if Good (X S) then 1 else 0) =
      (if ConnectedWith G S then 1 else 0 : ℕ) := if_congr (connected_iff_support G S).symm rfl rfl
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,phase,conn] at sum
  simpa only [F,X,Finset.sum_boole,Nat.cast_id,ThreeSites.count,allowed_sum,Finset.sum_const,
    Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using sum

end OMA.S_arxiv_2407_20217.FourSites

#print axioms OMA.S_arxiv_2407_20217.FourSites.count_identity
