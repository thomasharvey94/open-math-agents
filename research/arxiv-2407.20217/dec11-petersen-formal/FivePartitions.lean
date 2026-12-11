import FiveCandidate
import ThreeSites

namespace OMA.S_arxiv_2407_20217.FiveSites

def kind (x : Fin 5 × Fin 5) : Fin 11 :=
  (![![10,0,1,2,3],![0,10,4,5,6],![1,4,10,7,8],![2,5,7,10,9],![3,6,8,9,10]] :
    Fin 5 → Fin 5 → Fin 11) x.1 x.2

def pair : Fin 10 → Fin 5 × Fin 5 :=
  ![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def mult {m} (G : MultiGraph 5 m) (e : Fin 11) : ℕ :=
  (Finset.univ.filter fun i => kind (G i) = e).card

def bipMask : Fin 15 → ℕ := ![183,184,198,201,293,298,340,347,531,540,610,621,897,910,1008]

def triMask : Fin 25 → ℕ :=
  ![19,20,24,34,37,40,66,68,73,129,134,136,176,192,257,260,266,288,336,513,514,524,528,608,896]

def permits (mask : ℕ) : Finset (Fin 11) :=
  Finset.univ.filter fun e => e=10 ∨ mask.testBit e.val = true

private def neutral (B : Finset (Fin 5)) (e : Fin 11) : Bool :=
  if h : e.val < 10 then
    decide ((pair ⟨e.val,h⟩).1 ∈ B ↔ (pair ⟨e.val,h⟩).2 ∈ B)
  else true

attribute [local instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype

private theorem neutral_kind : ∀ (B : Finset (Fin 5)) (p : Fin 5 × Fin 5),
    neutral B (kind p) = true ↔ (p.1 ∈ B ↔ p.2 ∈ B) := by decide

private def Good (X : Finset (Fin 11)) : Prop :=
  ∀ B : Finset (Fin 5), B.Nonempty → B ≠ Finset.univ → ¬ ∀ e ∈ X, neutral B e = true

private instance (X) : Decidable (Good X) := by unfold Good; infer_instance

private theorem connected_iff_support {m} (G : MultiGraph 5 m) (S : Finset (Fin m)) :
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

private def allowed (mask : ℕ) (X : Finset (Fin 11)) : ℕ :=
  if X ⊆ permits mask then 1 else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The 52 partitions have coefficients 1, -1, 2, -6, 24 by number of blocks.
The identity is checked pointwise on all 2,048 possible category supports. -/
private theorem partition_identity : ∀ X : Finset (Fin 11),
    (if Good X then 1 else 0) + (∑ j : Fin 15, allowed (bipMask j) X) + 6 * (∑ j : Fin 10, allowed (2^j.val) X) =
    1 + 2 * (∑ j : Fin 25, allowed (triMask j) X) + 24 * allowed 0 X := by decide

def inside (c : Fin 11 → ℕ) (mask : ℕ) := ∑ e ∈ permits mask, c e

private theorem subset_sum {m} (k : ℕ) (U : Finset (Fin m)) :
    (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, if S ⊆ U then 1 else 0) =
      U.card.choose k := by
  have eq : (((Finset.univ : Finset (Fin m)).powersetCard k).filter fun S => S ⊆ U) =
      U.powersetCard k := by ext S; simp [and_comm]
  simp [eq]

private theorem allowed_sum {m} (G : MultiGraph 5 m) (k mask : ℕ) :
    (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, allowed mask (S.image (kind ∘ G))) =
    (inside (mult G) mask).choose k := by
  let U := Finset.univ.filter fun i => kind (G i) ∈ permits mask
  have eq (S : Finset (Fin m)) : S.image (kind ∘ G) ⊆ permits mask ↔ S ⊆ U := by
    simp [U,Finset.subset_iff]
  have card : U.card = inside (mult G) mask :=
    (Finset.sum_card_fiberwise_eq_card_filter Finset.univ (permits mask) (kind ∘ G)).symm
  simpa [allowed,eq,←card] using subset_sum k U

theorem sum_mult {m} (G : MultiGraph 5 m) : ∑ e, mult G e = m := by
  simpa [mult] using Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ (kind ∘ G)

theorem count_identity {m} (G : MultiGraph 5 m) (k : ℕ) :
    ThreeSites.count G k + (∑ j : Fin 15, (inside (mult G) (bipMask j)).choose k) +
      6 * (∑ j : Fin 10, (inside (mult G) (2^j.val)).choose k) =
    m.choose k + 2 * (∑ j : Fin 25, (inside (mult G) (triMask j)).choose k) +
      24 * (inside (mult G) 0).choose k := by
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

end OMA.S_arxiv_2407_20217.FiveSites

#print axioms OMA.S_arxiv_2407_20217.FiveSites.count_identity
