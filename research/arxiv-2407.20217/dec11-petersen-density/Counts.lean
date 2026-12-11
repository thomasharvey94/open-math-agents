import Mathlib

namespace OMA.S_arxiv_2407_20217

open scoped BigOperators

-- These four definitions match the project's statement.
abbrev MultiGraph (n m : ℕ) := Fin m → Fin n × Fin n

def Endpoints {V : Type} (e : V × V) (a b : V) : Prop :=
  e = (a, b) ∨ e = (b, a)

def ConnectedWith {n m : ℕ} (G : MultiGraph n m) (S : Finset (Fin m)) : Prop :=
  ∀ a b : Fin n, Relation.ReflTransGen
    (fun x y => ∃ i ∈ S, Endpoints (G i) x y) a b

noncomputable def reliability {n m : ℕ} (G : MultiGraph n m) (p : ℝ) : ℝ := by
  classical
  exact ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
    if ConnectedWith G S then p ^ S.card * (1 - p) ^ (m - S.card) else 0

/-- The number of connected outcomes with exactly k surviving labeled links. -/
noncomputable def connectedCount {n m : ℕ} (G : MultiGraph n m) (k : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin m)).powerset.filter
    (fun S => S.card = k ∧ ConnectedWith G S)).card

theorem reliability_by_count {n m : ℕ} (G : MultiGraph n m) (p : ℝ) :
    reliability G p = ∑ k ∈ Finset.range (m+1),
      (connectedCount G k : ℝ) * (p^k * (1-p)^(m-k)) := by
  classical
  let A := (Finset.univ : Finset (Fin m)).powerset
  let w := fun k : ℕ => p^k * (1-p)^(m-k)
  have grouped (k : ℕ) : (connectedCount G k : ℝ) * w k =
      ∑ S ∈ A, if S.card = k ∧ ConnectedWith G S then w k else 0 := by
    rw [← Finset.sum_filter]
    simp [connectedCount, A, nsmul_eq_mul]
  change (∑ S ∈ A, if ConnectedWith G S then w S.card else 0) = _
  change _ = ∑ k ∈ Finset.range (m+1), (connectedCount G k : ℝ) * w k
  simp_rw [grouped]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  have hcard : S.card < m+1 := by
    have h := Finset.card_le_univ S
    simpa using Nat.lt_succ_of_le h
  by_cases h : ConnectedWith G S
  · simp [h, Finset.mem_range, hcard]
  · simp [h]

/-- One strict coefficient improvement rules out global optimality at every
interior survival probability if the other coefficients do not decrease. -/
theorem reliability_lt_of_counts {n m : ℕ} (G H : MultiGraph n m) (p : ℝ)
    (hp : 0 < p) (hp' : p < 1)
    (hle : ∀ k ≤ m, connectedCount G k ≤ connectedCount H k)
    (hlt : ∃ k ≤ m, connectedCount G k < connectedCount H k) :
    reliability G p < reliability H p := by
  rw [reliability_by_count,reliability_by_count]
  apply Finset.sum_lt_sum
  · intro k hk
    have hc := hle k (by simpa using hk)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  · obtain ⟨k,hk,hc⟩ := hlt
    exact ⟨k, by simpa using hk,
      mul_lt_mul_of_pos_right (by exact_mod_cast hc) (by positivity)⟩

/-- A nonempty proper cut with no surviving crossing edge witnesses disconnection. -/
def cutTest {n m : ℕ} (G : MultiGraph n m) (S : Finset (Fin m)) : Prop :=
  ∀ T : Finset (Fin n), T.Nonempty → T ≠ Finset.univ →
    ¬ ∀ i ∈ S, ((G i).1 ∈ T ↔ (G i).2 ∈ T)

theorem connectedWith_iff_cutTest {n m : ℕ} (G : MultiGraph n m) (S : Finset (Fin m)) :
    ConnectedWith G S ↔ cutTest G S := by
  classical
  constructor
  · intro connected T hT hproper closed
    obtain ⟨a, ha⟩ := hT
    apply hproper
    apply Finset.eq_univ_of_forall
    intro b
    have path := connected a b
    induction path with
    | refl => exact ha
    | tail _ step ih =>
      obtain ⟨i,hi,hor | hrev⟩ := step
      · have h := closed i hi
        rw [hor] at h
        exact h.mp ih
      · have h := closed i hi
        rw [hrev] at h
        exact h.mpr ih
  · intro test a b
    let R := fun x y => ∃ i ∈ S, Endpoints (G i) x y
    let T := Finset.univ.filter (fun v => Relation.ReflTransGen R a v)
    have mem (v) : v ∈ T ↔ Relation.ReflTransGen R a v := by simp [T]
    by_contra hn
    have proper : T ≠ Finset.univ := by
      intro h
      exact hn ((mem b).mp (by simp [h]))
    apply test T ⟨a,(mem a).mpr .refl⟩ proper
    intro i hi
    rw [mem,mem]
    constructor
    · intro path
      exact path.tail ⟨i,hi,Or.inl (Prod.eta _).symm⟩
    · intro path
      exact path.tail ⟨i,hi,Or.inr (Prod.eta _).symm⟩

end OMA.S_arxiv_2407_20217
