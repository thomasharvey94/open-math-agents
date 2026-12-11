import OMAStatements.S_arxiv_2407_20217

/-! Reduce the all-terminal optimizer problem to the cubic-kernel structure theorem,
integer deletion polynomials, positive-chain realization, and the nine finite budgets.
The polynomial comparison uses one common contender at all seven degrees.
See Landgren and Steif, arXiv:2407.20217, Proposition 2.2 and Theorem 5.2. -/

open OMA.S_arxiv_2407_20217
open scoped BigOperators

namespace OMA.R_arxiv_2407_20217_R1

open Classical in
/-- Distillation or strict improvement. A positive Petersen representative lifts to
actual labels on the original network, including all internal chain vertices. -/
def H1 : Prop :=
  let C (K : PetersenEdge → PetersenVertex × PetersenVertex) (x : PetersenEdge → ℕ) (k : ℕ) :=
    ∑ S ∈ ((Finset.univ : Finset PetersenEdge).powersetCard k).filter
      (fun S => ∀ a b, Relation.ReflTransGen (fun u v => ∃ i ∉ S, Endpoints (K i) u v) a b),
      ∏ i ∈ S, x i
  let cubic (K : PetersenEdge → PetersenVertex × PetersenVertex) :=
    (∀ v, (Finset.univ.filter (fun i => (K i).1 = v)).card +
      (Finset.univ.filter (fun i => (K i).2 = v)).card = 3) ∧
    ∀ B : Finset PetersenEdge, B.card ≤ 2 →
      ∀ a b, Relation.ReflTransGen (fun u v => ∃ i ∉ B, Endpoints (K i) u v) a b
  ∀ n, 10 ≤ n → ∀ G : MultiGraph n (n+5), ConnectedWith G Finset.univ →
    (∃ J : MultiGraph n (n+5), ConnectedWith J Finset.univ ∧
      ∀ p : ℝ, 0 < p → p < 1 → reliability G p < reliability J p) ∨
    ∃ (K : PetersenEdge → PetersenVertex × PetersenVertex) (x : PetersenEdge → ℕ),
      cubic K ∧ (∑ i, x i) = n+5 ∧
      (∀ p : ℝ, reliability G p = ∑ k ∈ Finset.range 7, (C K x k : ℝ)*p^(n+5-k)*(1-p)^k) ∧
      (∀ (v : Equiv.Perm PetersenVertex) (e : Equiv.Perm PetersenEdge),
        (∀ i, Endpoints (petersenEdge (e i)) (v (K i).1) (v (K i).2)) → (∀ i, 0 < x i) →
        let y := x ∘ e.symm
        ∃ (w : RawVertex y ≃ Fin n) (j : NewEdge y ≃ Fin (n+5)),
          ∀ i, Endpoints (G (j i)) (w (chainVertex y i.1 i.2.val)) (w (chainVertex y i.1 (i.2.val+1))))

open Classical in
/-- One common balanced competitor must dominate at all seven degrees for each
integer allocation on any labeled, three-edge-connected cubic kernel. -/
def H2 : Prop :=
  let C (K : PetersenEdge → PetersenVertex × PetersenVertex) (x : PetersenEdge → ℕ) (k : ℕ) :=
    ∑ S ∈ ((Finset.univ : Finset PetersenEdge).powersetCard k).filter
      (fun S => ∀ a b, Relation.ReflTransGen (fun u v => ∃ i ∉ S, Endpoints (K i) u v) a b),
      ∏ i ∈ S, x i
  let cubic (K : PetersenEdge → PetersenVertex × PetersenVertex) :=
    (∀ v, (Finset.univ.filter (fun i => (K i).1 = v)).card +
      (Finset.univ.filter (fun i => (K i).2 = v)).card = 3) ∧
    ∀ B : Finset PetersenEdge, B.card ≤ 2 →
      ∀ a b, Relation.ReflTransGen (fun u v => ∃ i ∉ B, Endpoints (K i) u v) a b
  ∀ (K : PetersenEdge → PetersenVertex × PetersenVertex) (x : PetersenEdge → ℕ),
    cubic K → 15 ≤ ∑ i,x i →
    ((∀ i, 0 < x i) ∧ (∀ i j, x i ≤ x j+1) ∧
      ∃ (v : Equiv.Perm PetersenVertex) (e : Equiv.Perm PetersenEdge),
        ∀ i, Endpoints (petersenEdge (e i)) (v (K i).1) (v (K i).2)) ∨
    ∃ y : PetersenEdge → ℕ, (∀ i, 0 < y i) ∧ (∀ i j, y i ≤ y j+1) ∧
      (∑ i,y i) = ∑ i,x i ∧ (∀ k ≤ 6, C K x k ≤ C petersenEdge y k) ∧
      ∃ k ≤ 6, C K x k < C petersenEdge y k

open Classical in
/-- Realize the weighted corridor counts on a connected physical network. -/
def H3 : Prop :=
  let C (K : PetersenEdge → PetersenVertex × PetersenVertex) (x : PetersenEdge → ℕ) (k : ℕ) :=
    ∑ S ∈ ((Finset.univ : Finset PetersenEdge).powersetCard k).filter
      (fun S => ∀ a b, Relation.ReflTransGen (fun u v => ∃ i ∉ S, Endpoints (K i) u v) a b),
      ∏ i ∈ S, x i
  ∀ (n : ℕ) (x : PetersenEdge → ℕ), (∀ e, 0 < x e) → (∑ e,x e) = n+5 →
    ∃ G : MultiGraph n (n+5), ConnectedWith G Finset.univ ∧
      ∀ p : ℝ, reliability G p = ∑ k ∈ Finset.range 7,
        (C petersenEdge x k : ℝ) * p^(n+5-k) * (1-p)^k

open Classical in
/-- Finite budgets: any graph outside the desired class is strictly dominated
in the partial order of connected-subset counts. -/
def H4 : Prop :=
  ∀ n, 1 ≤ n → n ≤ 9 → ∀ G : MultiGraph n (n+5), ConnectedWith G Finset.univ →
    let c (J : MultiGraph n (n+5)) (k : ℕ) :=
      ((Finset.univ : Finset (Fin (n+5))).powerset.filter (fun S => S.card = k ∧ ConnectedWith J S)).card
    BalancedWeakSubdivision G ∨ ∃ J : MultiGraph n (n+5), ConnectedWith J Finset.univ ∧
      (∀ k ≤ n+5, c G k ≤ c J k) ∧ ∃ k ≤ n+5, c G k < c J k

open Classical in
theorem reliability_by_count {n m : ℕ} (G : MultiGraph n m) (p : ℝ) :
    reliability G p = ∑ k ∈ Finset.range (m+1),
      (((Finset.univ : Finset (Fin m)).powerset.filter (fun S => S.card = k ∧ ConnectedWith G S)).card : ℝ) *
      (p^k * (1-p)^(m-k)) := by
  classical
  let A := (Finset.univ : Finset (Fin m)).powerset
  let w := fun k : ℕ => p^k * (1-p)^(m-k)
  have grouped (k : ℕ) : ((A.filter (fun S => S.card = k ∧ ConnectedWith G S)).card : ℝ) * w k =
      ∑ S ∈ A, if S.card = k ∧ ConnectedWith G S then w k else 0 := by
    rw [← Finset.sum_filter]
    simp [A, nsmul_eq_mul]
  change (∑ S ∈ A, if ConnectedWith G S then w S.card else 0) = _
  change _ = ∑ k ∈ Finset.range (m+1), ((A.filter (fun S => S.card = k ∧ ConnectedWith G S)).card : ℝ) * w k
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

theorem lift_positive {n m : ℕ} {G : MultiGraph n m} {x : PetersenEdge → ℕ}
    (hp : ∀ e, 0 < x e) (hb : ∀ i j, x i ≤ x j+1)
    (realized : ∃ (v : RawVertex x ≃ Fin n) (e : NewEdge x ≃ Fin m), ∀ i,
      Endpoints (G (e i)) (v (chainVertex x i.1 i.2.val)) (v (chainVertex x i.1 (i.2.val+1)))) :
    BalancedWeakSubdivision G := by
  obtain ⟨v,e,inc⟩ := realized
  refine ⟨x,v,e,hb,fun i hi => (Nat.ne_of_gt (hp i) hi).elim,v.surjective,?_,inc⟩
  intro a b
  constructor
  · exact fun h => Or.inl (v.injective h)
  · rintro (rfl|⟨a,b,rfl,rfl,path⟩)
    · rfl
    · have same : a = b := by
        induction path with
        | refl => rfl
        | tail _ step _ =>
          obtain ⟨i,hi,-⟩ := step
          exact (Nat.ne_of_gt (hp i) hi).elim
      rw [same]

theorem weighted_lt {r : ℕ} {a b : ℕ → ℕ} (w : ℕ → ℝ) (pos : ∀ i < r, 0 < w i)
    (le : ∀ i < r, a i ≤ b i) (lt : ∃ i < r, a i < b i) :
    (∑ i ∈ Finset.range r, (a i : ℝ)*w i) < ∑ i ∈ Finset.range r, (b i : ℝ)*w i := by
  apply Finset.sum_lt_sum
  · intro i hi
    have h := Finset.mem_range.mp hi
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le i h) (pos i h).le
  · obtain ⟨i,hi,h⟩ := lt
    exact ⟨i,Finset.mem_range.mpr hi,mul_lt_mul_of_pos_right (by exact_mod_cast h) (pos i hi)⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2407_20217.main := by
  intro reduceKernel optimize realize small n hn p hp hp' G connected optimal
  by_cases large : 10 ≤ n
  · obtain ⟨J,hj,better⟩ | ⟨K,x,kernel,total,spectrum,lift⟩ := reduceKernel n large G connected
    · exact ((not_lt_of_ge (optimal J hj)) (better p hp hp')).elim
    · obtain ⟨positive,bal,v,e,he⟩ | ⟨y,positive,_,size,le,⟨k,hk,lt⟩⟩ :=
        optimize K x kernel (by omega)
      · apply lift_positive (x := x ∘ e.symm) (fun i => positive (e.symm i))
          (fun i j => bal (e.symm i) (e.symm j))
        exact lift v e he positive
      · obtain ⟨J,hj,law⟩ := realize n y positive (size.trans total)
        have gt := weighted_lt (r := 7) (fun i => p^(n+5-i)*(1-p)^i)
          (fun i _ => by positivity) (fun i hi => le i (by omega)) ⟨k,by omega,lt⟩
        simp only [← mul_assoc] at gt
        rw [← spectrum p, ← law p] at gt
        exact ((not_lt_of_ge (optimal J hj)) gt).elim
  · obtain yes | ⟨J,hj,le,⟨k,hk,lt⟩⟩ := small n hn (by omega) G connected
    · exact yes
    · have gt := weighted_lt (r := n+5+1) (fun i => p^i*(1-p)^(n+5-i))
          (fun i _ => by positivity) (fun i hi => le i (by omega)) ⟨k,by omega,lt⟩
      rw [← reliability_by_count G p, ← reliability_by_count J p] at gt
      exact ((not_lt_of_ge (optimal J hj)) gt).elim

end OMA.R_arxiv_2407_20217_R1
