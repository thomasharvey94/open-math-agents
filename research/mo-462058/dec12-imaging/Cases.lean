import Parent

namespace OMA.R_mo_462058_R1_H2_R1
open OMA.S_mo_462058 (Vertex neighbors walkSums)

/-- Fold across the diagonal. Ordered folded profiles are determined by
the first moments, even if neither input is pointwise below the other. -/
def H1 : Prop :=
  ∀ f g : Vertex → Bool,
    (∀ v, (f v).toNat + (f v.swap).toNat ≤ (g v).toNat + (g v.swap).toNat) →
    (∀ n, ((walkSums f (2*n) (0,0)).map (fun x : ℕ => (x : ℤ))).sum =
          ((walkSums g (2*n) (0,0)).map (fun x : ℕ => (x : ℤ))).sum) →
    ∀ v, (f v).toNat + (f v.swap).toNat = (g v).toNat + (g v.swap).toNat

/-- For a common folded profile, if f places every unpaired one above the
diagonal, the second moments alone synchronize all orientations in a ball. -/
def H2 : Prop :=
  ∀ f g : Vertex → Bool,
    (∀ v, (f v).toNat + (f v.swap).toNat = (g v).toNat + (g v.swap).toNat) →
    (∀ v : Vertex, v.2 < v.1 → (f v.swap).toNat ≤ (f v).toNat) →
    ∀ r : ℕ, (∀ n ≤ r + (r-1)/2,
      ((walkSums f (2*n) (0,0)).map (fun x : ℕ => (x : ℤ)^2)).sum =
      ((walkSums g (2*n) (0,0)).map (fun x : ℕ => (x : ℤ)^2)).sum) →
      (∀ v : Vertex, v.1 + v.2 ≤ r → f v = g v) ∨
      (∀ v : Vertex, v.1 + v.2 ≤ r → f v = g v.swap)

/-- Open case of incomparable folded profiles. Only a separating length
for this pair is needed, without any uniform bound. -/
def H3 : Prop :=
  ∀ f g : Vertex → Bool,
    (∃ u, (f u).toNat + (f u.swap).toNat < (g u).toNat + (g u.swap).toNat) →
    (∃ v, (g v).toNat + (g v.swap).toNat < (f v).toNat + (f v.swap).toNat) →
    ∃ n, walkSums f (2*n) (0,0) ≠ walkSums g (2*n) (0,0)

/-- Open orientation case. The images agree at two unpaired orbits of
opposite signs and disagree at a third orbit. -/
def H4 : Prop :=
  ∀ f g : Vertex → Bool,
    (∀ v, (f v).toNat + (f v.swap).toNat = (g v).toNat + (g v.swap).toNat) →
    (∃ u : Vertex, u.2 < u.1 ∧ f u = true ∧ f u.swap = false ∧ g u = true) →
    (∃ v : Vertex, v.2 < v.1 ∧ f v = false ∧ f v.swap = true ∧ g v = false) →
    (∃ w : Vertex, f w ≠ g w) →
    ∃ n, walkSums f (2*n) (0,0) ≠ walkSums g (2*n) (0,0)

theorem reflect (f : Vertex → Bool) (m : ℕ) (v : Vertex) :
    walkSums (fun w => f w.swap) m v = walkSums f m v.swap := by
  induction m generalizing v with
  | zero =>
    obtain ⟨x,y⟩ := v
    simp [walkSums,and_comm]
  | succ m ih =>
    rw [walkSums,walkSums]
    congr 1
    have eq : (↑(neighbors v.swap) : Multiset Vertex) =
        (↑(neighbors v) : Multiset Vertex).map Prod.swap := by
      obtain ⟨x,y⟩ := v
      by_cases hx : x=0 <;> by_cases hy : y=0 <;> simp [neighbors,hx,hy]
      · exact .swap _ _ _
      · exact .swap _ _ _
      · exact .swap _ _ _
      · exact (List.Perm.swap _ _ _).trans (.cons _ (.cons _ (.swap _ _ _)))
    rw [eq,Multiset.bind_map]
    exact Multiset.bind_congr (fun w _ => ih w)

private theorem profiles (ordered : H1) (cross : H3) (f g : Vertex → Bool)
    (obs : ∀ n, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0)) :
    ∀ v, (f v).toNat + (f v.swap).toNat = (g v).toNat + (g v.swap).toNat := by
  by_cases fg : ∀ v, (f v).toNat + (f v.swap).toNat ≤ (g v).toNat + (g v.swap).toNat
  · exact ordered f g fg (fun n => by rw [obs n])
  by_cases gf : ∀ v, (g v).toNat + (g v.swap).toNat ≤ (f v).toNat + (f v.swap).toNat
  · exact fun v => (ordered g f gf (fun n => by rw [obs n]) v).symm
  push Not at fg gf
  obtain ⟨n,ne⟩ := cross f g gf fg
  exact (ne (obs n)).elim

private theorem negative_site (sorted : H2) (f g : Vertex → Bool)
    (same : ∀ v, (f v).toNat + (f v.swap).toNat = (g v).toNat + (g v.swap).toNat)
    (obs : ∀ n, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0))
    (ne : f ≠ g) (nf : f ≠ fun v => g v.swap) :
    ∃ v : Vertex, v.2 < v.1 ∧ f v = false ∧ f v.swap = true := by
  by_contra no
  have order (v : Vertex) (top : v.2 < v.1) : (f v.swap).toNat ≤ (f v).toNat := by
    cases a : f v <;> cases b : f v.swap <;> first | decide | exact (no ⟨v,top,a,b⟩).elim
  obtain ⟨u,hu⟩ := Function.ne_iff.mp ne
  obtain ⟨w,hw⟩ := Function.ne_iff.mp nf
  rcases sorted f g same order (u.1+u.2+(w.1+w.2)) (fun n _ => by rw [obs n]) with a|b
  · exact hu (a u (by omega))
  · exact hw (b w (by omega))

private theorem positive_site (sorted : H2) (f g : Vertex → Bool)
    (same : ∀ v, (f v).toNat + (f v.swap).toNat = (g v).toNat + (g v.swap).toNat)
    (obs : ∀ n, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0))
    (ne : f ≠ g) (nf : f ≠ fun v => g v.swap) :
    ∃ v : Vertex, v.2 < v.1 ∧ f v = true ∧ f v.swap = false := by
  obtain ⟨u,top,a,b⟩ := negative_site sorted (fun v => f v.swap) g
    (fun v => (Nat.add_comm _ _).trans (same v))
    (fun n => (reflect f _ (0,0)).trans (obs n))
    (fun eq => nf (funext fun v => congrFun eq v.swap))
    (fun eq => ne (funext fun v => congrFun eq v.swap))
  exact ⟨u,top,b,a⟩

end OMA.R_mo_462058_R1_H2_R1
