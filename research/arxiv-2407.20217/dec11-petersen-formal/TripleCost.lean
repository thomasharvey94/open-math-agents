import TripleTotal

namespace OMA.S_arxiv_2407_20217.Triples
open Finset Balance
variable {E V : Type}

def band (r : ℤ) : ℕ := if r < 5 then 0 else if r < 10 then 1 else 2

def slope (q : ℤ) (j : ℕ) := if j=0 then q^2 else if j=1 then q*(q+1) else (q+1)^2
def base (q : ℤ) (j : ℕ) := if j=0 then q^3 else if j=1 then q^3-q else q^3-3*q-2

def loss (q r : ℤ) := 10*base q (band r) + slope q (band r)*(2*r)

def tight (j : ℕ) (q : ℤ) (A : Finset E) (x : E → ℤ) :=
  let load := (∑ i ∈ A, x i) - 3*q
  load = j ∨ load = (j : ℤ)+1

theorem local_bound (A : Finset E) (x : E → ℤ) (q : ℤ) (j : ℕ)
    (hq : 0 < q) (hj : j ≤ 2) (tri : A.card = 3) (bal : BalancedAt A q x) :
    let cost := base q j + slope q j * ((∑ i ∈ A, x i) - 3*q)
    cost ≤ ∏ i ∈ A, x i ∧ (cost = ∏ i ∈ A, x i ↔ tight j q A x) := by
  classical
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  have two : (A.erase a).card = 2 := by rw [card_erase_of_mem ha,tri]
  obtain ⟨b,c,bc,eq⟩ := card_eq_two.mp two
  have ab : a ≠ b := by intro e; exact notMem_erase a A (by rw [eq,e]; simp)
  have ac : a ≠ c := by intro e; exact notMem_erase a A (by rw [eq,e]; simp)
  have abc : A = {a,b,c} := by rw [← eq,insert_erase ha]
  rw [abc] at bal ⊢
  have step (u v w : ℤ) (hu : u=q ∨ u=q+1) (hv : v=q ∨ v=q+1) (hw : w=q ∨ w=q+1) :
      let price := base q j + slope q j * (u+(v+w)-3*q)
      price ≤ u*(v*w) ∧ (price = u*(v*w) ↔
        u+(v+w)-3*q = j ∨ u+(v+w)-3*q = (j:ℤ)+1) := by
    interval_cases j <;> rcases hu with hu|hu <;> rcases hv with h|h <;>
      rcases hw with z|z <;> simp only [base,slope,hu,h,z] <;> norm_num <;> constructor <;>
      first | (solve | ring_nf; omega) | (solve | ring_nf; simp)
  specialize step (x a) (x b) (x c) (bal a (by simp)) (bal b (by simp)) (bal c (by simp))
  simpa [tight,ab,ac,bc] using step

theorem star_bound [Fintype E] [DecidableEq E] (vertices : Finset V) (stars : V → Finset E) (x : E → ℤ)
    (q r : ℤ) (hq : 0 < q) (bal : BalancedAt univ q x) (sx : (∑ i, x i) = 15*q+r)
    (size : vertices.card = 10) (tri : ∀ v ∈ vertices, (stars v).card = 3)
    (twice : ∀ i, ∑ v ∈ vertices, (if i ∈ stars v then (1:ℤ) else 0) = 2) :
    loss q r ≤ ∑ v ∈ vertices, ∏ i ∈ stars v, x i ∧
    ((∀ v ∈ vertices, tight (band r) q (stars v) x) →
        loss q r = ∑ v ∈ vertices, ∏ i ∈ stars v, x i) := by
  classical
  have incidences : (∑ v ∈ vertices, ∑ i ∈ stars v, x i) = 2*(15*q+r) := by
    calc
      _ = ∑ v ∈ vertices, ∑ i, (if i ∈ stars v then (1:ℤ) else 0)*x i := by
        simp [ite_mul]
      _ = ∑ i, 2*x i := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [← sum_mul,twice]
      _ = _ := by rw [← mul_sum,sx]
  have hj : band r ≤ 2 := by unfold band; split_ifs <;> decide
  have sum : loss q r = ∑ v ∈ vertices, (base q (band r) +
      slope q (band r)*((∑ i ∈ stars v, x i)-3*q)) := by
    rw [sum_add_distrib,← mul_sum,sum_sub_distrib,incidences,sum_const,sum_const,size]
    simp only [loss,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  rw [sum]
  have pointwise (v) (hv : v ∈ vertices) :=
    local_bound (stars v) x q (band r) hq hj (tri v hv) (fun i _ => bal i (mem_univ _))
  exact ⟨sum_le_sum (fun v hv => (pointwise v hv).1),fun yes =>
    sum_congr rfl (fun v hv => (pointwise v hv).2.mpr (yes v hv))⟩

end OMA.S_arxiv_2407_20217.Triples

#print axioms OMA.S_arxiv_2407_20217.Triples.star_bound
