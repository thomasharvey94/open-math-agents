import OMAStatements.S_mo_262958
import Mathlib.Tactic

namespace DestinationAggregation
open OMA.S_mo_262958
variable {m n g : ℕ}

private theorem sum_mass (q : Vec n) (p : Assignment m n) (z : Vec m) :
    ∑ i, mass q p i*z i = ∑ j, q j*(∑ i, p j i*z i) := by
  simp only [mass, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

private theorem gain (q : Vec n) (p c : Assignment m n) :
    coarse q c (mass q p) - full q c p =
      ∑ j, q j*(∑ i, p j i*(meanCost q c i-c j i)) := by
  rw [coarse, sum_mass]
  simp only [full, mul_sub, Finset.sum_sub_distrib]

private theorem probability_mass (q : Vec n) (hq : law q)
    (p : Assignment m n) (hp : ∀ j, law (p j)) : law (mass q p) := by
  constructor
  · exact fun i => Finset.sum_nonneg fun j _ => mul_nonneg (hq.1 j) ((hp j).1 i)
  · have h := sum_mass q p (fun _ => 1)
    simpa [fun j => (hp j).2, hq.2] using h

private theorem lift_eq (q : Vec n) (hq : law q) (c : Assignment m n) (u : Vec m) :
    full q c (fun _ => u) = coarse q c u ∧ mass q (fun _ => u) = u := by
  constructor
  · simp only [full, coarse, meanCost, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  · funext i
    simp [mass, ← Finset.sum_mul, hq.2]

private theorem expect_le {q : Vec n} (hq : law q) (v : Vec n) (z : ℝ)
    (h : ∀ j, v j ≤ z) : ∑ j, q j*v j ≤ z := by
  calc
    _ ≤ ∑ j, q j*z := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hq.1 j)
    _ = z := by rw [← Finset.sum_mul, hq.2, one_mul]

private theorem dual_block {q : Vec n} (hq : law q) (c p : Assignment m n)
    (hp : ∀ j, law (p j)) (a : Vec m) (v : Vec n) (h : ∀ j i, a i+v j ≤ c j i) :
    (∑ i, mass q p i*a i) + (∑ j, q j*v j) ≤ full q c p := by
  rw [sum_mass, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hq.1 j)
  calc
    _ = ∑ i, p j i * (a i + v j) := by
      simp [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hp j).2]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h j i) ((hp j).1 i)

private theorem sum_supply (w : Vec g) (q : Fin g → Vec n) (p : Fin g → Assignment m n)
    (a : Vec m) : ∑ i, supply w q p i*a i =
      total w (fun b => ∑ i, mass (q b) (p b) i*a i) := by
  simp only [supply, total, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

private theorem bound_gain (w : Vec g) (q : Fin g → Vec n) (c p : Fin g → Assignment m n)
    (hw : ∀ b, 0 ≤ w b) (hq : ∀ b, law (q b)) (hp : ∀ b j, law (p b j))
    (e : Fin g → Vec n) (he : ∀ b j i, meanCost (q b) (c b) i - c b j i ≤ e b j) :
    total w (fun b => coarse (q b) (c b) (mass (q b) (p b))) - planCost w q c p ≤
      total w (fun b => ∑ j, q b j*e b j) := by
  simp only [total, planCost, ← Finset.sum_sub_distrib, ← mul_sub, gain]
  apply Finset.sum_le_sum; intro b _
  apply mul_le_mul_of_nonneg_left _ (hw b)
  apply Finset.sum_le_sum; intro j _
  apply mul_le_mul_of_nonneg_left _ ((hq b).1 j)
  exact expect_le (hp b j) _ _ (he b j)

end DestinationAggregation

open OMA.S_mo_262958 DestinationAggregation

theorem OMA.solution : type_of% @OMA.S_mo_262958.main := by
  intro m n g w q c p hw hq hp
  refine ⟨fun b => probability_mass (q b) (hq b) (p b) (hp b),
    fun b u => lift_eq (q b) (hq b) (c b) u, bound_gain w q c p hw hq hp, ?_, ?_, ?_, ?_⟩
  · intro a v hv
    rw [sum_supply]
    simp only [total, planCost, ← Finset.sum_add_distrib, ← mul_add]
    apply Finset.sum_le_sum; intro b _
    exact mul_le_mul_of_nonneg_left (dual_block (hq b) (c b) (p b) (hp b) a (v b) (hv b)) (hw b)
  · intro e pick he
    dsimp only
    simp only [planCost, total, ← Finset.sum_sub_distrib, ← mul_sub, gain]
    simp [ite_mul, he]
  · intro a u v hu hv hcommon hcert r hr hsource
    have reduced (b : Fin g) : u b ≤ ∑ j, q b j*v b j := by
      obtain ⟨i, hi⟩ := hcommon b
      have hi' := hu b i
      simp only [meanCost, hi, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hq b).2,
        one_mul] at hi'
      exact (add_le_add_iff_left _).mp hi'
    rw [hcert, ← hsource, sum_supply]
    simp only [total, planCost, ← Finset.sum_add_distrib, ← mul_add]
    apply Finset.sum_le_sum; intro b _
    apply mul_le_mul_of_nonneg_left _ (hw b)
    exact (add_le_add_right (reduced b) _).trans
      (dual_block (hq b) (c b) (r b) (hr b) a (v b) (hv b))
  · intro H hH
    apply bound_gain w q c p hw hq hp
    intro b j i
    calc
      _ = ∑ k, q b k*(c b k i-c b j i) := by
        simp [meanCost, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hq b).2]
      _ ≤ _ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hH b j k i) ((hq b).1 k)
