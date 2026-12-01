import Mathlib

/-!
# Uniform powers on an affinoid test object

The proof isolates the canonical-reduction and maximum-modulus input to
David Loeffler's rigid bidisc question (MathOverflow 338466, CC BY-SA 4.0).
Will Sawin suggested affinoid inequalities indexed by powers. The accompanying
note applies this result to the usual strict affinoid reduction.
-/

namespace RigidBidisc
variable {R B Y : Type*} [CommRing R] [CommRing B] [IsJacobsonRing B]

/-- R models the power-bounded functions, B their canonical reduction. -/
structure TestObject (R B Y : Type*) [CommRing R] [CommRing B] where
  red : R →+* B
  onto : Function.Surjective red
  value : Y → R → ℝ
  nonneg : ∀ y a, 0 ≤ value y a
  bounded : ∀ y a, value y a ≤ 1
  mul : ∀ y a b, value y (a*b) = value y a * value y b
  power : ∀ y a (n : ℕ), value y (a^n) = value y a ^ n
  add : ∀ y a b, value y (a+b) ≤ max (value y a) (value y b)
  liftClosed : ∀ M : Ideal B, M.IsMaximal → ∃ y : Y, ∀ a, red a ∈ M ↔ value y a < 1
  small : ∀ a, red a = 0 → ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ y, value y a ≤ r

theorem uniformPower (D : TestObject R B Y) (f g : R) (u : ℝ) (hu : 0<u)
    (image : ∀ y, D.value y g < 1 → D.value y f < 1) :
    ∃ N : ℕ, 0 < N ∧ ∀ y, D.value y f ^ N ≤ max (D.value y g) u := by
  let I := Ideal.span ({D.red g} : Set B)
  have rad : D.red f ∈ I.radical := by
    rw [Ideal.radical_eq_jacobson,Ideal.jacobson,Ideal.mem_sInf]
    intro M hM
    obtain ⟨y,hy⟩ := D.liftClosed M hM.2
    apply (hy f).2
    exact image y ((hy g).1 (hM.1 (Ideal.subset_span (Set.mem_singleton _))))
  obtain ⟨n,hn⟩ := rad
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hn
  obtain ⟨h,rfl⟩ := D.onto b
  let t := f^(n+1) - g*(h*f)
  have zero : D.red t = 0 := by
    simp only [t,map_sub,map_pow,map_mul,sub_eq_zero,pow_succ]
    rw [hb]
    ring
  obtain ⟨r,hr,hr1,small⟩ := D.small t zero
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one hu hr1
  refine ⟨(n+1)*(m+1),by positivity,?_⟩
  intro y
  have v : D.value y f ^ (n+1) ≤ max (D.value y g) r := by
    rw [← D.power]
    have decomp : f^(n+1) = g*(h*f)+t := by dsimp [t]; ring
    rw [decomp]
    exact (D.add y _ _).trans (max_le_max
      (by rw [D.mul]; exact mul_le_of_le_one_right (D.nonneg _ _) (D.bounded _ _))
      (small y))
  rw [pow_mul]
  have pw := pow_le_pow_left₀ (pow_nonneg (D.nonneg y f) _) v (m+1)
  apply pw.trans
  rcases le_total (D.value y g) r with hg|hg
  · rw [max_eq_right hg,pow_succ]
    calc
      r^m*r ≤ r^m := mul_le_of_le_one_right (pow_nonneg hr _) hr1.le
      _ ≤ _ := hm.le.trans (le_max_right _ _)
  · rw [max_eq_left hg]
    rw [pow_succ]
    exact (mul_le_of_le_one_left (D.nonneg _ _) (pow_le_one₀ (D.nonneg _ _) (D.bounded _ _))).trans (le_max_left _ _)

end RigidBidisc
#print axioms RigidBidisc.uniformPower

