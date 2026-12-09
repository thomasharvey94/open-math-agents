import Ritz

open OMA.S_mo_163537
open scoped RealInnerProductSpace

namespace RitzUpdate

/-- The same small subspace works for both endpoint completions. -/
def active {n : ℕ} (P C D : Op n) : Submodule ℝ (Space n) :=
  let Q := LinearMap.range ((1 : Op n) - P)
  (Q ⊔ Q.map (P*C)) ⊔ LinearMap.range D

theorem active_dimension {n : ℕ} (P C D : Op n) :
    Module.finrank ℝ (active P C D) ≤
      2*Module.finrank ℝ (LinearMap.range ((1 : Op n)-P)) + Module.finrank ℝ (LinearMap.range D) := by
  let Q := LinearMap.range ((1 : Op n)-P)
  have h1 := Submodule.finrank_add_le_finrank_add_finrank (Q ⊔ Q.map (P*C)) (LinearMap.range D)
  have h2 := Submodule.finrank_add_le_finrank_add_finrank Q (Q.map (P*C))
  have h3 := Submodule.finrank_map_le (P*C) Q
  change Module.finrank ℝ (((Q ⊔ Q.map (P*C)) ⊔ LinearMap.range D) : Submodule ℝ (Space n)) ≤
    2*Module.finrank ℝ Q + _
  omega

theorem range_endpoint {n : ℕ} (P C D : Op n) (h : P*C*P=0) (t : ℝ) :
    LinearMap.range (C+t • P+D-t • (1 : Op n)) ≤ active P C D := by
  let Q := (1 : Op n)-P
  have decomp : C+t • P+D-t • (1 : Op n) = Q*(C-t • 1) + P*C*Q + D := by
    simp only [Q, sub_mul, mul_sub, one_mul, mul_one, mul_smul_comm, smul_sub, h, sub_zero]
    abel
  rw [decomp]
  rintro _ ⟨x,rfl⟩
  apply Submodule.add_mem
  · apply Submodule.add_mem
    · exact (le_sup_left.trans le_sup_left : LinearMap.range Q ≤ active P C D)
        ⟨(C-t • 1) x,rfl⟩
    · exact (le_sup_right.trans le_sup_left :
          (LinearMap.range Q).map (P*C) ≤ active P C D) ⟨Q x,⟨x,rfl⟩,rfl⟩
  · exact (le_sup_right : LinearMap.range D ≤ active P C D) ⟨x,rfl⟩

theorem scalar_on_orthogonal {n : ℕ} (P C D : Op n) (h : P*C*P=0) (t : ℝ)
    (hs : (C+t • P+D).IsSymmetric) (x : Space n) (hx : x ∈ (active P C D)ᗮ) :
    (C+t • P+D) x = t • x := by
  let K := C+t • P+D-t • (1 : Op n)
  have hK : K.IsSymmetric := hs.sub (LinearMap.IsSymmetric.smul (by simp) LinearMap.IsSymmetric.one)
  have hk (y : Space n) := range_endpoint P C D h t (show K y ∈ LinearMap.range K from ⟨y,rfl⟩)
  have hz : inner ℝ (K x) (K x) = 0 := by
    rw [hK]; exact (real_inner_comm _ _).trans (hx _ (hk (K x)))
  have : K x = 0 := inner_self_eq_zero.mp hz
  exact sub_eq_zero.mp this

/-- Starting exclusively in an invariant retained space on which the update
vanishes reproduces every old Krylov power, even if larger eigenvalues appear
in a different direction. -/
theorem stale_krylov {n : ℕ} (A D : Op n) (S : Submodule ℝ (Space n))
    (hA : ∀ x ∈ S, A x ∈ S) (hD : ∀ x ∈ S, D x = 0)
    (x : Space n) (hx : x ∈ S) (k : ℕ) :
    (A^k) x ∈ S ∧ ((A+D)^k) x = (A^k) x := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ',pow_succ']
    change A ((A^k) x) ∈ S ∧ A (((A+D)^k) x) + D (((A+D)^k) x) = A ((A^k) x)
    exact ⟨hA _ ih.1, by rw [ih.2,hD _ ih.1,add_zero]⟩

end RitzUpdate

#print axioms RitzUpdate.active_dimension
#print axioms RitzUpdate.scalar_on_orthogonal
#print axioms RitzUpdate.stale_krylov
