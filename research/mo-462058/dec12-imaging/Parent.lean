import Lattice
namespace OMA.R_mo_462058_R1
open OMA.S_mo_462058 (Vertex neighbors walkSums)
def H2 : Prop :=
  ∀ r : ℕ, ∃ N : ℕ, ∀ f g : Vertex → Bool,
    (∃ u : Vertex, u.1 + u.2 ≤ r ∧ (g u).toNat < (f u).toNat) →
    (∃ v : Vertex, v.1 + v.2 ≤ r ∧ (f v).toNat < (g v).toNat) →
    (∃ w : Vertex, w.1 + w.2 ≤ r ∧ f w ≠ g (w.2, w.1)) →
    ∃ n ≤ N, walkSums f (2 * n) (0, 0) ≠ walkSums g (2 * n) (0, 0)


end OMA.R_mo_462058_R1
