import FourTypes

namespace OMA.S_arxiv_2407_20217.FourSites

def profile : Fin 10 → ℕ := ![0,0,0,51,113,124,84,36,9,1]

/-- Inclusion–exclusion with the seven explicit two-block partitions and the six
single-edge three-block partitions, evaluated on lexicographic pair counts. -/
def score (a b c d e f l k : ℕ) : ℕ :=
  let C (n : ℕ) := (l+n).choose k
  ((9 : ℕ).choose k + 2*(C a+C b+C c+C d+C e+C f)) -
    (C (d+e+f) + C (b+c+f) + C (a+c+e) + C (a+b+d) +
      C (a+f) + C (b+e) + C (c+d) + 6*l.choose k)

def outcome (a b c d e f l : ℕ) : Prop :=
  (∀ k : Fin 10, score a b c d e f l k ≤ profile k) ∧
    (51 ≤ score a b c d e f l 3 → pathPattern ![a,b,c,d,e,f,l])

private instance (a b c d e f l : ℕ) : Decidable (outcome a b c d e f l) := by
  unfold outcome pathPattern
  infer_instance

private def branch (a : Fin 10) : Prop :=
  ∀ b : Fin (10-a.val), ∀ c : Fin (10-a.val-b.val),
  ∀ d : Fin (10-a.val-b.val-c.val), ∀ e : Fin (10-a.val-b.val-c.val-d.val),
  ∀ f : Fin (10-a.val-b.val-c.val-d.val-e.val),
    outcome a b c d e f (9-a.val-b.val-c.val-d.val-e.val-f.val)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem finite_search (a : Fin 10) : branch a := by
  fin_cases a <;> unfold branch <;> decide

theorem finite_comparison (a b c d e f l : ℕ)
    (sum : a+b+c+d+e+f+l=9) : outcome a b c d e f l := by
  have search := finite_search ⟨a,by omega⟩
    ⟨b,by dsimp; omega⟩ ⟨c,by dsimp; omega⟩ ⟨d,by dsimp; omega⟩
    ⟨e,by dsimp; omega⟩ ⟨f,by dsimp; omega⟩
  change outcome a b c d e f (9-a-b-c-d-e-f) at search
  rwa [show 9-a-b-c-d-e-f=l by omega] at search

end OMA.S_arxiv_2407_20217.FourSites

#print axioms OMA.S_arxiv_2407_20217.FourSites.finite_comparison
