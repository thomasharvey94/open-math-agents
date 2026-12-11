import TriangleRelabel

namespace OMA.S_arxiv_2407_20217.FourSites

/-- The six undirected non-loop pairs in lexicographic order; label 6 gathers loops. -/
def kind (x : Fin 4 × Fin 4) : Fin 7 :=
  (![![6,0,1,2],![0,6,3,4],![1,3,6,5],![2,4,5,6]] : Fin 4 → Fin 4 → Fin 7) x.1 x.2

def pair : Fin 6 → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def mult {m} (G : MultiGraph 4 m) (e : Fin 7) : ℕ :=
  (Finset.univ.filter fun i => kind (G i) = e).card

def doubleMask : Fin 12 → ℕ := ![13,14,19,22,26,28,35,37,41,44,49,50]

def pathPattern (c : Fin 7 → ℕ) : Prop :=
  c 6 = 0 ∧ ∃ j : Fin 12, ∀ e : Fin 6,
    c e.castSucc = 1 + if (doubleMask j).testBit e.val then 1 else 0

def refCount (a b : Fin 4) : ℕ :=
  if a=b then 0 else if a.val+1=b.val ∨ b.val+1=a.val then 2 else 1

def shape (G : MultiGraph 4 9) : Prop :=
  ∃ u : Equiv.Perm (Fin 4), ∀ a b, MultiGraphRelabel.endpointCount G a b = refCount (u a) (u b)

end OMA.S_arxiv_2407_20217.FourSites
