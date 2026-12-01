import Mathlib

namespace BipartiteGap
open SimpleGraph

variable {V : Type*}

/-- Adding a matching inside one color class cannot create any square. -/
theorem preserve {F M : SimpleGraph V} (col : V → Fin 2) (t : Fin 2)
    (proper : ∀ {u v}, F.Adj u v → col u ≠ col v)
    (side : ∀ {u v}, M.Adj u v → col u = t ∧ col v = t)
    (match' : ∀ {u v w}, M.Adj u v → M.Adj u w → v = w)
    (free : (cycleGraph 4).Free F) : (cycleGraph 4).Free (F ⊔ M) := by
  rintro ⟨f⟩
  apply free
  refine ⟨⟨⟨f,fun {i j} ij => ?_⟩,f.injective⟩⟩
  obtain old|mat := (sup_adj F M _ _).mp (f.toHom.map_rel ij)
  · exact old
  have route : ∀ a b : Fin 4, (cycleGraph 4).Adj a b → ∃ c d,
      (cycleGraph 4).Adj a c ∧ (cycleGraph 4).Adj c d ∧ (cycleGraph 4).Adj b d ∧
      c ≠ b ∧ d ≠ a := by decide
  obtain ⟨k,l,ik,kl,jl,kj,li⟩ := route i j ij
  have fk : F.Adj (f i) (f k) := ((sup_adj F M _ _).mp (f.toHom.map_rel ik)).resolve_right
    (fun h => kj (f.injective (match' h mat)))
  have fl : F.Adj (f j) (f l) := ((sup_adj F M _ _).mp (f.toHom.map_rel jl)).resolve_right
    (fun h => li (f.injective (match' h mat.symm)))
  obtain ⟨hi,hj⟩ := side mat
  change col (f i) = t at hi
  change col (f j) = t at hj
  have hk := proper fk
  have hl := proper fl
  obtain inner|inner := (sup_adj F M _ _).mp (f.toHom.map_rel kl)
  · have h := proper inner
    change col (f k) ≠ col (f l) at h
    omega
  · have h := (side inner).1
    change col (f k) = t at h
    omega

def matchGraph {m : ℕ} (L R : Fin m ↪ V) : SimpleGraph V :=
  fromEdgeSet (Set.range fun i => s(L i,R i))

theorem match_adj {m : ℕ} (L R : Fin m ↪ V) (apart : ∀ i j, L i ≠ R j) {a b : V} :
    (matchGraph L R).Adj a b ↔ ∃ i, (a = L i ∧ b = R i) ∨ (a = R i ∧ b = L i) := by
  rw [matchGraph,fromEdgeSet_adj]
  change ((∃ i, s(L i,R i) = s(a,b)) ∧ a ≠ b) ↔ _
  simp only [Sym2.eq_iff]
  constructor
  · rintro ⟨⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩,_⟩ <;> exact ⟨i,by simp⟩
  · rintro ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> exact ⟨⟨i,by simp⟩,by grind⟩

theorem match_unique {m : ℕ} (L R : Fin m ↪ V) (apart : ∀ i j, L i ≠ R j) {a b c : V}
    (hb : (matchGraph L R).Adj a b) (hc : (matchGraph L R).Adj a c) : b = c := by
  obtain ⟨i,hi⟩ := (match_adj L R apart).mp hb
  obtain ⟨j,hj⟩ := (match_adj L R apart).mp hc
  rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hj with ⟨h,rfl⟩|⟨h,rfl⟩
  · exact congrArg R (L.injective h)
  · exact (apart _ _ h).elim
  · exact (apart _ _ h.symm).elim
  · exact congrArg L (R.injective h)

theorem match_card [Fintype V] {m : ℕ} (L R : Fin m ↪ V) (apart : ∀ i j, L i ≠ R j) :
    (matchGraph L R).edgeSet.ncard = m := by
  classical
  let e (i : Fin m) : Sym2 V := s(L i,R i)
  have inj : Function.Injective e := by
    intro i j h
    rcases Sym2.eq_iff.mp h with h|h
    · exact L.injective h.1
    · exact (apart _ _ h.1).elim
  have range : (matchGraph L R).edgeSet = Set.range e := by
    ext ⟨⟨a,b⟩⟩
    change (matchGraph L R).Adj a b ↔ ∃ i, s(L i,R i) = s(a,b)
    rw [match_adj L R apart]
    simp only [Sym2.eq_iff]
    grind
  rw [range,Set.ncard_range_of_injective inj]
  simp

/-- In a two-coloring, the larger class contains at least this many disjoint pairs. -/
theorem same_color_pairs {n : ℕ} (col : Fin n → Fin 2) :
    ∃ (t : Fin 2) (L R : Fin ((n+1)/4) ↪ Fin n),
      (∀ i j, L i ≠ R j) ∧ (∀ i, col (L i) = t) ∧ (∀ i, col (R i) = t) := by
  classical
  let m := (n+1)/4
  have total : Fintype.card {x // col x = 0} + Fintype.card {x // col x = 1} = n := by
    simpa only [Fintype.card_sigma,Fin.sum_univ_two,Fintype.card_fin] using
      Fintype.card_congr (Equiv.sigmaFiberEquiv col)
  have large : ∃ t : Fin 2, 2*m ≤ Fintype.card {x // col x = t} := by
    by_cases h : 2*m ≤ Fintype.card {x // col x = 0}
    · exact ⟨0,h⟩
    · refine ⟨1,?_⟩; dsimp [m] at *; omega
  obtain ⟨t,ht⟩ := large
  let s := {x // col x = t}
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  let l : Fin m ↪ Fin (Fintype.card s) :=
    ⟨fun i => ⟨i.val,by change _ < Fintype.card {x // col x = t}; omega⟩,
      fun i j h => Fin.ext (congrArg (fun k : Fin (Fintype.card s) => k.val) h)⟩
  let r : Fin m ↪ Fin (Fintype.card s) :=
    ⟨fun i => ⟨m+i.val,by change _ < Fintype.card {x // col x = t}; omega⟩,
      fun i j h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  let lift : Fin (Fintype.card s) ↪ Fin n :=
    e.toEmbedding.trans (Function.Embedding.subtype (fun x => col x = t))
  refine ⟨t,l.trans lift,r.trans lift,?_,fun i => (e (l i)).2,fun i => (e (r i)).2⟩
  intro i j eq
  have h := congrArg Fin.val (lift.injective eq)
  change i.val = m+j.val at h
  omega

/-- Every bipartite graph leaves room for a matching after removing its
four-cycles. The extremal number here is that for unrestricted graphs. -/
theorem bipartite_gap {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (bi : G.Colorable 2) :
    G.edgeFinset.card + (n+1)/4 ≤ extremalNumber n (cycleGraph 4) + G.copyCount (cycleGraph 4) := by
  classical
  obtain ⟨col⟩ := bi
  obtain ⟨t,L,R,apart,hL,hR⟩ := same_color_pairs col
  let M := matchGraph L R
  let F := G.killCopies (cycleGraph 4)
  have sub : F ≤ G := killCopies_le_left
  have not_empty : cycleGraph 4 ≠ ⊥ := by
    intro h
    have e : (cycleGraph 4).Adj 0 1 := by decide
    rw [h] at e; exact e
  have free : (cycleGraph 4).Free F := free_killCopies not_empty
  have side {u v} (h : M.Adj u v) : col u = t ∧ col v = t := by
    obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := (match_adj L R apart).mp h
    · exact ⟨hL i,hR i⟩
    · exact ⟨hR i,hL i⟩
  have proper {u v} (h : F.Adj u v) := col.valid (sub h)
  have extended := preserve (F := F) (M := M) col t (fun h => proper h)
    (fun h => side h) (fun h k => match_unique L R apart h k) free
  have disjoint : Disjoint F.edgeSet M.edgeSet := by
    apply Set.disjoint_left.mpr
    intro e ef em
    induction e using Sym2.inductionOn with | hf a b
    have f : F.Adj a b := ef
    have m : M.Adj a b := em
    exact proper f ((side m).1.trans (side m).2.symm)
  have upper := card_edgeFinset_le_extremalNumber extended
  have low : G.edgeFinset.card ≤ F.edgeFinset.card + G.copyCount (cycleGraph 4) :=
    le_card_edgeFinset_killCopies_add_copyCount
  have edges (S : SimpleGraph (Fin n)) [Fintype S.edgeSet] :
      S.edgeSet.ncard = S.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  rw [← edges,Fintype.card_fin,edgeSet_sup,Set.ncard_union_eq disjoint] at upper
  rw [← edges,← edges] at low
  rw [← edges]
  have count : M.edgeSet.ncard = (n+1)/4 := match_card L R apart
  omega

end BipartiteGap
