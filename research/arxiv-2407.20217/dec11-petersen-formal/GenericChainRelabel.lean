import GenericWeakReliability

namespace OMA.S_arxiv_2407_20217.GeneralChains

private def direction {n : ℕ} (back : Bool) : Equiv.Perm (Fin n) :=
  if back then Fin.revPerm else Equiv.refl _

private def oldRaw (x : PetersenEdge → ℕ) (a : Equiv.Perm PetersenVertex)
    (b : Equiv.Perm PetersenEdge) (back : PetersenEdge → Bool) :
    RawVertex (x ∘ b.symm) ≃ RawVertex x :=
  Equiv.sumCongr a.symm (Equiv.sigmaCongr b.symm (fun j => direction (back j)))

private def oldLink (x : PetersenEdge → ℕ) (b : Equiv.Perm PetersenEdge)
    (back : PetersenEdge → Bool) : NewEdge (x ∘ b.symm) ≃ NewEdge x :=
  Equiv.sigmaCongr b.symm (fun j => direction (back j))

private theorem position_forward (K : Kernel) (x : PetersenEdge → ℕ)
    (a : Equiv.Perm PetersenVertex) (b : Equiv.Perm PetersenEdge)
    (back : PetersenEdge → Bool) (j : PetersenEdge) (h : back j = false)
    (inc : petersenEdge j = (a (K (b.symm j)).1, a (K (b.symm j)).2)) (i : ℕ) :
    oldRaw x a b back (chainVertex (x ∘ b.symm) j i) = position K x (b.symm j) i := by
  unfold chainVertex position
  simp only [Function.comp_apply]
  split
  · simp [oldRaw,inc]
  · split
    · simp [oldRaw,Equiv.sigmaCongr,direction,h]
    · simp [oldRaw,inc]

private theorem position_reverse (K : Kernel) (x : PetersenEdge → ℕ)
    (a : Equiv.Perm PetersenVertex) (b : Equiv.Perm PetersenEdge)
    (back : PetersenEdge → Bool) (j : PetersenEdge) (h : back j = true)
    (inc : petersenEdge j = (a (K (b.symm j)).2, a (K (b.symm j)).1))
    (i : ℕ) (hp : 0 < x (b.symm j)) (hi : i ≤ x (b.symm j)) :
    oldRaw x a b back (chainVertex (x ∘ b.symm) j i) =
      position K x (b.symm j) (x (b.symm j)-i) := by
  by_cases hz : i = 0
  · subst i
    simp [chainVertex,position,oldRaw,inc,hp.ne']
  by_cases ht : i = x (b.symm j)
  · subst i
    simp [chainVertex,position,oldRaw,inc,hp.ne']
  have hleft : i-1 < x (b.symm j)-1 := by omega
  have hright : x (b.symm j)-i-1 < x (b.symm j)-1 := by omega
  have hn : x (b.symm j)-i ≠ 0 := by omega
  simp [chainVertex,position,oldRaw,Equiv.sigmaCongr,direction,h,hz,hn,hleft,hright]
  apply Fin.ext
  simp [Fin.rev]
  omega

/-- Positive lengths make the quotient map bijective. If the kernel is a
relabeled Petersen graph, lift that relabeling through every intermediate site
and physical edge, allowing independent orientation reversals. -/
theorem positive_petersen_labels {n m : ℕ} (K : Kernel) (G : MultiGraph n m)
    (x : PetersenEdge → ℕ) (v : RawVertex x → Fin n) (edge : NewEdge x ≃ Fin m)
    (onto : Function.Surjective v)
    (kernel : ∀ u w, v u = v w ↔ u = w ∨ ∃ c d, u = .inl c ∧ w = .inl d ∧ zeroReach K x none c d)
    (ends : ∀ j, Endpoints (G (edge j)) (v (segment K j).1) (v (segment K j).2))
    (a : Equiv.Perm PetersenVertex) (b : Equiv.Perm PetersenEdge)
    (inc : ∀ i, Endpoints (petersenEdge (b i)) (a (K i).1) (a (K i).2)) (pos : ∀ i, 0 < x i) :
    let y := x ∘ b.symm
    ∃ (w : RawVertex y ≃ Fin n) (j : NewEdge y ≃ Fin m),
      ∀ i, Endpoints (G (j i)) (w (chainVertex y i.1 i.2.val))
        (w (chainVertex y i.1 (i.2.val+1))) := by
  classical
  have zero_eq {u w} (h : zeroReach K x none u w) : u = w := by
    induction h with
    | refl => rfl
    | tail _ step _ => obtain ⟨e,he,_⟩ := step; exact ((pos e).ne' he).elim
  have inj : Function.Injective v := by
    intro u w h
    obtain eq|⟨c,d,hc,hd,hpath⟩ := (kernel u w).mp h
    · exact eq
    · rw [hc,hd,zero_eq hpath]
  let back (j : PetersenEdge) := decide (petersenEdge j ≠ (a (K (b.symm j)).1, a (K (b.symm j)).2))
  refine ⟨(oldRaw x a b back).trans (Equiv.ofBijective v ⟨inj,onto⟩),
    (oldLink x b back).trans edge, ?_⟩
  rintro ⟨j,t⟩
  have hi := t.isLt
  let u := b.symm j
  change t.val < x u at hi
  change Endpoints (G (edge (oldLink x b back ⟨j,t⟩)))
    (v (oldRaw x a b back (chainVertex _ j t.val)))
    (v (oldRaw x a b back (chainVertex _ j (t.val+1))))
  have orient : Endpoints (petersenEdge j) (a (K u).1) (a (K u).2) := by simpa [u] using inc u
  rcases em (petersenEdge j = (a (K u).1,a (K u).2)) with straight|reversed
  · have h : back j = false := by change decide (petersenEdge j ≠ (a (K u).1,a (K u).2)) = false; simp [straight]
    rw [position_forward _ _ _ _ _ _ h straight, position_forward _ _ _ _ _ _ h straight]
    simpa [oldLink,Equiv.sigmaCongr,direction,h,segment,u] using ends (⟨u,t⟩ : NewEdge x)
  · have h : back j = true := by simpa [back,u] using reversed
    have swapped := orient.resolve_left reversed
    rw [position_reverse _ _ _ _ _ _ h swapped _ (pos _) hi.le,
      position_reverse _ _ _ _ _ _ h swapped _ (pos _) hi]
    have ij : x u - (t.val+1) + 1 = x u - t.val := by omega
    have flip := (ends (⟨u,t.rev⟩ : NewEdge x)).symm
    simpa [Endpoints,oldLink,Equiv.sigmaCongr,direction,h,segment,u,Fin.val_rev,ij] using flip

/-- A geometric witness for the second branch of H1. Each fibre of the vertex
map identifies precisely the original junctions linked by contracted corridors. -/
structure Representation {n m : ℕ} (K : Kernel) (x : PetersenEdge → ℕ) (G : MultiGraph n m) where
  vertex : RawVertex x → Fin n
  link : NewEdge x ≃ Fin m
  onto : Function.Surjective vertex
  equal_iff : ∀ u w, vertex u = vertex w ↔ u = w ∨ ∃ c d, u = .inl c ∧ w = .inl d ∧
    zeroReach K x none c d
  endpoints : ∀ j, Endpoints (G (link j)) (vertex (segment K j).1) (vertex (segment K j).2)

/-- The total-length, reliability and physical relabeling clauses in H1 follow
from a subdivision representation alone. The separate structural work must
produce the witness or establish the strict improvement branch. -/
theorem representation_consequences {n m : ℕ} {G : MultiGraph n m} {K : Kernel}
    {x : PetersenEdge → ℕ} (rep : Representation K x G) :
    (∑ i, x i) = m ∧
    (∀ p, reliability G p = ∑ k ∈ Finset.range 7,
      (deletionCoefficient K x k : ℝ)*p^(m-k)*(1-p)^k) ∧
    (∀ (a : Equiv.Perm PetersenVertex) (b : Equiv.Perm PetersenEdge),
      (∀ i, Endpoints (petersenEdge (b i)) (a (K i).1) (a (K i).2)) → (∀ i, 0 < x i) →
      let y := x ∘ b.symm
      ∃ (w : RawVertex y ≃ Fin n) (j : NewEdge y ≃ Fin m), ∀ i,
        Endpoints (G (j i)) (w (chainVertex y i.1 i.2.val)) (w (chainVertex y i.1 (i.2.val+1)))) := by
  refine ⟨(PositiveChains.card_newEdge x).symm.trans ?_,?_,?_⟩
  · simpa using Fintype.card_congr rep.link
  · exact weak_reliability_seven K G x rep.vertex rep.link rep.onto rep.equal_iff rep.endpoints
  · exact positive_petersen_labels K G x rep.vertex rep.link rep.onto rep.equal_iff rep.endpoints

end OMA.S_arxiv_2407_20217.GeneralChains

#print axioms OMA.S_arxiv_2407_20217.GeneralChains.positive_petersen_labels
#print axioms OMA.S_arxiv_2407_20217.GeneralChains.representation_consequences
