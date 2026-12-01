import Mathlib

namespace UniqueSquare
open SimpleGraph
variable {V : Type*}

def Path3 (G : SimpleGraph V) (u v : V) : Prop :=
  ∃ a b, G.Adj u a ∧ G.Adj a b ∧ G.Adj b v

lemma Path3.symm {G : SimpleGraph V} {u v : V} (h : Path3 G u v) : Path3 G v u := by
  obtain ⟨a,b,ha,hab,hb⟩ := h
  exact ⟨b,a,hb.symm,hab.symm,ha.symm⟩

lemma Path3.mono {F G : SimpleGraph V} (h : F ≤ G) {u v : V} (hp : Path3 F u v) :
    Path3 G u v := by
  obtain ⟨a,b,ha,hab,hb⟩ := hp
  exact ⟨a,b,h ha,h hab,h hb⟩

private lemma other_three (i j : Fin 4) (h : (cycleGraph 4).Adj i j) :
    ∃ k l, (cycleGraph 4).Adj i k ∧ (cycleGraph 4).Adj k l ∧
      (cycleGraph 4).Adj j l ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j := by
  revert i j
  decide

/-- A new four-cycle in a one-edge extension gives a three-edge path in the old graph. -/
theorem path_of_new_cycle {F : SimpleGraph V} {u v : V} (hf : (cycleGraph 4).Free F)
    (copy : SimpleGraph.Copy (cycleGraph 4) (F ⊔ edge u v)) : Path3 F u v := by
  classical
  have missing : ∃ i j, (cycleGraph 4).Adj i j ∧ ¬F.Adj (copy i) (copy j) := by
    by_contra! h
    exact hf ⟨⟨⟨copy,fun e => h _ _ e⟩,copy.injective⟩⟩
  obtain ⟨i,j,hij,hn⟩ := missing
  have extra := (sup_adj F (edge u v) _ _).mp (copy.toHom.map_rel hij)
  have dirs := ((edge_adj u v _ _).mp (extra.resolve_left hn)).1
  have helper {i j : Fin 4} (ij : (cycleGraph 4).Adj i j)
      (iu : copy i = u) (jv : copy j = v) : Path3 F u v := by
    obtain ⟨k,l,ik,kl,jl,ki,kj,li,lj⟩ := other_three i j ij
    have old {a b : Fin 4} (e : (cycleGraph 4).Adj a b) (bi : b ≠ i) (bj : b ≠ j) :
        F.Adj (copy a) (copy b) := by
      obtain h|h := (sup_adj F (edge u v) _ _).mp (copy.toHom.map_rel e)
      · exact h
      · rcases ((edge_adj u v _ _).mp h).1 with ⟨_,h⟩ | ⟨_,h⟩
        · exact (bj (copy.injective (h.trans jv.symm))).elim
        · exact (bi (copy.injective (h.trans iu.symm))).elim
    refine ⟨copy k,copy l,?_,old kl li lj,?_⟩
    · exact (congrArg (fun w => F.Adj w (copy k)) iu).mp (old ik ki kj)
    · exact (congrArg (F.Adj (copy l)) jv).mp (old jl li lj).symm
  rcases dirs with ⟨hi,hj⟩ | ⟨hi,hj⟩
  · exact helper hij hi hj
  · exact helper hij.symm hj hi

/-- Every missing edge of a graph above the extremal threshold with at most
one four-cycle has a three-edge path joining its endpoints. -/
theorem saturated {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (excess : extremalNumber n (cycleGraph 4) < G.edgeFinset.card)
    (unique : G.copyCount (cycleGraph 4) ≤ 1) {u v : Fin n} (ne : u ≠ v) (nonedge : ¬G.Adj u v) :
    Path3 G u v := by
  classical
  let F := G.killCopies (cycleGraph 4)
  have not_empty : cycleGraph 4 ≠ ⊥ := by
    intro h
    have e : (cycleGraph 4).Adj 0 1 := by decide
    rw [h] at e; exact e
  have free : (cycleGraph 4).Free F := free_killCopies not_empty
  have sub : F ≤ G := killCopies_le_left
  have low : G.edgeFinset.card - G.copyCount (cycleGraph 4) ≤ F.edgeFinset.card :=
    le_card_edgeFinset_killCopies
  have old : ¬F.Adj u v := fun e => nonedge (sub e)
  have edgeCount (S : SimpleGraph (Fin n)) [Fintype S.edgeSet] :
      S.edgeSet.ncard = S.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  have high : extremalNumber n (cycleGraph 4) < (F ⊔ edge u v).edgeFinset.card := by
    rw [F.card_edgeFinset_sup_edge old ne]
    rw [← edgeCount] at excess ⊢
    rw [← edgeCount,← edgeCount] at low
    omega
  obtain ⟨c⟩ := IsContained.of_extremalNumber_lt_card_edgeFinset
    (G := F ⊔ edge u v) (H := cycleGraph 4) (by simpa using high)
  exact (path_of_new_cycle free c).mono sub

/-- No triangle uses a specified side. -/
def SideClear (G : SimpleGraph V) (a b : V) : Prop := ∀ v, G.Adj a v → ¬ G.Adj b v

lemma SideClear.symm {G : SimpleGraph V} {a b : V} (h : SideClear G a b) : SideClear G b a :=
  fun v h₁ h₂ => h v h₂ h₁

/-- A square with triangle-free sides forces a three-edge detour entirely
outside the square between opposite vertices. -/
theorem external_detour {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (excess : extremalNumber n (cycleGraph 4) < G.edgeFinset.card)
    (unique : G.copyCount (cycleGraph 4) ≤ 1) {a b c d : Fin n} (ac : a ≠ c)
    (bc : G.Adj b c) (ab₀ : SideClear G a b) (bc₀ : SideClear G b c)
    (cd₀ : SideClear G c d) (da₀ : SideClear G d a) :
    ∃ x y, G.Adj a x ∧ G.Adj x y ∧ G.Adj y c ∧
      x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ d := by
  have miss : ¬G.Adj a c := fun h => ab₀ c h bc
  obtain ⟨x,y,ax,xy,yc⟩ := saturated G excess unique ac miss
  refine ⟨x,y,ax,xy,yc,ax.ne.symm,?_,?_,?_,?_,?_,yc.ne,?_⟩
  · rintro rfl; exact bc₀ y xy yc.symm
  · rintro rfl; exact miss ax
  · rintro rfl; exact cd₀ y yc.symm xy
  · rintro rfl; exact miss yc
  · rintro rfl; exact ab₀ x ax xy.symm
  · rintro rfl; exact da₀ x xy.symm ax

/-- A five-cycle with its first three vertices prescribed, omitting d. -/
private lemma pentagon {G : SimpleGraph V} {a b c d x y : V}
    (a_b : a ≠ b) (a_c : a ≠ c) (a_d : a ≠ d) (b_c : b ≠ c) (b_d : b ≠ d) (c_d : c ≠ d)
    (ab : G.Adj a b) (bc : G.Adj b c) (ax : G.Adj a x) (xy : G.Adj x y) (yc : G.Adj y c)
    (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c) (xd : x ≠ d)
    (ya : y ≠ a) (yb : y ≠ b) (y_c : y ≠ c) (yd : y ≠ d) :
    ∃ f : SimpleGraph.Copy (cycleGraph 5) G, a ∈ Set.range f ∧ b ∈ Set.range f ∧
      c ∈ Set.range f ∧ d ∉ Set.range f := by
  let v : Fin 5 → V := ![a,b,c,y,x]
  have inj : Function.Injective v := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [v,xy.ne,ne_comm]
  have adj : ∀ ⦃i j : Fin 5⦄, (cycleGraph 5).Adj i j → G.Adj (v i) (v j) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first
      | exact False.elim ((by decide : ¬ _ ) h)
      | exact ab
      | exact bc
      | exact ax
      | exact xy
      | exact yc
      | exact ab.symm
      | exact bc.symm
      | exact ax.symm
      | exact xy.symm
      | exact yc.symm
  let f : SimpleGraph.Copy (cycleGraph 5) G := ⟨⟨v,fun h => adj h⟩,inj⟩
  refine ⟨f,⟨0,rfl⟩,⟨1,rfl⟩,⟨2,rfl⟩,?_⟩
  rintro ⟨i,hi⟩
  change v i = d at hi
  fin_cases i <;> simp_all [v]

theorem four_pentagons {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (excess : extremalNumber n (cycleGraph 4) < G.edgeFinset.card)
    (unique : G.copyCount (cycleGraph 4) ≤ 1) (c : SimpleGraph.Copy (cycleGraph 4) G)
    (clear : ∀ i j, (cycleGraph 4).Adj i j → SideClear G (c i) (c j)) :
    ∀ i : Fin 4, ∃ p : SimpleGraph.Copy (cycleGraph 5) G,
      ∀ j : Fin 4, c j ∈ Set.range p ↔ j ≠ i := by
  intro i
  have rotate : ∀ t : Fin 4, ∃ a b d : Fin 4,
      (cycleGraph 4).Adj a b ∧ (cycleGraph 4).Adj b d ∧ (cycleGraph 4).Adj d t ∧
      (cycleGraph 4).Adj t a ∧ a ≠ b ∧ a ≠ d ∧ a ≠ t ∧ b ≠ d ∧ b ≠ t ∧ d ≠ t ∧
      ∀ j : Fin 4, j = a ∨ j = b ∨ j = d ∨ j = t := by decide
  obtain ⟨a,b,d,ab,bd,di,ia,hab,had,hai,hbd,hbi,hdi,all⟩ := rotate i
  have ci : Function.Injective c := c.injective
  obtain ⟨x,y,ax,xy,yd,xa,xb,xd,xi,ya,yb,yd',yi⟩ :=
    external_detour G excess unique (ci.ne had) (c.toHom.map_rel bd)
      (clear _ _ ab) (clear _ _ bd) (clear _ _ di) (clear _ _ ia)
  obtain ⟨f,fa,fb,fd,fi⟩ := pentagon (ci.ne hab) (ci.ne had) (ci.ne hai) (ci.ne hbd)
    (ci.ne hbi) (ci.ne hdi) (c.toHom.map_rel ab) (c.toHom.map_rel bd) ax xy yd
    xa xb xd xi ya yb yd' yi
  refine ⟨f,fun j => ?_⟩
  rcases all j with rfl|rfl|rfl|rfl <;> simp_all

/-- These four pentagons are distinct even as unlabelled subgraphs. -/
theorem pentagon_count {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (excess : extremalNumber n (cycleGraph 4) < G.edgeFinset.card)
    (unique : G.copyCount (cycleGraph 4) ≤ 1) (c : SimpleGraph.Copy (cycleGraph 4) G)
    (clear : ∀ i j, (cycleGraph 4).Adj i j → SideClear G (c i) (c j)) :
    4 ≤ G.copyCount (cycleGraph 5) := by
  classical
  choose p hp using four_pentagons G excess unique c clear
  let s := Finset.univ.filter (fun S : G.Subgraph => Nonempty (cycleGraph 5 ≃g S.coe))
  let f (i : Fin 4) : s := ⟨(p i).toSubgraph,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨(p i).isoToSubgraph⟩⟩⟩
  have verts (i : Fin 4) : (p i).toSubgraph.verts = Set.range (p i) := by
    simp [Copy.toSubgraph, Subgraph.map_verts]
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    have subeq : (p i).toSubgraph = (p j).toSubgraph := congrArg Subtype.val eq
    have v := (hp j i).2 ne
    rw [← verts j,← subeq,verts i] at v
    exact (hp i i).1 v rfl
  calc 4 ≤ Fintype.card s := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f inj
       _ = s.card := Fintype.card_coe _
       _ = G.copyCount (cycleGraph 5) := by
         unfold copyCount
         apply congrArg Finset.card
         ext S
         simp [s]

/-- The two-copy statement holds, at every order at least three, for bipartite graphs. -/
theorem bipartite_two {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 3 ≤ n) (bi : G.Colorable 2) (excess : extremalNumber n (cycleGraph 4) < G.edgeFinset.card) :
    2 ≤ G.copyCount (cycleGraph 4) := by
  by_contra! hu
  obtain ⟨col⟩ := bi
  have inj : Function.Injective col := by
    intro u v eq
    by_contra ne
    have noed : ¬ G.Adj u v := fun h => col.valid h eq
    obtain ⟨a,b,ua,ab,bv⟩ := saturated G excess (by omega) ne noed
    have f := col.valid ua
    have g := col.valid ab
    have h := col.valid bv
    omega
  have h := Fintype.card_le_of_injective col inj
  simp only [Fintype.card_fin] at h
  omega

end UniqueSquare
