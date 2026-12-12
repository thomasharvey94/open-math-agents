import PhysicalPairs

namespace OMA.S_arxiv_2407_20217.CutShift
open Finset Network
variable {n m : ℕ} {G : MultiGraph n m} {tag : Fin n → Fin n}

/-- A maximal-size quotient. Every link lies in a series class and the
contraction of all nonrepresentatives has ten vertices. -/
structure FullCore (G : MultiGraph n m) (tag : Fin n → Fin n) : Prop where
  robust : Robust G
  rel : ∀ a b, tag a = tag b ↔ Path G (roots G)ᶜ a b
  verts : (univ.image tag).card = 10
  edges : (roots G).card = 15

theorem full_of_fifteen (r : Robust G) (size : m = n+5) (full : (roots G).card = 15) :
    ∃ tag, FullCore G tag := by
  obtain ⟨tag,rel,count,_⟩ := core_bound r size
  exact ⟨tag,r,rel,by omega,full⟩

noncomputable def star (G : MultiGraph n m) (tag : Fin n → Fin n) (v : Fin n) :=
  (univ : Finset ↥(roots G)).filter (fun e : ↥(roots G) => tag (G e).1 = v ∨ tag (G e).2 = v)

noncomputable def ports (G : MultiGraph n m) (tag : Fin n → Fin n) (v : Fin n) :=
  ∑ e : ↥(roots G), ((if tag (G e).1 = v then 1 else 0) + (if tag (G e).2 = v then 1 else 0) : ℕ)

theorem star_image (G : MultiGraph n m) (tag : Fin n → Fin n) (v : Fin n) :
    (star G tag v).image Subtype.val = Incidences G tag v := by
  ext e
  simp [star,Incidences,and_comm]

variable (h : FullCore G tag)
include h

theorem FullCore.fixed {e : Fin m} (he : e ∈ (roots G)ᶜ) : tag (G e).1 = tag (G e).2 :=
  (h.rel _ _).mpr (one_link he)

theorem FullCore.degree {v : Fin n} (hv : v ∈ univ.image tag) :
    (star G tag v).card = 3 ∧ ports G tag v = 3 := by
  have lower (u) (hu : u ∈ univ.image tag) : 3 ≤ (star G tag u).card := by
    have pos : 0 < m := by
      have bound : (roots G).card ≤ m := by simpa using card_le_univ (roots G)
      rw [h.edges] at bound
      omega
    have a := three_incident h.robust pos (fun _ hi => h.fixed hi) hu (by rw [h.verts]; decide)
    rwa [← star_image,card_image_of_injective _ Subtype.val_injective] at a
  have upper (u) : (star G tag u).card ≤ ports G tag u := by
    unfold star ports
    calc
      _ = ∑ i : ↥(roots G), if tag (G i).1 = u ∨ tag (G i).2 = u then 1 else 0 := by
        simp only [sum_boole,Nat.cast_id]
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        split_ifs <;> grind
  have total : ∑ u ∈ univ.image tag, ports G tag u = 30 := by
    unfold ports
    rw [sum_comm]
    have eq (i : ↥(roots G)) :
        ∑ u ∈ univ.image tag, ((if tag (G i).1 = u then 1 else 0) +
          (if tag (G i).2 = u then 1 else 0) : ℕ) = 2 := by
      rw [sum_add_distrib]
      simp [mem_image_of_mem tag (mem_univ _)]
    simp only [eq,sum_const,card_univ,Fintype.card_coe,h.edges]
    decide
  have ceil : ports G tag v ≤ 3 := by
    by_contra! bad
    have lt : (∑ _u ∈ univ.image tag, 3) < ∑ u ∈ univ.image tag, ports G tag u :=
      sum_lt_sum (fun u hu => (lower u hu).trans (upper u)) ⟨v,hv,bad⟩
    simp [total,h.verts] at lt
  exact ⟨le_antisymm ((upper _).trans ceil) (lower _ hv),
    le_antisymm ceil ((lower _ hv).trans (upper _))⟩

theorem FullCore.star_fails {v : Fin n} (hv : v ∈ univ.image tag) :
    ¬allowed G tag (star G tag v) := by
  intro ok
  unfold allowed at ok
  rw [star_image] at ok
  have path := (core_iff h.rel (filter_subset _ _)).mpr ok
  obtain ⟨i,live,inc⟩ := escape (fun _ hi => h.fixed hi) hv (by rw [h.verts]; decide) path
  exact mem_compl.mp live inc

theorem FullCore.different : Set.InjOn (star G tag) ↑(univ.image tag) := by
  intro u hu v hv same
  by_contra ne
  have inc (i : Fin m) (hi : i ∈ roots G) :
      (tag (G i).1 = u ∨ tag (G i).2 = u) ↔ (tag (G i).1 = v ∨ tag (G i).2 = v) := by
    have a := congrArg (fun S => (⟨i,hi⟩ : ↥(roots G)) ∈ S) same
    simpa [star] using Iff.of_eq a
  let color (x : Fin n) := decide (tag x = u ∨ tag x = v)
  have fixed : Respects G univ color := by
    intro i _
    unfold color
    by_cases hi : i ∈ roots G
    · apply decide_eq_decide.mpr
      have alt := inc i hi
      grind
    · rw [h.fixed (mem_compl.mpr hi)]
  have full : ConnectedWith G univ := by
    obtain ⟨i,_⟩ := card_pos.mp (show 0 < (roots G).card by rw [h.edges]; decide)
    exact extend_connected (subset_univ _) (h.robust i)
  have all := (connected_iff _ _).mp full color fixed
  obtain ⟨x,_,hx⟩ := mem_image.mp hu
  have sub : univ.image tag ⊆ {u,v} := by
    intro w hw
    obtain ⟨y,_,rfl⟩ := mem_image.mp hw
    simpa [color,hx] using all y x
  have := card_le_card sub
  simp [ne,h.verts] at this

theorem FullCore.twice (i : ↥(roots G)) :
    ((univ.image tag).filter (fun v => i ∈ star G tag v)).card = 2 := by
  let V := univ.image tag
  let hit (j : ↥(roots G)) := V.filter (fun v => j ∈ star G tag v)
  have upper (j) : (hit j).card ≤ 2 := by
    have sub : hit j ⊆ {tag (G j).1,tag (G j).2} := by
      intro v hv
      have x := (mem_filter.mp (mem_filter.mp hv).2).2
      exact mem_insert.mpr (x.imp Eq.symm (fun e => mem_singleton.mpr e.symm))
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
  have eq : (∑ j, (hit j).card) = ∑ _j : ↥(roots G), 2 := by
    calc
      _ = ∑ j, ∑ v ∈ V, if j ∈ star G tag v then 1 else 0 := by
        simp only [hit,sum_boole,Nat.cast_id]
      _ = ∑ v ∈ V, (star G tag v).card := by
        rw [sum_comm]
        apply sum_congr rfl
        intro v _
        have all : univ.filter (fun i => i ∈ star G tag v) = star G tag v := by ext; simp
        simp only [sum_boole,Nat.cast_id,all]
      _ = ∑ _v ∈ V, 3 := sum_congr rfl fun _ hv => (h.degree hv).1
      _ = _ := by simp [V,h.verts,h.edges]
  apply le_antisymm (upper i)
  by_contra! bad
  exact (sum_lt_sum (fun j _ => upper j) ⟨i,mem_univ _,bad⟩).ne eq

end OMA.S_arxiv_2407_20217.CutShift

#print axioms OMA.S_arxiv_2407_20217.CutShift.FullCore.degree
#print axioms OMA.S_arxiv_2407_20217.CutShift.FullCore.different
