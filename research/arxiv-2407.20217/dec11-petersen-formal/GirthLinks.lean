import GirthFrame

namespace OMA.S_arxiv_2407_20217.Girth
open GeneralChains CutShift

variable {K : Kernel}

namespace Frame
variable (F : Frame K)

theorem leaf_case (h : Cubic K) (tri : TriangleFree K) (sq : SquareFree K)
    {i : Fin 3} {t : Bool} {w : PetersenVertex} (a : Adj K (F.leaf i t) w)
    (ne : w ≠ F.arm i) : ∃ j s, j ≠ i ∧ w = F.leaf j s := by
  obtain ⟨slot,rfl⟩ := (F.node_bijective h tri sq).surjective w
  rcases slot with ⟨⟩|j|⟨j,s⟩
  · exact (tri _ _ _ (F.branch i) (F.tip i t) a).elim
  · have eq : i = j := F.arm_unique sq a
    exact (ne (congrArg F.arm eq.symm)).elim
  · refine ⟨j,s,?_,rfl⟩
    rintro rfl
    exact tri _ _ _ (F.tip j t) a (F.tip j s).symm

/-- Each leaf needs two neighbors besides its parent. Neither can be on its
own branch, and putting both on one other branch would create a four-cycle. -/
theorem link (h : Cubic K) (tri : TriangleFree K) (sq : SquareFree K)
    (i j : Fin 3) (t : Bool) (ne : i ≠ j) :
    ∃ s, Adj K (F.leaf i t) (F.leaf j s) := by
  obtain ⟨x,y,ax,ay,nx,ny,diff⟩ := two_more h (F.tip i t).symm
  obtain ⟨k,u,ki,rfl⟩ := F.leaf_case h tri sq ax nx
  obtain ⟨l,v,li,rfl⟩ := F.leaf_case h tri sq ay ny
  have kl : k ≠ l := by
    rintro rfl
    exact (sq _ _ _ _ ax (F.tip k u).symm (F.tip k v) ay.symm).elim
      (F.leaf_ne_arm tri i k t) diff
  have either : j = k ∨ j = l := by omega
  rcases either with rfl|rfl
  · exact ⟨u,ax⟩
  · exact ⟨v,ay⟩

/-- The edges between two different branches match both pairs of leaves. -/
theorem partner (h : Cubic K) (tri : TriangleFree K) (sq : SquareFree K)
    {i j : Fin 3} {t s : Bool} (ne : i ≠ j) (a : Adj K (F.leaf i t) (F.leaf j s)) :
    Adj K (F.leaf i (!t)) (F.leaf j (!s)) := by
  obtain ⟨u,b⟩ := F.link h tri sq i j (!t) ne
  have diff : u ≠ s := by
    intro eq
    rw [eq] at b
    have e := (sq _ _ _ _ (F.tip i t) a b.symm (F.tip i (!t)).symm).resolve_left
      (F.leaf_ne_arm tri j i s).symm
    have no := F.leaf_inj i e
    cases t <;> contradiction
  have eq : u = !s := by cases u <;> cases s <;> first | rfl | exact (diff rfl).elim
  rw [← eq]
  exact b

def swap (σ : Fin 3 → Bool) : Frame K where
  root := F.root
  arm := F.arm
  leaf i t := F.leaf i (if t then !(σ i) else σ i)
  arm_inj := F.arm_inj
  leaf_inj := by
    intro i t u eq
    have same := F.leaf_inj i eq
    cases t <;> cases u <;> cases e : σ i <;> simp [e] at same ⊢
  branch := F.branch
  tip i _ := F.tip i _
  outside i _ := F.outside i _

end Frame

/-- Orient the leaves so that branch zero is matched in order to the two
others. A triangle would result unless the last matching is reversed. -/
theorem canonical (h : Cubic K) (tri : TriangleFree K) (sq : SquareFree K) :
    ∃ N : Frame K, (∀ t, Adj K (N.leaf 0 t) (N.leaf 1 t)) ∧
      (∀ t, Adj K (N.leaf 0 t) (N.leaf 2 t)) ∧
      (∀ t, Adj K (N.leaf 1 t) (N.leaf 2 (!t))) := by
  obtain ⟨F⟩ := frame_exists h
  obtain ⟨a,left⟩ := F.link h tri sq 0 1 false (by decide)
  obtain ⟨b,right⟩ := F.link h tri sq 0 2 false (by decide)
  let N := F.swap ![false,a,b]
  have first : Adj K (N.leaf 0 false) (N.leaf 1 false) := left
  have second : Adj K (N.leaf 0 false) (N.leaf 2 false) := right
  have third : Adj K (N.leaf 1 false) (N.leaf 2 true) := by
    obtain ⟨s,link⟩ := N.link h tri sq 1 2 false (by decide)
    cases s
    · exact (tri _ _ _ first link second.symm).elim
    · exact link
  refine ⟨N,?_,?_,?_⟩
  · intro t; cases t
    · exact first
    · exact N.partner h tri sq (by decide) first
  · intro t; cases t
    · exact second
    · exact N.partner h tri sq (by decide) second
  · intro t; cases t
    · exact third
    · exact N.partner h tri sq (by decide) third

end OMA.S_arxiv_2407_20217.Girth

#print axioms OMA.S_arxiv_2407_20217.Girth.canonical
