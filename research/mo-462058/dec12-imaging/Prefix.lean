import Parent

namespace OMA.R_mo_462058_R1_H2_R1
open OMA.S_mo_462058 (Vertex neighbors walkSums)
open Filter Topology

private theorem stable_point {F : ℕ → Vertex → Bool} {f : Vertex → Bool}
    (h : Tendsto F atTop (𝓝 f)) (u : Vertex) : ∀ᶠ i in atTop, F i u = f u := by
  have one := tendsto_pi_nhds.mp h u
  exact one ((isOpen_discrete ({f u} : Set Bool)).mem_nhds (Set.mem_singleton _))

private theorem stable_ball {F : ℕ → Vertex → Bool} {f : Vertex → Bool}
    (h : Tendsto F atTop (𝓝 f)) (r : ℕ) :
    ∀ᶠ i in atTop, ∀ u : Vertex, u.1 + u.2 ≤ r → F i u = f u := by
  have sq : ∀ᶠ i in atTop, ∀ x y : Fin (r+1), F i (x,y) = f (x,y) :=
    eventually_all.mpr fun x => eventually_all.mpr fun y => stable_point h (x,y)
  filter_upwards [sq] with i hi
  intro v hv
  exact hi ⟨v.1,by omega⟩ ⟨v.2,by omega⟩

private theorem stable_walk {F : ℕ → Vertex → Bool} {f : Vertex → Bool}
    (h : Tendsto F atTop (𝓝 f)) (m : ℕ) (v : Vertex) :
    ∀ᶠ i in atTop, walkSums (F i) m v = walkSums f m v := by
  induction m generalizing v with
  | zero =>
    filter_upwards [stable_point h v] with i hi
    rw [walkSums,walkSums,hi]
  | succ m ih =>
    have good : ∀ᶠ i in atTop, ∀ w ∈ (neighbors v).toFinset,
        walkSums (F i) m w = walkSums f m w :=
      ((neighbors v).toFinset.eventually_all).mpr fun w _ => ih w
    filter_upwards [stable_point h v,good] with i hi ok
    rw [walkSums,walkSums,hi]
    congr 1
    exact Multiset.bind_congr fun w hw => ok w (List.mem_toFinset.mpr (Multiset.mem_coe.mp hw))

/-- A counterexample to a uniform prefix produces a limit pair. Each
finite walk histogram and each ball eventually stabilize along the subsequence. -/
private theorem uniform_prefix (unique : ∀ f g : Vertex → Bool,
    (∀ n, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0)) →
    f = g ∨ f = fun v => g v.swap) : OMA.R_mo_462058_R1.H2 := by
  intro r
  by_contra! bad
  choose F G fail using bad
  obtain ⟨p,φ,mono,lim⟩ := CompactSpace.tendsto_subseq (fun i => (F i,G i))
  have left : Tendsto (fun i => F (φ i)) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp lim
  have right : Tendsto (fun i => G (φ i)) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp lim
  have all (n : ℕ) : walkSums p.1 (2*n) (0,0) = walkSums p.2 (2*n) (0,0) := by
    obtain ⟨i,eqA,eqB,big⟩ := ((stable_walk left (2*n) (0,0)).and
      ((stable_walk right (2*n) (0,0)).and
        (mono.tendsto_atTop.eventually (eventually_ge_atTop n)))).exists
    exact eqA.symm.trans (((fail (φ i)).2.2.2 n big).trans eqB)
  obtain ⟨i,eqA,eqB⟩ := ((stable_ball left r).and (stable_ball right r)).exists
  obtain ⟨⟨u,hu,lt⟩,_,⟨v,hv,ne⟩,_⟩ := fail (φ i)
  rcases unique _ _ all with same|flip
  · rw [eqA u hu,eqB u hu,same] at lt
    exact lt_irrefl _ lt
  · apply ne
    exact (eqA v hv).trans ((congrFun flip v).trans
      (eqB v.swap (by simpa [add_comm] using hv)).symm)

end OMA.R_mo_462058_R1_H2_R1
