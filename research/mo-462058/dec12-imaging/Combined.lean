import Parent

/-!
# Reflected pixel pairs and the finite observation horizon
Credit: @thomasharvey94. Source: https://mathoverflow.net/questions/462058

Product compactness turns separation of each pair into a uniform finite
observation prefix for every fixed radius. Folding the two images across
the diagonal then leaves a profile question and an orientation question.
H1 and H2 use only the first and second raw moments, respectively.
H3 and H4 retain all histograms but have explicit local witnesses.
-/

namespace OMA.R_mo_462058_R1_H2_R1
open OMA.S_mo_462058 (Vertex neighbors walkSums)
open Filter Topology

/-- Fold across the diagonal. Ordered folded profiles are determined by
the first moments, even if neither input is pointwise below the other. -/
def H1 : Prop :=
  ∀ f g : Vertex → Bool,
    (∀ v, (f v).toNat + (f v.swap).toNat ≤ (g v).toNat + (g v.swap).toNat) →
    (∀ n, ((walkSums f (2*n) (0,0)).map (fun x : ℕ => (x : ℤ))).sum =
          ((walkSums g (2*n) (0,0)).map (fun x : ℕ => (x : ℤ))).sum) →
    ∀ v, (f v).toNat + (f v.swap).toNat = (g v).toNat + (g v.swap).toNat

/-- For a common folded profile, if f places every unpaired one above the
diagonal, the second moments alone synchronize all orientations in a ball. -/
def H2 : Prop :=
  ∀ f g : Vertex → Bool,
    (∀ v, (f v).toNat + (f v.swap).toNat = (g v).toNat + (g v.swap).toNat) →
    (∀ v : Vertex, v.2 < v.1 → (f v.swap).toNat ≤ (f v).toNat) →
    ∀ r : ℕ, (∀ n ≤ r + (r-1)/2,
      ((walkSums f (2*n) (0,0)).map (fun x : ℕ => (x : ℤ)^2)).sum =
      ((walkSums g (2*n) (0,0)).map (fun x : ℕ => (x : ℤ)^2)).sum) →
      (∀ v : Vertex, v.1 + v.2 ≤ r → f v = g v) ∨
      (∀ v : Vertex, v.1 + v.2 ≤ r → f v = g v.swap)

/-- Open case of incomparable folded profiles. Only a separating length
for this pair is needed, without any uniform bound. -/
def H3 : Prop :=
  ∀ f g : Vertex → Bool,
    (∃ u, (f u).toNat + (f u.swap).toNat < (g u).toNat + (g u.swap).toNat) →
    (∃ v, (g v).toNat + (g v.swap).toNat < (f v).toNat + (f v.swap).toNat) →
    ∃ n, walkSums f (2*n) (0,0) ≠ walkSums g (2*n) (0,0)

/-- Open orientation case. The images agree at two unpaired orbits of
opposite signs and disagree at a third orbit. -/
def H4 : Prop :=
  ∀ f g : Vertex → Bool,
    (∀ v, (f v).toNat + (f v.swap).toNat = (g v).toNat + (g v.swap).toNat) →
    (∃ u : Vertex, u.2 < u.1 ∧ f u = true ∧ f u.swap = false ∧ g u = true) →
    (∃ v : Vertex, v.2 < v.1 ∧ f v = false ∧ f v.swap = true ∧ g v = false) →
    (∃ w : Vertex, f w ≠ g w) →
    ∃ n, walkSums f (2*n) (0,0) ≠ walkSums g (2*n) (0,0)

theorem reflect (f : Vertex → Bool) (m : ℕ) (v : Vertex) :
    walkSums (fun w => f w.swap) m v = walkSums f m v.swap := by
  induction m generalizing v with
  | zero =>
    obtain ⟨x,y⟩ := v
    simp [walkSums,and_comm]
  | succ m ih =>
    rw [walkSums,walkSums]
    congr 1
    have eq : (↑(neighbors v.swap) : Multiset Vertex) =
        (↑(neighbors v) : Multiset Vertex).map Prod.swap := by
      obtain ⟨x,y⟩ := v
      by_cases hx : x=0 <;> by_cases hy : y=0 <;> simp [neighbors,hx,hy]
      · exact .swap _ _ _
      · exact .swap _ _ _
      · exact .swap _ _ _
      · exact (List.Perm.swap _ _ _).trans (.cons _ (.cons _ (.swap _ _ _)))
    rw [eq,Multiset.bind_map]
    exact Multiset.bind_congr (fun w _ => ih w)

private theorem profiles (ordered : H1) (cross : H3) (f g : Vertex → Bool)
    (obs : ∀ n, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0)) :
    ∀ v, (f v).toNat + (f v.swap).toNat = (g v).toNat + (g v.swap).toNat := by
  by_cases fg : ∀ v, (f v).toNat + (f v.swap).toNat ≤ (g v).toNat + (g v.swap).toNat
  · exact ordered f g fg (fun n => by rw [obs n])
  by_cases gf : ∀ v, (g v).toNat + (g v.swap).toNat ≤ (f v).toNat + (f v.swap).toNat
  · exact fun v => (ordered g f gf (fun n => by rw [obs n]) v).symm
  push Not at fg gf
  obtain ⟨n,ne⟩ := cross f g gf fg
  exact (ne (obs n)).elim

private theorem negative_site (sorted : H2) (f g : Vertex → Bool)
    (same : ∀ v, (f v).toNat + (f v.swap).toNat = (g v).toNat + (g v.swap).toNat)
    (obs : ∀ n, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0))
    (ne : f ≠ g) (nf : f ≠ fun v => g v.swap) :
    ∃ v : Vertex, v.2 < v.1 ∧ f v = false ∧ f v.swap = true := by
  by_contra no
  have order (v : Vertex) (top : v.2 < v.1) : (f v.swap).toNat ≤ (f v).toNat := by
    cases a : f v <;> cases b : f v.swap <;> first | decide | exact (no ⟨v,top,a,b⟩).elim
  obtain ⟨u,hu⟩ := Function.ne_iff.mp ne
  obtain ⟨w,hw⟩ := Function.ne_iff.mp nf
  rcases sorted f g same order (u.1+u.2+(w.1+w.2)) (fun n _ => by rw [obs n]) with a|b
  · exact hu (a u (by omega))
  · exact hw (b w (by omega))

private theorem positive_site (sorted : H2) (f g : Vertex → Bool)
    (same : ∀ v, (f v).toNat + (f v.swap).toNat = (g v).toNat + (g v.swap).toNat)
    (obs : ∀ n, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0))
    (ne : f ≠ g) (nf : f ≠ fun v => g v.swap) :
    ∃ v : Vertex, v.2 < v.1 ∧ f v = true ∧ f v.swap = false := by
  obtain ⟨u,top,a,b⟩ := negative_site sorted (fun v => f v.swap) g
    (fun v => (Nat.add_comm _ _).trans (same v))
    (fun n => (reflect f _ (0,0)).trans (obs n))
    (fun eq => nf (funext fun v => congrFun eq v.swap))
    (fun eq => ne (funext fun v => congrFun eq v.swap))
  exact ⟨u,top,b,a⟩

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

/-- If f has a positive and a negative orbit then g must place its two
unpaired ones on the same side. Otherwise H4 applies directly or after
reflecting g. -/
private theorem same_side (mixed : H4) (f g : Vertex → Bool)
    (same : ∀ v, (f v).toNat + (f v.swap).toNat = (g v).toNat + (g v.swap).toNat)
    (obs : ∀ n, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0))
    (ne : f ≠ g) (nf : f ≠ fun v => g v.swap)
    {u v : Vertex} (tu : u.2 < u.1) (au : f u = true) (bu : f u.swap = false)
    (tv : v.2 < v.1) (av : f v = false) (bv : f v.swap = true) :
    g u = g v := by
  cases a : g u <;> cases b : g v
  · rfl
  · have x : g u.swap = true := by
      have h := same u
      cases e : g u.swap <;> simp [au,bu,a,e] at h ⊢
    have y : g v.swap = false := by
      have h := same v
      cases e : g v.swap <;> simp [av,bv,b,e] at h ⊢
    obtain ⟨n,bad⟩ := mixed f (fun w => g w.swap)
      (fun w => (same w).trans (Nat.add_comm _ _))
      ⟨u,tu,au,bu,x⟩ ⟨v,tv,av,bv,y⟩ (Function.ne_iff.mp nf)
    exact (bad ((obs n).trans (reflect g _ (0,0)).symm)).elim
  · obtain ⟨n,bad⟩ := mixed f g same ⟨u,tu,au,bu,a⟩ ⟨v,tv,av,bv,b⟩ (Function.ne_iff.mp ne)
    exact (bad (obs n)).elim
  · rfl

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_462058_R1.H2 := by
  intro ordered sorted cross mixed
  apply uniform_prefix
  intro f g obs
  have same := profiles ordered cross f g obs
  by_contra! no
  have ne := no.1
  have nf := no.2
  obtain ⟨u,tu,au,bu⟩ := positive_site sorted f g same obs ne nf
  obtain ⟨v,tv,av,bv⟩ := negative_site sorted f g same obs ne nf
  have back : g ≠ fun w => f w.swap :=
    fun eq => nf (funext fun w => (congrFun eq w.swap).symm)
  have agree := same_side mixed f g same obs ne nf tu au bu tv av bv
  have split : ∃ z : Vertex, z.2 < z.1 ∧ g z ≠ g z.swap ∧ g z ≠ g u := by
    cases e : g u
    · obtain ⟨w,tw,aw,bw⟩ := positive_site sorted g f (fun z => (same z).symm)
        (fun n => (obs n).symm) ne.symm back
      exact ⟨w,tw,by simp [aw,bw],by simp [aw]⟩
    · obtain ⟨w,tw,aw,bw⟩ := negative_site sorted g f (fun z => (same z).symm)
        (fun n => (obs n).symm) ne.symm back
      exact ⟨w,tw,by simp [aw,bw],by simp [aw]⟩
  obtain ⟨z,tz,diff,other⟩ := split
  have opp : f z ≠ f z.swap := by
    have eq := same z
    revert eq diff
    cases f z <;> cases f z.swap <;> cases g z <;> cases g z.swap <;> decide
  apply other
  cases a : f z
  · have b : f z.swap = true := by cases e : f z.swap <;> simp [a,e] at opp ⊢
    exact (same_side mixed f g same obs ne nf tu au bu tz a b).symm
  · have b : f z.swap = false := by cases e : f z.swap <;> simp [a,e] at opp ⊢
    exact (same_side mixed f g same obs ne nf tz a b tv av bv).trans agree.symm

end OMA.R_mo_462058_R1_H2_R1

#print axioms OMA.R_mo_462058_R1_H2_R1.main
