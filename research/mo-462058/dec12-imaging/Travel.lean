import Motion

namespace OMA.S_mo_462058.Fold
variable {f g : Image}

def distance (a b : Vertex) :=
  (a.1-b.1)+(b.1-a.1)+(a.2-b.2)+(b.2-a.2)

def jointCost (v a b : Vertex) := distance v a + distance a b + depth b

theorem adjacent_cost {v w : Vertex} (h : w ∈ neighbors v) (a : Vertex) :
    distance v a ≤ distance w a + 1 ∧ depth v ≤ depth w + 1 ∧ depth w ≤ depth v + 1 := by
  obtain ⟨x,y⟩ := v
  obtain ⟨p,q⟩ := w
  simp only [distance,depth]
  by_cases hx : x=0 <;> by_cases hy : y=0 <;>
    simp [neighbors,hx,hy] at h <;> omega

theorem no_walk (f : Image) {m : ℕ} {v : Vertex} (short : m < depth v) :
    walkSums f m v = 0 := by
  induction m generalizing v with
  | zero =>
    have ne : v ≠ (0,0) := by rintro rfl; exact Nat.lt_irrefl _ short
    simp [walkSums,ne]
  | succ m ih =>
    rw [walkSums]
    have h : ((neighbors v : List Vertex) : Multiset Vertex).bind (walkSums f m) = 0 := by
      trans ((neighbors v : List Vertex) : Multiset Vertex).bind (fun _ => (0 : Multiset ℕ))
      swap
      · exact Multiset.bind_zero _
      apply Multiset.bind_congr
      intro w hw
      have := (adjacent_cost (Multiset.mem_coe.mp hw) v).2.1
      exact ih (by omega)
    rw [h,Multiset.map_zero]

theorem local_walk {r : ℕ} (eq : ∀ x, depth x ≤ r → f x = g x)
    {m : ℕ} {v : Vertex} (budget : m + depth v ≤ 2*r) :
    walkSums f m v = walkSums g m v := by
  induction m generalizing v with
  | zero =>
    by_cases hv : v=(0,0)
    · subst v
      rw [walkSums,walkSums,eq (0,0) (Nat.zero_le _)]
    · simp [walkSums,hv]
  | succ m ih =>
    by_cases short : m+1 < depth v
    · rw [no_walk f short,no_walk g short]
    rw [walkSums,walkSums,eq v (by omega)]
    congr 1
    apply Multiset.bind_congr
    intro w hw
    have := (adjacent_cost (Multiset.mem_coe.mp hw) v).2.2
    exact ih (by omega)

theorem avoid {a : Vertex} (eq : ∀ v, v ≠ a → f v = g v)
    {m : ℕ} {v : Vertex} (short : m < distance v a + depth a) :
    walkSums f m v = walkSums g m v := by
  induction m generalizing v with
  | zero =>
    by_cases hv : v=(0,0)
    · have ne : v ≠ a := by
        rintro rfl
        subst v
        simp [distance,depth] at short
      rw [walkSums,walkSums,eq v ne]
    · simp [walkSums,hv]
  | succ m ih =>
    by_cases hv : v=a
    · subst v
      simp [distance] at short
      rw [no_walk f short,no_walk g short]
    rw [walkSums,walkSums,eq v hv]
    congr 1
    apply Multiset.bind_congr
    intro w hw
    have := (adjacent_cost (Multiset.mem_coe.mp hw) a).1
    exact ih (by omega)

theorem swapped_walk (f : Image) (m : ℕ) (v : Vertex) :
    walkSums (mirror f) m v = walkSums f m v.swap := by
  induction m generalizing v with
  | zero =>
    rcases v with ⟨x,y⟩
    simp [walkSums,mirror,and_comm]
  | succ m ih =>
    rw [walkSums,walkSums]
    unfold mirror at *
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

def dot (a : Vertex) : Image := fun w => decide (w = a)
def pair (a b : Vertex) : Image := fun w => decide (w=a ∨ w=b)
def empty : Image := fun _ => false

theorem dot_swap (a : Vertex) : dot a.swap = mirror (dot a) := by
  funext w
  simp [dot,mirror,Prod.ext_iff,and_comm]

/-- Before a single return trip can visit both marked sites, the two-marker
histogram plus the empty histogram equals the sum of the individual ones. -/
theorem split_histogram (a b : Vertex) {m : ℕ} {v : Vertex}
    (ab : m < jointCost v a b) (ba : m < jointCost v b a) :
    walkSums (pair a b) m v + walkSums empty m v =
      walkSums (dot a) m v + walkSums (dot b) m v := by
  induction m generalizing v with
  | zero =>
    by_cases atA : v=a
    · subst v
      have short : 0 < distance a b + depth b := by simpa [jointCost,distance] using ab
      rw [avoid (f := pair a b) (g := dot a) (by intro w hw; simp [pair,dot,hw]) short,
          avoid (f := dot b) (g := empty) (by intro w hw; simp [dot,empty,hw]) short]
    · have hp : pair a b v = dot b v := by simp [pair,dot,atA]
      have ha : dot a v = empty v := by simp [dot,empty,atA]
      rw [walkSums,walkSums,walkSums,walkSums,hp,ha,add_comm]
  | succ m ih =>
    by_cases atA : v=a
    · subst v
      have short : m+1 < distance a b + depth b := by simpa [jointCost,distance] using ab
      rw [avoid (f := pair a b) (g := dot a) (by intro w hw; simp [pair,dot,hw]) short,
          avoid (f := dot b) (g := empty) (by intro w hw; simp [dot,empty,hw]) short]
    by_cases atB : v=b
    · subst v
      have short : m+1 < distance b a + depth a := by simpa [jointCost,distance] using ba
      rw [avoid (f := pair a b) (g := dot b) (by intro w hw; simp [pair,dot,hw]) short,
          avoid (f := dot a) (g := empty) (by intro w hw; simp [dot,empty,hw]) short,add_comm]
    have hp : pair a b v = false := by simp [pair,atA,atB]
    have ha : dot a v = false := by simp [dot,atA]
    have hb : dot b v = false := by simp [dot,atB]
    rw [walkSums,walkSums,walkSums,walkSums,hp,ha,hb]
    simp only [empty,Bool.toNat_false,Nat.zero_add,Multiset.map_id']
    rw [← Multiset.bind_add,← Multiset.bind_add]
    apply Multiset.bind_congr
    intro w hw
    have u := (adjacent_cost (Multiset.mem_coe.mp hw) a).1
    have t := (adjacent_cost (Multiset.mem_coe.mp hw) b).1
    unfold jointCost at *
    exact ih (by omega) (by omega)

end OMA.S_mo_462058.Fold
