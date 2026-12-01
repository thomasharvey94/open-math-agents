import OMAStatements.S_mo_486106

namespace OMA.S_mo_486106

open Matrix Finset

private theorem compressed_entry {n r : ℕ} (X Y : Matrix (Fin r) (Fin n) ℂ)
    (i j : Fin n) (k l : Fin r) :
    (X * Matrix.single i j (1:ℂ) * Y.transpose) k l = X k i * Y l j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp
  · intro b _ h
    simp [Matrix.mul_single_apply_of_ne, h]
  · simp

private theorem edge_scalar {n r : ℕ} (hr : 2 ≤ r) (X Y : Matrix (Fin r) (Fin n) ℂ)
    (i j : Fin n) (c : ℂ) (h : X * Matrix.single i j (1:ℂ) * Y.transpose = c • (1 : Square r)) :
    c = 0 := by
  let a : Fin r := ⟨0,by omega⟩
  let b : Fin r := ⟨1,by omega⟩
  have hab : a ≠ b := by intro e; have := congrArg Fin.val e; simp [a,b] at this
  have d (k : Fin r) : X k i * Y k j = c := by
    simpa [compressed_entry] using congrFun (congrFun h k) k
  have f : X a i * Y b j = 0 := by
    simpa [compressed_entry,Matrix.one_apply,hab] using congrFun (congrFun h a) b
  rcases mul_eq_zero.mp f with hx | hy
  · simpa [hx] using (d a).symm
  · simpa [hy] using (d b).symm

private theorem independent_of_feasible {n r : ℕ} (hr : 2 ≤ r)
    (G : SimpleGraph (Fin n)) (h : feasible (graphFamily G) r) :
    ∃ S : Finset (Fin n), S.card=r ∧ G.IsIndepSet (S : Set (Fin n)) := by
  classical
  obtain ⟨X,Y,hscalar,A,hA,hidentity⟩ := h
  have edge (i j : Fin n) (hij : G.Adj i j) : X * Matrix.single i j (1:ℂ) * Y.transpose = 0 := by
    obtain ⟨c,hc⟩ := hscalar _ (Or.inr ⟨i,j,hij,rfl⟩)
    simpa [edge_scalar hr X Y i j c hc] using hc
  have hXY : X*Y.transpose = 1 := by
    rcases hA with rfl | ⟨i,j,hij,rfl⟩
    · simpa using hidentity
    · have e := (edge i j hij).symm.trans hidentity
      let u : Fin r := ⟨0,by omega⟩
      simpa using congrFun (congrFun e u) u
  let B : Finset (Fin n) := univ.filter fun i => (∃ k, X k i ≠ 0) ∧ ∃ l, Y l i ≠ 0
  have memB (i : Fin n) : i ∈ B ↔ (∃ k, X k i ≠ 0) ∧ ∃ l, Y l i ≠ 0 := by simp [B]
  let U := X.submatrix id (fun i : B => i.val)
  let V := Y.submatrix id (fun i : B => i.val)
  have product : U*V.transpose = X*Y.transpose := by
    ext k l
    simp only [U,V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,id_eq]
    apply (Finset.sum_attach B (fun i => X k i * Y l i)).trans
    apply Finset.sum_subset (Finset.subset_univ B)
    intro i _ hi
    by_contra hn
    apply hi ((memB i).mpr ⟨⟨k,left_ne_zero_of_mul hn⟩,⟨l,right_ne_zero_of_mul hn⟩⟩)
  have count : r ≤ B.card := by
    calc
      r = (1 : Square r).rank := by simp
      _ = (U*V.transpose).rank := congrArg Matrix.rank (product.trans hXY).symm
      _ ≤ U.rank := Matrix.rank_mul_le_left U V.transpose
      _ ≤ Fintype.card B := U.rank_le_card_width
      _ = B.card := Fintype.card_coe _
  obtain ⟨S,hSB,hcard⟩ := Finset.exists_subset_card_eq count
  refine ⟨S,hcard,G.isIndepSet_iff.mpr ?_⟩
  intro i hi j hj _ hij
  obtain ⟨⟨k,hk⟩,_⟩ := (memB _).mp (hSB hi)
  obtain ⟨_,⟨l,hl⟩⟩ := (memB _).mp (hSB hj)
  exact (mul_ne_zero hk hl) (by simpa [compressed_entry] using congrFun (congrFun (edge i j hij) k) l)

private theorem feasible_of_independent {n r : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (hcard : S.card=r) (hS : G.IsIndepSet (S : Set (Fin n))) :
    feasible (graphFamily G) r := by
  classical
  let e := (Finset.equivFinOfCardEq hcard).symm
  let f (k : Fin r) : Fin n := (e k).val
  have inj : Function.Injective f := fun _ _ eq => e.injective (Subtype.ext eq)
  let P : Matrix (Fin r) (Fin n) ℂ := Matrix.of fun k i => if f k=i then 1 else 0
  have PI : P * (1 : Square n) * P.transpose = 1 := by
    rw [Matrix.mul_one]
    ext k l
    by_cases hkl : k=l
    · subst l
      simp [P,Matrix.mul_apply,eq_comm]
    · have hne := inj.ne hkl
      simp [P,Matrix.mul_apply,eq_comm,hkl,hne]
  refine ⟨P,P,?_,1,Or.inl rfl,PI⟩
  intro A hA
  rcases hA with rfl | ⟨i,j,hij,rfl⟩
  · exact ⟨1,by simpa using PI⟩
  · refine ⟨0,?_⟩
    ext k l
    rw [compressed_entry]
    have hboth : ¬(f k=i ∧ f l=j) := by
      rintro ⟨rfl,rfl⟩
      exact (G.isIndepSet_iff.mp hS (e k).property (e l).property hij.ne) hij
    by_cases hk : f k=i
    · have hl : f l ≠ j := fun hl => hboth ⟨hk,hl⟩
      simp [P,hl]
    · simp [P,hk]

end OMA.S_mo_486106

open OMA.S_mo_486106 in
theorem OMA.solution : type_of% @OMA.S_mo_486106.main := by
  intro n r hr hn G
  refine ⟨?_,independent_of_feasible hr G,?_⟩
  · intro A hA hzero
    rcases hA with rfl | ⟨i,j,_,rfl⟩
    · let u : Fin n := ⟨0,by omega⟩
      simpa using congrFun (congrFun hzero u) u
    · simpa using congrFun (congrFun hzero i) j
  · rintro ⟨S,c,hS⟩
    exact feasible_of_independent G S c hS
