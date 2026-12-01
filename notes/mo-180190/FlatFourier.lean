import OMAStatements.S_mo_180190

/-! A comparison with the ℓ²-ball in the coordinate supremum norm for the square,
flat-vector Fourier example from MathOverflow 180190. -/

namespace FourierCoverFlat
open OMA.S_mo_180190 Matrix Finset Set Metric
open scoped Matrix.Norms.L2Operator
noncomputable section

def flat (n : ℕ) : Fin n → ℝ := fun _ => (Real.sqrt n)⁻¹
def normalized (n : ℕ) [NeZero n] : Mat n n := (((Real.sqrt n:ℝ):ℂ)⁻¹) • fourier n n
def diag {n : ℕ} (x : Fin n → ℝ) : Mat n n := Matrix.diagonal (fun i => (x i:ℂ))

private theorem fin_cast (n : ℕ) [NeZero n] (i : Fin n) : ZMod.finEquiv n i=(i.val:ZMod n) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => exact (ZMod.natCast_zmod_val (show ZMod (n+1) from i)).symm

private theorem char_star {n : ℕ} [NeZero n] (z : ZMod n) :
    star (ZMod.stdAddChar z)=ZMod.stdAddChar (-z) := by
  rw [AddChar.map_neg_eq_inv]
  exact (Complex.inv_eq_conj (Circle.norm_coe _)).symm

private theorem gram (n : ℕ) [NeZero n] : (fourier n n)ᴴ*fourier n n = (n:ℂ) • (1:Mat n n) := by
  classical
  ext i j
  let u := ZMod.finEquiv n
  have orth := AddChar.sum_mulShift (u i-u j) (ZMod.isPrimitive_stdAddChar n)
  calc
    _ = ∑ k:Fin n, ZMod.stdAddChar (u k*(u i-u j)) := by
      rw [Matrix.mul_apply]
      apply sum_congr rfl
      intro k _
      change star (ZMod.stdAddChar (-((k.val : ZMod n)*(i.val : ZMod n)))) *
        (ZMod.stdAddChar (-((k.val : ZMod n)*(j.val : ZMod n)))) = _
      simp only [←fin_cast,char_star,neg_neg,← AddChar.map_add_eq_mul]
      congr 1
      dsimp [u]
      ring
    _ = ∑ k:ZMod n, ZMod.stdAddChar (k*(u i-u j)) := u.toEquiv.sum_comp (fun k => ZMod.stdAddChar (k*(u i-u j)))
    _ = _ := by
      rw [orth]
      by_cases ij : i=j <;> simp [ij,sub_eq_zero,u.injective.eq_iff]

theorem normalized_unitary (n : ℕ) [NeZero n] : normalized n ∈ unitary (Mat n n) := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (normalized n)ᴴ * normalized n = 1
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hq : (Real.sqrt n:ℂ)^2=(n:ℂ) := by exact_mod_cast Real.sq_sqrt (show (0:ℝ)≤n by positivity)
  have hp : (Real.sqrt n:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hn.symm)).ne'
  simp only [normalized,conjTranspose_smul,star_inv₀,Complex.star_def,Complex.conj_ofReal,
    Matrix.smul_mul,Matrix.mul_smul,gram,smul_smul]
  have hscale : ((Real.sqrt n:ℂ)⁻¹*((Real.sqrt n:ℂ)⁻¹*(n:ℂ)))=1 := by rw [← hq]; field_simp
  rw [hscale,one_smul]

theorem representation {n : ℕ} [NeZero n] (x y : Fin n → ℝ) :
    transform (flat n) (flat n) (x,y) = normalized n*diag x + diag y*normalized n := by
  classical
  ext i j
  change fourier n n i j * (((Real.sqrt n)⁻¹*x j+y i*(Real.sqrt n)⁻¹ : ℝ):ℂ) = _
  simp [diag,normalized,Matrix.add_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply]
  ring

private theorem norm_diag {n : ℕ} (x : Fin n → ℝ) : ‖diag x‖=‖x‖ := by
  simp [diag,l2_opNorm_diagonal,Pi.norm_def]

theorem norm_upper {n : ℕ} [NeZero n] (x y : Fin n → ℝ) :
    ‖transform (flat n) (flat n) (x,y)‖ ≤ ‖x‖+‖y‖ := by
  rw [representation]
  refine (norm_add_le ..).trans_eq ?_
  exact congrArg₂ (·+·) ((CStarRing.norm_mem_unitary_mul (E := Mat n n) (diag x) (normalized_unitary n)).trans (norm_diag x))
    ((CStarRing.norm_mul_mem_unitary (E := Mat n n) (diag y) (normalized_unitary n)).trans (norm_diag y))

theorem norm_slice {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    ‖transform (flat n) (flat n) (x,0)‖=‖x‖ := by
  rw [representation]
  have z : diag (0:Fin n → ℝ)=0 := by simp [diag]
  rw [z,Matrix.zero_mul,add_zero]
  exact (CStarRing.norm_mem_unitary_mul (E := Mat n n) (diag x) (normalized_unitary n)).trans (norm_diag x)

#print axioms normalized_unitary
#print axioms norm_upper
#print axioms norm_slice

abbrev Params (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

def paramBall (n : ℕ) : Set (Params n) := {p | (∑ j,(p.1 j)^2)+(∑ j,(p.2 j)^2)≤1}

def lift {n : ℕ} [NeZero n] (p : Params n) : ImageSpace (flat n) (flat n) :=
  ⟨transform (flat n) (flat n) p,p,rfl⟩

private theorem energy {n : ℕ} [NeZero n] (x y : Fin n → ℝ) (hy : ∑ j,y j=0) :
    frobSq (lift (x,y)).val = (∑ j,(x j)^2)+(∑ j,(y j)^2) := by
  let q := (Real.sqrt n)⁻¹
  have r0 : (n:ℝ)≠0 := by exact_mod_cast NeZero.ne n
  have scale : q^2*(n:ℝ)=1 := by
    dsimp [q]
    rw [inv_pow,Real.sq_sqrt (by positivity),inv_mul_cancel₀ r0]
  have entry (i j : Fin n) : ‖(lift (x,y)).val i j‖^2 = q^2*((x j)^2+2*y i*x j+(y i)^2) := by
    change ‖fourier n n i j * ((q*x j+y i*q:ℝ):ℂ)‖^2 = _
    rw [norm_mul,show ‖fourier n n i j‖=1 from Circle.norm_coe _,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    ring
  unfold frobSq
  simp_rw [entry,← mul_sum,sum_add_distrib,← mul_sum]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [← sum_mul,← mul_sum,hy,mul_zero,zero_mul,add_zero]
  linear_combination ((∑ i,(x i)^2)+(∑ j,(y j)^2))*scale

theorem coordinates {n : ℕ} [NeZero n] (X : ImageSpace (flat n) (flat n))
    (hX : X ∈ body (flat n) (flat n)) : ∃ p ∈ paramBall n, lift p=X := by
  obtain ⟨⟨x,y⟩,he⟩ := X.property
  let mean := (∑ j,y j)/(n:ℝ)
  let u := fun j => x j+mean
  let v := fun j => y j-mean
  have r0 : (n:ℝ)≠0 := by exact_mod_cast NeZero.ne n
  have hv : ∑ j,v j=0 := by
    simp [v,mean,sum_sub_distrib]
    field_simp
    ring
  have repr : lift (u,v)=X := by
    apply Subtype.ext
    rw [← he]
    ext i j
    change fourier n n i j * (((flat n i)*(x j+mean)+(y i-mean)*(flat n j):ℝ):ℂ)=
      fourier n n i j * (((flat n i)*x j+y i*(flat n j):ℝ):ℂ)
    unfold flat
    push_cast
    ring
  refine ⟨(u,v),?_,repr⟩
  change (∑ j,(u j)^2)+(∑ j,(v j)^2)≤1
  rw [← energy u v hv,repr]
  exact hX

private theorem lift_dist_le {n : ℕ} [NeZero n] (p q : Params n) : dist (lift p) (lift q) ≤ 2*dist p q := by
  rw [Prod.dist_eq]
  change dist (transform (flat n) (flat n) p) (transform (flat n) (flat n) q) ≤ _
  rw [dist_eq_norm,← map_sub]
  have h := norm_upper (p.1-q.1) (p.2-q.2)
  rw [dist_eq_norm,dist_eq_norm]
  exact h.trans (by linarith only [le_max_left ‖p.1-q.1‖ ‖p.2-q.2‖,le_max_right ‖p.1-q.1‖ ‖p.2-q.2‖])

/-- An external coordinate-supremum cover of the Euclidean parameter ball gives an
internal spectral-norm cover of the source set at four times the radius. -/
theorem cover_transfer {n : ℕ} [NeZero n] {δ : ℝ} (C : Finset (Params n))
    (hC : ∀ p ∈ paramBall n, ∃ z ∈ C, dist p z ≤ δ) :
    ∃ D, Covers (4*δ) (body (flat n) (flat n)) D ∧ D.card ≤ C.card := by
  classical
  let S := body (flat n) (flat n)
  have z0 : (0:ImageSpace (flat n) (flat n)) ∈ S := by simp [S,body,frobSq]
  have rep (z : Params n) : ∃ X ∈ S, (∃ Y ∈ S, dist Y (lift z) ≤ 2*δ) → dist X (lift z) ≤ 2*δ := by
    by_cases h : ∃ Y ∈ S, dist Y (lift z) ≤ 2*δ
    · obtain ⟨Y,hy,hd⟩ := h; exact ⟨Y,hy,fun _ => hd⟩
    · exact ⟨0,z0,fun contra => (h contra).elim⟩
  choose f hf hf' using rep
  refine ⟨C.image f,⟨?_,?_⟩,card_image_le⟩
  · intro X hx; obtain ⟨z,_,rfl⟩ := mem_image.mp hx; exact hf z
  · intro X hx
    obtain ⟨p,hp,rfl⟩ := coordinates X hx
    obtain ⟨z,hz,hd⟩ := hC p hp
    have hnear := (lift_dist_le p z).trans (by linarith only [hd] : 2*dist p z ≤ 2*δ)
    have hrep := hf' z ⟨_,hx,hnear⟩
    refine ⟨f z,mem_image_of_mem f hz,?_⟩
    have htri := dist_triangle (lift p) (lift z) (f z)
    rw [dist_comm (lift z) (f z)] at htri
    linarith

theorem slice_packing {n : ℕ} [NeZero n] {ε : ℝ} (P : Finset (Fin n → ℝ))
    (hP : ∀ x ∈ P, (∑ j,(x j)^2) ≤ 1)
    (sep : (P:Set (Fin n → ℝ)).Pairwise fun x y => 2*ε < dist x y)
    (C : Finset (ImageSpace (flat n) (flat n))) (cover : Covers ε (body (flat n) (flat n)) C) :
    P.card ≤ C.card := by
  classical
  let S (x : Fin n → ℝ) := lift (x,0)
  have hx (x) (hp:x∈P) : S x ∈ body (flat n) (flat n) := by
    change frobSq (lift (x,0)).val ≤ 1
    simpa [energy x 0 (by simp)] using hP x hp
  have chooseCenter (x : P) : ∃ c : C, dist (S x) c.val ≤ ε := by
    obtain ⟨c,hc,hd⟩ := cover.2 _ (hx x x.property)
    exact ⟨⟨c,hc⟩,hd⟩
  choose f hf using chooseCenter
  apply card_le_card_of_injective (f := f)
  intro x y eq
  apply Subtype.ext
  by_contra ne
  have hsep := sep x.property y.property ne
  have close := dist_triangle (S x) (f x).val (S y)
  have h1 := hf x
  rw [eq,dist_comm (f y).val (S y)] at close
  have ds : dist (S x) (S y)=dist x.val y.val := by
    change dist (transform (flat n) (flat n) (x.val,0)) (transform (flat n) (flat n) (y.val,0)) = _
    rw [dist_eq_norm,← map_sub]
    simpa [dist_eq_norm] using norm_slice (x.val-y.val)
  rw [ds] at close
  rw [eq] at h1
  linarith only [close,h1,hf y,hsep]

#print axioms cover_transfer
#print axioms slice_packing

end
end FourierCoverFlat
