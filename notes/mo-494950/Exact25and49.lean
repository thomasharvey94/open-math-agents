import OMAStatements.S_mo_494950
namespace CubeStrip
open MeasureTheory Set
open scoped ENNReal MeasureTheory
noncomputable section
open OMA.S_mo_494950

private def box (l w : ℝ) : Set Plane :=
  WithLp.ofLp ⁻¹' (Set.Icc (0 : Fin 2 → ℝ) ![l,w])

private theorem box_mem {l w : ℝ} {x : Plane} :
    x ∈ box l w ↔ (0 ≤ x 0 ∧ x 0 ≤ l) ∧ (0 ≤ x 1 ∧ x 1 ≤ w) := by
  change ((∀ i, 0 ≤ x i) ∧ ∀ i, x i ≤ ![l,w] i) ↔ _
  simp [Fin.forall_fin_two,and_assoc,and_left_comm]

private theorem box_closed (l w : ℝ) : IsClosed (box l w) :=
  isClosed_Icc.preimage (PiLp.continuous_ofLp 2 _)

private theorem box_compact (l w : ℝ) : IsCompact (box l w) := by
  exact (PiLp.homeomorph 2 _).isCompact_preimage.mpr isCompact_Icc

private theorem box_convex (l w : ℝ) : Convex ℝ (box l w) := by
  exact (convex_Icc _ _).linear_preimage (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap

private theorem box_interior {l w : ℝ} (hl : 0 < l) (hw : 0 < w) :
    (interior (box l w)).Nonempty := by
  let U : Set Plane := WithLp.ofLp ⁻¹' Set.univ.pi (fun i : Fin 2 => Set.Ioo (0:ℝ) (![l,w] i))
  have hu : IsOpen U := (isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)).preimage
    (PiLp.continuous_ofLp 2 _)
  have sub : U ⊆ box l w := by
    intro x hx
    have h : ∀ i, 0 < x i ∧ x i < ![l,w] i := by simpa [U,Set.mem_pi] using hx
    exact box_mem.mpr ⟨⟨(h 0).1.le,(h 0).2.le⟩,⟨(h 1).1.le,(h 1).2.le⟩⟩
  apply (show U.Nonempty from ?_).mono ((interior_maximal sub hu))
  refine ⟨WithLp.toLp 2 ![l/2,w/2],?_⟩
  simp [U,Set.mem_pi,Fin.forall_fin_two,hl,hw]

private theorem box_area {l w : ℝ} (hl : 0 ≤ l) (hw : 0 ≤ w) :
    (volume (box l w)).toReal=l*w := by
  unfold box
  rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage measurableSet_Icc.nullMeasurableSet]
  simp [Real.volume_Icc_pi,Fin.prod_univ_two,hl,hw,ENNReal.toReal_mul]

private def shift (t : ℝ) : Plane := WithLp.toLp 2 ![t,0]

private theorem cut_fold {S R : Set Plane} {g : Plane → Space} (hg : Fold S g)
    (hR : IsClosed R) (hc : Convex ℝ R) (v : Plane) (sub : ∀ x ∈ R, x+v ∈ S) :
    Fold R (fun x => g (x+v)) := by
  classical
  obtain ⟨hg,P,hP,hgP⟩ := hg
  refine ⟨hg.comp (continuous_id.add continuous_const).continuousOn sub,?_⟩
  let part (C : Set Plane) := R ∩ (fun x : Plane => x+v) ⁻¹' C
  refine ⟨P.image part,?_,?_⟩
  · ext x
    simp only [Set.mem_iUnion,Finset.mem_image]
    constructor
    · intro hx
      have hs := sub x hx
      rw [hP] at hs
      obtain ⟨C,hC⟩ := Set.mem_iUnion.mp hs
      obtain ⟨hm,hxC⟩ := Set.mem_iUnion.mp hC
      exact ⟨part C,⟨⟨C,hm,rfl⟩,hx,hxC⟩⟩
    · rintro ⟨_,⟨⟨C,_,rfl⟩,hx,_⟩⟩
      exact hx
  · intro C hC
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨hd,hcD,hgD⟩ := hgP D hD
    refine ⟨hR.inter (hd.preimage (continuous_id.add continuous_const)),?_,?_⟩
    · apply hc.inter
      intro x hx y hy a b ha hb hab
      change (a • x + b • y)+v ∈ D
      have he : a • (x+v)+b • (y+v)=(a • x+b • y)+v := by
        rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul]
      rw [← he]
      exact hcD hx hy ha hb hab
    · intro x hx y hy
      exact (hgD _ hx.2 _ hy.2).trans (dist_add_right ..)

private theorem cut_mem {n : ℕ} (hn : 0 < n) {l w : ℝ} (hl : 0 < l) (hw : 0 < w)
    (x : Plane) (hx : x ∈ box (n*l) w) :
    ∃ j : Fin n, x-shift (j.val*l) ∈ box l w := by
  have split_intervals (m : ℕ) (hm : 0 < m) (t : ℝ) (ht : 0 ≤ t) (hb : t ≤ m*l) :
      ∃ j : Fin m, j.val*l ≤ t ∧ t ≤ j.val*l+l := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases h : m*l ≤ t
      · exact ⟨⟨m,Nat.lt_succ_self _⟩,h,by push_cast at hb; linarith⟩
      · have hm' : 0 < m := by
          by_contra! hz
          have he : m=0 := by omega
          subst m
          exact h (by simpa using ht)
        obtain ⟨j,hj⟩ := ih hm' (le_of_not_ge h)
        exact ⟨j.castSucc,hj⟩
  obtain ⟨⟨h0,h1⟩,h2⟩ := box_mem.mp hx
  obtain ⟨j,lo,hi⟩ := split_intervals n hn (x 0) h0 h1
  refine ⟨j,box_mem.mpr ?_⟩
  change (0 ≤ x 0-j.val*l ∧ x 0-j.val*l ≤ l) ∧ (0 ≤ x 1-0 ∧ x 1-0 ≤ w)
  exact ⟨⟨by linarith,by linarith⟩,by simpa using h2⟩

theorem congruent_pieces {n : ℕ} (hn : 0 < n) {l w : ℝ} (hl : 0 < l) (hw : 0 < w)
    {g : Plane → Space} (hg : Fold (box (n*l) w) g)
    (covers : surface ⊆ g '' box (n*l) w) : l*w ∈ feasible n := by
  refine ⟨box l w,box_compact ..,box_convex ..,box_interior hl hw,box_area hl.le hw.le,
    fun j x => g (x+shift (j.val*l)),?_,?_⟩
  · intro j
    apply cut_fold hg (box_closed ..) (box_convex ..)
    intro x hx
    obtain ⟨⟨h0,h1⟩,h2⟩ := box_mem.mp hx
    apply box_mem.mpr
    change (0 ≤ x 0+j.val*l ∧ x 0+j.val*l ≤ n*l) ∧ (0 ≤ x 1+0 ∧ x 1+0 ≤ w)
    have hj : (j.val:ℝ)+1 ≤ n := by exact_mod_cast j.isLt
    exact ⟨⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_right hj hl.le]⟩,by simpa using h2⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := covers hy
    obtain ⟨j,hj⟩ := cut_mem hn hl hw x hx
    exact ⟨j,x-shift (j.val*l),hj,by simp⟩

end

open OMA.S_mo_494950
open Set MeasureTheory
noncomputable section
private def triple (a b c : ℝ) : Space := WithLp.toLp 2 ![a,b,c]
private def point (a b : ℝ) : Plane := WithLp.toLp 2 ![a,b]
private def clamp (t : ℝ) : ℝ := max 0 (min 1 t)
private theorem clamp_zero {t : ℝ} (h : t ≤ 0) : clamp t=0 := by
  exact max_eq_left (min_le_of_right_le h)
private theorem clamp_one {t : ℝ} (h : 1 ≤ t) : clamp t=1 := by simp [clamp,min_eq_left h]
private theorem clamp_id {t : ℝ} (h : 0 ≤ t) (hh : t ≤ 1) : clamp t=t := by
  simp [clamp,min_eq_right hh,max_eq_right h]

private def base (p : Plane) : Space :=
  triple (clamp (p 0-1)) (clamp (1-p 0)+clamp (p 0-2)) (p 1)

private theorem base0 (p : Plane) (a : 0 ≤ p 0) (b : p 0 ≤ 1) :
    base p = triple 0 (1-p 0) (p 1) := by
  simp [base,clamp_zero (show p 0 -1 ≤ 0 by linarith),
    clamp_id (show 0 ≤ 1-p 0 by linarith) (show 1-p 0 ≤ 1 by linarith),
    clamp_zero (show p 0-2 ≤ 0 by linarith)]
private theorem base1 (p : Plane) (a : 1 ≤ p 0) (b : p 0 ≤ 2) :
    base p = triple (p 0-1) 0 (p 1) := by
  simp [base,clamp_id (show 0 ≤ p 0-1 by linarith) (show p 0-1 ≤ 1 by linarith),
    clamp_zero (show 1-p 0 ≤ 0 by linarith),clamp_zero (show p 0-2 ≤ 0 by linarith)]
private theorem base2 (p : Plane) (a : 2 ≤ p 0) (b : p 0 ≤ 3) :
    base p = triple 1 (p 0-2) (p 1) := by
  simp [base,clamp_one (show 1 ≤ p 0-1 by linarith),
    clamp_zero (show 1-p 0 ≤ 0 by linarith),
    clamp_id (show 0 ≤ p 0-2 by linarith) (show p 0-2 ≤ 1 by linarith)]

private theorem dist3 (a b c x y z : ℝ) :
    dist (triple a b c) (triple x y z)=Real.sqrt ((a-x)^2+(b-y)^2+(c-z)^2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp [triple,Fin.sum_univ_three,Real.dist_eq,sq_abs,add_assoc]
private theorem dist2 (x y : Plane) :
    dist x y=Real.sqrt ((x 0-y 0)^2+(x 1-y 1)^2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two,Real.dist_eq,sq_abs]

private def panel (j : Fin 3) : Set Plane :=
  {p | (j.val:ℝ) ≤ p 0 ∧ p 0 ≤ j.val+1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1}

private theorem fold_base : Fold (box 3 1) base := by
  classical
  constructor
  · apply Continuous.continuousOn
    unfold base triple
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp [clamp] <;> fun_prop
  · refine ⟨Finset.univ.image panel,?_,?_⟩
    · ext p
      simp only [Set.mem_iUnion,Finset.mem_image,Finset.mem_univ,true_and]
      constructor
      · intro hp
        obtain ⟨⟨a,b⟩,h⟩ := box_mem.mp hp
        by_cases h₁ : p 0 ≤ 1
        · exact ⟨panel 0,⟨⟨0,rfl⟩,by exact ⟨by simpa using a,by simpa using h₁,h⟩⟩⟩
        by_cases h₂ : p 0 ≤ 2
        · exact ⟨panel 1,⟨⟨1,rfl⟩,by exact ⟨by simpa using le_of_not_ge h₁,by norm_num at *; assumption,h⟩⟩⟩
        · exact ⟨panel 2,⟨⟨2,rfl⟩,by exact ⟨by norm_num at *; linarith,by norm_num at *; assumption,h⟩⟩⟩
      · rintro ⟨_,⟨⟨j,rfl⟩,hp⟩⟩
        obtain ⟨a,b,h⟩ := hp
        apply box_mem.mpr
        fin_cases j <;> norm_num at * <;> exact ⟨⟨by linarith,by linarith⟩,h⟩
    · intro C hC
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hC
      refine ⟨?_,?_,?_⟩
      · have h0 : Continuous (fun x : Plane => x 0) := by fun_prop
        have h1 : Continuous (fun x : Plane => x 1) := by fun_prop
        exact (isClosed_le continuous_const h0).inter
          ((isClosed_le h0 continuous_const).inter
          ((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const)))
      · intro x hx y hy a b ha hb hab
        obtain ⟨x0,x1,x2,x3⟩ := hx
        obtain ⟨y0,y1,y2,y3⟩ := hy
        change (j.val:ℝ) ≤ a*x 0+b*y 0 ∧ a*x 0+b*y 0 ≤ j.val+1 ∧
          0 ≤ a*x 1+b*y 1 ∧ a*x 1+b*y 1 ≤ 1
        refine ⟨?_,?_,?_,?_⟩
        · nlinarith [mul_le_mul_of_nonneg_left x0 ha,mul_le_mul_of_nonneg_left y0 hb,
              congrArg (fun z : ℝ => z*(j.val:ℝ)) hab]
        · nlinarith [mul_le_mul_of_nonneg_left x1 ha,mul_le_mul_of_nonneg_left y1 hb,
              congrArg (fun z : ℝ => z*(j.val:ℝ)) hab]
        · positivity
        · nlinarith [mul_le_mul_of_nonneg_left x3 ha,mul_le_mul_of_nonneg_left y3 hb]
      · intro x hx y hy
        obtain ⟨a,b,_⟩ := hx
        obtain ⟨c,d,_⟩ := hy
        fin_cases j <;> norm_num at a b c d
        · rw [base0 x a b,base0 y c d,dist3,dist2];congr 1 <;> ring
        · rw [base1 x a b,base1 y c d,dist3,dist2];congr 1 <;> ring
        · rw [base2 x a b,base2 y c d,dist3,dist2];congr 1 <;> ring

private def turnA (p : Space) := triple (p 2) (1-p 1) (p 0)
private def turnB (p : Space) := triple (1-p 1) (p 2) (p 0)
private def turnC (p : Space) := triple (p 2) (1-p 0) (1-p 1)
private theorem turn_isos : Isometry turnA ∧ Isometry turnB ∧ Isometry turnC := by
  refine ⟨Isometry.of_dist_eq ?_,Isometry.of_dist_eq ?_,Isometry.of_dist_eq ?_⟩ <;> intro x y <;>
    simp only [turnA,turnB,turnC,dist3,EuclideanSpace.dist_eq x y,Fin.sum_univ_three,Real.dist_eq,sq_abs] <;>
    congr 1 <;> ring

private theorem post_fold {g : Plane → Space} {S : Set Plane} (hg : Fold S g)
    {f : Space → Space} (hf : Isometry f) : Fold S (f ∘ g) := by
  obtain ⟨hc,P,hP,hi⟩ := hg
  refine ⟨hf.continuous.comp_continuousOn hc,P,hP,?_⟩
  intro C hC
  obtain ⟨h1,h2,h3⟩ := hi C hC
  exact ⟨h1,h2, fun x hx y hy => (hf.dist_eq _ _).trans (h3 x hx y hy)⟩

end

open OMA.S_mo_494950 Set
noncomputable section

private def hinge (x : Plane) : Space := triple (max 0 (x 0)) (max 0 (-x 0)) (x 1)

private theorem raw_hinge : Fold univ hinge := by
  classical
  have cont : Continuous hinge := by
    unfold hinge triple
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  let C (s : Bool) : Set Plane := if s then {x | 0 ≤ x 0} else {x | x 0 ≤ 0}
  refine ⟨cont.continuousOn,Finset.univ.image C,?_,?_⟩
  · ext x
    simp [C,le_total]
  · intro D hD
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hD
    cases s
    · change IsClosed {x : Plane | x 0 ≤ 0} ∧ Convex ℝ {x : Plane | x 0 ≤ 0} ∧ _
      refine ⟨isClosed_le (by fun_prop) continuous_const,?_,?_⟩
      · intro x hx y hy a b ha hb hab
        change a*x 0+b*y 0 ≤ 0
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx) (mul_nonpos_of_nonneg_of_nonpos hb hy)
      · intro x hx y hy
        change x 0 ≤ 0 at hx
        change y 0 ≤ 0 at hy
        simp [hinge,max_eq_left hx,max_eq_left hy,max_eq_right (neg_nonneg.mpr hx),
          max_eq_right (neg_nonneg.mpr hy),dist3,dist2]
        congr 1 <;> ring
    · change IsClosed {x : Plane | 0 ≤ x 0} ∧ Convex ℝ {x : Plane | 0 ≤ x 0} ∧ _
      refine ⟨isClosed_le continuous_const (by fun_prop),?_,?_⟩
      · intro x hx y hy a b ha hb hab
        change 0 ≤ a*x 0+b*y 0
        exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
      · intro x hx y hy
        change 0 ≤ x 0 at hx
        change 0 ≤ y 0 at hy
        simp [hinge,max_eq_right hx,max_eq_right hy,max_eq_left (neg_nonpos.mpr hx),
          max_eq_left (neg_nonpos.mpr hy),dist3,dist2]

private def swapP (s : Bool) (p : Plane) : Plane :=
  if s then point (p 1) (p 0) else p

private theorem swap_fold (s : Bool) {g : Plane → Space} (hg : Fold univ g) :
    Fold univ (g ∘ swapP s) := by
  classical
  cases s
  · simpa [swapP,Function.comp_def] using hg
  obtain ⟨hc,P,hP,hi⟩ := hg
  let f := swapP true
  have c : Continuous f := by
    unfold f swapP point
    simp only [if_true]
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  refine ⟨hc.comp c.continuousOn (fun _ _ => trivial),P.image (fun C => f ⁻¹' C),?_,?_⟩
  · ext x
    have h : f x ∈ ⋃ C ∈ P,C := hP ▸ Set.mem_univ _
    simpa using h
  · intro C hC
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨closed,cv,iso⟩ := hi D hD
    refine ⟨closed.preimage c,?_,?_⟩
    · intro x hx y hy a b ha hb hab
      have eq : f (a • x+b • y) = a • f x+b • f y := by
        ext i
        fin_cases i <;> rfl
      change f _ ∈ D
      rw [eq]
      exact cv hx hy ha hb hab
    · intro x hx y hy
      change dist (g (f x)) (g (f y)) = _
      rw [iso _ hx _ hy,dist2,dist2]
      simp [f,swapP,point,add_comm]

structure MeshPatch where
  a : Fin 3
  b : Fin 3
  c : Fin 3
  fa : Bool
  fb : Bool
  t0 : ℤ
  u0 : ℤ
  swapped : Bool
deriving DecidableEq

private def flip (s : Bool) (x : ℝ) : ℝ := if s then 1-x else x
private theorem flip_sq (s : Bool) (a b : ℝ) : (flip s a-flip s b)^2=(a-b)^2 := by
  cases s <;> simp [flip] <;> ring
private def pull3 (d : MeshPatch) (y : Space) : Space :=
  triple (flip d.fa (y d.a)) (flip d.fb (y d.b)) (y d.c)
private def push3 (d : MeshPatch) (p : Space) : Space := WithLp.toLp 2 (fun i : Fin 3 =>
  if i=d.a then flip d.fa (p 0) else if i=d.b then flip d.fb (p 1) else p 2)

private theorem push_pull (d : MeshPatch) (hab : d.a≠d.b) (hbc : d.b≠d.c) (hca : d.c≠d.a)
    (y : Space) : push3 d (pull3 d y)=y := by
  rcases d with ⟨a,b,c,f,g,t,u,s⟩
  ext i
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases i <;>
    simp_all [push3,pull3,triple,flip] <;> split_ifs <;> ring

private theorem push_iso (d : MeshPatch) (hab : d.a≠d.b) (hbc : d.b≠d.c) (hca : d.c≠d.a) :
    Isometry (push3 d) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [EuclideanSpace.dist_eq,EuclideanSpace.dist_eq]
  congr 1
  obtain ⟨a,b,c,f,g,t,u,s⟩ := d
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp_all [push3,Fin.sum_univ_three,Real.dist_eq,sq_abs,flip_sq,add_comm,add_left_comm,add_assoc]

private def model (m : ℕ) (d : MeshPatch) (p : Plane) : Space :=
  push3 d (hinge (swapP d.swapped p + point ((d.t0:ℝ)/m) ((d.u0:ℝ)/m)))

private theorem model_fold (m : ℕ) (d : MeshPatch) (hab : d.a≠d.b) (hbc : d.b≠d.c) (hca : d.c≠d.a) :
    Fold (box (2/(m:ℝ)) (3/(m:ℝ))) (model m d) := by
  let v := point ((d.t0:ℝ)/m) ((d.u0:ℝ)/m)
  have h := cut_fold raw_hinge (R:=univ) isClosed_univ convex_univ v (fun _ _ => trivial)
  have hs := swap_fold d.swapped h
  have hp := post_fold hs (push_iso d hab hbc hca)
  have hr := cut_fold hp (box_closed (2/(m:ℝ)) (3/(m:ℝ))) (box_convex ..) 0 (fun _ _ => trivial)
  change Fold _ (fun p => push3 d (hinge (swapP d.swapped p + v)))
  simpa [Function.comp_def] using hr

end

open OMA.S_mo_494950 Set
noncomputable section

private abbrev Band := ℤ × ℤ
private abbrev GridCell (m : ℕ) := (Fin 3 × Bool) × (Fin m × Fin m)
private def coordinateBands {m : ℕ} (z : GridCell m) : Fin 3 → Band :=
  let a := z.1.1
  let side : ℤ := if z.1.2 then m else 0
  a.insertNth (side,side) ![((z.2.1.val:ℤ),z.2.1.val+1),((z.2.2.val:ℤ),z.2.2.val+1)]

private def invertBand (m : ℕ) (s : Bool) (x : Band) : Band :=
  if s then ((m:ℤ)-x.2,(m:ℤ)-x.1) else x

private def accepts {m : ℕ} (z : GridCell m) (d : MeshPatch) : Bool := Id.run do
  let bands := coordinateBands z
  let a := invertBand m d.fa (bands d.a)
  let b := invertBand m d.fb (bands d.b)
  let c := bands d.c
  return (d.a != d.b && d.b != d.c && d.c != d.a &&
    (a == (0,0) || b == (0,0)) && 0 ≤ a.1 && 0 ≤ b.1 &&
    d.t0 ≤ a.1-b.2 && a.2-b.1 ≤ d.t0+(if d.swapped then 3 else 2) &&
    d.u0 ≤ c.1 && c.2 ≤ d.u0+(if d.swapped then 2 else 3))

private def inBand (m : ℕ) (b : Band) (x : ℝ) : Prop := b.1 ≤ m*x ∧ m*x ≤ b.2

private theorem flipped_band {m : ℕ} {b : Band} {x : ℝ} (h : inBand m b x) (s : Bool) :
    inBand m (invertBand m s b) (flip s x) := by
  obtain ⟨h0,h1⟩ := h
  cases s <;> simp [inBand,invertBand,flip] at * <;> constructor <;> linarith

private theorem square_index (m : ℕ) (hm : 0 < m) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ m) :
    ∃ i : Fin m, (i.val:ℝ) ≤ x ∧ x ≤ i.val+1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : (m:ℝ) ≤ x
    · exact ⟨⟨m,Nat.lt_succ_self _⟩,h,by exact_mod_cast h1⟩
    · have hp : 0 < m := by
        by_contra! h'
        have he : m=0 := by omega
        subst m
        exact h (by simpa using h0)
      obtain ⟨i,hi⟩ := ih hp (le_of_not_ge h)
      exact ⟨i.castSucc,hi⟩

private theorem target_cell (m : ℕ) (hm : 0 < m) {y : Space} (hy : y ∈ surface) :
    ∃ z : GridCell m, ∀ k, inBand m (coordinateBands z k) (y k) := by
  obtain ⟨unit,a,ha⟩ := hy
  have ix (j : Fin 2) := square_index m hm ((m:ℝ)*y (a.succAbove j))
    (mul_nonneg (by positivity) (unit _).1)
    (by simpa using mul_le_mul_of_nonneg_left (unit (a.succAbove j)).2 (show (0:ℝ) ≤ m by positivity))
  obtain ⟨i,hi⟩ := ix 0
  obtain ⟨j,hj⟩ := ix 1
  let s := decide (y a=1)
  refine ⟨((a,s),(i,j)),?_⟩
  intro k
  by_cases eq : k=a
  · subst k
    rcases ha with h|h <;> simp [inBand,coordinateBands,Fin.insertNth_apply_same,s,h]
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq eq
    fin_cases k
    · simpa [inBand,coordinateBands,Fin.insertNth_apply_succAbove] using hi
    · simpa [inBand,coordinateBands,Fin.insertNth_apply_succAbove] using hj

private theorem cell_preimage {m : ℕ} (hm : 0 < m) (d : MeshPatch) (z : GridCell m)
    (h : accepts z d=true) (y : Space) (hy : ∀ k, inBand m (coordinateBands z k) (y k)) :
    ∃ x ∈ box (2/(m:ℝ)) (3/(m:ℝ)), model m d x=y := by
  let A := invertBand m d.fa (coordinateBands z d.a)
  let B := invertBand m d.fb (coordinateBands z d.b)
  let C := coordinateBands z d.c
  have ok : d.a≠d.b ∧ d.b≠d.c ∧ d.c≠d.a ∧ (A=(0,0) ∨ B=(0,0)) ∧ 0≤A.1 ∧
      0≤B.1 ∧ d.t0 ≤ A.1-B.2 ∧ A.2-B.1 ≤ d.t0+(if d.swapped then 3 else 2) ∧
      d.u0 ≤ C.1 ∧ C.2 ≤ d.u0+(if d.swapped then 2 else 3) := by
    simpa [accepts,A,B,C,and_assoc] using h
  obtain ⟨hab,hbc,hca,hz,ha,hb,ht0,ht1,hu0,hu1⟩ := ok
  let p := pull3 d y
  have hA : inBand m A (p 0) := flipped_band (hy d.a) d.fa
  have hB : inBand m B (p 1) := flipped_band (hy d.b) d.fb
  have hC : inBand m C (p 2) := hy d.c
  obtain ⟨a0,a1⟩ := hA
  obtain ⟨b0,b1⟩ := hB
  obtain ⟨c0,c1⟩ := hC
  have mr : (0:ℝ) < m := by exact_mod_cast hm
  have pa : 0 ≤ p 0 := by
    have h' : (0:ℝ) ≤ A.1 := by exact_mod_cast ha
    by_contra! hn; nlinarith [mul_neg_of_pos_of_neg mr hn]
  have pb : 0 ≤ p 1 := by
    have h' : (0:ℝ) ≤ B.1 := by exact_mod_cast hb
    by_contra! hn; nlinarith [mul_neg_of_pos_of_neg mr hn]
  have pz : p 0=0 ∨ p 1=0 := by
    rcases hz with h|h
    · left; rw [h] at a0 a1;norm_num at a0 a1
      rcases mul_eq_zero.mp (le_antisymm a1 a0) with hm|hp
      · linarith
      · exact hp
    · right; rw [h] at b0 b1;norm_num at b0 b1
      rcases mul_eq_zero.mp (le_antisymm b1 b0) with hm|hp
      · linarith
      · exact hp
  let t : ℝ := p 0-p 1-(d.t0:ℝ)/m
  let u : ℝ := p 2-(d.u0:ℝ)/m
  have ht : 0 ≤ t ∧ t ≤ ((if d.swapped then 3 else 2):ℝ)/m := by
    have l : (d.t0:ℝ) ≤ (A.1:ℝ)-B.2 := by exact_mod_cast ht0
    have v : (A.2:ℝ)-B.1 ≤ d.t0+((if d.swapped then 3 else 2):ℝ) := by
      cases e : d.swapped <;> simp [e] at ht1 ⊢ <;> exact_mod_cast ht1
    dsimp [t]
    constructor
    · field_simp [mr.ne',mr] <;> nlinarith
    · field_simp [mr.ne',mr] <;> nlinarith
  have hu : 0 ≤ u ∧ u ≤ ((if d.swapped then 2 else 3):ℝ)/m := by
    have l : (d.u0:ℝ) ≤ C.1 := by exact_mod_cast hu0
    have v : (C.2:ℝ) ≤ d.u0+((if d.swapped then 2 else 3):ℝ) := by
      cases e : d.swapped <;> simp [e] at hu1 ⊢ <;> exact_mod_cast hu1
    dsimp [u]
    constructor
    · field_simp [mr.ne',mr] <;> nlinarith
    · field_simp [mr.ne',mr] <;> nlinarith
  refine ⟨swapP d.swapped (point t u),box_mem.mpr ?_,?_⟩
  · cases e : d.swapped <;> simp [e,swapP,point] at ht hu ⊢ <;> exact ⟨by assumption,by assumption⟩
  · have he : swapP d.swapped (swapP d.swapped (point t u)) + point ((d.t0:ℝ)/m) ((d.u0:ℝ)/m)
        = point (p 0-p 1) (p 2) := by
      cases e : d.swapped <;> ext i <;> fin_cases i <;> simp [swapP,point,t,u]
    rw [model,he]
    have h' : hinge (point (p 0-p 1) (p 2))=p := by
      ext i
      rcases pz with h|h <;> fin_cases i <;> simp [hinge,point,triple,h,pa,pb]
    rw [h']
    exact push_pull d hab hbc hca y

end

open OMA.S_mo_494950 Set
noncomputable section

private theorem valid_mesh (m : ℕ) (hm : 0 < m) (patch : Fin (m*m) → MeshPatch)
    (tile : GridCell m → Fin (m*m))
    (valid : ∀ i, (patch i).a ≠ (patch i).b ∧ (patch i).b ≠ (patch i).c ∧ (patch i).c ≠ (patch i).a)
    (covers : ∀ z, accepts z (patch (tile z))=true) :
    6/((m*m:ℕ):ℝ) ∈ feasible (m*m) := by
  have hr : (0:ℝ) < m := by exact_mod_cast hm
  refine ⟨box (2/(m:ℝ)) (3/(m:ℝ)),box_compact ..,box_convex ..,box_interior (by positivity) (by positivity),?_,
    fun i => model m (patch i),?_,?_⟩
  · rw [box_area (by positivity) (by positivity)]
    push_cast
    field_simp
    <;> ring
  · intro i
    exact model_fold m _ (valid i).1 (valid i).2.1 (valid i).2.2
  · intro y hy
    obtain ⟨z,hz⟩ := target_cell m hm hy
    exact ⟨tile z,cell_preimage hm _ z (covers z) y hz⟩

private def pieces5 : Array MeshPatch := #[
  ⟨0,1,2,false,false,(-2),0,false⟩,
  ⟨0,1,2,false,false,(-1),3,true⟩,
  ⟨0,1,2,false,false,(-4),3,true⟩,
  ⟨0,1,2,false,false,(-4),0,false⟩,
  ⟨0,1,2,false,true,(-1),0,true⟩,
  ⟨0,1,2,false,true,(-1),2,false⟩,
  ⟨1,0,2,false,false,(-2),0,false⟩,
  ⟨2,0,1,false,false,(-2),0,false⟩,
  ⟨2,0,1,false,false,(-3),3,true⟩,
  ⟨2,0,1,true,false,(-3),0,true⟩,
  ⟨2,0,1,true,false,(-2),2,false⟩,
  ⟨1,0,2,true,false,(-3),2,false⟩,
  ⟨1,0,2,true,false,(-5),0,true⟩,
  ⟨1,0,2,false,false,(-5),3,true⟩,
  ⟨1,0,2,false,false,(-5),1,true⟩,
  ⟨1,2,0,false,false,(-1),2,false⟩,
  ⟨2,0,1,false,false,(-5),1,true⟩,
  ⟨0,2,1,true,false,(-1),3,true⟩,
  ⟨2,0,1,true,false,(-4),2,false⟩,
  ⟨0,2,1,true,true,(-1),0,true⟩,
  ⟨1,0,2,true,false,(-5),2,false⟩,
  ⟨0,2,1,true,true,(-1),2,false⟩,
  ⟨0,1,2,true,false,(-3),0,true⟩,
  ⟨0,1,2,true,false,(-3),2,true⟩,
  ⟨0,1,2,true,false,(-5),1,false⟩
]

private def owner5 : Array (Fin 25) := #[
  0,0,0,1,1,
  0,0,0,2,2,
  3,3,3,2,2,
  3,3,3,2,2,
  4,4,5,5,5,
  22,22,23,23,19,
  22,22,23,23,19,
  22,22,23,23,21,
  17,24,24,24,21,
  17,24,24,24,21,
  6,6,6,1,1,
  6,6,6,1,1,
  15,14,14,13,13,
  15,14,14,13,13,
  15,14,14,13,13,
  4,4,5,5,5,
  4,4,11,11,11,
  12,12,11,11,11,
  12,12,20,20,20,
  12,12,20,20,20,
  7,7,7,8,8,
  7,7,7,8,8,
  15,16,16,8,8,
  15,16,16,17,17,
  15,16,16,17,17,
  9,9,10,10,10,
  9,9,10,10,10,
  9,9,18,18,18,
  19,19,18,18,18,
  19,19,21,21,21
]

private def layout5 (i : Fin 25) : MeshPatch := pieces5[i.val]?.getD ⟨0,1,2,false,false,0,0,false⟩
private def lookup5 (z : GridCell 5) : Fin 25 :=
  owner5[((z.1.1.val*2+(if z.1.2 then 1 else 0))*5+z.2.1.val)*5+z.2.2.val]?.getD 0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 4000000 in
private theorem exhaustive5 : ∀ z : GridCell 5, accepts z (layout5 (lookup5 z))=true := by decide

set_option maxRecDepth 60000 in
theorem exact_25 : 6/25 ∈ feasible 25 := by
  exact valid_mesh 5 (by decide) layout5 lookup5 (by decide) exhaustive5

private def pieces7 : Array MeshPatch := #[
  ⟨0,1,2,false,false,(-2),0,false⟩,
  ⟨0,1,2,false,false,(-1),3,true⟩,
  ⟨0,1,2,false,false,(-4),3,true⟩,
  ⟨0,1,2,false,false,(-5),1,true⟩,
  ⟨0,2,1,false,false,(-1),2,false⟩,
  ⟨0,1,2,false,false,(-7),3,true⟩,
  ⟨0,1,2,false,false,(-7),0,false⟩,
  ⟨1,0,2,false,false,(-2),0,false⟩,
  ⟨2,0,1,false,false,(-3),0,true⟩,
  ⟨2,0,1,false,false,(-3),5,true⟩,
  ⟨1,0,2,true,false,(-3),0,true⟩,
  ⟨1,0,2,true,false,(-3),2,true⟩,
  ⟨1,0,2,true,false,(-3),4,true⟩,
  ⟨0,1,2,false,false,(-7),5,true⟩,
  ⟨0,1,2,false,false,(-4),5,true⟩,
  ⟨0,1,2,false,false,(-1),5,true⟩,
  ⟨2,0,1,true,false,(-3),0,true⟩,
  ⟨2,0,1,true,false,(-3),2,true⟩,
  ⟨2,0,1,true,false,(-3),4,true⟩,
  ⟨1,2,0,true,true,(-1),0,false⟩,
  ⟨2,0,1,false,false,(-3),2,false⟩,
  ⟨1,0,2,false,false,(-4),0,false⟩,
  ⟨1,0,2,false,false,(-5),3,true⟩,
  ⟨1,0,2,false,false,(-5),5,true⟩,
  ⟨2,0,1,false,false,(-5),0,false⟩,
  ⟨2,0,1,true,false,(-5),0,false⟩,
  ⟨2,0,1,false,false,(-5),3,false⟩,
  ⟨2,0,1,true,false,(-5),3,false⟩,
  ⟨1,2,0,true,false,(-2),3,true⟩,
  ⟨1,2,0,true,true,(-2),3,true⟩,
  ⟨1,0,2,true,false,(-5),2,false⟩,
  ⟨1,0,2,false,false,(-6),0,false⟩,
  ⟨0,1,2,true,false,(-1),3,true⟩,
  ⟨1,2,0,false,true,(-2),5,true⟩,
  ⟨0,1,2,true,false,(-3),5,true⟩,
  ⟨2,0,1,true,false,(-7),1,false⟩,
  ⟨2,0,1,false,false,(-7),0,false⟩,
  ⟨2,0,1,false,false,(-7),3,false⟩,
  ⟨1,2,0,true,false,(-2),5,true⟩,
  ⟨2,0,1,true,false,(-7),4,false⟩,
  ⟨1,0,2,true,false,(-7),2,false⟩,
  ⟨0,1,2,true,true,(-1),5,true⟩,
  ⟨0,1,2,true,false,(-1),0,false⟩,
  ⟨0,1,2,true,false,(-4),0,true⟩,
  ⟨0,1,2,true,false,(-3),2,false⟩,
  ⟨0,1,2,true,false,(-5),2,false⟩,
  ⟨0,1,2,true,false,(-6),5,true⟩,
  ⟨0,1,2,true,false,(-7),0,true⟩,
  ⟨0,1,2,true,false,(-7),2,false⟩
]

private def owner7 : Array (Fin 49) := #[
  0,0,0,1,1,15,15,
  0,0,0,2,2,14,14,
  4,3,3,2,2,14,14,
  4,3,3,2,2,14,14,
  4,3,3,5,5,13,13,
  6,6,6,5,5,13,13,
  6,6,6,5,5,13,13,
  42,42,42,32,32,34,34,
  43,43,44,44,44,34,34,
  43,43,44,44,44,34,34,
  43,43,45,45,45,46,46,
  47,47,45,45,45,46,46,
  47,47,48,48,48,46,46,
  47,47,48,48,48,41,41,
  7,7,7,1,1,15,15,
  7,7,7,1,1,15,15,
  21,21,21,22,22,23,23,
  21,21,21,22,22,23,23,
  31,31,31,22,22,23,23,
  31,31,31,32,32,33,33,
  42,42,42,32,32,33,33,
  10,10,11,11,12,12,19,
  10,10,11,11,12,12,19,
  10,10,11,11,12,12,19,
  28,28,30,30,30,29,29,
  28,28,30,30,30,29,29,
  38,38,40,40,40,41,41,
  38,38,40,40,40,41,41,
  8,8,4,4,4,9,9,
  8,8,20,20,20,9,9,
  8,8,20,20,20,9,9,
  24,24,24,26,26,26,28,
  24,24,24,26,26,26,28,
  36,36,36,37,37,37,38,
  36,36,36,37,37,37,38,
  16,16,17,17,18,18,19,
  16,16,17,17,18,18,19,
  16,16,17,17,18,18,19,
  25,25,25,27,27,27,29,
  25,25,25,27,27,27,29,
  33,35,35,35,39,39,39,
  33,35,35,35,39,39,39
]

private def layout7 (i : Fin 49) : MeshPatch := pieces7[i.val]?.getD ⟨0,1,2,false,false,0,0,false⟩
private def lookup7 (z : GridCell 7) : Fin 49 :=
  owner7[((z.1.1.val*2+(if z.1.2 then 1 else 0))*7+z.2.1.val)*7+z.2.2.val]?.getD 0

set_option maxRecDepth 60000 in
set_option maxHeartbeats 4000000 in
private theorem exhaustive7 : ∀ z : GridCell 7, accepts z (layout7 (lookup7 z))=true := by decide

set_option maxRecDepth 60000 in
theorem exact_49 : 6/49 ∈ feasible 49 := by
  exact valid_mesh 7 (by decide) layout7 lookup7 (by decide) exhaustive7

end

end CubeStrip
