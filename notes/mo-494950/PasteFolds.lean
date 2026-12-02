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

open OMA.S_mo_494950 Set MeasureTheory
noncomputable section

/-- Folded faces can be joined whenever their maps agree on all common seams. -/
theorem paste_folds {ι : Type*} [Fintype ι] (D : ι → Set Plane) (g : ι → Plane → Space)
    (closed : ∀ i, IsClosed (D i)) (folds : ∀ i,Fold (D i) (g i))
    (seams : ∀ i j x, x ∈ D i → x ∈ D j → g i x=g j x) :
    ∃ G, Fold (⋃ i,D i) G ∧ ∀ i, EqOn G (g i) (D i) := by
  classical
  let G (x : Plane) := if hx : ∃ i,x ∈ D i then g hx.choose x else 0
  have agrees (i : ι) : EqOn G (g i) (D i) := by
    intro x hx
    have he : ∃ j,x ∈ D j := ⟨i,hx⟩
    simpa only [G,dif_pos he] using seams he.choose i x he.choose_spec hx
  refine ⟨G,⟨?_,?_⟩,agrees⟩
  · apply (locallyFinite_of_finite D).continuousOn_iUnion closed
    intro i
    exact (folds i).1.congr (agrees i)
  · choose P cover good using fun i => (folds i).2
    let allP := Finset.univ.biUnion P
    refine ⟨allP,?_,?_⟩
    · ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨i,hi⟩
        rw [cover i] at hi
        obtain ⟨C,hC⟩ := Set.mem_iUnion.mp hi
        obtain ⟨hm,mx⟩ := Set.mem_iUnion.mp hC
        exact ⟨C,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hm⟩,mx⟩
      · rintro ⟨C,hm,mx⟩
        obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hm
        exact ⟨i,by rw [cover i];exact Set.mem_iUnion.mpr ⟨C,Set.mem_iUnion.mpr ⟨hi,mx⟩⟩⟩
    · intro C hC
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hC
      obtain ⟨cl,cv,iso⟩ := good i C hi
      have sub : C ⊆ D i := by
        rw [cover i]
        intro x hx
        exact Set.mem_iUnion.mpr ⟨C,Set.mem_iUnion.mpr ⟨hi,hx⟩⟩
      refine ⟨cl,cv,?_⟩
      intro x hx y hy
      rw [agrees i (sub hx),agrees i (sub hy)]
      exact iso x hx y hy

private def diag (p : Plane) : Space := triple (min (p 0) (p 1)) (max (p 0) (p 1)) 0

/-- A diagonal fold sends opposite ordered seams to adjacent sides of a unit square. -/
theorem diagonal_fold : Fold univ diag := by
  classical
  let C (s : Bool) : Set Plane := if s then {p | p 0 ≤ p 1} else {p | p 1 ≤ p 0}
  have c0 : Continuous (fun p : Plane => p 0) := by fun_prop
  have c1 : Continuous (fun p : Plane => p 1) := by fun_prop
  have cg : Continuous diag := by
    unfold diag triple
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  refine ⟨cg.continuousOn,Finset.univ.image C,?_,?_⟩
  · ext x
    simp [C,le_total]
  · intro D hD
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hD
    cases s
    · refine ⟨isClosed_le c1 c0,?_,?_⟩
      · intro x hx y hy a b ha hb hab
        exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      · intro x hx y hy
        change x 1 ≤ x 0 at hx
        change y 1 ≤ y 0 at hy
        simp [diag,min_eq_right hx,max_eq_left hx,min_eq_right hy,max_eq_left hy,dist3,dist2,add_comm]
    · refine ⟨isClosed_le c0 c1,?_,?_⟩
      · intro x hx y hy a b ha hb hab
        exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      · intro x hx y hy
        change x 0 ≤ x 1 at hx
        change y 0 ≤ y 1 at hy
        simp [diag,min_eq_left hx,max_eq_right hx,min_eq_left hy,max_eq_right hy,dist3,dist2]

end

end CubeStrip
