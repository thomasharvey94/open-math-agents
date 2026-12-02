import OMAReductions.R_mo_494950_R1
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

open OMA.S_mo_494950 Set
noncomputable section

/-- For the even-mesh construction only a single folded rectangle and its area
    estimate remain as geometric input. Division into n identical sheets and
    the quantified approximation claim are consequences. -/
theorem approx_of_even_strips
    (wrap : ∀ k : ℕ, 0 < k → ∃ L : ℝ, 0 < L ∧ L/(2*k) ≤ 6+12/(2*k) ∧
       ∃ g : Plane → Space, Fold (box L (1/(2*k))) g ∧ surface ⊆ g '' box L (1/(2*k))) :
    OMA.R_mo_494950_R1.H2 := by
  intro n hn ε hε
  have nr : (0:ℝ)<n := by exact_mod_cast hn
  obtain ⟨k,hk⟩ := exists_nat_gt (12/(ε*n))
  have ep : 0 < ε*(n:ℝ) := mul_pos hε nr
  have k0 : (0:ℝ)<k := lt_trans (by positivity) hk
  have kn : 0<k := by exact_mod_cast k0
  have k2 : (0:ℝ)<2*k := by positivity
  have small : 12/(2*(k:ℝ)) < ε*n := by
    apply (div_lt_iff₀ k2).mpr
    have h := (div_lt_iff₀ ep).mp hk
    nlinarith [mul_pos k0 ep]
  obtain ⟨L,hL,area,g,fold,cover⟩ := wrap k kn
  let l := L/n
  have eqL : (n:ℝ)*l=L := by dsimp [l];field_simp
  have ok := congruent_pieces hn (l:=l) (w:=1/(2*k)) (g:=g)
    (by dsimp [l];positivity) (by positivity) (by simpa only [eqL] using fold) (by simpa only [eqL] using cover)
  refine ⟨_,ok,?_⟩
  have area' : l*(1/(2*k))=(L/(2*k))/n := by dsimp [l];ring
  rw [area']
  apply (div_lt_iff₀ nr).mpr
  have cancel : (6/(n:ℝ)+ε)*n=6+ε*n := by field_simp
  rw [cancel]
  linarith

end
end CubeStrip


