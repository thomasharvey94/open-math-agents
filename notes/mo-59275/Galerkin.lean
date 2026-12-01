import Mathlib

/-! A residual-minimizing finite-section method for Szopa's MathOverflow 59275.
The real Hilbert inner product is used to fix the kernel direction. -/

namespace FiniteSectionRepair
open Filter
open scoped RealInnerProductSpace Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Op (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E →L[ℝ] E

/-- A compact perturbation of the identity with a one-dimensional kernel is
bounded below on its orthogonal complement, including in the non-self-adjoint case. -/
theorem gap (A T : Op E) (ht : ∀ x,T x=x+A x) (compact : IsCompactOperator A)
    (v : E) (hv : ‖v‖=1) (ker : ∀ x,T x=0 → ∃ t : ℝ,x=t • v) :
    ∃ γ : ℝ, 0<γ ∧ ∀ z, ⟪v,z⟫=0 → γ*‖z‖ ≤ ‖T z‖ := by
  by_contra! bad
  obtain ⟨φ,_,pos,lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have chooseUnit (n : ℕ) : ∃ x : E, ⟪v,x⟫=0 ∧ ‖x‖=1 ∧ ‖T x‖ < φ n := by
    obtain ⟨y,orth,small⟩ := bad (φ n) (pos n)
    have hy : 0<‖y‖ := by
      by_contra! h
      have := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
      subst y
      simp at small
    refine ⟨‖y‖⁻¹ • y,by simp [inner_smul_right,orth],?_,?_⟩
    · simp [norm_smul,hy.ne']
    · rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hy),← div_eq_inv_mul]
      exact (div_lt_iff₀ hy).mpr small
  choose x orth unit small using chooseUnit
  have tozero : Tendsto (fun n => T (x n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (small n).le) lim
  obtain ⟨K,hK,im⟩ := compact.image_closedBall_subset_compact 1
  obtain ⟨y,_,s,hs,hs'⟩ := hK.tendsto_subseq (x:=fun n => A (x n))
    (fun n => im ⟨x n,by simp [unit],rfl⟩)
  have t0 := tozero.comp hs.tendsto_atTop
  have conv : Tendsto (fun n => x (s n)) atTop (𝓝 (-y)) := by
    simpa [Function.comp_def,ht] using t0.sub hs'
  have yunit : ‖-y‖=1 := tendsto_nhds_unique conv.norm (by simp [unit])
  have yo : ⟪v,-y⟫=0 := tendsto_nhds_unique (tendsto_const_nhds.inner conv)
    (by simp [orth])
  have yk : T (-y)=0 := tendsto_nhds_unique (T.continuous.continuousAt.tendsto.comp conv) t0
  obtain ⟨t,eq⟩ := ker _ yk
  rw [eq,inner_smul_right,real_inner_self_eq_norm_sq,hv] at yo
  have ht0 : t=0 := by simpa using yo
  simp [eq,ht0] at yunit

def tail (P : Op E) : Op E := ContinuousLinearMap.id ℝ E-P

/-- Here minres is the homogeneous minimizing property of a unit right singular
vector for the compression of T to the range of P. -/
theorem estimate (A T P : Op E) (ht : ∀ x,T x=x+A x)
    (proj : ∀ x,P (P x)=P x) (contract : ∀ x,‖P x‖≤‖x‖) (v w : E)
    (hv : ‖v‖=1) (hw : ‖w‖=1) (zw : P w=w) (tv : T v=0) (pv : 0<‖P v‖)
    (minres : ∀ x, P x=x → ‖P (T w)‖*‖x‖≤‖P (T x)‖)
    (γ : ℝ) (bound : ∀ z,⟪v,z⟫=0 → γ*‖z‖≤‖T z‖) :
    (γ-‖(tail P).comp A‖)*‖w-⟪v,w⟫ • v‖ ≤
      (1+‖T‖/‖P v‖)*‖v-P v‖ := by
  let t := ⟪v,w⟫
  let z := w-t • v
  have orth : ⟪v,z⟫=0 := by simp [z,t,inner_sub_right,inner_smul_right,hv]
  have decomp : z+t • v=w := sub_add_cancel _ _
  have hz : T z=T w := by simp [z,tv]
  have hr : ‖P (T w)‖ ≤ ‖T‖/‖P v‖*‖v-P v‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ pv]
    calc
      _ ≤ ‖P (T (P v))‖ := minres _ (proj _)
      _ ≤ ‖T (P v)‖ := contract _
      _ = ‖T (v-P v)‖ := by simp [tv]
      _ ≤ ‖T‖*‖v-P v‖ := T.le_opNorm _
  have hav : A v = -v := by
    have e := ht v
    rw [tv] at e
    exact eq_neg_of_add_eq_zero_left (add_comm (A v) v ▸ e.symm)
  have high (x : E) : tail P x=x-P x := rfl
  have split : tail P (T w) = (tail P).comp A z - t • (v-P v) := by
    rw [ht,map_add,high w,zw,sub_self,zero_add,← decomp,map_add,map_smul,map_add,map_smul,hav,map_neg,high]
    simp only [ContinuousLinearMap.comp_apply,high,smul_neg,sub_eq_add_neg]
  have ht1 : ‖t‖≤1 := by simpa [t,Real.norm_eq_abs,hv,hw] using abs_real_inner_le_norm v w
  have highBound : ‖T w-P (T w)‖ ≤ ‖(tail P).comp A‖*‖z‖+‖v-P v‖ := by
    rw [← high,split]
    calc
      _ ≤ ‖(tail P).comp A z‖+‖t • (v-P v)‖ := norm_sub_le _ _
      _ ≤ _ := by rw [norm_smul]; gcongr; exact ((tail P).comp A).le_opNorm _; exact mul_le_of_le_one_left (norm_nonneg _) ht1
  have whole := norm_le_norm_add_norm_sub (P (T w)) (T w)
  rw [norm_sub_rev] at whole
  have low := bound z orth
  rw [hz] at low
  change (γ-‖(tail P).comp A‖)*‖z‖ ≤ _
  linarith only [low,whole,hr,highBound]

theorem compact_tail (A : Op E) (compact : IsCompactOperator A) (P : ℕ → Op E)
    (contract : ∀ n x,‖P n x‖ ≤ ‖x‖) (strong : ∀ x,Tendsto (fun n => P n x) atTop (𝓝 x)) :
    Tendsto (fun n => ‖(tail (P n)).comp A‖) atTop (𝓝 0) := by
  obtain ⟨K,hK,im⟩ := compact.image_closedBall_subset_compact 1
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨C,_,finite,net⟩ := Metric.finite_approx_of_totallyBounded hK.totallyBounded (ε/8) (by positivity)
  have uniform : ∀ᶠ n in atTop, ∀ y ∈ C, dist (P n y) y < ε/8 :=
    finite.eventually_all.mpr (fun y _ => Metric.tendsto_nhds.mp (strong y) _ (by positivity))
  filter_upwards [uniform] with n unif
  simp only [dist_zero_right,Real.norm_of_nonneg (norm_nonneg _)]
  apply lt_of_le_of_lt (b:=ε/2) _ (by linarith)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro x hx
  have ax := net (im ⟨x,by simp [hx],rfl⟩)
  simp only [Set.mem_iUnion,exists_prop,Metric.mem_ball] at ax
  obtain ⟨y,hy,near⟩ := ax
  have hp := unif y hy
  rw [dist_eq_norm] at near hp
  change ‖A x-y‖ < ε/8 at near
  have id : A x-P n (A x) = (A x-y) + (y-P n y) - P n (A x-y) := by rw [map_sub]; abel
  change ‖A x - P n (A x)‖ ≤ ε/2
  rw [id]
  have := norm_sub_le ((A x-y)+(y-P n y)) (P n (A x-y))
  have add := norm_add_le (A x-y) (y-P n y)
  rw [norm_sub_rev y] at add
  linarith only [this,add,near,hp,contract n (A x-y),he]

def signed (v w : E) := if 0≤⟪v,w⟫ then w else -w

theorem oriented_error (v w : E) (hv : ‖v‖=1) (hw : ‖w‖=1) :
    ‖signed v w-v‖ ≤ 2*‖w-⟪v,w⟫ • v‖ := by
  let t := ⟪v,w⟫
  have ht : |t|≤1 := by simpa [t,hv,hw] using abs_real_inner_le_norm v w
  have proj : ‖w-t • v‖^2=1-t^2 := by
    rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm v w,norm_smul,hv,hw,Real.norm_eq_abs]
    simp only [mul_one,sq_abs,one_pow]
    dsimp [t]
    ring
  have mag : ‖signed v w-v‖^2=2*(1-|t|) := by
    unfold signed
    split_ifs with pos
    · rw [norm_sub_sq_real,real_inner_comm v w,hv,hw,abs_of_nonneg pos]; ring
    · rw [norm_sub_sq_real,inner_neg_left,real_inner_comm v w,norm_neg,hw,hv,abs_of_neg (lt_of_not_ge pos)]; ring
  have small := mul_le_mul_of_nonneg_left ht (abs_nonneg t)
  rw [← sq,sq_abs,mul_one] at small
  change ‖signed v w-v‖ ≤ 2*‖w-t • v‖
  nlinarith only [proj,mag,small,norm_nonneg (signed v w-v),norm_nonneg (w-t • v),
    sq_nonneg (‖signed v w-v‖-2*‖w-t • v‖)]

/-- Strongly convergent contractive projections, compactness and a simple
kernel suffice for a quasioptimal error and strong convergence after fixing the sign. -/
theorem convergence (A T : Op E) (ht : ∀ x,T x=x+A x) (compact : IsCompactOperator A)
    (P : ℕ → Op E) (proj : ∀ n x,P n (P n x)=P n x) (contract : ∀ n x,‖P n x‖ ≤ ‖x‖)
    (strong : ∀ x,Tendsto (fun n => P n x) atTop (𝓝 x))
    (v : E) (hv : ‖v‖=1) (tv : T v=0) (ker : ∀ x,T x=0 → ∃ t : ℝ,x=t • v)
    (w : ℕ → E) (hw : ∀ n,‖w n‖=1) (pw : ∀ n,P n (w n)=w n)
    (minres : ∀ n x,P n x=x → ‖P n (T (w n))‖*‖x‖≤‖P n (T x)‖) :
    (∃ C : ℝ, 0<C ∧ ∀ᶠ n in atTop, ‖signed v (w n)-v‖ ≤ C*‖v-P n v‖) ∧
      Tendsto (fun n => signed v (w n)) atTop (𝓝 v) := by
  obtain ⟨γ,hγ,bound⟩ := gap A T ht compact v hv ker
  let C := 4*(1+2*‖T‖)/γ
  have hC : 0<C := by dsimp [C]; positivity
  have pv := (strong v).norm.eventually_const_lt (show (1/2:ℝ)<‖v‖ by rw [hv]; norm_num)
  have ctail := (compact_tail A compact P contract strong).eventually_lt_const (show 0<γ/2 by positivity)
  have eventual : ∀ᶠ n in atTop, ‖signed v (w n)-v‖ ≤ C*‖v-P n v‖ := by
    filter_upwards [pv,ctail] with n hn small
    have hvn : 0 < ‖P n v‖ := by linarith
    have a := estimate A T (P n) ht (proj n) (contract n) v (w n) hv (hw n) (pw n) tv hvn (minres n) γ bound
    let d := ‖w n-⟪v,w n⟫ • v‖
    have d0 : 0≤d := norm_nonneg _
    have b := oriented_error v (w n) hv (hw n)
    change ‖signed v (w n)-v‖ ≤ 2*d at b
    change (γ-‖(tail (P n)).comp A‖)*d ≤ _ at a
    have hlo : γ/2*d ≤ (γ-‖(tail (P n)).comp A‖)*d := mul_le_mul_of_nonneg_right (by linarith) d0
    have op : ‖T‖/‖P n v‖ ≤ 2*‖T‖ := by
      apply (div_le_iff₀ hvn).mpr
      nlinarith only [mul_nonneg (norm_nonneg T) (sub_nonneg.mpr hn.le)]
    have hhi := mul_le_mul_of_nonneg_right (add_le_add_right op 1) (norm_nonneg (v-P n v))
    have step : γ/2*d ≤ (1+2*‖T‖)*‖v-P n v‖ := hlo.trans (a.trans (by simpa [add_comm] using hhi))
    dsimp [C]
    rw [div_mul_eq_mul_div,le_div_iff₀ hγ]
    nlinarith only [step,mul_le_mul_of_nonneg_right b hγ.le]
  refine ⟨⟨C,hC,eventual⟩,?_⟩
  have vanish : Tendsto (fun n => C*‖v-P n v‖) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=C) (f:=atTop)).mul ((tendsto_const_nhds (x:=v)).sub (strong v)).norm
  have limit := (squeeze_zero_norm' eventual vanish).add (tendsto_const_nhds (x:=v))
  simpa using limit

#print axioms convergence
#print axioms compact_tail
#print axioms oriented_error
#print axioms gap
#print axioms estimate
end
end FiniteSectionRepair


namespace FiniteSectionRepair
open Filter Finset
open scoped Topology RealInnerProductSpace ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A finite-dimensional compression attains its smallest singular value. -/
theorem minimizer (T P : Op E) [FiniteDimensional ℝ (LinearMap.range P.toLinearMap)]
    (proj : ∀ x,P (P x)=P x) (unit : ∃ x, P x=x ∧ ‖x‖=1) :
    ∃ w : E, ‖w‖=1 ∧ P w=w ∧ ∀ x, P x=x → ‖P (T w)‖*‖x‖≤‖P (T x)‖ := by
  let V := LinearMap.range P.toLinearMap
  have fixed (x : V) : P x.val=x.val := by
    obtain ⟨a,ha⟩ := x.property
    rw [← ha]
    exact proj a
  let f (u : V) := ‖P (T u.val)‖
  have se : (Metric.sphere (0:V) 1).Nonempty := by
    obtain ⟨x,px,hx⟩ := unit
    exact ⟨⟨x,x,px⟩,by simpa [Metric.mem_sphere] using hx⟩
  have fc : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨u,hu,low⟩ := (isCompact_sphere (0:V) 1).exists_isMinOn se fc.continuousOn
  refine ⟨u.val,by simpa [Metric.mem_sphere] using hu,fixed u,?_⟩
  intro x px
  by_cases h0 : x=0
  · simp [h0]
  have hx := norm_pos_iff.mpr h0
  let b : V := ⟨x,x,px⟩
  have bs : ‖x‖⁻¹ • b ∈ Metric.sphere (0:V) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx)]
    exact inv_mul_cancel₀ hx.ne'
  have l := low bs
  change ‖P (T u.val)‖ ≤ ‖P (T (‖x‖⁻¹ • x))‖ at l
  rw [map_smul,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx),← div_eq_inv_mul] at l
  exact (le_div_iff₀ hx).mp l

abbrev Space := lp (fun _ : ℕ => ℝ) 2

def leading (N : ℕ) : Op Space :=
  ∑ i ∈ range N, (lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 2 i).comp
    (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 i)

theorem leading_sum (N : ℕ) (x : Space) : leading N x=∑ i ∈ range N,lp.single 2 i (x i) := by
  simp [leading]; rfl

theorem leading_coord (N : ℕ) (x : Space) (j : ℕ) : leading N x j=if j<N then x j else 0 := by
  rw [leading_sum]
  change (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 j) (∑ i ∈ range N,lp.single 2 i (x i))=_
  rw [map_sum]
  change ∑ i ∈ range N,Pi.single i (x i) j=_
  rw [Finset.sum_pi_single]
  simp

theorem leading_idem (N : ℕ) (x : Space) : leading N (leading N x)=leading N x := by
  ext j
  by_cases h : j<N <;> simp [leading_coord,h]

theorem leading_contract (N : ℕ) (x : Space) : ‖leading N x‖≤‖x‖ := by
  rw [leading_sum]
  let s := range N
  have hn := lp.norm_sum_single (p:=2) (by norm_num) (fun i => x i) s
  have hc := lp.norm_sub_norm_compl_sub_single (p:=2) (by norm_num) x s
  norm_num at hn hc
  change ‖∑ i ∈ s,lp.single 2 i (x i)‖ ≤ _
  nlinarith [norm_nonneg x,sq_nonneg ‖x-∑ i ∈ s,lp.single 2 i (x i)‖]

theorem leading_strong (x : Space) : Tendsto (fun n => leading (n+1) x) atTop (𝓝 x) := by
  simpa [leading_sum,Function.comp_def] using ((lp.hasSum_single (p:=2) (by norm_num) x).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))

theorem finite_range (N : ℕ) : FiniteDimensional ℝ (LinearMap.range (leading N).toLinearMap) := by
  let V := LinearMap.range (leading N).toLinearMap
  let R : V →ₗ[ℝ] Fin N → ℝ := LinearMap.pi (fun i => (lp.evalₗ (𝕜:=ℝ) (fun _ : ℕ => ℝ) 2 i.val).comp V.subtype)
  apply FiniteDimensional.of_injective R
  intro x y eq
  apply Subtype.ext
  have fx (a : V) : leading N a.val=a.val := by
    obtain ⟨q,hq⟩ := a.property
    rw [← hq]
    exact leading_idem N q
  ext j
  by_cases hj : j<N
  · exact congrFun eq ⟨j,hj⟩
  · rw [← fx x,← fx y,leading_coord,leading_coord,if_neg hj,if_neg hj]

/-- The actual leading-section least residual vectors of an infinite ℓ² system
exist at every positive truncation size, and converge up to sign. -/
theorem principal_convergence (A T : Op Space) (ht : ∀ x,T x=x+A x)
    (compact : IsCompactOperator A) (v : Space) (hv : ‖v‖=1) (tv : T v=0)
    (ker : ∀ x,T x=0 → ∃ t : ℝ,x=t • v) :
    ∃ w : ℕ → Space, (∀ n, ‖w n‖=1 ∧ leading (n+1) (w n)=w n ∧
      ∀ x,leading (n+1) x=x → ‖leading (n+1) (T (w n))‖*‖x‖≤‖leading (n+1) (T x)‖) ∧
      (∃ C : ℝ, 0<C ∧ ∀ᶠ n in atTop, ‖signed v (w n)-v‖ ≤ C*‖v-leading (n+1) v‖) ∧
      Tendsto (fun n => signed v (w n)) atTop (𝓝 v) := by
  have chooseVec (n : ℕ) : ∃ w : Space, ‖w‖=1 ∧ leading (n+1) w=w ∧
      ∀ x,leading (n+1) x=x → ‖leading (n+1) (T w)‖*‖x‖≤‖leading (n+1) (T x)‖ := by
    let := finite_range (n+1)
    apply minimizer T (leading (n+1)) (leading_idem _)
    let u : Space := lp.single 2 0 (1:ℝ)
    refine ⟨u,?_,?_⟩
    · ext j
      rw [leading_coord]; split_ifs with hj
      · rfl
      · simp [u,lp.single_apply,show j≠0 by omega]
    · simp [u,lp.norm_single (by norm_num : (0:ℝ≥0∞)<2)]
  choose w hw using chooseVec
  exact ⟨w,hw,convergence A T ht compact (fun n => leading (n+1))
    (fun n => leading_idem _) (fun n => leading_contract _) leading_strong
    v hv tv ker w (fun n => (hw n).1) (fun n => (hw n).2.1) (fun n => (hw n).2.2)⟩

#print axioms principal_convergence
end
end FiniteSectionRepair


/-! A square-summable infinite matrix acts compactly on ℓ². This supplies
the compactness hypothesis in the finite-section repair directly from the
coefficients in MathOverflow 59275. -/

namespace FiniteSectionRepair
open Filter Matrix
open scoped Topology RealInnerProductSpace ENNReal
noncomputable section

def HS (a : Matrix ℕ ℕ ℝ) := Summable (fun p : ℕ × ℕ => (a p.1 p.2)^2)
variable {a : Matrix ℕ ℕ ℝ}

private theorem splitHS (h : HS a) : (∀ i,Summable (fun j => (a i j)^2)) ∧
    Summable (fun i => ∑' j,(a i j)^2) :=
  (summable_prod_of_nonneg (f:=fun p : ℕ × ℕ => (a p.1 p.2)^2)
    (fun p => sq_nonneg (a p.1 p.2))).mp h

def rowVec (h : HS a) (i : ℕ) : Space :=
  ⟨a i,memℓp_gen (by simpa [Real.norm_eq_abs] using (splitHS h).1 i)⟩

private theorem row_sq (h : HS a) (i : ℕ) : ‖rowVec h i‖^2=∑' j,(a i j)^2 := by
  simpa [rowVec,Real.norm_eq_abs] using lp.norm_rpow_eq_tsum (p:=2) (by norm_num) (rowVec h i)

def weights (h : HS a) : Space :=
  ⟨fun i => ‖rowVec h i‖,memℓp_gen (by simpa [row_sq] using (splitHS h).2)⟩

private theorem coord_bound (h : HS a) (x : Space) (i : ℕ) :
    ‖⟪rowVec h i,x⟫‖≤‖(‖x‖ • weights h) i‖ := by
  change ‖⟪rowVec h i,x⟫‖≤‖‖x‖*‖rowVec h i‖‖
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),mul_comm]
  exact norm_inner_le_norm _ _

private def act (h : HS a) (x : Space) : Space :=
  ⟨fun i => ⟪rowVec h i,x⟫, (lp.memℓp (‖x‖ • weights h)).mono' (coord_bound h x)⟩

def matrixOp (h : HS a) : Op Space :=
  let L : Space →ₗ[ℝ] Space :=
    { toFun := act h
      map_add' := fun x y => by ext i; exact inner_add_right _ _ _
      map_smul' := fun t x => by ext i; exact real_inner_smul_right _ _ _ }
  L.mkContinuous ‖weights h‖ (fun x => by
    calc
      ‖act h x‖ ≤ ‖‖x‖ • weights h‖ := lp.norm_mono (by norm_num) (coord_bound h x)
      _ = _ := by rw [norm_smul,norm_norm,mul_comm])

theorem matrixOp_apply (h : HS a) (x : Space) (i : ℕ) :
    matrixOp h x i=∑' j,a i j*x j := by
  change ⟪rowVec h i,x⟫=_
  simp [lp.inner_eq_tsum,RCLike.inner_apply,rowVec,mul_comm]

private theorem approx (h : HS a) (n : ℕ) :
    ‖(leading n).comp (matrixOp h)-matrixOp h‖≤‖leading n (weights h)-weights h‖ := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
  intro x hx
  apply lp.norm_mono (by norm_num)
  intro i
  change ‖leading n (matrixOp h x) i-matrixOp h x i‖ ≤
    ‖leading n (weights h) i-weights h i‖
  rw [leading_coord,leading_coord]
  by_cases hi : i<n
  · simp [hi]
  · simp only [if_neg hi,zero_sub,norm_neg]
    change ‖⟪rowVec h i,x⟫‖ ≤ ‖‖rowVec h i‖‖
    simpa [hx] using norm_inner_le_norm (𝕜:=ℝ) (rowVec h i) x

theorem hs_compact (h : HS a) : IsCompactOperator (matrixOp h) := by
  let L (n : ℕ) := (leading (n+1)).comp (matrixOp h)
  have low : Tendsto (fun n => ‖leading (n+1) (weights h)-weights h‖) atTop (𝓝 0) := by
    simpa using ((leading_strong (weights h)).sub (tendsto_const_nhds (x:=weights h))).norm
  have conv0 : Tendsto (fun n => L n-matrixOp h) atTop (𝓝 0) := squeeze_zero_norm (fun n => approx h (n+1)) low
  have conv : Tendsto L atTop (𝓝 (matrixOp h)) := by
    simpa using conv0.add (tendsto_const_nhds (x:=matrixOp h))
  apply isCompactOperator_of_tendsto conv
  apply Eventually.of_forall
  intro n
  let P := leading (n+1)
  let V := LinearMap.range P.toLinearMap
  let : FiniteDimensional ℝ V := finite_range (n+1)
  let PS : Space →L[ℝ] V := P.codRestrict V (fun x => ⟨x,rfl⟩)
  have compact : IsCompactOperator PS := isCompactOperator_of_locallyCompactSpace_dom PS
  exact (compact.clm_comp V.subtypeL).comp_clm (matrixOp h)

/-- In the coefficient model of the source question, the matrix alone supplies
an operator. Every leading positive truncation has a least residual vector and
those vectors, after orientation, approximate the given kernel vector with its
coordinate-tail rate. -/
theorem matrix_convergence (h : HS a) (v : Space) (hv : ‖v‖=1)
    (eqn : ∀ i,v i+∑' j,a i j*v j=0)
    (ker : ∀ x : Space, (∀ i,x i+∑' j,a i j*x j=0) → ∃ t : ℝ,x=t • v) :
    let T : Op Space := ContinuousLinearMap.id ℝ Space+matrixOp h
    ∃ w : ℕ → Space, (∀ n, ‖w n‖=1 ∧ leading (n+1) (w n)=w n ∧
      ∀ x,leading (n+1) x=x → ‖leading (n+1) (T (w n))‖*‖x‖≤‖leading (n+1) (T x)‖) ∧
      (∃ C : ℝ, 0<C ∧ ∀ᶠ n in atTop, ‖signed v (w n)-v‖ ≤ C*‖v-leading (n+1) v‖) ∧
      Tendsto (fun n => signed v (w n)) atTop (𝓝 v) := by
  intro T
  apply principal_convergence (matrixOp h) T (fun _ => rfl) (hs_compact h) v hv
  · ext i
    change v i+matrixOp h v i=0
    rw [matrixOp_apply]
    exact eqn i
  · intro x hx
    apply ker
    intro i
    have e := congrArg (fun u : Space => u i) hx
    change x i+matrixOp h x i=0 at e
    simpa only [matrixOp_apply] using e

/-- Superalgebraic coordinate decay implies superalgebraic decay of the ℓ²
tail, and hence of every quasioptimal signed approximation. -/
theorem rapid_tail (v : Space)
    (rapid : ∀ k : ℕ,Tendsto (fun n : ℕ => (n:ℝ)^k*v n) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^k*‖v-leading (n+1) v‖) atTop (𝓝 0) := by
  have weighted : Memℓp (fun i : ℕ => (i:ℝ)^k*v i) 2 := by
    apply memℓp_gen
    norm_num
    apply Summable.of_norm_bounded_eventually_nat (Real.summable_one_div_nat_pow (p:=2) |>.mpr (by norm_num))
    have b := (rapid (k+1)).norm.eventually_lt_const (show ‖(0:ℝ)‖<1 by norm_num)
    filter_upwards [b,eventually_gt_atTop 0] with i hi ip
    have ir : 0<(i:ℝ) := by exact_mod_cast ip
    have h1 : |(i:ℝ)^k*v i| ≤ 1/(i:ℝ) := by
      apply (le_div_iff₀ ir).mpr
      rw [← abs_of_pos ir,← abs_mul]
      convert hi.le using 1; simp [Real.norm_eq_abs,pow_succ,mul_right_comm]
    have sqle := pow_le_pow_left₀ (abs_nonneg _) h1 2
    simpa [Real.norm_eq_abs,div_pow] using sqle
  let z : Space := ⟨_,weighted⟩
  have comparison (n : ℕ) : (n:ℝ)^k*‖v-leading (n+1) v‖ ≤ ‖z-leading (n+1) z‖ := by
    rw [← show ‖((n:ℝ)^k)‖=(n:ℝ)^k from Real.norm_of_nonneg (by positivity),← norm_smul]
    apply lp.norm_mono (by norm_num)
    intro i
    change ‖(n:ℝ)^k*(v i-leading (n+1) v i)‖ ≤ ‖z i-leading (n+1) z i‖
    rw [leading_coord,leading_coord]
    by_cases hi : i<n+1
    · simp [hi]
    · simp only [if_neg hi,sub_zero]
      change ‖(n:ℝ)^k*v i‖ ≤ ‖(i:ℝ)^k*v i‖
      simp only [norm_mul,Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
      gcongr
      exact_mod_cast (show n ≤ i from by omega)
  apply squeeze_zero (fun n => mul_nonneg (by positivity) (norm_nonneg _)) comparison
  simpa using ((tendsto_const_nhds (x:=z)).sub (leading_strong z)).norm

theorem rapid_quasioptimal (v : Space) (u : ℕ → Space)
    (rapid : ∀ k : ℕ,Tendsto (fun n : ℕ => (n:ℝ)^k*v n) atTop (𝓝 0))
    {C : ℝ} (hc : ∀ᶠ n in atTop, ‖u n-v‖≤C*‖v-leading (n+1) v‖) (k : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^k*‖u n-v‖) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun n => mul_nonneg (by positivity) (norm_nonneg _)))
    (hc.mono (fun n h => mul_le_mul_of_nonneg_left h (pow_nonneg (Nat.cast_nonneg _) k)))
  simpa [mul_left_comm C] using (tendsto_const_nhds (x:=C)).mul (rapid_tail v rapid k)

#print axioms rapid_quasioptimal
#print axioms matrix_convergence
end
end FiniteSectionRepair
