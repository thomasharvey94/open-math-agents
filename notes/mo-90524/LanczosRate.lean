import OMAStatements.S_mo_90524

namespace LanczosAngle
open OMA.S_mo_90524 Matrix Finset
noncomputable section

def filterVal {k : ℕ} (c : Fin k → ℝ) (s : ℝ) := ∑ j,c j*s^j.val

private theorem diag_iter {d} (μ b : V d) (j : ℕ) (i : Fin d) :
    iter (diagonal μ) b j i=(μ i)^j*b i := by
  induction j with
  | zero => simp [iter]
  | succ j ih => simp [iter,Matrix.mulVec_diagonal,ih,pow_succ]; ring

theorem filter_mem {k d} (μ b : V d) (c : Fin k → ℝ) :
    (fun i => filterVal c (μ i)*b i) ∈ krylov (diagonal μ) b k := by
  classical
  have rep : (fun i => filterVal c (μ i)*b i)=∑ j,c j • iter (diagonal μ) b j.val := by
    funext i
    simp [filterVal,Finset.sum_apply,diag_iter,sum_mul,mul_assoc]
  rw [rep]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨i,rfl⟩

/-- A fixed starting vector supplies at most one direction for each repeated
eigenvalue, even after arbitrarily many Krylov steps. -/
theorem repeated {d} (μ b : V d) (k : ℕ) {i j : Fin d} (eq : μ i=μ j)
    {x} (hx : x ∈ krylov (diagonal μ) b k) : b j*x i=b i*x j := by
  let S : Submodule ℝ (V d) :=
    { carrier := {x | b j*x i=b i*x j}
      zero_mem' := by simp
      add_mem' := fun ha hb => by dsimp at *; linarith
      smul_mem' := fun t a ha => by dsimp at *; linear_combination t*ha }
  suffices (krylov (diagonal μ) b k) ≤ S from this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨t,rfl⟩
  change _*iter (diagonal μ) b t.val i=_*iter (diagonal μ) b t.val j
  rw [diag_iter,diag_iter,eq]; ring

private theorem diag_quad {d} (μ x : V d) :
    quad (diagonal μ) x=∑ i,μ i*(x i)^2 := by
  unfold quad dotProduct
  apply sum_congr rfl
  intro i _
  simp [Matrix.mulVec_diagonal]; ring

private theorem surplus {n} (μ x : V (n+1)) :
    quad (diagonal μ) x-μ 0*energy x=∑ i:Fin n,(μ i.succ-μ 0)*(x i.succ)^2 := by
  rw [diag_quad,energy,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp_rw [sub_mul]
  rw [sum_sub_distrib,←mul_sum]
  ring

/-- In an orthonormal eigenbasis, a polynomial filter gives an upper bound
on Ritz error and the spectral gap converts the latter to squared sine. -/
theorem angle {n k} (μ b w : V (n+1)) (g L τ : ℝ) (c : Fin k → ℝ)
    (hg : 0<g) (width : ∀ i : Fin n, g≤μ i.succ-μ 0 ∧ μ i.succ-μ 0≤L)
    (hL : 0≤L) (bunit : energy b=1) (wunit : energy w=1) (b0 : b 0≠0)
    (p0 : filterVal c (μ 0)=1) (attenuation : ∀ i : Fin n,|filterVal c (μ i.succ)|≤τ)
    (best : ∀ x ∈ krylov (diagonal μ) b k,quad (diagonal μ) w*energy x≤quad (diagonal μ) x) :
    let err := quad (diagonal μ) w-μ 0
    g*(1-(w 0)^2) ≤ err ∧ 0≤err ∧ err ≤ L*τ^2*(1-(b 0)^2)/(b 0)^2 := by
  let y : V (n+1) := fun i => filterVal c (μ i)*b i
  have exc := surplus μ w
  rw [wunit,mul_one] at exc
  have parts (x : V (n+1)) : energy x=(x 0)^2+∑ i : Fin n,(x i.succ)^2 := Fin.sum_univ_succ _
  have partW := parts w
  have partB := parts b
  rw [wunit] at partW
  rw [bunit] at partB
  have lower := sum_le_sum (s:=univ) (fun (i : Fin n) _ =>
    mul_le_mul_of_nonneg_right (width i).1 (sq_nonneg (w i.succ)))
  rw [← mul_sum,← exc] at lower
  have er0 : 0≤quad (diagonal μ) w-μ 0 := by
    rw [exc]
    exact sum_nonneg (fun i _ => mul_nonneg (hg.le.trans (width i).1) (sq_nonneg _))
  have remaining : 1-(w 0)^2=∑ i : Fin n,(w i.succ)^2 := by linarith only [partW]
  refine ⟨by simpa only [remaining] using lower,er0,?_⟩
  have lowy : (b 0)^2≤energy y := by
    rw [parts]
    have z : y 0=b 0 := by simp [y,p0]
    rw [z]
    linarith only [sum_nonneg (s:=univ) (fun (i : Fin n) _ => sq_nonneg (y i.succ))]
  have controlled := sum_le_sum (s:=univ) (fun (i : Fin n) _ =>
    calc
      (μ i.succ-μ 0)*(y i.succ)^2 ≤ L*(y i.succ)^2 := mul_le_mul_of_nonneg_right (width i).2 (sq_nonneg _)
      _ ≤ L*τ^2*(b i.succ)^2 := by
        have hh := pow_le_pow_left₀ (abs_nonneg _) (attenuation i) 2
        rw [sq_abs] at hh
        dsimp [y]
        rw [mul_pow,mul_assoc]
        gcongr)
  rw [← surplus,← mul_sum] at controlled
  have optimal := best y (filter_mem μ b c)
  change quad (diagonal μ) w-μ 0 ≤ _
  apply (le_div_iff₀ (sq_pos_of_ne_zero b0)).mpr
  have e := mul_le_mul_of_nonneg_left lowy er0
  have scal := congrArg (fun t : ℝ => L*τ^2*t) partB
  nlinarith only [e,optimal,controlled,scal]

#print axioms angle
#print axioms repeated
end
end LanczosAngle


namespace LanczosAngle
open OMA.S_mo_90524 Matrix Finset Polynomial Polynomial.Chebyshev Real
noncomputable section

/-- A degree m polynomial normalized at μ₀, with exponential attenuation on
the unwanted interval [μ₀+g,μ₀+L]. -/
theorem cheb_filter (m : ℕ) (s g L : ℝ) (hg : 0<g) (hgL : g<L) :
    ∃ c : Fin (m+1) → ℝ, filterVal c s=1 ∧
      ∀ x, g≤x-s → x-s≤L →
        |filterVal c x|≤2*exp (-(m:ℝ)*arcosh ((L+g)/(L-g))) := by
  let z := (L+g)/(L-g)
  have hd : 0<L-g := by linarith
  have hz : 1≤z := by apply (le_div_iff₀ hd).mpr; linarith
  let q := T ℝ (m:ℤ)
  let D := q.eval z
  have hD : 0<D := lt_of_lt_of_le one_pos (one_le_eval_T_real (m:ℤ) hz)
  let l : ℝ[X] := C ((L+g+2*s)/(L-g))-C (2/(L-g))*X
  let p := C D⁻¹*q.comp l
  have ld : l.natDegree≤1 := (natDegree_sub_le ..).trans (max_le (by simp) ((natDegree_C_mul_le ..).trans natDegree_X_le))
  have pd : p.natDegree < m+1 := by
    apply Nat.lt_succ_of_le
    calc p.natDegree ≤ (q.comp l).natDegree := natDegree_C_mul_le ..
         _ ≤ q.natDegree*l.natDegree := natDegree_comp_le
         _ ≤ q.natDegree*1 := Nat.mul_le_mul_left _ ld
         _ = m := by simp [q,natDegree_T]
  let c : Fin (m+1) → ℝ := fun i => p.coeff i.val
  have f (x : ℝ) : filterVal c x=p.eval x := by
    rw [eval_eq_sum_range' pd,filterVal]
    exact Fin.sum_univ_eq_sum_range (fun j => p.coeff j*x^j) (m+1)
  have lval (x : ℝ) : l.eval x=(L+g-2*(x-s))/(L-g) := by
    simp [l]; field_simp; ring
  refine ⟨c,?_,?_⟩
  · rw [f]; simp [p,lval,z,D,hD.ne']
  · intro x lo hi
    have inter : |l.eval x|≤1 := by
      rw [lval,abs_le]
      constructor
      · apply (le_div_iff₀ hd).mpr; linarith
      · apply (div_le_iff₀ hd).mpr; linarith
    have lim := abs_eval_T_real_le_one (m:ℤ) inter
    have dd : D=cosh ((m:ℝ)*arcosh z) := by
      dsimp [D,q]
      conv_lhs => rw [← cosh_arcosh hz,T_real_cosh]
      norm_num
    have lb : exp ((m:ℝ)*arcosh z) ≤ 2*D := by rw [dd,cosh_eq]; linarith only [exp_pos (-((m:ℝ)*arcosh z))]
    rw [f,show p.eval x=D⁻¹*q.eval (l.eval x) by simp [p],abs_mul,abs_inv,abs_of_pos hD]
    calc
      D⁻¹*|q.eval (l.eval x)| ≤ D⁻¹*1 := mul_le_mul_of_nonneg_left lim (inv_pos.mpr hD).le
      _ ≤ _ := by
        rw [mul_one,neg_mul,Real.exp_neg]
        change D⁻¹≤2*(exp ((m:ℝ)*arcosh z))⁻¹
        rw [← div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ hD (exp_pos _)]
        simpa using lb

theorem cheb_ritz {n m} (μ b w : V (n+1)) (g L : ℝ)
    (hg : 0<g) (hgL : g<L) (width : ∀ i : Fin n, g≤μ i.succ-μ 0 ∧ μ i.succ-μ 0≤L)
    (bunit : energy b=1) (wunit : energy w=1) (b0 : b 0≠0)
    (best : ∀ x ∈ krylov (diagonal μ) b (m+1),quad (diagonal μ) w*energy x≤quad (diagonal μ) x) :
    let err := quad (diagonal μ) w-μ 0
    g*(1-(w 0)^2) ≤ err ∧ 0≤err ∧
      err ≤ L*(2*exp (-(m:ℝ)*arcosh ((L+g)/(L-g))))^2*(1-(b 0)^2)/(b 0)^2 := by
  obtain ⟨c,hc,att⟩ := cheb_filter m (μ 0) g L hg hgL
  exact angle μ b w g L _ c hg width (hg.trans hgL).le bunit wunit b0 hc
    (fun i => att _ (width i).1 (width i).2) best

#print axioms cheb_ritz
end
end LanczosAngle


/-! Elementary Gaussian anti-concentration for the initial Lanczos overlap.
The first coordinate is an independent standard Gaussian, and Y is the norm
of the remaining coordinates. -/

namespace LanczosRandomStart
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section

abbrev G := gaussianReal 0 1

private theorem small_interval (r : ℝ) (hr : 0≤r) :
    G (Ioo (-r) r) ≤ ENNReal.ofReal r := by
  rw [gaussianReal_apply_eq_integral 0 (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have pdf (x : ℝ) : gaussianPDFReal 0 1 x≤1/2 := by
    have root : 2 ≤ sqrt (2*Real.pi) := (le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [Real.pi_gt_three])
    have e : exp (-(x^2)/2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
    rw [← one_div]
    calc _ ≤ (1/sqrt (2*Real.pi))*1 := mul_le_mul_of_nonneg_left e (by positivity)
         _ ≤ 1/2 := by rw [mul_one]; gcongr
  calc
    _ ≤ ∫ _ : ℝ in Ioo (-r) r,(1/2:ℝ) := setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
      (integrableOn_const (by simp)) measurableSet_Ioo (fun x _ => pdf x)
    _ = r := by rw [setIntegral_const]; simp [Measure.real,Real.volume_Ioo,hr]; ring

theorem slab {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (Y : Ω → ℝ) (meas : Measurable Y) (nonneg : ∀ y,0≤Y y) (integr : Integrable Y ν)
    (r : ℝ) (hr : 0≤r) :
    (ν.prod G) {p : Ω × ℝ | |p.2| < r*Y p.1} ≤ ENNReal.ofReal (r*∫ y,Y y ∂ν) := by
  have event : MeasurableSet {p : Ω × ℝ | |p.2| < r*Y p.1} :=
    measurableSet_lt measurable_snd.abs (measurable_const.mul (meas.comp measurable_fst))
  rw [Measure.prod_apply event]
  calc
    _ ≤ ∫⁻ y,ENNReal.ofReal (r*Y y) ∂ν := by
      apply lintegral_mono
      intro y
      have eq : (Prod.mk y ⁻¹' {p : Ω × ℝ | |p.2| < r*Y p.1})=Ioo (-(r*Y y)) (r*Y y) := by
        ext x
        change |x| < r*Y y ↔ -(r*Y y)<x ∧ x<r*Y y
        exact abs_lt
      change G (Prod.mk y ⁻¹' {p : Ω × ℝ | |p.2| < r*Y p.1}) ≤ ENNReal.ofReal (r*Y y)
      rw [eq]
      exact small_interval _ (mul_nonneg hr (nonneg y))
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integr.const_mul r) (ae_of_all _ (fun y => mul_nonneg hr (nonneg y))),integral_const_mul]

/-- In total dimension d=m+1, the probability that the squared first
coordinate is below δ²/d times the squared norm is at most δ. -/
theorem overlap {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (Y : Ω → ℝ) (meas : Measurable Y) (nonneg : ∀ y,0≤Y y) (integr : Integrable Y ν)
    (m δ : ℝ) (hm : 0 < m) (δ0 : 0≤δ) (δ1 : δ≤1)
    (mean : ∫ y,Y y ∂ν ≤ sqrt m) :
    (ν.prod G) {p : Ω × ℝ | (m+1)*p.2^2 < δ^2*(p.2^2+(Y p.1)^2)} ≤ ENNReal.ofReal δ := by
  let r := δ/sqrt m
  have rs : 0<sqrt m := sqrt_pos.mpr hm
  have r0 : 0≤r := div_nonneg δ0 rs.le
  have r2 : r^2*m=δ^2 := by dsimp [r]; rw [div_pow,sq_sqrt hm.le]; field_simp
  have move := slab ν Y meas nonneg integr r r0
  refine (measure_mono (t:= {p : Ω × ℝ | |p.2| < r*Y p.1}) ?_).trans (move.trans ?_)
  · rintro ⟨y,x⟩ bad
    change (m+1)*x^2<δ^2*(x^2+(Y y)^2) at bad
    change |x|<r*Y y
    by_contra! far
    have sq := pow_le_pow_left₀ (mul_nonneg r0 (nonneg y)) far 2
    rw [mul_pow,sq_abs] at sq
    have one := pow_le_pow_left₀ δ0 δ1 2
    rw [one_pow] at one
    have t := mul_le_mul_of_nonneg_right one (sq_nonneg x)
    have u := mul_le_mul_of_nonneg_left sq hm.le
    have u' := congrArg (fun q : ℝ => q*(Y y)^2) r2
    nlinarith only [bad,t,u,u']
  · apply ENNReal.ofReal_le_ofReal
    calc _ ≤ r*sqrt m := mul_le_mul_of_nonneg_left mean r0
         _ = δ := div_mul_cancel₀ δ rs.ne'

abbrev others (m : ℕ) : Measure (Fin m → ℝ) := Measure.pi (fun _ => G)
def radius {m : ℕ} (x : Fin m → ℝ) := sqrt (∑ i,(x i)^2)

/-- This specialization has only the dimension and confidence as hypotheses.
It uses m+1 independent standard normal coordinates, with the distinguished
coordinate written last in the product measure. -/
theorem gaussian_overlap (m : ℕ) (hm : 0 < m) (δ : ℝ) (δ0 : 0≤δ) (δ1 : δ≤1) :
    ((others m).prod G) {p : (Fin m → ℝ) × ℝ |
      ((m:ℝ)+1)*p.2^2 < δ^2*(p.2^2+∑ i,(p.1 i)^2)} ≤ ENNReal.ofReal δ := by
  have d (x : Fin m → ℝ) : (radius x)^2=∑ i,(x i)^2 := sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have coord (i : Fin m) : MeasurePreserving (Function.eval i) (others m) G :=
    measurePreserving_eval (fun _ => G) i
  have g2 : MemLp (fun x : ℝ => x) 2 G := memLp_id_gaussianReal' 2 (by norm_num)
  have x2 (i : Fin m) : MemLp (fun x : Fin m → ℝ => x i) 2 (others m) := g2.comp_measurePreserving (coord i)
  have sqInt : Integrable (fun x : Fin m → ℝ => (radius x)^2) (others m) := by
    simp only [d]
    exact integrable_finsetSum _ (fun i _ => (x2 i).integrable_sq)
  have meas : Measurable (@radius m) := by unfold radius; fun_prop
  have y2 := (memLp_two_iff_integrable_sq meas.aestronglyMeasurable).mpr sqInt
  have mom : (∫ x : ℝ,x^2 ∂G)=1 := by
    have v := variance_fun_id_gaussianReal (μ:=0) (v:=1)
    rw [variance_eq_sub g2] at v
    simpa using v
  have ex (i : Fin m) : (∫ x : Fin m → ℝ,(x i)^2 ∂others m)=1 := by
    have eq := (coord i).map_eq
    rw [← eq,integral_map (coord i).measurable.aemeasurable (by fun_prop)] at mom
    exact mom
  have moment : (∫ x : Fin m → ℝ,(radius x)^2 ∂others m)=m := by
    simp only [d]
    rw [integral_finsetSum _ (fun i _ => (x2 i).integrable_sq)]
    simp [ex]
  have bound : (∫ x,radius x ∂others m) ≤ sqrt (m:ℝ) := by
    have v := variance_nonneg (@radius m) (others m)
    rw [variance_eq_sub y2] at v
    simp only [Pi.pow_apply,moment] at v
    exact le_sqrt_of_sq_le (by linarith)
  simpa only [d] using overlap (others m) radius meas (fun _ => sqrt_nonneg _) (y2.integrable one_le_two)
    (m:ℝ) δ (by exact_mod_cast hm) δ0 δ1 bound

#print axioms gaussian_overlap
#print axioms overlap
end
end LanczosRandomStart


namespace LanczosRandomStart
open LanczosAngle OMA.S_mo_90524 MeasureTheory ProbabilityTheory Set Real Matrix
open scoped ENNReal
noncomputable section

def sample {n : ℕ} (p : (Fin n → ℝ) × ℝ) : V (n+1) := Fin.cons (α:=fun _ => ℝ) p.2 p.1
def normalized {n : ℕ} (p : (Fin n → ℝ) × ℝ) : V (n+1) :=
  (sqrt (energy (sample p)))⁻¹ • sample p

/-- Outside one event of probability at most δ, the normalized Gaussian start
gives this Ritz-value and squared-sine estimate simultaneously for every k. -/
theorem random_ritz (n : ℕ) (hn : 0 < n) (δ : ℝ) (δ0 : 0<δ) (δ1 : δ≤1) :
    ∃ F : Set ((Fin n → ℝ) × ℝ), MeasurableSet F ∧ ((others n).prod G) F ≤ ENNReal.ofReal δ ∧
      ∀ p ∉ F, ∀ (m : ℕ) (μ w : V (n+1)) (g L : ℝ), 0<g → g<L →
      (∀ i : Fin n, g≤μ i.succ-μ 0 ∧ μ i.succ-μ 0≤L) → energy w=1 →
      (∀ x ∈ krylov (diagonal μ) (normalized p) (m+1),
        quad (diagonal μ) w*energy x≤quad (diagonal μ) x) →
      let err := quad (diagonal μ) w-μ 0
      g*(1-(w 0)^2) ≤ err ∧ 0≤err ∧
      err ≤ L*(2*Real.exp (-(m:ℝ)*arcosh ((L+g)/(L-g))))^2*((n:ℝ)+1)/δ^2 := by
  let bad : Set ((Fin n → ℝ) × ℝ) := {p | ((n:ℝ)+1)*p.2^2 < δ^2*(p.2^2+∑ i,(p.1 i)^2)}
  let zero : Set ((Fin n → ℝ) × ℝ) := {p | p.2=0}
  have bz : MeasurableSet zero := measurableSet_eq_fun measurable_snd measurable_const
  have bb : MeasurableSet bad := by dsimp [bad]; apply measurableSet_lt <;> fun_prop
  have gz : ((others n).prod G) zero=0 := by
    let := nullSingletonClass_gaussianReal (μ:=0) (v:=1) one_ne_zero
    rw [Measure.prod_apply bz]
    have eq (x : Fin n → ℝ) : Prod.mk x ⁻¹' zero=({0}:Set ℝ) := rfl
    simp [eq]
  refine ⟨bad ∪ zero,bb.union bz,?_,?_⟩
  · exact (measure_union_le _ _).trans (by simpa [gz] using gaussian_overlap n hn δ δ0.le δ1)
  · intro p good m μ w g L hg hgL width wu best
    have nz : p.2≠0 := fun e => good (Or.inr e)
    have eng : energy (sample p)=p.2^2+∑ i,(p.1 i)^2 := by rw [energy,Fin.sum_univ_succ]; simp [sample]
    have pos : 0<energy (sample p) := by rw [eng]; exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero nz) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    let q := sqrt (energy (sample p))
    have qs : q^2=energy (sample p) := sq_sqrt pos.le
    have qp : 0<q := sqrt_pos.mpr pos
    have unit : energy (normalized p)=1 := by
      change (∑ i,(q⁻¹*sample p i)^2)=1
      simp_rw [mul_pow]; rw [← Finset.mul_sum]
      change (q⁻¹)^2*energy (sample p)=1
      rw [← qs,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ qp.ne')]
    have b0 : normalized p 0=q⁻¹*p.2 := by simp [normalized,sample,q]
    have n0 : normalized p 0≠0 := b0 ▸ mul_ne_zero (inv_ne_zero qp.ne') nz
    have un : δ^2*energy (sample p)≤((n:ℝ)+1)*p.2^2 := by
      rw [eng]
      exact le_of_not_gt (fun h => good (Or.inl h))
    have overlap' : δ^2≤((n:ℝ)+1)*(normalized p 0)^2 := by
      rw [b0,mul_pow,inv_pow,inv_mul_eq_div,mul_div_assoc',le_div_iff₀ (sq_pos_of_pos qp),qs]
      exact un
    obtain ⟨low,nn,ub⟩ := cheb_ritz μ (normalized p) w g L hg hgL width unit wu n0 best
    refine ⟨low,nn,ub.trans ?_⟩
    let f := L*(2*Real.exp (-(m:ℝ)*arcosh ((L+g)/(L-g))))^2
    have f0 : 0≤f := mul_nonneg (hg.trans hgL).le (sq_nonneg _)
    change f*(1-(normalized p 0)^2)/(normalized p 0)^2 ≤ f*((n:ℝ)+1)/δ^2
    apply (div_le_div_iff₀ (sq_pos_of_ne_zero n0) (sq_pos_of_pos δ0)).mpr
    have factor := mul_le_mul_of_nonneg_left overlap' f0
    have drop := mul_nonneg (mul_nonneg f0 (sq_nonneg (normalized p 0))) (sq_nonneg δ)
    nlinarith only [factor,drop]

#print axioms random_ritz
end
end LanczosRandomStart
