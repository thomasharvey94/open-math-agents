import Mathlib

/-! # Supporting inequalities for a conditional polynomial on an integer simplex

The degree parameter is written d+1, so it is positive. The analytic input is
concavity of the (d+1)-st root along the segment under consideration. For a
matroid basis polynomial or its specialization this is the external Lorentzian
theorem. No matroid or graph fact is assumed about other coefficient families.
-/

namespace NetworkSupport
open Set

private theorem root_pow {v : ℝ} (hv : 0≤v) (d : ℕ) :
    (v ^ (1/((d:ℝ)+1)))^(d+1) = v := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hv]
  have hk : (0:ℝ)<d+1 := by positivity
  rw [show 1/((d:ℝ)+1)*((d+1:ℕ):ℝ)=1 by push_cast; field_simp,Real.rpow_one]

/-- Concavity and the polynomial's directional derivative imply the powered
tangent inequality. The endpoint x=1 may have zero value; only the supporting
point x=0 is required to have positive value. -/
theorem segment_support (d : ℕ) (f : ℝ → ℝ) (g : ℝ) (hf : HasDerivAt f g 0)
    (ha : 0<f 0) (hb : 0≤f 1)
    (conc : ConcaveOn ℝ (Icc (0:ℝ) 1) (fun t => f t ^ (1/((d:ℝ)+1)))) :
    0 ≤ ((d:ℝ)+1)*f 0+g ∧
    ((d:ℝ)+1)^(d+1)*(f 0)^d*f 1 ≤ (((d:ℝ)+1)*f 0+g)^(d+1) := by
  let K : ℝ := d+1
  have hK : 0<K := by dsimp [K]; positivity
  have rt := hf.rpow_const (p:=1/K) (Or.inl ha.ne')
  have slope := conc.slope_le_of_hasDerivAt (by norm_num) (by norm_num) zero_lt_one rt
  simp only [slope_def_field,sub_zero,div_one] at slope
  rw [Real.rpow_sub_one ha.ne'] at slope
  have scale := mul_le_mul_of_nonneg_left slope (mul_nonneg hK.le ha.le)
  have cancel : K*f 0*(g*(1/K)*(f 0^(1/K)/f 0)) = g*f 0^(1/K) := by field_simp
  rw [cancel] at scale
  have tangent : K*f 0*f 1^(1/K) ≤ (K*f 0+g)*f 0^(1/K) := by
    change K * f 0 * (f 1 ^ (1/K) - f 0 ^ (1/K)) ≤ _ at scale
    linarith only [scale]
  have nonneg : 0≤K*f 0+g := by
    by_contra! hg
    have hh := mul_neg_of_neg_of_pos hg (Real.rpow_pos_of_pos ha (1/K))
    have hn := mul_nonneg (mul_nonneg hK.le ha.le) (Real.rpow_nonneg hb (1/K))
    linarith
  refine ⟨nonneg,?_⟩
  have pow_bound := pow_le_pow_left₀
    (mul_nonneg (mul_nonneg hK.le ha.le) (Real.rpow_nonneg hb (1/K))) tangent (d+1)
  rw [mul_pow,mul_pow (K*f 0+g),root_pow hb d,root_pow ha.le d] at pow_bound
  apply (mul_le_mul_iff_of_pos_right ha).mp
  calc
    K^(d+1)*(f 0)^d*f 1*f 0 = (K*f 0)^(d+1)*f 1 := by
      rw [mul_pow,pow_succ (f 0)]; ring
    _ ≤ _ := pow_bound

variable {ι : Type*} [DecidableEq ι]

/-- Free-variable specialization of a square-free polynomial. Coefficients may
already include the values assigned to fixed coordinates. -/
def value (terms : Finset (Finset ι)) (coeff : Finset ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ S ∈ terms, coeff S * ∏ j ∈ S, x j

def directional (terms : Finset (Finset ι)) (coeff : Finset ι → ℝ) (b dx : ι → ℝ) : ℝ :=
  ∑ S ∈ terms, coeff S * ∑ i ∈ S, (∏ j ∈ S.erase i, b j) * dx i

def partialValue (terms : Finset (Finset ι)) (coeff : Finset ι → ℝ) (b : ι → ℝ) (i : ι) : ℝ :=
  ∑ S ∈ terms, if i ∈ S then coeff S * ∏ j ∈ S.erase i, b j else 0

theorem hasDerivAt_value (terms : Finset (Finset ι)) (coeff : Finset ι → ℝ)
    (b dx : ι → ℝ) :
    HasDerivAt (fun t : ℝ => value terms coeff (fun i => b i + t*dx i))
      (directional terms coeff b dx) 0 := by
  apply HasDerivAt.fun_sum
  intro S _
  have factors (i : ι) : HasDerivAt (fun t : ℝ => b i+t*dx i) (dx i) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (dx i)).const_add (b i)
  have times := HasDerivAt.fun_finsetProd (u:=S) (fun i _ => factors i)
  simpa [smul_eq_mul] using times.const_mul (coeff S)

theorem directional_eq_dot [Fintype ι] (terms : Finset (Finset ι))
    (coeff : Finset ι → ℝ) (b dx : ι → ℝ) :
    directional terms coeff b dx = ∑ i, partialValue terms coeff b i * dx i := by
  unfold directional partialValue
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=terms)]
  apply Finset.sum_congr rfl
  intro S _
  simp only [ite_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter,mul_assoc]

omit [DecidableEq ι] in
/-- Each monomial at a feasible endpoint is nonnegative. -/
theorem value_nonneg (terms : Finset (Finset ι)) (coeff : Finset ι → ℝ) (x : ι → ℝ)
    (hc : ∀ S∈terms, 0≤coeff S) (hx : ∀ i, 0≤x i) : 0≤value terms coeff x :=
  Finset.sum_nonneg fun S hS => mul_nonneg (hc S hS) (Finset.prod_nonneg fun j _ => hx j)

omit [DecidableEq ι] in
/-- A zero value at the equal allocation forces the polynomial to vanish on the
entire nonnegative slice, including when the remaining allocation is zero. -/
theorem zero_barycentre [Fintype ι] {n m : ℝ} (hn : 0 < n) (hm : 0 ≤ m)
    (terms : Finset (Finset ι)) (coeff : Finset ι → ℝ) (x : ι → ℝ)
    (hc : ∀ S∈terms, 0 ≤ coeff S) (hx : ∀ i, 0 ≤ x i) (sumx : ∑ i, x i = m)
    (zero : value terms coeff (fun _ => m/n) = 0) : value terms coeff x = 0 := by
  rcases hm.eq_or_lt with h|h
  · rw [← h] at sumx zero
    have same : x = fun _ => (0:ℝ)/n := by
      funext i
      rw [zero_div]
      apply le_antisymm _ (hx i)
      simpa only [sumx] using
        (Finset.single_le_sum (fun j (_ : j∈(Finset.univ : Finset ι)) => hx j) (Finset.mem_univ i))
    simpa only [same] using zero
  · have hb := div_pos h hn
    unfold value at zero ⊢
    apply Finset.sum_eq_zero
    intro S hS
    have bound := Finset.single_le_sum
      (s:=terms) (f:=fun S : Finset ι => coeff S * ∏ _j ∈ S, m/n)
      (fun s hs => mul_nonneg (hc s hs) (Finset.prod_nonneg (fun _ _ => hb.le))) hS
    rw [zero] at bound
    have hcoeff : coeff S ≤ 0 := by
      by_contra! hpos
      exact (not_lt_of_ge bound) (mul_pos hpos (Finset.prod_pos (fun _ _ => hb)))
    rw [le_antisymm hcoeff (hc S hS),zero_mul]

section Scaled
variable [Fintype ι]

/-- With k=d+1 free-variable powers are scaled as V=n^k F and
G_i=n^(k-1) ∂ᵢF. A positive n can be the number of remaining coordinates. -/
noncomputable def scaledValue (d : ℕ) (n m : ℝ) (terms : Finset (Finset ι))
    (coeff : Finset ι → ℝ) := n^(d+1)*value terms coeff (fun _ => m/n)

noncomputable def scaledGrad (d : ℕ) (n m : ℝ) (terms : Finset (Finset ι))
    (coeff : Finset ι → ℝ) (i : ι) := n^d*partialValue terms coeff (fun _ => m/n) i

def certificate (d : ℕ) (n m V : ℝ) (G x : ι → ℝ) :=
  ((d:ℝ)+1)*V + ∑ i, G i*(n*x i-m)

private theorem scaled_identity (d : ℕ) {n m : ℝ} (hn : 0<n)
    (terms : Finset (Finset ι)) (coeff : Finset ι → ℝ) (x : ι → ℝ) :
    certificate d n m (scaledValue d n m terms coeff) (scaledGrad d n m terms coeff) x =
    n^(d+1)*(((d:ℝ)+1)*value terms coeff (fun _ => m/n) +
      directional terms coeff (fun _ => m/n) (fun i => x i-m/n)) := by
  unfold certificate scaledValue scaledGrad
  rw [directional_eq_dot,mul_add,Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    field_simp

/-- The scaled conditional-barycentre inequality used by the integer search.
The polynomial can have terms of different degrees after coordinates are fixed.
The degree determining the concave root is that of the original basis polynomial. -/
theorem conditional_barycentre (d : ℕ) {n m : ℝ} (hn : 0<n)
    (terms : Finset (Finset ι)) (coeff : Finset ι → ℝ) (x : ι → ℝ)
    (positive : 0 < value terms coeff (fun _ => m/n))
    (endpoint : 0 ≤ value terms coeff x)
    (conc : ConcaveOn ℝ (Icc (0:ℝ) 1) (fun t =>
      (value terms coeff (fun i => m/n+t*(x i-m/n)))^(1/((d:ℝ)+1)))) :
    let V := scaledValue d n m terms coeff
    let W := certificate d n m V (scaledGrad d n m terms coeff) x
    0≤W ∧ ((d:ℝ)+1)^(d+1)*V^d*n^(d+1)*value terms coeff x ≤ W^(d+1) := by
  let b : ι → ℝ := fun _ => m/n
  let dx : ι → ℝ := fun i => x i-m/n
  let f : ℝ → ℝ := fun t => value terms coeff (fun i => b i+t*dx i)
  have f0 : f 0 = value terms coeff b := by simp [f]
  have f1 : f 1 = value terms coeff x := by simp [f,b,dx]
  have rt := segment_support d f _ (hasDerivAt_value terms coeff b dx)
        (f0 ▸ positive) (f1 ▸ endpoint) conc
  rw [f0,f1] at rt
  dsimp only
  rw [scaled_identity d hn]
  change 0≤n^(d+1)*(((d:ℝ)+1)*value terms coeff b+directional terms coeff b dx) ∧ _
  constructor
  · exact mul_nonneg (pow_nonneg hn.le _) rt.1
  · have h := mul_le_mul_of_nonneg_left rt.2 (pow_nonneg (pow_nonneg hn.le (d+1)) (d+1))
    calc
      _ = (n^(d+1))^(d+1)*(((d:ℝ)+1)^(d+1)*(value terms coeff b)^d*value terms coeff x) := by
        unfold scaledValue
        rw [mul_pow,pow_succ (n^(d+1))]
        dsimp only [b]
        ring
      _ ≤ _ := h
      _ = _ := by rw [mul_pow]

omit [DecidableEq ι] in
/-- Sorted derivative allocation maximizes the linear part over a fixed-sum
box. The threshold is the gradient of the marginal coordinate. Coordinates
tied at the threshold may share the remaining mass arbitrarily. -/
theorem greedy_box (grad x y lo hi : ι → ℝ) (cut : ℝ)
    (sum_eq : ∑ i, x i = ∑ i, y i)
    (xl : ∀ i, lo i ≤ x i) (xu : ∀ i, x i ≤ hi i)
    (low : ∀ i, grad i < cut → y i = lo i)
    (high : ∀ i, cut < grad i → y i = hi i) :
    ∑ i, grad i*x i ≤ ∑ i, grad i*y i := by
  have split (z : ι → ℝ) :
      (∑ i, grad i*z i) = (∑ i, (grad i-cut)*z i) + cut*∑ i,z i := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [split x,split y,sum_eq]
  apply add_le_add <;> try exact le_rfl
  apply Finset.sum_le_sum
  intro i _
  rcases lt_trichotomy (grad i) cut with h|h|h
  · rw [low i h]
    exact mul_le_mul_of_nonpos_left (xl i) (sub_nonpos.mpr h.le)
  · simp [h]
  · rw [high i h]
    exact mul_le_mul_of_nonneg_left (xu i) (sub_nonneg.mpr h.le)

end Scaled

/-- Restrict a global root-concavity input to a segment inside the nonnegative
orthant, including coordinates that are zero at either endpoint. -/
theorem along_segment {ι : Type*} (f : (ι → ℝ) → ℝ)
    (conc : ConcaveOn ℝ {z : ι → ℝ | ∀ i, 0 ≤ z i} f) (b x : ι → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hx : ∀ i, 0 ≤ x i) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (fun t => f (fun i => b i+t*(x i-b i))) := by
  have inside {t : ℝ} (ht : t∈Icc (0:ℝ) 1) (i : ι) : 0 ≤ b i+t*(x i-b i) := by
    calc
      0 ≤ (1-t)*b i+t*x i := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hb i))
        (mul_nonneg ht.1 (hx i))
      _ = _ := by ring
  refine ⟨convex_Icc _ _,?_⟩
  intro s hs t ht a c ha hc hac
  have affine : (fun i => b i + (a*s+c*t)*(x i-b i)) =
      a • (fun i => b i + s*(x i-b i)) + c • (fun i => b i + t*(x i-b i)) := by
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination -b i*hac
  change _ ≤ f (fun i => b i + (a*s+c*t)*(x i-b i))
  rw [affine]
  exact conc.2 (inside hs) (inside ht) ha hc hac

/-- A complete pruning rule. The supplied box candidate y saturates upper
bounds above the marginal derivative and lower bounds below it. One powered
comparison at y then bounds the original polynomial at any feasible x. -/
theorem prune_box [Fintype ι] (d : ℕ) {n m T : ℝ} (hn : 0 < n) (hm : 0 ≤ m)
    (terms : Finset (Finset ι)) (coeff : Finset ι → ℝ) (x y lo hi : ι → ℝ)
    (nonneg : ∀ S∈terms, 0≤coeff S) (hx : ∀ i, 0≤x i)
    (positive : 0 < value terms coeff (fun _ => m/n))
    (conc : ConcaveOn ℝ {z : ι → ℝ | ∀ i, 0≤z i}
      (fun z => (value terms coeff z)^(1/((d:ℝ)+1))))
    (sumx : ∑ i, x i = m) (sumy : ∑ i, y i = m)
    (xl : ∀ i, lo i ≤ x i) (xu : ∀ i, x i ≤ hi i) (cut : ℝ)
    (low : ∀ i, scaledGrad d n m terms coeff i < cut → y i = lo i)
    (high : ∀ i, cut < scaledGrad d n m terms coeff i → y i = hi i)
    (cap : let V := scaledValue d n m terms coeff
           certificate d n m V (scaledGrad d n m terms coeff) y ^ (d+1) ≤
           ((d:ℝ)+1)^(d+1)*V^d*n^(d+1)*T) : value terms coeff x ≤ T := by
  let V := scaledValue d n m terms coeff
  let G := scaledGrad d n m terms coeff
  have hV : 0<V := mul_pos (pow_pos hn _) positive
  have rhs := conditional_barycentre d hn terms coeff x positive (value_nonneg _ _ _ nonneg hx)
    (along_segment _ conc (fun _ => m/n) x (fun _ => div_nonneg hm hn.le) hx)
  have greedy := greedy_box G x y lo hi cut (sumx.trans sumy.symm) xl xu low high
  have expand (z : ι → ℝ) : certificate d n m V G z =
      ((d:ℝ)+1)*V + (n*(∑ i, G i*z i) - m*∑ i,G i) := by
    unfold certificate
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hW : certificate d n m V G x ≤ certificate d n m V G y := by
    rw [expand,expand]
    linarith only [mul_le_mul_of_nonneg_left greedy hn.le]
  have factor : 0 < ((d:ℝ)+1)^(d+1)*V^d*n^(d+1) := by positivity
  apply (mul_le_mul_iff_of_pos_left factor).mp
  exact rhs.2.trans ((pow_le_pow_left₀ rhs.1 hW (d+1)).trans cap)

end NetworkSupport
