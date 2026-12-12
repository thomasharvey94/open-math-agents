import OMAReductions.R_arxiv_2602_07563_R1_H3_R2

-- Credit: @thomasharvey94
-- Wästlund, arXiv:2602.07563, recursion (41).

namespace Assignment

/-- The division-free equation (41), matching the H3 reduction. -/
structure Table (k m n : ℕ) (z : ℂ) (L : ℕ → ℕ → ℂ) : Prop where
  start : L 0 0 = 1
  off : (∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j < i →
          (((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) - ((i - j : ℕ) : ℂ) * z) * L i j =
            ((n - k + i : ℕ) : ℂ) * L (i - 1) j +
              if j = 0 then 0
              else ((i - j + 1 : ℕ) : ℂ) * ((m - j : ℕ) : ℂ) * z * L i (j - 1) +
                ((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) * L (i - 1) (j - 1))
  diag : (∀ i : ℕ, 1 ≤ i → i ≤ k →
          ((n - k + i : ℕ) : ℂ) * L i i =
            z * L i (i - 1) + ((n - k + i : ℕ) : ℂ) * L (i - 1) (i - 1))

end Assignment

namespace Assignment

noncomputable def forcing (q : ℕ → ℂ) (u : ℕ → ℕ → ℂ) (i r : ℕ) :=
  u i r - (if r = 0 then 0 else (q i * (1 - ((r-1:ℕ):ℂ) / (i:ℂ)) * u i (r-1) +
    (1 - q i) * u (i-1) (r-1)))

end Assignment

namespace Assignment
open Finset

/-- One row of the change of basis has a nonzero diagonal even near the first pole. -/
theorem row_diag (q : ℂ) (hq : ‖q‖ ≤ 1) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x ≤ ‖1 - q + q * x‖ ∧ ‖1 - q‖ ≤ (1 + x) * ‖1 - q + q * x‖ := by
  have half : (1 - x/2) * ‖1 - q‖ ≤ ‖1 - q + q * x‖ := by
    have A : ‖q‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q]
    have B : ‖1 - q‖ ^ 2 ≤ 4 := by
      have h := norm_sub_le (1 : ℂ) q
      rw [norm_one] at h
      nlinarith [norm_nonneg (1 - q)]
    have id : ‖1 - q + q * x‖ ^ 2 =
        (1-x) * ‖1-q‖^2 + x^2 + x*(1-x)*(1-‖q‖^2) := by
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
        Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.one_re,
        Complex.one_im,Complex.ofReal_re,Complex.ofReal_im]
      ring
    have D : ((1-x/2)*‖1-q‖)^2 ≤ ‖1-q+q*x‖^2 := by
      rw [id]
      nlinarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr B),
        mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hx')) (sub_nonneg.mpr A)]
    nlinarith only [D,norm_nonneg (1-q+q*x)]
  constructor
  · rw [show (1-q+q*x : ℂ) = 1-q*(↑(1-x : ℝ)) by push_cast; ring]
    have h := norm_sub_norm_le (1 : ℂ) (q * ↑(1-x : ℝ))
    rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx')] at h
    nlinarith
  · exact le_trans (b := (1+x)*((1-x/2)*‖1-q‖))
      (by nlinarith only [mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hx')) (norm_nonneg (1-q))])
      (mul_le_mul_of_nonneg_left half (by positivity))

theorem decay {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * (1+b) ≤ 1) (r : ℕ) :
    (1 + r*b) * a^r ≤ 1 := by
  have first : 1 + r*b ≤ (1+b)^r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ]
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1+b),
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (sq_nonneg b)]
  apply le_trans (mul_le_mul_of_nonneg_right first (pow_nonneg ha r))
  rw [← mul_pow, mul_comm (1+b)]
  exact pow_le_one₀ (by positivity) h

end Assignment

namespace Assignment
open Finset

noncomputable def mass (R : ℝ) (f : ℕ → ℂ) (r : ℕ) := ‖f r‖ * R ^ r
noncomputable def tail (R : ℝ) (f : ℕ → ℂ) (i : ℕ) :=
  ∑ j ∈ range i, mass R f (j+1)
noncomputable def total (R : ℝ) (f : ℕ → ℂ) (i : ℕ) :=
  ∑ j ∈ range (i+1), mass R f j

variable {i : ℕ} {R : ℝ} {f : ℕ → ℂ}

theorem positive_mass (hR : 0 ≤ R) (f : ℕ → ℂ) (r : ℕ) : 0 ≤ mass R f r :=
  mul_nonneg (norm_nonneg _) (pow_nonneg hR _)

theorem total_eq (R : ℝ) (hf : f 0 = 1) (i : ℕ) : total R f i = tail R f i + 1 := by
  unfold total tail
  rw [sum_range_succ']
  simp [mass,hf]

theorem total_le {S : ℝ} (f : ℕ → ℂ) (hR : 0 ≤ R) (hs : R ≤ S) (i : ℕ) :
    total R f i ≤ total S f i := by
  apply sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hs _) (norm_nonneg _)

theorem total_prev (hi : 1 ≤ i) (h : f i = 0) (R : ℝ) :
    total R f i = total R f (i-1) := by
  unfold total
  rw [Nat.sub_add_cancel hi,sum_range_succ]
  simp [mass,h]

theorem transfer_le (hR : 1 ≤ R) (i : ℕ) (f : ℕ → ℂ) :
    (∑ j ∈ range i, (((j+1:ℕ):ℝ) * mass R f (j+1) +
        ((i-j:ℕ):ℝ) * R * mass R f j)) ≤ (i:ℝ)*R*total R f i := by
  rw [sum_add_distrib]
  have first : (∑ j ∈ range i, ((j+1:ℕ):ℝ) * mass R f (j+1)) =
      ∑ j ∈ range (i+1), (j:ℝ) * mass R f j := by
    rw [sum_range_succ']
    simp
  have second : (∑ j ∈ range i, ((i-j:ℕ):ℝ) * R * mass R f j) =
      ∑ j ∈ range (i+1), ((i-j:ℕ):ℝ) * R * mass R f j := by
    rw [sum_range_succ]
    simp
  rw [first,second,← sum_add_distrib,total,mul_sum]
  apply sum_le_sum
  intro j hj
  have le : j ≤ i := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [Nat.cast_sub le,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (positive_mass (by linarith) _ _)
  nlinarith [Nat.cast_nonneg (α:=ℝ) j]

theorem forcing_part {q : ℕ → ℂ} {u : ℕ → ℕ → ℂ} (hi : 1 ≤ i)
    (hq : ‖q i‖ ≤ 1) (hR : 0 ≤ R) {j : ℕ} (hj : j < i) :
    mass R (forcing q u i) (j+1) ≤ mass R (u i) (j+1) +
      R * mass R (u i) j + 2*R*mass R (u (i-1)) j := by
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  have hj' : (j:ℝ) / i ≤ 1 := (div_le_one hi').mpr (by exact_mod_cast hj.le)
  have hq' : ‖1 - q i‖ ≤ 2 := by
    have h := norm_sub_le (1:ℂ) (q i)
    rw [norm_one] at h
    linarith
  have bound : ‖q i * (1 - (j:ℂ)/i)‖ ≤ 1 := by
    rw [norm_mul,show (1 - (j:ℂ)/i) = ↑(1 - (j:ℝ)/i) by push_cast; rfl,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hj')]
    exact mul_le_one₀ hq (by linarith) (by linarith [show 0 ≤ (j:ℝ)/i by positivity])
  have h : ‖forcing q u i (j+1)‖ ≤ ‖u i (j+1)‖ + (1*‖u i j‖ + 2*‖u (i-1) j‖) := by
    simp only [forcing,Nat.add_one_ne_zero,ite_false,add_tsub_cancel_right]
    apply le_trans (norm_sub_le _ _)
    apply add_le_add le_rfl
    apply le_trans (norm_add_le _ _)
    rw [norm_mul _ (u i j),norm_mul _ (u (i-1) j)]
    exact add_le_add (mul_le_mul_of_nonneg_right bound (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hq' (norm_nonneg _))
  unfold mass
  apply le_trans (mul_le_mul_of_nonneg_right h (pow_nonneg hR _))
  rw [pow_succ]
  exact le_of_eq (by ring)

end Assignment

namespace Assignment
open Finset

noncomputable def radius (k i : ℕ) := (k:ℝ) / (max i 1:ℕ)
theorem radius_eq {i : ℕ} (k : ℕ) (hi : 1 ≤ i) : radius k i = (k:ℝ) / i := by
  rw [radius,max_eq_left hi]

theorem radius_mono {i j : ℕ} (k : ℕ) (h : i ≤ j) : radius k j ≤ radius k i := by
  unfold radius
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact_mod_cast max_le_max h (le_refl (1:ℕ))
theorem mul_radius {i : ℕ} (k : ℕ) (hi : 1 ≤ i) : (i:ℝ)*radius k i = k := by
  rw [radius_eq k hi,mul_div_cancel₀ _ (by positivity)]

theorem propagate {k i r : ℕ} (hi : 1 ≤ i) (prev : ℕ → ℂ) (top : prev i = 0)
    (hr : 1 ≤ r) (le : r ≤ i) :
    (1+(r:ℝ)/i) * mass (radius k i) prev r ≤ mass (radius k (i-1)) prev r := by
  by_cases eq : r = i
  · simp [eq,mass,top]
  have lit : 1 ≤ i-1 := by omega
  let a : ℝ := (i-1:ℕ) / (i:ℝ)
  have hp : (0:ℝ) < i := by positivity
  have ha : 0 ≤ a := by unfold a; positivity
  have shrink : a * (1+1/(i:ℝ)) ≤ 1 := by
    unfold a
    rw [Nat.cast_sub hi,Nat.cast_one]
    field_simp
    nlinarith
  have h := decay ha (by positivity : 0 ≤ 1/(i:ℝ)) shrink r
  rw [mul_one_div] at h
  have scale : radius k i = a * radius k (i-1) := by
    rw [radius_eq k hi,radius_eq k lit]
    unfold a
    have h0 : (0:ℝ) < ↑(i-1:ℕ) := by positivity
    field_simp
  unfold mass
  rw [scale,mul_pow]
  have h0 : 0 ≤ radius k (i-1) := by unfold radius; positivity
  have h1 := mul_le_mul_of_nonneg_right h (show 0 ≤ ‖prev r‖ * radius k (i-1)^r by positivity)
  linarith only [h1]

theorem step_bound {k i m r : ℕ} (hi : 1 ≤ i) (hr : 1 ≤ r) (le : r ≤ i)
    (q : ℂ) (hq : ‖q‖ ≤ 1) (cur prev : ℕ → ℂ) (top : prev i = 0)
    (err : ℂ) (eq : (m:ℂ) * ((1 - q + q * r / i) * cur r - (1 - q) * prev r) = err) :
    (m:ℝ) * mass (radius k i) cur r ≤ (m:ℝ) * mass (radius k (i-1)) prev r +
      (i:ℝ) * (‖err‖ * radius k i ^ r) := by
  let d := (1 - q + q * r / i)
  have ip : (0:ℝ) < i := by positivity
  have rp : (1:ℝ) ≤ r := by exact_mod_cast hr
  have ri : (r:ℝ)/i ≤ 1 := (div_le_one ip).mpr (by exact_mod_cast le)
  obtain ⟨lower,upper⟩ := row_diag q hq (by positivity : 0 ≤ (r:ℝ)/i) ri
  rw [show 1-q+q*↑((r:ℝ)/i) = d by unfold d; push_cast; ring] at lower upper
  have h1 : 1 ≤ ‖d‖ * (i:ℝ) := rp.trans ((div_le_iff₀ ip).mp lower)
  have h2 : 0 < ‖d‖ := by nlinarith
  have ia : (m:ℝ)*(‖d‖*‖cur r‖) ≤ ‖err‖ + (m:ℝ)*(‖1-q‖*‖prev r‖) := by
    have aux : (m:ℂ) * (d * cur r) = err + (m:ℂ) * ((1-q)*prev r) := by
      rw [← eq]; unfold d; ring
    have h := norm_add_le err ((m:ℂ)*((1-q)*prev r))
    rwa [← aux,norm_mul,norm_mul d,norm_mul (m:ℂ),norm_mul (1-q),Complex.norm_natCast] at h
  have rs : 0 ≤ radius k i := by unfold radius; positivity
  have prevbound : ‖1-q‖ * mass (radius k i) prev r ≤
      ‖d‖ * mass (radius k (i-1)) prev r := by
    apply le_trans (mul_le_mul_of_nonneg_right upper (positive_mass rs _ _))
    rw [mul_comm _ ‖d‖,mul_assoc]
    exact mul_le_mul_of_nonneg_left (propagate hi prev top hr le) h2.le
  apply le_of_mul_le_mul_left _ h2
  have h3 := mul_le_mul_of_nonneg_right ia (pow_nonneg rs r)
  have h4 := mul_le_mul_of_nonneg_left prevbound (Nat.cast_nonneg (α:=ℝ) m)
  have h5 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ ‖err‖ * radius k i ^ r by positivity)
  unfold mass at *
  linarith only [h3,h4,h5]
end Assignment

namespace Assignment
open Finset
variable {k i : ℕ} {q : ℕ → ℂ} {u : ℕ → ℕ → ℂ}

noncomputable def energy (k : ℕ) (u : ℕ → ℕ → ℂ) (i : ℕ) :=
  tail (radius k i) (u i) i

theorem forcing_total (hi : 1 ≤ i) (ik : i ≤ k)
    (hq : ‖q i‖ ≤ 1) (uz : ∀ j, j ≤ k → u j 0 = 1) :
    total (radius k i) (forcing q u i) i ≤
       2 * radius k i * (2 + energy k u i + energy k u (i-1)) := by
  let R := radius k i
  have hr : 1 ≤ R := by
    unfold R
    rw [radius_eq k hi]
    exact (one_le_div (by positivity : 0 < (i:ℝ))).mpr (by exact_mod_cast ik)
  have hp : 0 ≤ R := by linarith
  have fu : forcing q u i 0 = 1 := by simp [forcing,uz _ ik]
  have step : tail R (forcing q u i) i ≤ tail R (u i) i +
      R * (∑ j ∈ range i, mass R (u i) j) + 2*R * (∑ j ∈ range i, mass R (u (i-1)) j) := by
    unfold tail
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_le_sum (fun _ hj => forcing_part hi hq hp (mem_range.mp hj))
  have first : (∑ j ∈ range i, mass R (u i) j) ≤ energy k u i + 1 := by
    change _ ≤ tail R (u i) i + 1
    rw [← total_eq _ (uz _ ik),total,sum_range_succ]
    exact le_add_of_nonneg_right (positive_mass hp _ _)
  have second : (∑ j ∈ range i, mass R (u (i-1)) j) ≤ energy k u (i-1) + 1 := by
    have zb := uz (i-1) (by omega)
    rw [energy,← total_eq _ zb]
    apply le_trans _ (total_le (u (i-1)) hp (radius_mono k (show i-1 ≤ i by omega)) (i-1))
    rw [total,Nat.sub_add_cancel hi]
  have nn : 0 ≤ tail R (u i) i := sum_nonneg (fun _ _ => positive_mass hp _ _)
  rw [total_eq _ fu]
  have a := mul_le_mul_of_nonneg_left first hp
  have b := mul_le_mul_of_nonneg_left second (show 0 ≤ 2*R by positivity)
  have c := mul_le_mul_of_nonneg_right hr (show 0 ≤ tail R (u i) i + 1 by linarith)
  change tail R (forcing q u i) i + 1 ≤ 2*R*(2 + energy k u i + energy k u (i-1))
  change _ ≤ R * (tail R (u i) i + 1) at a
  change _ ≤ 2*R*(2 + tail R (u i) i + energy k u (i-1))
  linarith only [step,a,b,c]

noncomputable def diff (f : ℕ → ℂ) (i j : ℕ) :=
  ((j+1:ℕ):ℂ) * f (j+1) + ((i-j:ℕ):ℂ) * f j

theorem diff_sum (f : ℕ → ℂ) (hi : 1 ≤ i) (ik : i ≤ k) :
    (∑ j ∈ range i, ‖diff f i j‖ * radius k i ^ (j+1)) ≤
      (k:ℝ)*total (radius k i) f i := by
  have hr : 1 ≤ radius k i := by
    rw [radius_eq k hi]
    exact (one_le_div (by positivity : 0 < (i:ℝ))).mpr (by exact_mod_cast ik)
  have h := transfer_le hr i f
  rw [mul_radius k hi] at h
  apply le_trans _ h
  apply sum_le_sum
  intro j _
  unfold diff
  apply le_trans (mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg (by linarith) _))
  rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
  unfold mass
  rw [pow_succ]
  exact le_of_eq (by ring)

end Assignment

namespace Assignment
open Finset

theorem row_energy {k m i : ℕ} (hi : 1 ≤ i) (ik : i ≤ k)
    (q : ℕ → ℂ) (hq : ‖q i‖ < 1)
    (u : ℕ → ℕ → ℂ) (uz : ∀ j, j ≤ k → u j 0 = 1) (deg : ∀ i r, i < r → u i r = 0)
    (step : ∀ r : ℕ, 1 ≤ r → r ≤ i →
      (m:ℂ) * ((1 - q i + q i * r / i) * u i r - (1 - q i) * u (i-1) r) =
      (r:ℂ) * forcing q u i r + ((i-r+1:ℕ):ℂ) * forcing q u i (r-1)) :
    (m:ℝ) * energy k u i ≤ (m:ℝ) * energy k u (i-1) +
      2 * (k:ℝ)^2 * (2 + energy k u i + energy k u (i-1)) := by
  let F := forcing q u i
  have top : u (i-1) i = 0 := deg _ _ (by omega)
  have local_step : ∀ j ∈ range i, (m:ℝ) * mass (radius k i) (u i) (j+1) ≤
      (m:ℝ) * mass (radius k (i-1)) (u (i-1)) (j+1) +
      (i:ℝ) * (‖diff F i j‖ * radius k i ^ (j+1)) := by
    intro j hj
    have lt := mem_range.mp hj
    apply step_bound hi (by omega) lt (q i) hq.le _ _ top
    unfold diff F
    simpa only [show i-(j+1)+1 = i-j by omega,Nat.add_sub_cancel] using
      step (j+1) (by omega) lt
  have h := sum_le_sum local_step
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum] at h
  have stop : tail (radius k (i-1)) (u (i-1)) i = energy k u (i-1) := by
    unfold energy tail
    conv_lhs => arg 1; rw [show i = (i-1)+1 by omega]
    rw [sum_range_succ]
    simp [Nat.sub_add_cancel hi,mass,top]
  have h' : (m:ℝ) * energy k u i ≤ (m:ℝ) * energy k u (i-1) +
      (i:ℝ)*((k:ℝ)*total (radius k i) F i) := by
    rw [← stop]
    exact le_trans h (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (diff_sum F hi ik) (by positivity)))
  refine le_trans h' (add_le_add le_rfl ?_)
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (forcing_total hi ik hq.le uz)
      (Nat.cast_nonneg (α:=ℝ) k)) (Nat.cast_nonneg (α:=ℝ) i))
  calc
    _ = 2 * (k:ℝ) * (i * radius k i) * (2 + energy k u i + energy k u (i-1)) := by ring
    _ ≤ 2 * (k:ℝ)^2 * (2 + energy k u i + energy k u (i-1)) := by
      rw [mul_radius k hi,pow_two,← mul_assoc]

theorem next_energy {e f : ℝ} {k m i : ℕ} (hk : 1 ≤ k) (hm : 8*k^3 ≤ m)
    (ik : i ≤ k) (hi : 1 ≤ i) (prev : f ≤ ((i-1:ℕ):ℝ) / k)
    (step : (m:ℝ)*e ≤ (m:ℝ)*f + 2*(k:ℝ)^2*(2+e+f)) :
    e < (i:ℝ)/k := by
  have kp : (0:ℝ) < k := by positivity
  have low : 8*(k:ℝ)^3 ≤ m := by exact_mod_cast hm
  rw [Nat.cast_sub hi,Nat.cast_one,le_div_iff₀ kp] at prev
  rw [lt_div_iff₀ kp]
  by_contra! bad
  have small : (i:ℝ) ≤ k := by exact_mod_cast ik
  have gap : 0 ≤ e-f := by
    apply nonneg_of_mul_nonneg_left _ kp
    linarith
  have t := mul_le_mul_of_nonneg_right low gap
  have s : 0 ≤ (k:ℝ)^2 * (2+e+f - 4*(k:ℝ)*(e-f)) := by linarith only [step,t]
  have z := nonneg_of_mul_nonneg_right s (by positivity : 0 < (k:ℝ)^2)
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have gap' : 0 ≤ e*k-f*k-1 := by linarith
  nlinarith only [prev,small,mul_nonneg (show 0 ≤ (4:ℝ)*k-1 by linarith) gap',
    mul_nonneg kp.le z]

theorem stable {k m : ℕ} (hk : 1 ≤ k) (hm : 8*k^3 ≤ m)
    (q : ℕ → ℂ) (hq : ∀ i, 1 ≤ i → i ≤ k → ‖q i‖ < 1)
    (u : ℕ → ℕ → ℂ) (uz : ∀ i, i ≤ k → u i 0 = 1)
    (deg : ∀ i r, i < r → u i r = 0)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ r : ℕ, 1 ≤ r → r ≤ i →
      (m:ℂ) * ((1 - q i + q i * r / i) * u i r - (1 - q i) * u (i-1) r) =
      (r:ℂ) * forcing q u i r + ((i-r+1:ℕ):ℂ) * forcing q u i (r-1)) :
    (∑ j ∈ range (k+1), u k j) ≠ 0 := by
  have grow (i : ℕ) (hi : 1 ≤ i) (ik : i ≤ k)
      (prev : energy k u (i-1) ≤ ((i-1:ℕ):ℝ) / k) : energy k u i < (i:ℝ)/k :=
    next_energy hk hm ik hi prev (row_energy hi ik q (hq i hi ik) u uz deg (step i hi ik))
  have ind (i : ℕ) (ik : i ≤ k) : energy k u i ≤ (i:ℝ)/k := by
    induction i with
    | zero => simp [energy,tail]
    | succ i ih => exact (grow _ (by omega) ik (ih (by omega))).le
  have last := grow k hk le_rfl (ind _ (by omega))
  have kp : (k:ℝ) ≠ 0 := by positivity
  rw [energy,tail,radius_eq k hk,div_self kp] at last
  simp only [mass,one_pow,mul_one] at last
  have lt : ‖∑ j ∈ range k, u k (j+1)‖ < 1 :=
    lt_of_le_of_lt (norm_sum_le _ _) last
  rw [sum_range_succ',uz k le_rfl]
  intro eq
  rw [eq_neg_of_add_eq_zero_left eq,norm_neg,norm_one] at lt
  exact (lt_irrefl _ lt)

end Assignment

/-!
A change of basis for the triangular assignment recursion.
The degree i row uses y^j (1-y)^(i-j), without binomial factors.
-/
namespace Assignment
noncomputable section
open Finset Polynomial

def B (i j : ℕ) : ℂ[X] := X^j * (1-X)^(i-j)

def euler (p : ℂ[X]) := X * derivative p

def raise (i : ℕ) (p : ℂ[X]) := X * (C (i:ℂ) * p - euler p)

def indexOp (i : ℕ) (p : ℂ[X]) := euler p + raise i p

def expand (i : ℕ) (a : ℕ → ℂ) := ∑ j ∈ range (i+1), C (a j) * B i j

theorem euler_pow (j : ℕ) : euler (X^j) = C (j:ℂ) * X^j := by
  cases j with
  | zero => simp [euler]
  | succ j => rw [euler,derivative_X_pow_succ,pow_succ,Nat.cast_succ]; ring

theorem euler_B {i j : ℕ} (hj : j ≤ i) :
    euler (B i j) = C (j:ℂ) * B i j - C (((i-j:ℕ):ℂ)) * B i (j+1) := by
  have hx : X * derivative (X^j : ℂ[X]) = C (j:ℂ) * X^j := euler_pow j
  rw [B,euler,derivative_mul,mul_add,← mul_assoc,hx]
  by_cases eq : j=i
  · subst i
    simp [B]
  · have diff : i-j = (i-(j+1))+1 := by omega
    rw [diff,derivative_pow_succ,derivative_sub,derivative_one,derivative_X]
    unfold B
    rw [pow_succ X j,Nat.cast_add,Nat.cast_one]
    ring

theorem raise_B {i j : ℕ} (hj : j ≤ i) :
    raise i (B i j) = C (((i-j:ℕ):ℂ)) * B i (j+1) := by
  rw [raise,euler_B hj]
  have split : C (i:ℂ) = C (j:ℂ) + (C (((i-j:ℕ):ℂ)) : ℂ[X]) := by
    rw [← map_add, Nat.cast_sub hj]; congr 1; ring
  rw [split]
  by_cases eq : j=i
  · subst i
    simp
  · have diff : i-j = (i-(j+1))+1 := by omega
    unfold B
    rw [diff,pow_succ X j,pow_succ (1-X : ℂ[X]) (i-(j+1))]
    ring

theorem index_B {i j : ℕ} (hj : j ≤ i) :
    indexOp i (B i j) = C (j:ℂ) * B i j := by
  rw [indexOp,euler_B hj,raise_B hj]; ring

theorem index_sum {α : Type} (s : Finset α) (f : α → ℂ[X]) (i : ℕ) :
    indexOp i (∑ j ∈ s, f j) = ∑ j ∈ s, indexOp i (f j) := by
  simp only [indexOp,raise,euler,derivative_sum,mul_sub,mul_sum,sum_sub_distrib,sum_add_distrib]

theorem raise_sum {α : Type} (s : Finset α) (f : α → ℂ[X]) (i : ℕ) :
    raise i (∑ j ∈ s, f j) = ∑ j ∈ s, raise i (f j) := by
  simp only [raise,euler,derivative_sum,mul_sub,mul_sum,sum_sub_distrib]

theorem index_expand (i : ℕ) (a : ℕ → ℂ) :
    indexOp i (expand i a) = expand i (fun j => j * a j) := by
  unfold expand
  rw [index_sum]
  apply sum_congr rfl
  intro j hj
  have le : j ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have c (x : ℂ) (p : ℂ[X]) : indexOp i (C x * p) = C x * indexOp i p := by
    simp only [indexOp,raise,euler,derivative_mul,derivative_C,zero_mul,zero_add]
    ring
  rw [c,index_B le,map_mul]
  ring

theorem degree_expand (i : ℕ) (a : ℕ → ℂ) : (expand i a).natDegree ≤ i := by
  unfold expand
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have le : j ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have h : (1-X : ℂ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  unfold B
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  rw [natDegree_X_pow]
  exact (Nat.add_le_add_left ((natDegree_pow_le).trans (Nat.mul_le_mul_left _ h)) _).trans
    (by omega)

theorem zero_expand (i : ℕ) (a : ℕ → ℂ) : (expand i a).coeff 0 = a 0 := by
  rw [coeff_zero_eq_eval_zero,expand,eval_finsetSum,sum_eq_single_of_mem 0 (by simp)]
  · simp [B]
  · intro j _ ne
    simp [B,zero_pow ne]

theorem one_expand (i : ℕ) (a : ℕ → ℂ) : (expand i a).eval 1 = a i := by
  rw [expand,eval_finsetSum,sum_eq_single_of_mem i (by simp)]
  · simp [B]
  · intro j hj ne
    have lt := mem_range.mp hj
    have diff : i-j ≠ 0 := by omega
    simp [B,zero_pow diff]

end
end Assignment

namespace Assignment
noncomputable section
open Finset Polynomial

def shift (a : ℕ → ℂ) (j : ℕ) := if j = 0 then 0 else a (j-1)

def keep (i : ℕ) (a : ℕ → ℂ) (j : ℕ) := if j = i then 0 else a j

def up (i : ℕ) (a : ℕ → ℂ) := shift (fun j => ((i:ℂ) - j) * a j)

def rowForce (i : ℕ) (t : ℂ) (a b : ℕ → ℂ) (j : ℕ) :=
  a j - (t * up i a j + (1 - i*t) * shift b j)

/-- At column j the preceding row contributes b(j) to the unshifted part
and b(j−1) to the shifted part. The former is zero beyond the row. -/
def rowEq (m i : ℕ) (t : ℂ) (a b : ℕ → ℂ) :=
  ∀ j, j ≤ i → ((m:ℂ) - j) * rowForce i t a b j =
    m * (t * (((i:ℂ) - j) * a j) + (1 - i*t) * keep i b j)

def polyForce (i : ℕ) (t : ℂ) (P R : ℂ[X]) :=
  P - (C t * raise i P + C (1 - i*t) * (X * R))

theorem expand_sub (i : ℕ) (a b : ℕ → ℂ) :
    expand i (fun j => a j - b j) = expand i a - expand i b := by
  simp only [expand,map_sub,sub_mul,sum_sub_distrib]

theorem expand_add (i : ℕ) (a b : ℕ → ℂ) :
    expand i (fun j => a j + b j) = expand i a + expand i b := by
  simp only [expand,map_add,add_mul,sum_add_distrib]

theorem expand_c (i : ℕ) (c : ℂ) (a : ℕ → ℂ) :
    expand i (fun j => c * a j) = C c * expand i a := by
  simp only [expand,map_mul,mul_sum,mul_assoc]

theorem expand_shift (i : ℕ) (a : ℕ → ℂ) :
    expand i (shift a) = ∑ j ∈ range i, C (a j) * B i (j+1) := by
  unfold expand
  rw [sum_range_succ']
  simp [shift]

theorem raise_expand (i : ℕ) (a : ℕ → ℂ) :
    expand i (up i a) = raise i (expand i a) := by
  rw [up,expand_shift,expand,raise_sum,sum_range_succ]
  have c (x : ℂ) (p : ℂ[X]) : raise i (C x * p) = C x * raise i p := by
    simp only [raise,euler,derivative_C_mul]
    ring
  rw [c (a i),raise_B (le_refl i)]
  simp only [tsub_self,Nat.cast_zero,map_zero,zero_mul,mul_zero,add_zero]
  apply sum_congr rfl
  intro j hj
  have le := (mem_range.mp hj).le
  rw [c,raise_B le,Nat.cast_sub le,map_mul]
  ring

theorem shift_prev (i : ℕ) (a : ℕ → ℂ) :
    expand (i+1) (shift a) = X * expand i a := by
  rw [expand_shift,expand,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [B,B,Nat.add_sub_add_right,pow_succ]
  ring

theorem keep_prev (i : ℕ) (a : ℕ → ℂ) :
    expand (i+1) (keep (i+1) a) = (1-X) * expand i a := by
  unfold expand
  rw [sum_range_succ,mul_sum]
  simp only [keep,if_true,map_zero,zero_mul,add_zero]
  apply sum_congr rfl
  intro j hj
  have lt := mem_range.mp hj
  rw [if_neg lt.ne,B,B,show i+1-j = i-j+1 by omega,pow_succ (1-X : ℂ[X])]
  ring

theorem force_expand {i : ℕ} (hi : 1 ≤ i) (t : ℂ) (a b : ℕ → ℂ) :
    expand i (rowForce i t a b) = polyForce i t (expand i a) (expand (i-1) b) := by
  cases i with
  | zero => omega
  | succ k =>
    unfold rowForce polyForce
    rw [expand_sub,expand_add,expand_c,expand_c _ _ (shift b),raise_expand,shift_prev]
    rfl

/-- In monomial coordinates the principal part is diagonal. All terms
which depend on the larger dimension m enter through the index operator. -/
theorem poly_step {m i : ℕ} {t : ℂ} {a b : ℕ → ℂ} (hi : 1 ≤ i) (row : rowEq m i t a b) :
    C (m:ℂ) * (C (1 - i*t) * expand i a + C t * euler (expand i a) -
      C (1 - i*t) * expand (i-1) b) =
    indexOp i (polyForce i t (expand i a) (expand (i-1) b)) := by
  have mapped :
      expand i (fun j => (m:ℂ) * rowForce i t a b j - (j:ℂ) * rowForce i t a b j) =
      expand i (fun j => (m:ℂ) * (t * (((i:ℂ) - j) * a j) + (1 - i*t) * keep i b j)) := by
    apply sum_congr rfl
    intro j hj
    dsimp only
    rw [← sub_mul,row j (Nat.lt_succ_iff.mp (mem_range.mp hj))]
  have down : expand i (fun j => ((i:ℂ) - j) * a j) =
      C (i:ℂ) * expand i a - indexOp i (expand i a) := by
    simp only [sub_mul,expand_sub,expand_c,index_expand]
  have hold : expand i (keep i b) = (1-X) * expand (i-1) b := by
    cases i with
    | zero => omega
    | succ k => exact keep_prev k b
  rw [expand_sub,← index_expand i (rowForce i t a b),expand_c,expand_c,expand_add,expand_c,
    down,expand_c,hold,force_expand hi] at mapped
  have solved := sub_eq_iff_eq_add.mp mapped
  rw [show indexOp i (polyForce i t (expand i a) (expand (i-1) b)) =
    C (m:ℂ) * polyForce i t (expand i a) (expand (i-1) b) -
    C (m:ℂ) * (C t * (C (i:ℂ) * expand i a - indexOp i (expand i a)) +
    C (1 - i*t) * ((1-X) * expand (i-1) b)) from eq_sub_of_add_eq (by rw [add_comm]; exact solved.symm)]
  unfold polyForce indexOp
  simp only [map_sub,map_one,map_mul]
  ring

end
end Assignment

namespace Assignment
noncomputable section
open Finset Polynomial

theorem coeff_euler (p : ℂ[X]) (r : ℕ) : (euler p).coeff r = r * p.coeff r := by
  cases r with
  | zero => simp [euler]
  | succ r =>
    rw [euler,coeff_X_mul,coeff_derivative]
    push_cast
    ring

theorem coeff_raise (i r : ℕ) (p : ℂ[X]) :
    (raise i p).coeff (r+1) = ((i:ℂ) - r) * p.coeff r := by
  rw [raise,coeff_X_mul,coeff_sub,coeff_C_mul,coeff_euler]
  ring

theorem coeff_indexOp (i r : ℕ) (p : ℂ[X]) :
    (indexOp i p).coeff (r+1) = ((r+1:ℕ):ℂ) * p.coeff (r+1) +
      ((i:ℂ) - r) * p.coeff r := by
  rw [indexOp,coeff_add,coeff_euler,coeff_raise]

def monomials (P : ℕ → ℂ[X]) (i r : ℕ) := (P i).coeff r

def ratio (t : ℕ → ℂ) (i : ℕ) := (i:ℂ) * t i

theorem coeff_force {i : ℕ} (hi : 1 ≤ i) (t : ℕ → ℂ) (P : ℕ → ℂ[X]) (r : ℕ) :
    (polyForce i (t i) (P i) (P (i-1))).coeff r =
      forcing (ratio t) (monomials P) i r := by
  cases r with
  | zero => simp [forcing,monomials,polyForce,raise]
  | succ r =>
    have ip : (i:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hi)
    simp only [polyForce,coeff_sub,coeff_add,coeff_C_mul,coeff_raise,coeff_X_mul,
      forcing,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,ratio,monomials]
    field_simp

theorem coefficient_step {m i : ℕ} {t : ℕ → ℂ} {a : ℕ → ℕ → ℂ}
    (hi : 1 ≤ i) (row : rowEq m i (t i) (a i) (a (i-1))) :
    let u := monomials (fun j => expand j (a j))
    let q := ratio t
    ∀ r : ℕ, 1 ≤ r → r ≤ i →
      (m:ℂ) * ((1 - q i + q i * r / i) * u i r - (1 - q i) * u (i-1) r) =
        (r:ℂ) * forcing q u i r + ((i-r+1:ℕ):ℂ) * forcing q u i (r-1) := by
  intro u q r hr le
  cases r with
  | zero => omega
  | succ r =>
    have ip : (i:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hi)
    let P := fun j => expand j (a j)
    have raw := congrArg (fun p : ℂ[X] => p.coeff (r+1)) (poly_step hi row)
    rw [coeff_C_mul,coeff_sub,coeff_add,coeff_C_mul,coeff_C_mul,coeff_euler,coeff_C_mul,
      coeff_indexOp,coeff_force hi t P,coeff_force hi t P] at raw
    rw [Nat.succ_sub_one,show i-(r+1)+1 = i-r by omega,Nat.cast_sub (by omega : r ≤ i)]
    change (m:ℂ) * ((1 - ratio t i + ratio t i * (↑(r+1:ℕ):ℂ) / (i:ℂ)) *
      (P i).coeff (r+1) - (1 - ratio t i) * (P (i-1)).coeff (r+1)) = _
    convert raw using 1
    unfold ratio P
    field_simp

theorem monomial_end (i : ℕ) (a : ℕ → ℕ → ℂ) :
    (∑ j ∈ range (i+1), monomials (fun l => expand l (a l)) i j) = a i i := by
  have ev := eval_eq_sum_range' (Nat.lt_succ_of_le (degree_expand i (a i))) (1:ℂ)
  simpa [monomials,one_expand] using ev.symm

end
end Assignment

namespace Assignment
noncomputable section

def rate (k m n : ℕ) (z : ℂ) (i : ℕ) := z / ((m:ℂ) * ((n-k+i:ℕ):ℂ))

def scale (t : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | i+1 => (1 - (↑(i+1:ℕ):ℂ)*t (i+1)) * scale t i

def scaled (m : ℕ) (t : ℕ → ℂ) (L : ℕ → ℕ → ℂ) (i j : ℕ) :=
  (m:ℂ)^(i-j) * scale t i * L i j

theorem scale_step (t : ℕ → ℂ) {i : ℕ} (hi : 1 ≤ i) :
    scale t i = (1 - i*t i) * scale t (i-1) := by
  cases i with
  | zero => omega
  | succ i => rfl

theorem rate_eq {k m n i : ℕ} (z : ℂ) (hm : 1 ≤ m) (hi : 1 ≤ i) :
    z = rate k m n z i * m * ((n-k+i:ℕ):ℂ) := by
  have m0 : (m:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_zero_of_lt hm)
  have d0 : ((n-k+i:ℕ):ℂ) ≠ 0 := by exact_mod_cast (by omega : n-k+i ≠ 0)
  unfold rate
  field_simp

theorem shifted_scaled (m : ℕ) (t : ℕ → ℂ) (L : ℕ → ℕ → ℂ) {i j : ℕ} (le : j ≤ i) :
    shift (scaled m t L i) j = (m:ℂ)^(i-j+1) * scale t i * shift (L i) j := by
  by_cases eq : j=0
  · simp [shift,eq]
  · simp [shift,scaled,eq,show i-(j-1) = i-j+1 by omega]

theorem up_scaled (m : ℕ) (t : ℕ → ℂ) (L : ℕ → ℕ → ℂ) {i j : ℕ} (le : j ≤ i) :
    up i (scaled m t L i) j =
      ((i:ℂ)-j+1) * ((m:ℂ)^(i-j+1) * scale t i * shift (L i) j) := by
  rw [← shifted_scaled _ _ _ le]
  by_cases eq : j=0
  · simp [up,shift,eq]
  · simp only [up,shift,if_neg eq,Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one]
    ring

variable {k m n i j : ℕ} {z : ℂ} {L : ℕ → ℕ → ℂ}

theorem Table.raw (tab : Table k m n z L) (km : k ≤ m)
    (hi : 1 ≤ i) (ik : i ≤ k) (ji : j < i) :
    (((m:ℂ)-j) * ((n-k+i:ℕ):ℂ) - ((i:ℂ)-j)*z) * L i j =
      ((n-k+i:ℕ):ℂ) * L (i-1) j +
        (((i:ℂ)-j+1) * ((m:ℂ)-j) * z * shift (L i) j +
        ((m:ℂ)-j) * ((n-k+i:ℕ):ℂ) * shift (L (i-1)) j) := by
  have e := tab.off i hi ik j ji
  simp only [Nat.cast_sub (by omega : j ≤ m),Nat.cast_sub ji.le,Nat.cast_add,Nat.cast_one] at e ⊢
  by_cases eq : j=0 <;> simpa [shift,eq] using e

private theorem algebra {m i j t d s p a b c f : ℂ} (hd : d ≠ 0)
    (e : ((m-j) * d - (i-j)*(t*m*d)) * a = d*b +
        ((i-j+1)*(m-j)*(t*m*d)*c + (m-j)*d*f)) :
    (m-j)*((p*m)*((1-i*t)*s)*a -
      (t*((i-j+1)*(p*m*m*((1-i*t)*s)*c))+(1-i*t)*(p*m*s*f))) =
      m * (t*((i-j)*((p*m)*((1-i*t)*s)*a)) + (1-i*t)*(p*s*b)) := by
  apply mul_left_cancel₀ hd
  linear_combination p*m*(1-i*t)*s*e

theorem Table.row (tab : Table k m n z L) (km : k ≤ m) (hi : 1 ≤ i) (ik : i ≤ k) :
    rowEq m i (rate k m n z i) (scaled m (rate k m n z) L i)
      (scaled m (rate k m n z) L (i-1)) := by
  have hz := rate_eq (k:=k) (n:=n) z (by omega : 1 ≤ m) hi
  have hd : ((n-k+i:ℕ):ℂ) ≠ 0 := by exact_mod_cast (by omega : n-k+i ≠ 0)
  intro j le
  rcases le.eq_or_lt with eq|lt
  · subst j
    have diag := tab.diag i hi ik
    rw [hz] at diag
    have a : L i i = rate k m n z i * m * L i (i-1) + L (i-1) (i-1) := by
      apply mul_left_cancel₀ hd
      linear_combination diag
    simp only [rowForce,up,shift,keep,if_true,if_neg (by omega : i ≠ 0),scaled,
      Nat.cast_sub hi,Nat.cast_one,scale_step _ hi,a,tsub_self,pow_zero,
      show i-(i-1) = 1 by omega,pow_one]
    ring
  · have raw := tab.raw km hi ik lt
    rw [hz] at raw
    rw [rowForce,up_scaled _ _ _ le,shifted_scaled _ _ _ (by omega : j ≤ i-1),
      keep,if_neg lt.ne]
    unfold scaled
    rw [scale_step _ hi,show i-j = i-1-j+1 by omega,pow_succ,pow_succ]
    exact algebra hd raw

end
end Assignment

/-!
# A polynomial threshold for the zero-free disk in random assignment

For Wästlund's triangular recursion, if m ≥ 8 k³ and n ≥ k, the final
entry is nonzero throughout |z| < mn/k. The basis transformation has no
poles except the row factors already known to be nonzero in this disk.
-/
namespace Assignment
open Finset Polynomial
variable {k m n : ℕ} {z : ℂ} {L : ℕ → ℕ → ℂ}

theorem ratio_bound (km : k ≤ m) (kn : k ≤ n) (hz : ‖z‖ < (m:ℝ)*n/k)
    (i : ℕ) (hi : 1 ≤ i) (ik : i ≤ k) : ‖ratio (rate k m n z) i‖ < 1 := by
  have ip : 0 < (i:ℝ) := by positivity
  have kp : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have mp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have dp : 0 < ((n-k+i:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < n-k+i)
  have product : (i:ℝ)*n ≤ (k:ℝ)*((n-k+i:ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_sub kn]
    nlinarith [mul_nonneg (sub_nonneg.mpr (show (i:ℝ) ≤ k by exact_mod_cast ik))
      (sub_nonneg.mpr (show (k:ℝ) ≤ n by exact_mod_cast kn))]
  simp only [ratio,rate,norm_mul,norm_div,Complex.norm_natCast]
  rw [← mul_div_assoc,div_lt_one (mul_pos mp dp)]
  calc
    _ < (i:ℝ)*((m:ℝ)*n/k) := mul_lt_mul_of_pos_left hz ip
    _ ≤ _ := by
      rw [← mul_div_assoc,div_le_iff₀ kp]
      nlinarith [mul_le_mul_of_nonneg_left product mp.le]

theorem constant_preserved {m i : ℕ} {t : ℕ → ℂ} {a b : ℕ → ℂ}
    (hm : 1 ≤ m) (hi : 1 ≤ i) (h : ‖ratio t i‖ < 1)
    (row : rowEq m i (t i) a b) (hb : b 0 = 1) : a 0 = 1 := by
  have d : 1 - (i:ℂ)*t i ≠ 0 := by
    intro eq
    have bad : ratio t i = 1 := (sub_eq_zero.mp eq).symm
    simp [bad] at h
  have eq := row 0 (Nat.zero_le _)
  simp [rowForce,up,shift,keep,show 0 ≠ i by omega,hb] at eq
  apply mul_left_cancel₀ d
  have moved := eq.resolve_right (by omega)
  linear_combination moved

theorem Table.constant_term (tab : Table k m n z L)
    (km : k ≤ m) (kn : k ≤ n) (hz : ‖z‖ < (m:ℝ)*n/k) (i : ℕ) (le : i ≤ k) :
    scaled m (rate k m n z) L i 0 = 1 := by
  induction i with
  | zero => simp [scaled,scale,tab.start]
  | succ i ih =>
    have hi : 1 ≤ i+1 := by omega
    exact constant_preserved (by omega : 1 ≤ m) hi (ratio_bound km kn hz _ hi le)
      (tab.row km hi le) (ih (by omega))

/-- Full-disk nonvanishing for every matching size at a polynomial threshold. -/
theorem Table.wide (tab : Table k m n z L) (hk : 1 ≤ k) (km : k ≤ m)
    (kn : k ≤ n) (hm : 8*k^3 ≤ m) (hz : ‖z‖ < (m:ℝ)*n/k) : L k k ≠ 0 := by
  let t := rate k m n z
  let a := scaled m t L
  let u := monomials (fun i => expand i (a i))
  have uz : ∀ i, i ≤ k → u i 0 = 1 :=
    fun i le => (zero_expand i (a i)).trans (tab.constant_term km kn hz i le)
  have deg : ∀ i r, i < r → u i r = 0 :=
    fun i r hr => natDegree_le_iff_coeff_eq_zero.mp (degree_expand i (a i)) r hr
  have end_ne : a k k ≠ 0 := by
    rw [← monomial_end k a]
    exact stable hk hm (ratio t) (ratio_bound km kn hz) u uz deg
      (fun i hi ik => coefficient_step hi (tab.row km hi ik))
  intro zero
  apply end_ne
  simp [a,scaled,zero]

end Assignment

theorem OMA.solution : OMA.R_arxiv_2602_07563_R1_H3_R2.H2 := by
  intro k m n hk km kn big z hz L init off diag
  have tab : Assignment.Table k m n z L := ⟨init,off,diag⟩
  exact tab.wide (by omega) km kn big hz
