import Mathlib

/-!
# An optimal evaluation site for the integer linear-fractional CDF family

Eckhard asks for quantitative recovery of integer coefficients of a rational
cumulative distribution function from a uniform approximant.  In the family
`cdf k`, with an integer parameter from 0 through N+1, one evaluation attains
the sharp uniform noise threshold.  The two largest adjacent parameters give
the obstruction to any estimator which observes the entire function.

Source: https://mathoverflow.net/questions/140228 (Eckhard, CC BY-SA 3.0).
-/

namespace IntegerCdf

noncomputable section

def cdf (k : ℕ) (x : ℝ) := ((k:ℝ)+1)*x/(1+(k:ℝ)*x)

def leftRoot (N : ℕ) := Real.sqrt ((N:ℝ)+1)
def rightRoot (N : ℕ) := Real.sqrt ((N:ℝ)+2)
def site (N : ℕ) := 1/(1+leftRoot N * rightRoot N)
def gap (N : ℕ) := 1/(leftRoot N + rightRoot N)^2

/-- The endpoint conditions and pole-free normalization force the displayed
family for every integer numerator and denominator of degree at most one. -/
theorem classify (a b d : ℤ)
    (hp : ∀ x ∈ Set.Icc (0:ℝ) 1, 1+(d:ℝ)*x ≠ 0)
    (h₀ : ((a:ℝ)+b*0)/(1+d*0) = 0)
    (h₁ : ((a:ℝ)+b*1)/(1+d*1) = 1) :
    ∃ k : ℕ, d = k ∧ a = 0 ∧ b = (k:ℤ)+1 ∧
      ∀ x : ℝ, ((a:ℝ)+b*x)/(1+d*x) = cdf k x := by
  have hd : 0 ≤ d := by
    by_contra! hneg
    have hd' : (d:ℝ) ≤ -1 := by exact_mod_cast (show d ≤ -1 by omega)
    have hpos : 0 < -(d:ℝ) := by linarith
    have hx : 1/(-(d:ℝ)) ∈ Set.Icc (0:ℝ) 1 := by
      exact ⟨by positivity, (div_le_iff₀ hpos).mpr (by linarith)⟩
    apply hp _ hx
    have hdne : (d:ℝ) ≠ 0 := by linarith
    field_simp [hdne]
    ring
  obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le hd
  have ha : a = 0 := by exact_mod_cast (show (a:ℝ) = 0 by simpa using h₀)
  subst a
  have hden := hp 1 (by constructor <;> norm_num)
  have hb : (b:ℝ) = 1 + (k:ℝ) := by simpa using (div_eq_iff hden).mp h₁
  have hbi : b = (k:ℤ)+1 := by exact_mod_cast hb.trans (add_comm _ _)
  subst b
  exact ⟨k,rfl,rfl,rfl, by intro x; simp [cdf]⟩

private theorem roots (N : ℕ) :
    0 < leftRoot N ∧ 0 < rightRoot N ∧
    leftRoot N ^ 2 = (N:ℝ)+1 ∧ rightRoot N ^ 2 = (N:ℝ)+2 := by
  unfold leftRoot rightRoot
  exact ⟨by positivity, by positivity, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)⟩

theorem site_mem (N : ℕ) : site N ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨ha,hb,_,_⟩ := roots N
  unfold site
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_pos ha hb]

private theorem diff (j k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    cdf k x - cdf j x =
      (((k:ℝ)-j)*x*(1-x))/((1+(j:ℝ)*x)*(1+(k:ℝ)*x)) := by
  have hj : 0 < 1+(j:ℝ)*x := by positivity
  have hk : 0 < 1+(k:ℝ)*x := by positivity
  unfold cdf
  field_simp
  ring

private theorem adjacent (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    cdf (j+1) x - cdf j x = (x*(1-x))/((1+(j:ℝ)*x)*(1+((j:ℝ)+1)*x)) := by
  rw [diff j (j+1) hx]
  push_cast
  ring

private theorem square_certificate (N : ℕ) (x : ℝ) :
    (1+(N:ℝ)*x)*(1+((N:ℝ)+1)*x) - (leftRoot N + rightRoot N)^2*x*(1-x) =
      (1-x-leftRoot N*rightRoot N*x)^2 := by
  obtain ⟨_,_,ha,hb⟩ := roots N
  calc
    _ = (1-x+leftRoot N^2*x)*(1-x+rightRoot N^2*x) -
          (leftRoot N + rightRoot N)^2*x*(1-x) := by rw [ha,hb]; ring
    _ = _ := by ring

theorem worst_pair_upper (N : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    cdf (N+1) x - cdf N x ≤ gap N := by
  obtain ⟨ha,hb,_,_⟩ := roots N
  have hx₀ := hx.1
  rw [adjacent N hx₀]
  unfold gap
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [square_certificate N x, sq_nonneg (1-x-leftRoot N*rightRoot N*x)]

theorem worst_pair_exact (N : ℕ) :
    cdf (N+1) (site N) - cdf N (site N) = gap N := by
  obtain ⟨ha,hb,_,_⟩ := roots N
  have hx₀ := (site_mem N).1
  have hzero : 1-site N-leftRoot N*rightRoot N*site N = 0 := by
    unfold site
    have : 0 < 1+leftRoot N*rightRoot N := by positivity
    field_simp
    ring
  have cert := square_certificate N (site N)
  rw [hzero] at cert
  rw [adjacent N hx₀]
  unfold gap
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  nlinarith only [cert]

theorem maximal_gap_iff (N : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    cdf (N+1) x - cdf N x = gap N ↔ x = site N := by
  constructor
  · intro h
    have hx₀ := hx.1
    obtain ⟨ha,hb,_,_⟩ := roots N
    rw [adjacent N hx₀] at h
    unfold gap at h
    have hcross := (div_eq_div_iff (by positivity) (by positivity)).mp h
    have hzero : (1-x-leftRoot N*rightRoot N*x)^2 = 0 := by
      nlinarith only [hcross, square_certificate N x]
    have eq : 1-x-leftRoot N*rightRoot N*x = 0 := by
      rw [sq, mul_eq_zero] at hzero
      exact hzero.elim id id
    unfold site
    apply (eq_div_iff (by positivity)).mpr
    linarith only [show x*(1+leftRoot N*rightRoot N) = 1-(1-x-leftRoot N*rightRoot N*x) by ring, eq]
  · rintro rfl
    exact worst_pair_exact N

private theorem monotone_cdf {i j : ℕ} (hij : i ≤ j) {x : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) : cdf i x ≤ cdf j x := by
  have hcast : (i:ℝ) ≤ j := by exact_mod_cast hij
  have hx₀ := hx.1
  apply sub_nonneg.mp
  rw [diff i j hx₀]
  exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hcast) hx₀)
    (sub_nonneg.mpr hx.2)) (by positivity)

private theorem gap_order {i N : ℕ} (hi : i ≤ N) {x : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) :
    cdf (N+1) x - cdf N x ≤ cdf (i+1) x - cdf i x := by
  have hi' : (i:ℝ) ≤ N := by exact_mod_cast hi
  have hx₀ := hx.1
  rw [adjacent N hx₀, adjacent i hx₀]
  apply div_le_div_of_nonneg_left (mul_nonneg hx₀ (sub_nonneg.mpr hx.2)) (by positivity)
  apply mul_le_mul (by gcongr) (by gcongr) (by positivity) (by positivity)

theorem separated_at_site {i j N : ℕ} (hij : i < j) (hj : j ≤ N+1) :
    gap N ≤ cdf j (site N) - cdf i (site N) := by
  rw [← worst_pair_exact N]
  exact (gap_order (i := i) (by omega) (site_mem N)).trans
    (sub_le_sub_right (monotone_cdf (i := i+1) (by omega) (site_mem N)) _)

/-- One observed value with uniform error at most ε selects at most one parameter. -/
theorem one_site_unique {N i j : ℕ} {ε y : ℝ} (hi : i ≤ N+1) (hj : j ≤ N+1)
    (hε : 2*ε < gap N) (h₁ : |y-cdf i (site N)| ≤ ε)
    (h₂ : |y-cdf j (site N)| ≤ ε) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · have sep := separated_at_site h hj
    linarith [(abs_le.mp h₁).2, (abs_le.mp h₂).1]
  · exact h
  · have sep := separated_at_site h hi
    linarith [(abs_le.mp h₂).2, (abs_le.mp h₁).1]

/-- Midway between the final two CDFs gives indistinguishable observations at threshold. -/
theorem ambiguity {N : ℕ} {ε : ℝ} (hε : gap N ≤ 2*ε) :
    ∃ g : ℝ → ℝ, ∀ x ∈ Set.Icc (0:ℝ) 1,
      |g x-cdf N x| ≤ ε ∧ |g x-cdf (N+1) x| ≤ ε := by
  refine ⟨fun x => (cdf N x + cdf (N+1) x)/2, ?_⟩
  intro x hx
  have upper := worst_pair_upper N hx
  have lower := monotone_cdf (i := N) (j := N+1) (by omega) hx
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

def Identifiable (N : ℕ) (ε : ℝ) : Prop :=
  ∀ (g : ℝ → ℝ) (i j : ℕ), i ≤ N+1 → j ≤ N+1 →
    (∀ x ∈ Set.Icc (0:ℝ) 1, |g x-cdf i x| ≤ ε) →
    (∀ x ∈ Set.Icc (0:ℝ) 1, |g x-cdf j x| ≤ ε) → i = j

theorem identifiable_iff (N : ℕ) (ε : ℝ) : Identifiable N ε ↔ 2*ε < gap N := by
  constructor
  · intro h
    by_contra! bad
    obtain ⟨g,hg⟩ := ambiguity bad
    have := h g N (N+1) (by omega) le_rfl
      (fun x hx => (hg x hx).1) (fun x hx => (hg x hx).2)
    omega
  · intro h g i j hi hj h₁ h₂
    exact one_site_unique hi hj h (h₁ _ (site_mem N)) (h₂ _ (site_mem N))

end
end IntegerCdf

#print axioms IntegerCdf.one_site_unique
#print axioms IntegerCdf.ambiguity
#print axioms IntegerCdf.classify
#print axioms IntegerCdf.identifiable_iff
#print axioms IntegerCdf.maximal_gap_iff
