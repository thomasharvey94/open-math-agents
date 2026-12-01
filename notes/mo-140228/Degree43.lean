import Sharp

/-!
# A sharp recovery example of exact rational type (4,3)

Eckhard's numerical example has numerator degree four and denominator degree
three.  The integer family here has exactly those degrees after cancellation.
It mixes a fixed rational CDF with proportional-odds CDFs of odd index.

Source: https://mathoverflow.net/questions/140228 (Eckhard, CC BY-SA 3.0).
-/

namespace IntegerCdf43

open Polynomial IntegerCdf Set

noncomputable section

def numerator (R : Type*) [CommRing R] (k : ℕ) : R[X] :=
  C ((k:R)+1)*X + C ((k:R)+2)*X^3 + C (2*(k:R)+1)*X^4

def denominator (R : Type*) [CommRing R] (k : ℕ) : R[X] :=
  1 + C (2*(k:R)+1)*X + X^2 + C (2*(k:R)+1)*X^3

theorem integer_coefficients (k : ℕ) :
    (numerator ℤ k).map (Int.castRingHom ℝ) = numerator ℝ k ∧
    (denominator ℤ k).map (Int.castRingHom ℝ) = denominator ℝ k := by
  simp [numerator,denominator,C_ofNat]

theorem degrees (k : ℕ) :
    (numerator ℝ k).natDegree = 4 ∧ (denominator ℝ k).natDegree = 3 := by
  constructor
  · unfold numerator; compute_degree!
  · unfold denominator; compute_degree!

private theorem add_multiple {p q : ℝ[X]} (h : IsCoprime p q) (v : ℝ[X]) :
    IsCoprime (p+v*q) q := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨a,b-a*v,by linear_combination h⟩

theorem reduced (k : ℕ) : IsCoprime (numerator ℝ k) (denominator ℝ k) := by
  let a : ℝ := (k:ℝ)+1
  let c : ℝ := 2*(k:ℝ)+1
  let L := (1+C c*X : ℝ[X])
  let T := (1+X^2 : ℝ[X])
  have ha : a ≠ 0 := by dsimp [a]; positivity
  have hcoef : IsCoprime (C a) L := by
    refine ⟨C a⁻¹,0,?_⟩
    simp [← C_mul,ha]
  have hxL : IsCoprime X L := ⟨-C c,1,by dsimp [L]; ring⟩
  have hxT : IsCoprime X T := ⟨-X,1,by dsimp [T]; ring⟩
  have hLT : IsCoprime L T := by
    let z : ℝ := 1+c^2
    have hz : z ≠ 0 := by dsimp [z]; positivity
    refine ⟨C z⁻¹*(1-C c*X), C z⁻¹*(C c)^2, ?_⟩
    calc
      _ = C z⁻¹ * (1+(C c)^2) := by dsimp [L,T]; ring
      _ = C z⁻¹ * C z := by simp [z]
      _ = 1 := by simp [← C_mul,hz]
  have hD : denominator ℝ k = L*T := by dsimp [denominator,L,T,c]; ring
  have hP : numerator ℝ k = C a*X*T + X^3*L := by
    dsimp [numerator,T,L,a,c]
    simp only [C_add,C_mul,C_ofNat,C_1]
    ring
  rw [hD,hP]
  apply IsCoprime.mul_right
  · exact add_multiple ((hcoef.mul_left hxL).mul_left hLT.symm) _
  · rw [add_comm]
    exact add_multiple ((hxT.pow_left (m := 3)).mul_left hLT) _

def model (k : ℕ) (x : ℝ) := (numerator ℝ k).eval x/(denominator ℝ k).eval x
def warp (x : ℝ) := 2*x/(1+x)
def background (x : ℝ) := 2*x^3/(1+x^2)

theorem denominator_pos (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 < (denominator ℝ k).eval x := by
  simp [denominator]
  positivity

theorem warp_mem {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : warp x ∈ Icc (0:ℝ) 1 := by
  have hx₀ := hx.1
  unfold warp
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith [hx.2])⟩

theorem mixture (k : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    model k x = (cdf k (warp x) + background x)/2 := by
  have hx₀ := hx.1
  have hw := (warp_mem hx).1
  have hp : 0 < 1+(k:ℝ)*warp x := by positivity
  have ht : 0 < 1+x := by positivity
  have hq := denominator_pos k hx₀
  unfold model cdf background
  field_simp
  simp [numerator,denominator,warp]
  field_simp
  ring

private theorem cdf_strict (k : ℕ) : StrictMonoOn (cdf k) (Icc 0 1) := by
  intro x hx y hy hxy
  have h₁ : 0 < 1+(k:ℝ)*x := by positivity [hx.1]
  have h₂ : 0 < 1+(k:ℝ)*y := by positivity [hy.1]
  unfold cdf
  rw [div_lt_div_iff₀ h₁ h₂]
  nlinarith only [mul_pos (show 0 < (k:ℝ)+1 by positivity) (sub_pos.mpr hxy)]

theorem cdf_properties (k : ℕ) :
    ContinuousOn (model k) (Icc 0 1) ∧ StrictMonoOn (model k) (Icc 0 1) ∧
    model k 0 = 0 ∧ model k 1 = 1 := by
  refine ⟨(numerator ℝ k).continuous.continuousOn.div
    (denominator ℝ k).continuous.continuousOn (fun x hx => (denominator_pos k hx.1).ne'), ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have hw : warp x < warp y := by
      have hy' := cdf_strict 1 hx hy hxy
      norm_num [warp,cdf] at hy' ⊢
      exact hy'
    have hf := cdf_strict k (warp_mem hx) (warp_mem hy) hw
    have hb : background x < background y := by
      unfold background
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      have hx₀ := hx.1
      have hy₀ := hx.1.trans_lt hxy
      have pos : 0 < x^2+x*y+y^2+x^2*y^2 := by positivity
      nlinarith only [mul_pos (sub_pos.mpr hxy) pos]
    rw [mixture k hx,mixture k hy]
    linarith
  · simp [model,numerator,denominator]
  · rw [mixture k (show (1:ℝ) ∈ Icc 0 1 by simp)]
    simp [warp,background,cdf]
    field_simp
    ring

def bestSite (N : ℕ) := 1/(1+2*leftRoot N*rightRoot N)

theorem best_site (N : ℕ) : bestSite N ∈ Icc (0:ℝ) 1 ∧ warp (bestSite N) = site N := by
  have ha : 0 ≤ leftRoot N := Real.sqrt_nonneg _
  have hb : 0 ≤ rightRoot N := Real.sqrt_nonneg _
  have ht : 0 < 1+2*leftRoot N*rightRoot N := by positivity
  have hs : 0 < 1+leftRoot N*rightRoot N := by positivity
  constructor
  · unfold bestSite
    exact ⟨by positivity,(div_le_iff₀ ht).mpr (by nlinarith only [mul_nonneg ha hb])⟩
  · unfold bestSite warp site
    field_simp
    ring

theorem separated {i j N : ℕ} (hij : i < j) (hj : j ≤ N+1) :
    gap N / 2 ≤ model j (bestSite N) - model i (bestSite N) := by
  obtain ⟨hm,hs⟩ := best_site N
  rw [mixture j hm,mixture i hm,hs]
  linarith only [separated_at_site hij hj]

theorem last_upper (N : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |model (N+1) x - model N x| ≤ gap N / 2 := by
  rw [mixture (N+1) hx,mixture N hx]
  have hu := worst_pair_upper N (warp_mem hx)
  have hm : 0 ≤ cdf (N+1) (warp x) - cdf N (warp x) := by
    unfold cdf
    have hw₀ := (warp_mem hx).1
    have hw₁ := (warp_mem hx).2
    apply sub_nonneg.mpr
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    push_cast
    nlinarith only [mul_nonneg hw₀ (sub_nonneg.mpr hw₁)]
  apply abs_le.mpr
  constructor <;> linarith

theorem unique {N i j : ℕ} {ε y : ℝ} (hi : i ≤ N+1) (hj : j ≤ N+1)
    (hε : 4*ε < gap N) (h₁ : |y-model i (bestSite N)| ≤ ε)
    (h₂ : |y-model j (bestSite N)| ≤ ε) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · linarith [separated h hj,(abs_le.mp h₁).2,(abs_le.mp h₂).1]
  · exact h
  · linarith [separated h hi,(abs_le.mp h₂).2,(abs_le.mp h₁).1]

theorem ambiguous {N : ℕ} {ε : ℝ} (hε : gap N ≤ 4*ε) :
    ∃ g : ℝ → ℝ, ∀ x ∈ Icc (0:ℝ) 1,
      |g x-model N x| ≤ ε ∧ |g x-model (N+1) x| ≤ ε := by
  refine ⟨fun x => (model N x + model (N+1) x)/2, ?_⟩
  intro x hx
  obtain ⟨lo,hi⟩ := abs_le.mp (last_upper N hx)
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

/-- At the concrete degrees in the source, arbitrarily close CDFs have
different normalized integer coefficients despite each representation being reduced. -/
theorem no_degree_threshold {ε : ℝ} (hε : 0 < ε) : ∃ k : ℕ,
    (denominator ℝ (k+1)).coeff 1 ≠ (denominator ℝ k).coeff 1 ∧
    ∀ x ∈ Icc (0:ℝ) 1, |model (k+1) x-model k x| < ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  refine ⟨k, ?_, ?_⟩
  · simp [denominator,coeff_X_pow]
    ring_nf
    norm_num
  · intro x hx
    apply (last_upper k hx).trans_lt
    have hu : 0 ≤ leftRoot k := Real.sqrt_nonneg _
    have hv : 0 ≤ rightRoot k := Real.sqrt_nonneg _
    have hs : (leftRoot k)^2 = (k:ℝ)+1 := Real.sq_sqrt (by positivity)
    have bound : (k:ℝ)+1 ≤ (leftRoot k+rightRoot k)^2 := by
      nlinarith only [hs,mul_nonneg hu hv,sq_nonneg (rightRoot k)]
    have hrough : gap k ≤ 1/((k:ℝ)+1) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) bound
    have hinv : 1 < (k:ℝ)*ε := (div_lt_iff₀ hε).mp hk
    have hfinal : 1/((k:ℝ)+1) < ε := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
    linarith

end
end IntegerCdf43

#print axioms IntegerCdf43.degrees
#print axioms IntegerCdf43.reduced
#print axioms IntegerCdf43.cdf_properties
#print axioms IntegerCdf43.unique
#print axioms IntegerCdf43.ambiguous
#print axioms IntegerCdf43.no_degree_threshold
