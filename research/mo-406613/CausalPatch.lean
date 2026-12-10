import Mathlib

/-! Bounded-memory causal entropy and channel-information certificates.
Background: https://mathoverflow.net/questions/406613 ; contributor @thomasharvey94.
All logarithmic statements in this file are in nats. Division by log 2 gives bits.
-/
namespace CausalPatch
open Finset

/-- Local conditioning with arbitrary nonnegative exterior factors: the full conditional
    is bounded by any enclosure of its finite boundary-condition ratios. -/
theorem patch_ratio {ι : Type*} (s : Finset ι) (a plus total : ι → ℝ) (l u : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (ht : ∀ i ∈ s, 0 < total i)
    (hw : 0 < ∑ i ∈ s, a i*total i)
    (hb : ∀ i ∈ s, plus i/total i ∈ Set.Icc l u) :
    (∑ i ∈ s, a i*plus i)/(∑ i ∈ s, a i*total i) ∈ Set.Icc l u := by
  constructor
  · apply (le_div_iff₀ hw).mpr
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have h := (le_div_iff₀ (ht i hi)).mp (hb i hi).1
    nlinarith [mul_nonneg (ha i hi) (sub_nonneg.mpr h)]
  · apply (div_le_iff₀ hw).mpr
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have h := (div_le_iff₀ (ht i hi)).mp (hb i hi).2
    nlinarith [mul_nonneg (ha i hi) (sub_nonneg.mpr h)]

def stage (R : ℝ → ℝ) (v0 v1 p : ℝ) : ℝ := R p + (1-p)*v0+p*v1

theorem stage_concave {R : ℝ → ℝ} (hc : ConcaveOn ℝ (Set.Icc 0 1) R) (v0 v1 : ℝ) :
    ConcaveOn ℝ (Set.Icc 0 1) (stage R v0 v1) := by
  refine ⟨hc.1,?_⟩
  intro x hx y hy a b ha hb hab
  have h := hc.2 hx hy ha hb hab
  simp only [smul_eq_mul,stage] at h ⊢
  have e : b = 1-a := by linarith
  nlinarith [show a*(1-x)*v0+b*(1-y)*v0 = (1-(a*x+b*y))*v0 by rw [e]; ring]

def expected {S : Type*} (R : ℝ → ℝ) (p : ℕ → S → ℝ) (move : ℕ → S → Bool → S) :
    ℕ → S → ℝ
  | 0, _ => 0
  | n+1, s => stage R (expected R p move n (move n s false))
      (expected R p move n (move n s true)) (p n s)

def lower {S : Type*} (R : ℝ → ℝ) (l u : ℕ → S → ℝ) (move : ℕ → S → Bool → S) :
    ℕ → S → ℝ
  | 0, _ => 0
  | n+1, s =>
    let v0 := lower R l u move n (move n s false)
    let v1 := lower R l u move n (move n s true)
    min (stage R v0 v1 (l n s)) (stage R v0 v1 (u n s))

/-- A deterministic compressor can forget any part of the past provided the bounds
    still hold for all full histories that it merges. -/
theorem lower_bound {H S : Type*} (R : ℝ → ℝ) (hc : ConcaveOn ℝ (Set.Icc 0 1) R)
    (p : ℕ → H → ℝ) (l u : ℕ → S → ℝ) (f : H → S)
    (next : ℕ → H → Bool → H) (move : ℕ → S → Bool → S)
    (compat : ∀ n h b, f (next n h b) = move n (f h) b)
    (hl : ∀ n h, l n (f h) ∈ Set.Icc (0:ℝ) 1)
    (hu : ∀ n h, u n (f h) ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ n h, p n h ∈ Set.Icc (l n (f h)) (u n (f h))) :
    ∀ n h, lower R l u move n (f h) ≤ expected R p next n h := by
  intro n
  induction n with
  | zero => intro h; rfl
  | succ n ih =>
    intro h
    simp only [lower,expected]
    refine ((stage_concave hc _ _).min_le_of_mem_Icc (hl n h) (hu n h) (hp n h)).trans ?_
    unfold stage
    have h0 := ih (next n h false)
    have h1 := ih (next n h true)
    rw [compat] at h0 h1
    have hp0 := (hl n h).1.trans (hp n h).1
    have hp1 := (hp n h).2.trans (hu n h).2
    linarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hp1), mul_le_mul_of_nonneg_left h1 hp0]

/-- The computed minimum is attained by an explicit causal binary law on memory states. -/
theorem exists_policy {S : Type*} (R : ℝ → ℝ) (l u : ℕ → S → ℝ) (move : ℕ → S → Bool → S) :
    ∃ p : ℕ → S → ℝ, (∀ n s, p n s = l n s ∨ p n s = u n s) ∧
      ∀ n s, expected R p move n s = lower R l u move n s := by
  classical
  let cost := fun n s => stage R (lower R l u move n (move n s false))
    (lower R l u move n (move n s true))
  let p := fun n s => if cost n s (l n s) ≤ cost n s (u n s) then l n s else u n s
  refine ⟨p,fun n s => by dsimp [p]; split <;> simp_all,?_⟩
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    simp only [expected, lower, ih]
    change cost n s (p n s) = min _ _
    dsimp [p]
    split
    next h => exact (min_eq_left h).symm
    next h => exact (min_eq_right (le_of_not_ge h)).symm

/-- Exact binary chain rule for two positive groups of leaf weights.
    a,b are group masses, x,y their sums of w*log w. This identity iterates on the tree. -/
theorem entropy_split (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.log (a+b) - (x+y)/(a+b) =
    stage Real.binEntropy (Real.log a-x/a) (Real.log b-y/b) (b/(a+b)) := by
  have hab : 0 < a+b := by positivity
  have h : 1-b/(a+b) = a/(a+b) := by field_simp; ring
  unfold stage
  rw [Real.binEntropy, h, Real.log_inv, Real.log_inv, Real.log_div hb.ne' hab.ne', Real.log_div ha.ne' hab.ne']
  field_simp
  ring

theorem binEntropy_concave : ConcaveOn ℝ (Set.Icc 0 1) Real.binEntropy :=
  Real.strictConcave_binEntropy.concaveOn

/-- Any binary symmetric channel, including its zero and half-error endpoints. -/
theorem bsc_concave (e : ℝ) (he : 0 ≤ e) (he' : e ≤ 1/2) : ConcaveOn ℝ (Set.Icc 0 1)
    (fun p => Real.binEntropy (e+(1-2*e)*p)-Real.binEntropy e) := by
  constructor
  · exact convex_Icc _ _
  · intro x hx y hy a b ha hb hab
    have q (v : ℝ) (hv : v ∈ Set.Icc 0 1) : e+(1-2*e)*v ∈ Set.Icc (0:ℝ) 1 := by
      constructor <;> nlinarith [mul_nonneg (show 0 ≤ 1-2*e by linarith) hv.1,
        mul_nonneg (show 0 ≤ 1-2*e by linarith) (sub_nonneg.mpr hv.2)]
    have h := binEntropy_concave.2 (q x hx) (q y hy) ha hb hab
    simp only [smul_eq_mul] at h ⊢
    have hb' : b=1-a := by linarith
    have id' : a*(e+(1-2*e)*x)+b*(e+(1-2*e)*y) = e+(1-2*e)*(a*x+b*y) := by rw [hb']; ring
    rw [id'] at h
    nlinarith [show a*Real.binEntropy e + b*Real.binEntropy e = Real.binEntropy e by rw [← add_mul,hab,one_mul]]

/-- A finite weighted binary prefix tree. Positive leaf masses include Gibbs weights
    before division by their common partition function. -/
inductive WeightTree
  | leaf (weight : ℝ) (positive : 0 < weight)
  | fork (left right : WeightTree)

namespace WeightTree
def mass : WeightTree → ℝ
  | .leaf w _ => w
  | .fork x y => x.mass+y.mass

theorem mass_pos (t : WeightTree) : 0 < t.mass := by
  induction t with
  | leaf w h => exact h
  | fork x y hx hy => exact add_pos hx hy

noncomputable def weightedLog : WeightTree → ℝ
  | .leaf w _ => w*Real.log w
  | .fork x y => x.weightedLog+y.weightedLog

noncomputable def causalEntropy : WeightTree → ℝ
  | .leaf _ _ => 0
  | .fork x y => stage Real.binEntropy x.causalEntropy y.causalEntropy (y.mass/(x.mass+y.mass))

/-- Summing causal binary entropies equals the Shannon entropy of normalized leaf masses. -/
theorem entropy_eq (t : WeightTree) :
    t.causalEntropy = Real.log t.mass - t.weightedLog/t.mass := by
  induction t with
  | leaf w hw =>
    simp only [causalEntropy,mass,weightedLog]
    field_simp
    ring
  | fork x y hx hy =>
    simp only [causalEntropy,mass,weightedLog,hx,hy]
    exact (entropy_split _ _ _ _ x.mass_pos y.mass_pos).symm
end WeightTree

#print axioms patch_ratio
#print axioms lower_bound
#print axioms exists_policy
#print axioms WeightTree.entropy_eq
#print axioms bsc_concave
end CausalPatch
