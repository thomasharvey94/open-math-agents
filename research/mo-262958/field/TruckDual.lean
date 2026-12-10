import Mathlib

/-!
# Coupled vehicle and load prices for a closed truck trip

The real-valued flow theorem covers integer trip counts and integer loads
by casting. An arc may represent a station departure including a stop
charge. The theorem needs neither symmetry nor a triangle inequality.
-/

namespace TruckDual

open Finset

noncomputable section

variable {Vertex Arc Cut : Type*}

/-- Checking the two load endpoints is equivalent to the exact maximum-price
condition used by the integer certificate verifier. -/
theorem endpoint_checks_iff {Q a w c : ℝ} (hQ : 0 ≤ Q) :
    (a ≤ c ∧ a + Q*w ≤ c) ↔ a + Q*max 0 w ≤ c := by
  constructor
  · rintro ⟨h₀,h₁⟩
    by_cases hw : 0 ≤ w
    · simpa [max_eq_right hw] using h₁
    · simpa [max_eq_left (le_of_not_ge hw)] using h₀
  · intro h
    exact ⟨(le_add_of_nonneg_right (mul_nonneg hQ (le_max_left 0 w))).trans h,
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right 0 w) hQ)).trans h⟩

/-- The endpoint prices control an aggregate load over any nonnegative
number of traversals of the arc. -/
theorem endpoint_checks_bound_load {Q a w c x load : ℝ}
    (hx : 0 ≤ x) (hl : 0 ≤ load) (hcap : load ≤ Q*x)
    (h₀ : a ≤ c) (h₁ : a+Q*w ≤ c) : x*a + load*w ≤ x*c := by
  by_cases hw : 0 ≤ w
  · have hb := mul_le_mul_of_nonneg_right hcap hw
    have ha := mul_le_mul_of_nonneg_left h₁ hx
    nlinarith only [ha,hb]
  · have hb := mul_nonpos_of_nonneg_of_nonpos hl (le_of_not_ge hw)
    have ha := mul_le_mul_of_nonneg_left h₀ hx
    nlinarith only [ha,hb]

variable [Fintype Vertex] [Fintype Arc] [Fintype Cut] [DecidableEq Vertex]

def outbound (source : Arc → Vertex) (flow : Arc → ℝ) (v : Vertex) : ℝ :=
  ∑ e, if source e = v then flow e else 0

def balance (source target : Arc → Vertex) (flow : Arc → ℝ) (v : Vertex) : ℝ :=
  outbound source flow v - outbound target flow v

def escapes (inside : Cut → Vertex → Bool) (source target : Arc → Vertex)
    (k : Cut) (e : Arc) : Bool :=
  inside k (source e) && !(inside k (target e))

def escapeFlow (inside : Cut → Vertex → Bool) (source target : Arc → Vertex)
    (flow : Arc → ℝ) (k : Cut) : ℝ :=
  ∑ e, if escapes inside source target k e then flow e else 0

def escapePrice (inside : Cut → Vertex → Bool) (source target : Arc → Vertex)
    (price : Cut → ℝ) (e : Arc) : ℝ :=
  ∑ k, if escapes inside source target k e then price k else 0

private theorem outbound_dot (source : Arc → Vertex) (x : Arc → ℝ) (p : Vertex → ℝ) :
    (∑ v, p v * outbound source x v) = ∑ e, x e * p (source e) := by
  classical
  simp only [outbound, mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_eq_single (source e)]
  · simp [mul_comm]
  · intro v _ h
    simp [Ne.symm h]
  · simp

private theorem potential_balance (source target : Arc → Vertex)
    (x : Arc → ℝ) (p : Vertex → ℝ) :
    (∑ e, x e * (p (source e) - p (target e))) =
      ∑ v, p v * balance source target x v := by
  simp only [balance, mul_sub, Finset.sum_sub_distrib, outbound_dot]

omit [Fintype Vertex] [DecidableEq Vertex] in
private theorem escape_dot (inside : Cut → Vertex → Bool) (source target : Arc → Vertex)
    (x : Arc → ℝ) (price : Cut → ℝ) :
    (∑ e, x e * escapePrice inside source target price e) =
      ∑ k, price k * escapeFlow inside source target x k := by
  classical
  simp only [escapePrice, escapeFlow, mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp_rw [mul_comm]

/-- Price any closed-trip aggregate with nonnegative visit and escape
prices. The vehicle balance is zero, and the load balance equals the
signed net pickup at each vertex. The cost of each arc is independent
of the carried load. Visit and escape requirements are supplied as
necessary conditions of the trip model. -/
theorem weak_duality
    (source target : Arc → Vertex) (inside : Cut → Vertex → Bool)
    (Q : ℝ) (cost trips load : Arc → ℝ)
    (V W z net visitRequirement : Vertex → ℝ) (y escapeRequirement : Cut → ℝ)
    (htrips : ∀ e, 0 ≤ trips e) (hload : ∀ e, 0 ≤ load e)
    (hcap : ∀ e, load e ≤ Q*trips e)
    (hvehicle : ∀ v, balance source target trips v = 0)
    (hbikes : ∀ v, balance source target load v = net v)
    (hz : ∀ v, 0 ≤ z v) (hy : ∀ k, 0 ≤ y k)
    (hvisits : ∀ v, visitRequirement v ≤ outbound source trips v)
    (hescapes : ∀ k, escapeRequirement k ≤ escapeFlow inside source target trips k)
    (hempty : ∀ e,
      V (source e) - V (target e) + z (source e) + escapePrice inside source target y e ≤ cost e)
    (hfull : ∀ e,
      V (source e) - V (target e) + z (source e) + escapePrice inside source target y e +
        Q*(W (source e) - W (target e)) ≤ cost e) :
    (∑ v, z v * visitRequirement v) + (∑ k, y k * escapeRequirement k) +
      (∑ v, W v * net v) ≤ ∑ e, trips e * cost e := by
  have hpay (e : Arc) :
      trips e * (V (source e) - V (target e) + z (source e) +
        escapePrice inside source target y e) + load e * (W (source e) - W (target e)) ≤
        trips e * cost e :=
    endpoint_checks_bound_load (htrips e) (hload e) (hcap e) (hempty e) (hfull e)
  have htotal := Finset.sum_le_sum (fun e (_ : e ∈ Finset.univ) => hpay e)
  simp only [mul_add, Finset.sum_add_distrib] at htotal
  rw [potential_balance source target trips V, ← outbound_dot source trips z,
    escape_dot inside source target trips y, potential_balance source target load W] at htotal
  simp only [hvehicle, hbikes, mul_zero, Finset.sum_const_zero, zero_add] at htotal
  calc
    _ ≤ (∑ v, z v * outbound source trips v) +
        (∑ k, y k * escapeFlow inside source target trips k) + (∑ v, W v * net v) := by
      refine add_le_add (add_le_add ?_ ?_) le_rfl
      · exact Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hvisits v) (hz v))
      · exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hescapes k) (hy k))
    _ ≤ _ := htotal

private theorem telescope (p : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (p i - p (i+1))) = p 0 - p n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Vehicle prices telescope around a closed sequence of station visits. -/
theorem closed_vehicle_potential (p : ℕ → ℝ) (n : ℕ) (hclosed : p n = p 0) :
    (∑ i ∈ Finset.range n, (p i - p (i+1))) = 0 := by
  rw [telescope, hclosed, sub_self]

/-- With an empty truck at both endpoints, the carried-load arc prices
equal station prices times the signed changes in load at the visits. -/
theorem empty_endpoints_load_potential (p load : ℕ → ℝ) (n : ℕ)
    (hstart : load 0 = 0) (hfinish : load n = 0) :
    (∑ i ∈ Finset.range n, load i * (p i - p (i+1))) =
      ∑ i ∈ Finset.range n, (load (i+1) - load i) * p (i+1) := by
  have hsplit :
      (∑ i ∈ Finset.range n, load i * (p i - p (i+1))) =
        (∑ i ∈ Finset.range n, (load i * p i - load (i+1) * p (i+1))) +
        ∑ i ∈ Finset.range n, (load (i+1) - load i) * p (i+1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit, telescope (fun i => load i * p i)]
  simp [hstart, hfinish]

theorem integer_cost_ceiling {bound : ℝ} {cost : ℤ} (h : bound ≤ (cost : ℝ)) :
    ⌈bound⌉ ≤ cost :=
  Int.ceil_le.mpr h

end

end TruckDual

#print axioms TruckDual.endpoint_checks_iff
#print axioms TruckDual.weak_duality
#print axioms TruckDual.closed_vehicle_potential
#print axioms TruckDual.empty_endpoints_load_potential
