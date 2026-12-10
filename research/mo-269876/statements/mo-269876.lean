import Mathlib

/-!
# A finite-state signal observed at irregular times
Source: https://mathoverflow.net/questions/269876 (Andres Burbano)
Contributor: @thomasharvey94

The observation-index model answers what the next *reading* will be. A physical
time transition kernel K(t) is conditional on an elapsed time t. For exogenous
i.i.d. gaps the joint law of the gaps is the indicated product measure. The
product inside the integral is the physical Markov path likelihood conditional
on the gap vector and the initial state. The finite-trace conclusions require
no timing assumption. The signal has 16 states in the source; the formulas work
for every finite state space. See Besag and Mondal (2013), DOI 10.1111/biom.12009,
for the conditional goodness-of-fit test being specialized.
-/

namespace OMA.S_mo_269876
open Finset MeasureTheory
open scoped NNReal
noncomputable section

abbrev State (s : ℕ) := Fin s
abbrev Trace (s n : ℕ) := Fin (n+1) → State s

def isKernel {s : ℕ} (K : Matrix (State s) (State s) ℝ) : Prop :=
  (∀ i j, 0 ≤ K i j) ∧ ∀ i, ∑ j, K i j = 1

def average {s : ℕ} (μ : Measure ℝ≥0) (K : ℝ≥0 → Matrix (State s) (State s) ℝ) :
    Matrix (State s) (State s) ℝ := fun i j => ∫ t, K t i j ∂μ

def edge {s n : ℕ} (x : Trace s n) (k : Fin n) : State s × State s :=
  (x k.castSucc, x k.succ)

def counts {s n : ℕ} (x : Trace s n) (e : State s × State s) : ℕ :=
  (univ.filter (fun k => edge x k = e)).card

def outgoing {s n : ℕ} (x : Trace s n) (i : State s) : ℕ :=
  ∑ (k : Fin n), if x k.castSucc = i then 1 else 0

def incoming {s n : ℕ} (x : Trace s n) (i : State s) : ℕ :=
  ∑ (k : Fin n), if x k.succ = i then 1 else 0

def empirical {s n : ℕ} (x : Trace s n) : Matrix (State s) (State s) ℝ :=
  fun i j => if outgoing x i = 0 then (if i = j then 1 else 0)
    else (counts x (i,j) : ℝ) / outgoing x i

def frequency {s n : ℕ} (x : Trace s n) (i : State s) : ℝ := outgoing x i/(n : ℝ)

def mass {s n : ℕ} (K : Matrix (State s) (State s) ℝ) (x : Trace s n) : ℝ :=
  ∏ k : Fin n, K (x k.castSucc) (x k.succ)

def fiber {s n : ℕ} (x : Trace s n) : Finset (Trace s n) :=
  univ.filter fun y => y 0 = x 0 ∧ counts y = counts x

def modelResults : Prop :=
  ∀ {s : ℕ} (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (K : ℝ≥0 → Matrix (State s) (State s) ℝ),
    (∀ t, isKernel (K t)) → (∀ i j, Integrable (fun t => K t i j) μ) →
    isKernel (average μ K) ∧ ∀ {n : ℕ} (x : Trace s n),
      (∫ t : Fin n → ℝ≥0, (∏ k, K (t k) (x k.castSucc) (x k.succ))
        ∂(Measure.pi fun _ : Fin n => μ)) = mass (average μ K) x

def histogramResults : Prop :=
  ∀ {s n : ℕ} (x : Trace s n), 0 < n →
    isKernel (empirical x) ∧
    (∀ j, (∑ i, frequency x i * empirical x i j) - frequency x j =
      ((if x (Fin.last n) = j then (1:ℝ) else 0) -
       (if x 0 = j then (1:ℝ) else 0))/(n:ℝ)) ∧
    (1/2:ℝ) * (∑ j, |(∑ i, frequency x i * empirical x i j) - frequency x j|) =
      if x 0 = x (Fin.last n) then 0 else 1/(n:ℝ)

def validationResults : Prop :=
  ∀ {s n : ℕ} (x : Trace s n) (K : Matrix (State s) (State s) ℝ),
    isKernel K → 0 < mass K x →
    ∀ A : Finset (Trace s n), A ⊆ fiber x →
      (∑ y ∈ A, mass K y)/(∑ y ∈ fiber x, mass K y) =
        (A.card : ℝ)/(fiber x).card

theorem main : modelResults ∧ histogramResults ∧ validationResults := by
  sorry

end
end OMA.S_mo_269876
