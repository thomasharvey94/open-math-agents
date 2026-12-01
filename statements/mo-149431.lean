import Mathlib

/-!
# Greedy polynomial interpolation of continuous functions

Source: https://mathoverflow.net/questions/149431
Contributor: @thomasharvey94

At each stage choose any fresh maximizer of the absolute residual and
interpolate at every point selected so far. For an identically zero
residual every fresh point is allowed and interpolation stays exact.
The norm on continuous functions on the compact interval is the supremum
norm. The main conjecture is the source's first, universal continuous
claim. The source also asks a distinct question about inputs with
holomorphic extensions to a neighborhood of the interval.
-/

open Polynomial
namespace GreedyContinuous

abbrev K := ↥(Set.Icc (-1:ℝ) 1)
abbrev X := C(K,ℝ)

noncomputable def polyMap (p : ℝ[X]) : X :=
  ⟨fun x => p.eval x.val,p.continuous.comp continuous_subtype_val⟩

noncomputable def interp (f : X) (v : ℕ → K) (n : ℕ) : ℝ[X] :=
  Lagrange.interpolate (Finset.range n) (fun i => (v i).val) (fun i => f (v i))

noncomputable def residual (f : X) (v : ℕ → K) (n : ℕ) : X :=
  f - polyMap (interp f v n)

def Legal (f : X) (v : ℕ → K) (N : ℕ) : Prop :=
  Set.InjOn v (Finset.range N) ∧ ∀ i < N, ∀ x : K,
    |residual f v i x| ≤ |residual f v i (v i)|

def AllLarge (M : ℝ) (N : ℕ) : Set X :=
  {f | ∀ v : ℕ → K, Legal f v N → M < ‖residual f v N‖}

def NonPolynomial (f : X) : Prop := ∀ p : ℝ[X], f ≠ polyMap p

end GreedyContinuous

namespace OMA.S_mo_149431
open GreedyContinuous Filter
open scoped Topology

def Converges (f : X) (v : ℕ → K) : Prop :=
  Tendsto (fun n => ‖residual f v n‖) atTop (𝓝 0)

/-- The source's separate question for analytic inputs. -/
def AnalyticQuestion : Prop :=
  ∀ (f : X), (∃ (U : Set ℂ) (F : ℂ → ℂ), IsOpen U ∧
    (∀ x : K, (x.val : ℂ) ∈ U ∧ F x.val = f x) ∧ DifferentiableOn ℂ F U) →
    ∀ v : ℕ → K, (∀ n, Legal f v n) → Converges f v

theorem main : ∀ (f : X) (v : ℕ → K), (∀ n, Legal f v n) → Converges f v := by
  sorry
end OMA.S_mo_149431
