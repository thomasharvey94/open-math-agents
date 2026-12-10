import Mathlib

/-!
# An exact finite enclosure for the G-test on a countable alphabet

Source: https://mathoverflow.net/questions/98655
Credit: @thomasharvey94

The source alphabet is ℕ × ℕ. The result uses its specified likelihood-ratio
statistic and allows any countable alphabet with a known positive cell law.
The score omits the common sample-size correction and the factor of two.
Neither change affects its tail order. Geometric decay controls the enclosure
width by controlling the omitted mass of the joint categorical law.
-/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OMA.S_mo_98655

def used {α : Type*} [DecidableEq α] {n : ℕ} (x : Fin n → α) : Finset α :=
  Finset.univ.image x

def frequency {α : Type*} [DecidableEq α] {n : ℕ} (x : Fin n → α) (a : α) : ℕ :=
  (Finset.univ.filter (fun i => x i = a)).card

def discarded {α : Type*} [DecidableEq α] {n : ℕ} (F : Finset α) (x : Fin n → α) :
    Finset α := (used x).filter fun a => a ∉ F

noncomputable def term (n : ℕ) (p : ℝ) : ℝ :=
  n * Real.log (n / p)

noncomputable def full {α : Type*} [DecidableEq α] [MeasurableSpace α] {n : ℕ}
    (μ : Measure α) (x : Fin n → α) : ℝ :=
  ∑ a ∈ used x, term (frequency x a) (μ.real {a})

noncomputable def pooled {α : Type*} [DecidableEq α] [MeasurableSpace α] {n : ℕ}
    (μ : Measure α) (F : Finset α) (x : Fin n → α) : ℝ :=
  (∑ a ∈ (used x).filter (fun a => a ∈ F), term (frequency x a) (μ.real {a})) +
  term (∑ a ∈ discarded F x, frequency x a) (μ.real ((↑F : Set α)ᶜ))

def outside {α : Type*} (n : ℕ) (F : Finset α) : Set (Fin n → α) :=
  (Set.pi Set.univ (fun _ => (↑F : Set α)))ᶜ

theorem main :
    ∀ {α : Type*} [DecidableEq α] [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
      (μ : Measure α) [IsProbabilityMeasure μ] (F : Finset α) (n : ℕ) (z : ℝ),
      (∀ a, 0 < μ.real {a}) →
      let P := Measure.pi (fun _ : Fin n => μ)
      let L := {x | z ≤ pooled μ F x}
      let E := {x | z ≤ full μ x}
      let U := outside n F \ L
      P L ≤ P E ∧ P E ≤ P L + P U ∧ P U ≤ 1-μ (↑F : Set α)^n := by
  sorry

end OMA.S_mo_98655
