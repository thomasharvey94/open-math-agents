import Mathlib

/-!
# A local regression preconditioner and one global correction

Source: https://mathoverflow.net/questions/426670 (Yaroslav Bulatov)
Credit: @thomasharvey94

An equicorrelated Gram matrix represents channels sharing a common signal. Each
column is predicted using its d graph neighbours. The preconditioner applies
the prediction residual divided by its fitted residual variance. The second
iteration removes the common mode exactly before applying local corrections.
-/

noncomputable section

namespace OMA.S_mo_426670

abbrev V (n : ℕ) := Fin n → ℝ
abbrev Graph (n : ℕ) := Fin n → Finset (Fin n)

def beta (r : ℝ) (d : ℕ) : ℝ := r / (1 - r + d*r)
def variance (r : ℝ) (d : ℕ) : ℝ := 1 - d*r*beta r d
def coef (r : ℝ) (d : ℕ) : ℝ := r / (1 + d*r)

def loss {n : ℕ} (s : Finset (Fin n)) (r : ℝ) (b : V n) : ℝ :=
  1 - 2*r*(∑ j ∈ s, b j) + (1-r)*(∑ j ∈ s, (b j)^2) + r*(∑ j ∈ s, b j)^2

def gram {n : ℕ} (r : ℝ) (x : V n) (i : Fin n) : ℝ :=
  (1-r)*x i + r*(∑ j, x j)

def precond {n : ℕ} (s : Graph n) (r : ℝ) (d : ℕ) (z : V n) (i : Fin n) : ℝ :=
  (z i - beta r d * (∑ j ∈ s i, z j)) / variance r d

def err {n : ℕ} (s : Graph n) (r : ℝ) (d : ℕ) (x : V n) (i : Fin n) : ℝ :=
  x i - precond s r d (gram r x) i

def bounded {n : ℕ} (x : V n) (B : ℝ) : Prop := ∀ i, |x i| ≤ B

theorem main : ∀ (n d : ℕ) (r : ℝ) (s : Graph n),
    0 < n → 0 < r → r < 1 → (∀ i, (s i).card = d) → (∀ i, i ∉ s i) →
    (∀ i j, j ∈ s i ↔ i ∈ s j) →
    (∀ (i : Fin n) (b : V n), loss (s i) r (fun _ => beta r d) = variance r d ∧
      variance r d ≤ loss (s i) r b) ∧
    (∀ (x : V n) i, err s r d x i =
      -coef r d * (∑ j ∈ Finset.univ \ insert i (s i), x j)) ∧
    ((∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ (x : V n) (B : ℝ), bounded x B →
      bounded (err s r d x) (q*B)) ↔ coef r d * (n-1-d : ℝ) < 1) ∧
    (coef r d * (1+d) < 1 ∧ ∀ (x : V n) (B : ℝ), (∑ j, x j) = 0 → bounded x B →
      (∑ j, err s r d x j) = 0 ∧ bounded (err s r d x) (coef r d*(1+d)*B)) ∧
    (∀ (x : V n) (eigenvalue : ℝ), (∑ j, x j) = 0 →
      (∀ i, (∑ j ∈ s i, x j) = eigenvalue*x i) →
      ∀ i, err s r d x i = coef r d*(1+eigenvalue)*x i) := by
  sorry

end OMA.S_mo_426670
