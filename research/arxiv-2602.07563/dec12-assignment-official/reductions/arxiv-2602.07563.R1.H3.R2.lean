import OMAReductions.R_arxiv_2602_07563_R1

/-!
# A finite parameter search at each matching size
Credit: @thomasharvey94

For the Wästlund recursion (41) in arXiv:2602.07563, use the transposition
of the terminal value to orient the two dimensions. Above a polynomial
threshold a weighted coefficient estimate suffices on the entire disk.
Only an ordered, bounded triangle of integer parameters remains for each k.
The complex disk still requires proof, even for fixed integer parameters.
-/

namespace OMA.R_arxiv_2602_07563_R1_H3_R2

/-- Exchange the two vertex classes directly in the triangular recursion. -/
def H1 : Prop :=
  ∀ k m n : ℕ, 5 ≤ k → k ≤ m → k ≤ n →
    ∀ z : ℂ, ‖z‖ < ((m : ℝ) * n) / k →
      let tab (m n : ℕ) (L : ℕ → ℕ → ℂ) :=
        L 0 0 = 1 ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j < i →
          (((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) - ((i - j : ℕ) : ℂ) * z) * L i j =
            ((n - k + i : ℕ) : ℂ) * L (i - 1) j +
              if j = 0 then 0
              else ((i - j + 1 : ℕ) : ℂ) * ((m - j : ℕ) : ℂ) * z * L i (j - 1) +
                ((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) * L (i - 1) (j - 1)) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ k →
          ((n - k + i : ℕ) : ℂ) * L i i =
            z * L i (i - 1) + ((n - k + i : ℕ) : ℂ) * L (i - 1) (i - 1))
      ∀ L, tab m n L → ∃ T, tab n m T ∧ L k k = T k k

/-- Wide assignment tables, with no restriction on the second dimension beyond feasibility. -/
def H2 : Prop :=
  ∀ k m n : ℕ, 5 ≤ k → k ≤ m → k ≤ n → 8*k^3 ≤ m →
    ∀ z : ℂ, ‖z‖ < ((m : ℝ) * n) / k →
      ∀ L : ℕ → ℕ → ℂ,
        L 0 0 = 1 →
        (∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j < i →
          (((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) - ((i - j : ℕ) : ℂ) * z) * L i j =
            ((n - k + i : ℕ) : ℂ) * L (i - 1) j +
              if j = 0 then 0
              else ((i - j + 1 : ℕ) : ℂ) * ((m - j : ℕ) : ℂ) * z * L i (j - 1) +
                ((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) * L (i - 1) (j - 1)) →
        (∀ i : ℕ, 1 ≤ i → i ≤ k →
          ((n - k + i : ℕ) : ℂ) * L i i =
            z * L i (i - 1) + ((n - k + i : ℕ) : ℂ) * L (i - 1) (i - 1)) →
        L k k ≠ 0

/-- The remaining ordered triangle. -/
def H3 : Prop :=
  ∀ k m n : ℕ, 5 ≤ k → k ≤ n → n ≤ m → m < 8*k^3 →
    ∀ z : ℂ, ‖z‖ < ((m : ℝ) * n) / k →
      ∀ L : ℕ → ℕ → ℂ,
        L 0 0 = 1 →
        (∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j < i →
          (((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) - ((i - j : ℕ) : ℂ) * z) * L i j =
            ((n - k + i : ℕ) : ℂ) * L (i - 1) j +
              if j = 0 then 0
              else ((i - j + 1 : ℕ) : ℂ) * ((m - j : ℕ) : ℂ) * z * L i (j - 1) +
                ((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) * L (i - 1) (j - 1)) →
        (∀ i : ℕ, 1 ≤ i → i ≤ k →
          ((n - k + i : ℕ) : ℂ) * L i i =
            z * L i (i - 1) + ((n - k + i : ℕ) : ℂ) * L (i - 1) (i - 1)) →
        L k k ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2602_07563_R1.H3 := by
  intro swap wide bounded k m n hk km kn z hz L init off diag
  have ordered : ∀ m n : ℕ, k ≤ n → n ≤ m →
      ‖z‖ < ((m : ℝ)*n)/k →
      ∀ L : ℕ → ℕ → ℂ,
        L 0 0 = 1 ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j < i →
          (((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) - ((i - j : ℕ) : ℂ) * z) * L i j =
            ((n - k + i : ℕ) : ℂ) * L (i - 1) j +
              if j = 0 then 0
              else ((i - j + 1 : ℕ) : ℂ) * ((m - j : ℕ) : ℂ) * z * L i (j - 1) +
                ((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) * L (i - 1) (j - 1)) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ k →
          ((n - k + i : ℕ) : ℂ) * L i i =
            z * L i (i - 1) + ((n - k + i : ℕ) : ℂ) * L (i - 1) (i - 1)) → L k k ≠ 0 := by
    rintro a b kb ba hz' G ⟨base,step,edge⟩
    rcases lt_or_ge a (8*k^3) with small|large
    · exact bounded k a b hk kb ba small z hz' G base step edge
    · exact wide k a b hk (kb.trans ba) kb large z hz' G base step edge
  rcases le_total n m with nm|mn
  · exact ordered m n kn nm hz L ⟨init,off,diag⟩
  obtain ⟨T,hT,eq⟩ := swap k m n hk km kn z hz L ⟨init,off,diag⟩
  rw [eq]
  exact ordered n m km mn (by rwa [mul_comm (n:ℝ)]) T hT

end OMA.R_arxiv_2602_07563_R1_H3_R2
