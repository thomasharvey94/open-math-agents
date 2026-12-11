import BridgeFormula

namespace OMA.S_arxiv_2407_20217.Network
open Finset LinkImportance
variable {n m : ℕ} {G : MultiGraph n m} {e f : Fin m}

noncomputable def hostScore (G : MultiGraph n m) (p : Fin m → ℝ) (f : Fin m) :=
  p f * availability G (Function.update p f 0)

theorem score_sensitivity (G : MultiGraph n m) (p : Fin m → ℝ) (f : Fin m) :
    hostScore G p f = p f * (availability G p - p f *
      (availability G (Function.update p f 1) - availability G (Function.update p f 0))) := by
  have h := upgrade_gain G p f 0 (p f)
  rw [Function.update_eq_self, sub_zero] at h
  unfold hostScore
  rw [← h]
  ring

private theorem bridge_factor (cut : Bridge G e) (p : Fin m → ℝ) :
    availability G p = p e * availability G (Function.update p e 1) := by
  classical
  have zero : availability G (Function.update p e 0) = 0 := by
    unfold availability
    apply sum_eq_zero
    intro S _
    by_cases ok : ConnectedWith G S
    · rw [if_pos ok]
      exact prod_eq_zero (mem_univ e) (by simp [cut.required ok])
    · simp [ok]
  have h := availability_update G p e (p e)
  simpa [zero] using h

theorem scaled_gain (conn : ConnectedWith G univ) (cut : Bridge G e) (ne : e ≠ f)
    (p : Fin m → ℝ) :
    p e * (availability (move G e f) p - availability G p) =
      (1-p e) * hostScore G p f := by
  have commute : Function.update (Function.update p f 0) e 1 = force p e f 1 0 := by
    funext i
    by_cases hi : i = e
    · simp [hi,force,ne]
    · by_cases hj : i = f <;> simp [hi,force,hj,ne.symm]
  rw [exact_gain conn cut ne, hostScore, bridge_factor cut (Function.update p f 0),
    Function.update_of_ne ne, commute]
  ring

private theorem score_nonneg (G : MultiGraph n m) (p : Fin m → ℝ)
    (bounds : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (f : Fin m) : 0 ≤ hostScore G p f := by
  classical
  apply mul_nonneg (bounds f).1
  unfold availability
  apply sum_nonneg
  intro S _
  split
  · apply prod_nonneg
    intro i _
    by_cases hi : i = f
    · by_cases h : f ∈ S <;> simp [hi,h]
    · rw [Function.update_of_ne hi]
      split
      · exact (bounds i).1
      · exact sub_nonneg.mpr (bounds i).2
  · exact le_rfl

/-- For independent links of positive survival, a least reliable bridge
and a highest-scoring nonbridge can be selected independently. -/
theorem best_move (conn : ConnectedWith G univ) (p : Fin m → ℝ)
    (rates : ∀ i, 0 < p i ∧ p i ≤ 1)
    (cut : Bridge G e) (spare : ¬Bridge G f)
    (weakest : ∀ i, Bridge G i → p e ≤ p i)
    (best : ∀ j, ¬Bridge G j → hostScore G p j ≤ hostScore G p f)
    (i j : Fin m) (hi : Bridge G i) (hj : ¬Bridge G j) :
    availability (move G i j) p ≤ availability (move G e f) p := by
  have factor (a b : Fin m) (ha : Bridge G a) (hb : ¬Bridge G b) :
      availability (move G a b) p - availability G p =
        (1-p a)/p a * hostScore G p b := by
    have ne : a ≠ b := fun h => hb (h ▸ ha)
    rw [div_mul_eq_mul_div,eq_div_iff (rates a).1.ne',mul_comm]
    exact scaled_gain conn ha ne p
  have odds : (1-p i)/p i ≤ (1-p e)/p e := by
    rw [div_le_div_iff₀ (rates i).1 (rates e).1]
    linarith [weakest i hi]
  apply (sub_le_sub_iff_right (availability G p)).mp
  rw [factor i j hi hj, factor e f cut spare]
  exact mul_le_mul odds (best j hj)
    (score_nonneg G p (fun k => ⟨(rates k).1.le,(rates k).2⟩) j)
    (div_nonneg (sub_nonneg.mpr (rates e).2) (rates e).1.le)

end OMA.S_arxiv_2407_20217.Network

#print axioms OMA.S_arxiv_2407_20217.Network.best_move
#print axioms OMA.S_arxiv_2407_20217.Network.score_sensitivity
