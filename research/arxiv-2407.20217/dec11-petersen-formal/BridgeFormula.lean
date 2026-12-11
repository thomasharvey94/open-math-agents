import BridgeStates

namespace OMA.S_arxiv_2407_20217.Network
open Finset CutShift LinkImportance
variable {n m : ℕ} {G : MultiGraph n m} {e f : Fin m}

noncomputable def force (p : Fin m → ℝ) (e f : Fin m) (a b : ℝ) :=
  Function.update (Function.update p e a) f b

private theorem condition (G : MultiGraph n m) (p : Fin m → ℝ) (e : Fin m) :
    availability G p = (1-p e) * availability G (Function.update p e 0) +
      p e * availability G (Function.update p e 1) := by
  simpa using availability_update G p e (p e)

private theorem only_when {p q : Fin m → ℝ} {H : MultiGraph n m}
    (test : ∀ S, (∀ i, p i = 1 → i ∈ S) → (∀ i, p i = 0 → i ∉ S) →
      (ConnectedWith G S ↔ ConnectedWith H S)) (eq : p = q) :
    availability G p = availability H q := by
  subst q
  classical
  unfold availability
  apply sum_congr rfl
  intro S _
  by_cases yes : ∀ i, p i = 1 → i ∈ S
  · by_cases no : ∀ i, p i = 0 → i ∉ S
    · exact if_congr (test S yes no) rfl rfl
    · push Not at no
      obtain ⟨j,hj,live⟩ := no
      have zero : (∏ i, (if i ∈ S then p i else 1-p i)) = 0 :=
        prod_eq_zero (mem_univ j) (by simp [live,hj])
      simp [zero]
  · push Not at yes
    obtain ⟨j,hj,lost⟩ := yes
    have zero : (∏ i, (if i ∈ S then p i else 1-p i)) = 0 :=
      prod_eq_zero (mem_univ j) (by simp [lost,hj])
    simp [zero]

private theorem forced_failure (p : Fin m → ℝ)
    (fail : ∀ S, (∀ i, p i = 0 → i ∉ S) → ¬ConnectedWith G S) :
    availability G p = 0 := by
  classical
  unfold availability
  apply sum_eq_zero
  intro S _
  by_cases no : ∀ i, p i = 0 → i ∉ S
  · simp [fail S no]
  · push Not at no
    obtain ⟨j,hj,live⟩ := no
    have zero : (∏ i, (if i ∈ S then p i else 1-p i)) = 0 :=
      prod_eq_zero (mem_univ j) (by simp [live,hj])
    simp [zero]

private theorem mixed (p : Fin m → ℝ) (ne : (G e).1 ≠ (G e).2) (distinct : e ≠ f) :
    availability (move G e f) (force p e f 0 1) = availability G (force p e f 1 0) := by
  classical
  let A := (univ.erase e : Finset (Fin m)).erase f
  let weight (S : Finset (Fin m)) := ∏ i ∈ A, (if i ∈ S then p i else 1-p i)
  have rest (a b : ℝ) (S : Finset (Fin m)) :
      (∏ i, (if i ∈ S then force p e f a b i else 1-force p e f a b i)) =
        (if e ∈ S then a else 1-a) * ((if f ∈ S then b else 1-b) * weight S) := by
    rw [← mul_prod_erase univ _ (mem_univ e),
        ← mul_prod_erase (univ.erase e) _ (mem_erase.mpr ⟨distinct.symm,mem_univ f⟩)]
    have tail : (∏ i ∈ A, (if i ∈ S then force p e f a b i else 1-force p e f a b i)) = weight S := by
      apply prod_congr rfl
      intro i hi
      obtain ⟨hf,hi⟩ := mem_erase.mp hi
      simp [force,hf,(mem_erase.mp hi).1]
    unfold A at tail
    rw [tail]
    simp [force,distinct]
  have swap_one (j : Fin m) (hj : j = e ∨ j = f) (S : Finset (Fin m)) :
      weight (insert j S) = weight S := by
    apply prod_congr rfl
    intro i hi
    have diff : i ≠ j := by
      obtain ⟨h1,h2⟩ := mem_erase.mp hi
      rcases hj with rfl|rfl
      · exact (mem_erase.mp h2).1
      · exact h1
    simp [diff]
  have split (F : Finset (Fin m) → ℝ) :
      ∑ S ∈ univ.powerset, F S =
        ∑ S ∈ A.powerset, (F S + F (insert f S) + (F (insert e S) + F (insert e (insert f S)))) := by
    have one := sum_powerset_insert (notMem_erase e univ) F
    have two := sum_powerset_insert (notMem_erase f (univ.erase e)) F
    have three := sum_powerset_insert (notMem_erase f (univ.erase e)) (fun S => F (insert e S))
    rw [insert_erase (mem_univ e)] at one
    rw [insert_erase (mem_erase.mpr ⟨distinct.symm,mem_univ f⟩)] at two three
    rw [one,two,three]
    simp only [A,sum_add_distrib]
  unfold availability
  rw [split,split]
  apply sum_congr rfl
  intro S hs
  have subset := mem_powerset.mp hs
  have he : e ∉ S := fun h => notMem_erase e _ (mem_erase.mp (subset h)).2
  have hf : f ∉ S := fun h => notMem_erase f _ (subset h)
  have repaired : ConnectedWith (move G e f) (insert f S) ↔ ConnectedWith G (insert e S) := by
    rw [when_bridge_down ne distinct (by simp [he,distinct]),erase_insert hf]
    simp
  simp only [rest,swap_one e (Or.inl rfl),swap_one f (Or.inr rfl)]
  simp [he,hf,distinct,distinct.symm,repaired]

/-- Exact gain. The old network is evaluated with its bridge forced on and the
proposed host link forced off. This formula includes zero and unit probabilities. -/
theorem exact_gain (conn : ConnectedWith G univ) (cut : Bridge G e) (distinct : e ≠ f)
    (p : Fin m → ℝ) :
    availability (move G e f) p - availability G p =
      (1-p e)*p f*availability G (force p e f 1 0) := by
  have ne := cut.nonloop conn
  have up : availability (move G e f) (Function.update p e 1) =
      availability G (Function.update p e 1) :=
    only_when (fun _ yes _ => (move_connected_iff ne distinct (yes e (by simp))).symm) rfl
  have down : availability G (Function.update p e 0) = 0 :=
    forced_failure _ (fun _ no works => no e (by simp) (cut.required works))
  have both : availability (move G e f) (force p e f 0 0) = 0 :=
    forced_failure _ (fun _ no => cannot_drop_both (midpointCut G e f ne distinct)
      (no e (by simp [force,distinct])) (no f (by simp [force])))
  have single := condition (move G e f) (Function.update p e 0) f
  rw [Function.update_of_ne distinct.symm] at single
  change _ = _ * availability _ (force p e f 0 0) + _ * availability _ (force p e f 0 1) at single
  rw [both,mixed p ne distinct] at single
  rw [condition (move G e f) p e,condition G p e,up,down,single]
  ring

end OMA.S_arxiv_2407_20217.Network

#print axioms OMA.S_arxiv_2407_20217.Network.exact_gain
