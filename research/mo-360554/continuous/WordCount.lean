import Grid

namespace OMA.S_mo_360554.WordCount

/-- The fixed increasing phase vector used to evaluate words. -/
noncomputable def canonical {k : ℕ} (i : Fin k) : ℝ :=
  ((i.val : ℝ) + 1) / ((k : ℝ) + 1)

/-- Cell assignments that attain the target count at the supplied phases. -/
noncomputable def hitWords (H W n k : ℕ) (u : Fin k → ℝ) :
    Finset (Fin k → Fin H) := by
  classical
  exact Finset.univ.filter
    (fun c => window (H : ℝ) (W : ℝ) n k (fun i => ((c i).val : ℝ) + u i))

@[simp] theorem mem_hitWords (H W n k : ℕ) (u : Fin k → ℝ) (c : Fin k → Fin H) :
    c ∈ hitWords H W n k u ↔
      window (H : ℝ) (W : ℝ) n k (fun i => ((c i).val : ℝ) + u i) := by
  classical
  simp [hitWords]

private theorem canonical_interior {k : ℕ} (i : Fin k) :
    0 < canonical i ∧ canonical i < 1 := by
  have hi : (i.val : ℝ) < (k : ℝ) := by exact_mod_cast i.isLt
  constructor
  · unfold canonical
    positivity
  · rw [canonical, div_lt_iff₀ (show (0 : ℝ) < (k : ℝ) + 1 by positivity)]
    linarith

private theorem canonical_strictMono (k : ℕ) : StrictMono (@canonical k) := by
  intro i j hij
  have hij' : (i.val : ℝ) < (j.val : ℝ) := by
    exact_mod_cast (show i.val < j.val from hij)
  unfold canonical
  apply (div_lt_div_iff_of_pos_right (show (0 : ℝ) < (k : ℝ) + 1 by positivity)).mpr
  linarith

private def relabel {k : ℕ} {α : Type} (σ : Equiv.Perm (Fin k)) :
    (Fin k → α) ≃ (Fin k → α) where
  toFun x := x ∘ σ
  invFun x := x ∘ σ.symm
  left_inv x := by
    funext i
    simp
  right_inv x := by
    funext i
    simp

private theorem window_iff_relabel (T τ : ℝ) (n k : ℕ)
    (x : Fin k → ℝ) (σ : Equiv.Perm (Fin k)) :
    window T τ n k x ↔ window T τ n k (x ∘ σ) := by
  classical
  have hcard (t : ℝ) :
      (Finset.univ.filter (fun i => t < x i ∧ x i ≤ t + τ)).card =
      (Finset.univ.filter (fun i => t < (x ∘ σ) i ∧ (x ∘ σ) i ≤ t + τ)).card := by
    apply Finset.card_equiv σ.symm
    intro i
    simp
  simp only [window, hcard]

/-- Reordering the arrivals by phase and then replacing phases by their ranks
preserves the number of cell assignments attaining the target count. -/
theorem card_eq_canonical (H W n k : ℕ) (u : Fin k → ℝ)
    (hu : ∀ i, 0 < u i ∧ u i < 1) (hinj : Function.Injective u) :
    (hitWords H W n k u).card = (hitWords H W n k canonical).card := by
  classical
  let σ := Tuple.sort u
  have hstrict : StrictMono (u ∘ σ) :=
    (Tuple.monotone_sort u).strictMono_of_injective (hinj.comp σ.injective)
  have horder (i j : Fin k) : u (σ i) ≤ u (σ j) ↔ canonical i ≤ canonical j :=
    hstrict.le_iff_le.trans (canonical_strictMono k).le_iff_le.symm
  apply Finset.card_equiv (relabel σ)
  intro c
  simp only [mem_hitWords]
  calc
    window H W n k (fun i => ((c i).val : ℝ) + u i) ↔
        window H W n k (fun i => ((c (σ i)).val : ℝ) + u (σ i)) :=
      window_iff_relabel H W n k (fun i => ((c i).val : ℝ) + u i) σ
    _ ↔ window H W n k (fun i => (((relabel σ) c i).val : ℝ) + canonical i) := by
      simpa only [Int.cast_natCast, relabel, Equiv.coe_fn_mk, Function.comp_apply] using
        window_iff_of_phase_order (H : ℤ) (W : ℤ) n k
          (fun i => ((c (σ i)).val : ℤ)) (u ∘ σ) canonical
          (fun i => hu (σ i)) canonical_interior horder

#print axioms card_eq_canonical

end OMA.S_mo_360554.WordCount
