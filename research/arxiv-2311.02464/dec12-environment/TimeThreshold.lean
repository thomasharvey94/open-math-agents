import Critical

/-! The exact prior rate of temporal change at which a threshold peak
can first become possible in the synthetic seven-reading example. -/

namespace Transect.Timed
open Transect.Demo

def TimedBreach (T : ℝ) : Prop :=
  ∃ (bad : Finset (Fin 8)) (p : Fin 8 → ℝ) (x : ℝ) (F : ℝ → ℝ → ℝ),
    bad.card ≤ 1 ∧ Raw p ∧ x ∈ Set.Icc 0 12 ∧ Change.Field 1 T F ∧
    (∀ i, q.Good bad i → F (-age i) (p i) ≤ q.cap i) ∧ 6 ≤ F 0 x

def StaticBreach (T : ℝ) : Prop :=
  ∃ (bad : Finset (Fin 8)) (p : Fin 8 → ℝ) (x : ℝ) (f : ℝ → ℝ),
    bad.card ≤ 1 ∧ q.Path p ∧ x ∈ Set.Icc 0 12 ∧ q.Regular f ∧
    (∀ i, q.Good bad i → f (p i) ≤ q.cap i + T*age i) ∧ 6 ≤ f x

theorem time_iff {T : ℝ} (ht : 0 ≤ T) : TimedBreach T ↔ StaticBreach T := by
  have correct (bad : Finset (Fin 8)) (p : Fin 8 → ℝ) (f : ℝ → ℝ) :=
    Change.reference_iff (K:=1) (by norm_num) ht 0 f
      (fun i : {i // q.Good bad i} => -age i.val)
      (fun i => p i.val) (fun i => q.cap i.val) (fun i => q.cap_nonneg i.val)
  have ages (bad : Finset (Fin 8)) (i : Fin 8) (hi : q.Good bad i) : |0 - -age i| = age i := by
    have h := age_bound hi.1
    rw [sub_neg_eq_add,zero_add,abs_of_nonneg (by linarith)]
  constructor
  · rintro ⟨bad,p,x,F,hb,hp,hx,hF,data,peak⟩
    obtain ⟨reg,readings⟩ := (correct bad p (F 0)).mp ⟨F,hF,rfl,fun i => data i.val i.property⟩
    refine ⟨bad,p,x,F 0,hb,(path_iff_raw p).mpr hp,hx,reg,?_,peak⟩
    intro i hi
    simpa only [ages bad i hi] using readings ⟨i,hi⟩
  · rintro ⟨bad,p,x,f,hb,hp,hx,hf,data,peak⟩
    have readings : ∀ i : {i // q.Good bad i},
        f (p i.val) ≤ q.cap i.val + T*|0 - -age i.val| := by
      intro i
      rw [ages bad i.val i.property]
      exact data i.val i.property
    obtain ⟨F,hF,rfl,fit⟩ := (correct bad p f).mpr ⟨hf,readings⟩
    exact ⟨bad,p,x,F,hb,(path_iff_raw p).mp hp,hx,hF,fun i hi => fit ⟨i,hi⟩,peak⟩

theorem critical {T : ℝ} (ht : 0 ≤ T) : TimedBreach T ↔ 1/12 ≤ T := by
  rw [time_iff ht]
  constructor
  · rintro ⟨bad,p,x,f,hb,hp,hx,hf,data,peak⟩
    by_contra! small
    let delta := 1/12 - T
    have positive : 0 < delta := sub_pos.mpr small
    have possibility : adjusted.Possible bad (6+delta) := by
      refine ⟨p,x,fun z => f z + delta,hp,hx,?_,?_,by linarith⟩
      · refine ⟨fun z => add_nonneg (hf.1 z) positive.le,?_⟩
        intro z w
        rw [add_sub_add_right_eq_sub]
        exact hf.2 z w
      · intro i hi
        have large : 1 ≤ age i := age_bound hi.1
        rw [cap_eq]
        dsimp [delta]
        nlinarith [data i hi,mul_nonneg (sub_nonneg.mpr small.le) (sub_nonneg.mpr large)]
    have ub : 6+delta ≤ (6 : ℝ) := result.2 ⟨bad,hb,possibility⟩
    linarith
  · intro high
    obtain ⟨bad,hb,p,x,f,hp,hx,hf,data,peak⟩ := result.1
    refine ⟨bad,p,x,f,hb,hp,hx,hf,?_,peak⟩
    intro i hi
    have ai : 0 ≤ age i := le_trans (by norm_num) (age_bound hi.1)
    have valid := data i hi
    rw [cap_eq] at valid
    exact valid.trans (add_le_add_right (mul_le_mul_of_nonneg_right high ai) _)

#print axioms time_iff
#print axioms critical
end Transect.Timed
