import Moments

namespace OMA.S_mo_462058.Fold

/-- At most k individual readouts have changed, preserving the total count.
The common multiset contains all readings that were kept unchanged. -/
def Replaced (k : ℕ) (clean observed : Multiset ℕ) : Prop :=
  ∃ kept old fresh : Multiset ℕ, clean = old + kept ∧ observed = fresh + kept ∧
    old.card = fresh.card ∧ old.card ≤ k

private theorem partition (s : Multiset ℕ) (k : ℕ) (fits : k ≤ s.card) :
    ∃ a b : Multiset ℕ, s = a+b ∧ a.card = k := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    have hk : k = 0 := by simpa using fits
    exact ⟨0,0,by simp,by simp [hk]⟩
  | cons x s ih =>
    cases k with
    | zero => exact ⟨0,_,(zero_add _).symm,rfl⟩
    | succ k =>
      rw [Multiset.card_cons] at fits
      obtain ⟨a,b,eq,card⟩ := ih k (by omega)
      exact ⟨x ::ₘ a,b,by simp [eq],by simp [card]⟩

/-- Two equally sized exact histograms can be mistaken for the same
measurement under k substitutions each precisely at this threshold. -/
theorem overlap_iff (A B : Multiset ℕ) (k : ℕ) (same : A.card = B.card) :
    (∃ R, Replaced k A R ∧ Replaced k B R) ↔ (A-B).card ≤ 2*k := by
  constructor
  · rintro ⟨R,⟨C,D,E,rfl,rfl,size,bound⟩,⟨F,G,H,rfl,eq,size',bound'⟩⟩
    have le : D+C-(G+F) ≤ D+H := by
      apply Multiset.le_iff_count.mpr
      intro x
      have matching := congrArg (Multiset.count x) eq
      simp only [Multiset.count_sub,Multiset.count_add] at matching ⊢
      omega
    have total := Multiset.card_le_card le
    rw [Multiset.card_add] at total
    omega
  · intro bound
    let C := A ∩ B
    let X := A-B
    let Y := B-A
    have left : A = X+C := (Multiset.sub_add_inter _ _).symm
    have right : B = Y+C := by
      unfold Y C
      rw [Multiset.inter_comm,Multiset.sub_add_inter]
    have len : X.card = Y.card := by
      rw [left,right,Multiset.card_add,Multiset.card_add] at same
      omega
    let t := X.card/2
    obtain ⟨a,b,e,p⟩ := partition X t (by unfold t; omega)
    obtain ⟨c,d,f,q⟩ := partition Y t (by unfold t; omega)
    have x : X.card = a.card + b.card := by rw [e,Multiset.card_add]
    have y : Y.card = c.card + d.card := by rw [f,Multiset.card_add]
    change X.card ≤ 2*k at bound
    unfold t at p q
    refine ⟨c+(b+C),⟨b+C,a,c,?_,rfl,p.trans q.symm,by omega⟩,
      ⟨c+C,d,b,?_,?_,by omega,by omega⟩⟩
    · rw [left,e,add_assoc]
    · rw [right,f,add_comm c d,add_assoc]
    · ac_rfl

/-- A sensor designer can check the exact count margin at each length.
No probabilistic model of the individual substitutions is required. -/
theorem distinguish_iff (f g : Image) (m k : ℕ) :
    (¬ ∃ R, Replaced k (walkSums f m (0,0)) R ∧ Replaced k (walkSums g m (0,0)) R) ↔
      2*k < (walkSums f m (0,0) - walkSums g m (0,0)).card := by
  have eq : (walkSums f m (0,0)).card = (walkSums g m (0,0)).card := by
    exact_mod_cast (card_eq f m (0,0)).trans (card_eq g m (0,0)).symm
  rw [overlap_iff _ _ _ eq,not_le]

end OMA.S_mo_462058.Fold

#print axioms OMA.S_mo_462058.Fold.distinguish_iff
