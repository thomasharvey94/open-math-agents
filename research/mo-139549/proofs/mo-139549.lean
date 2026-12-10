import OMAStatements.S_mo_139549
import Mathlib.Tactic

open Finset OMA.S_mo_139549

namespace FrontierEstimator

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

private theorem plan_exists (s : Finset V) : ∃ vs, Plan G s vs := by
  classical
  by_cases h : ∃ v, Frontier G s v
  · obtain ⟨v,hv⟩ := h
    obtain ⟨vs,hvs⟩ := plan_exists (insert v s)
    exact ⟨v :: vs,hv,hvs⟩
  · exact ⟨[], fun v hv => h ⟨v,hv⟩⟩
termination_by Fintype.card V - s.card
decreasing_by
  have hcard := card_insert_of_notMem hv.1
  have hle := card_le_univ (insert v s)
  omega

omit [Fintype V] in
private theorem walk_closed {s : Finset V} (h : ∀ v, ¬ Frontier G s v)
    {a b : V} (p : G.Walk a b) (ha : a ∈ s) : b ∈ s := by
  induction p with
  | nil => exact ha
  | @cons a b c hab q ih =>
    apply ih
    by_contra hb
    exact h b ⟨hb,a,ha,hab⟩

private theorem plan_size (hG : G.Connected) (vs : List V) (s : Finset V)
    (hs : s.Nonempty) (hp : Plan G s vs) : s.card + vs.length = Fintype.card V := by
  induction vs generalizing s with
  | nil =>
    have hall : s = univ := by
      apply eq_univ_of_forall
      intro v
      obtain ⟨u,hu⟩ := hs
      obtain ⟨walk⟩ := hG u v
      exact walk_closed G hp walk hu
    simp [hall]
  | cons v vs ih =>
    obtain ⟨hf,ht⟩ := hp
    have h := ih (insert v s) (insert_nonempty _ _) ht
    rw [card_insert_of_notMem hf.1] at h
    simp only [List.length_cons]
    omega

private def mass (xs : List (ℚ × ℕ)) := (xs.map Prod.fst).sum
private def moment (xs : List (ℚ × ℕ)) := (xs.map (fun x => x.1 * (x.2 : ℚ))).sum

private theorem continuation (xs : List (ℚ × ℕ)) :
    let ys := xs.map (fun (p,n) => (p/2,1+2*n))
    mass ys = mass xs / 2 ∧ moment ys = mass xs / 2 + moment xs := by
  induction xs with
  | nil => simp [mass,moment]
  | cons x xs ih =>
    rcases x with ⟨p,n⟩
    rcases ih with ⟨hm,he⟩
    dsimp only
    simp only [mass, moment, List.map_cons, List.sum_cons, Nat.cast_add,
      Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hm he ⊢
    constructor <;> linarith only [hm,he,show p / 2 * (1 + 2 * (n : ℚ)) =
      p / 2 + p * (n : ℚ) by ring]

private theorem law_moments {α : Type*} (xs : List α) :
    mass (law xs) = 1 ∧ moment (law xs) = xs.length + 1 := by
  induction xs with
  | nil => norm_num [law,mass,moment]
  | cons y ys ih =>
    obtain ⟨hm,he⟩ := continuation (law ys)
    obtain ⟨hp,hn⟩ := ih
    change (1/2 : ℚ) + mass _ = 1 ∧ (1/2 : ℚ) * 1 + moment _ = _
    rw [hm,he,hp,hn,List.length_cons,Nat.cast_add,Nat.cast_one]
    constructor <;> ring

end FrontierEstimator

open FrontierEstimator

theorem OMA.solution : type_of% @OMA.S_mo_139549.main := by
  intro V _ _ G hG start
  refine ⟨plan_exists G {start}, ?_⟩
  intro vs hp
  have hsize := plan_size G hG vs {start} (singleton_nonempty _) hp
  obtain ⟨hm, he⟩ := law_moments vs
  refine ⟨hm,he.trans ?_⟩
  simp only [card_singleton] at hsize
  exact_mod_cast (show vs.length + 1 = Fintype.card V by omega)
