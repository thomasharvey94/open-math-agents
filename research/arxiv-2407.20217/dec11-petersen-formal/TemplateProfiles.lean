import PetersenCounts
import RankSix

namespace OMA.S_arxiv_2407_20217.TemplateProfiles
open Finset PetersenCounts

def mask : Fin 10 → ℕ := ![1519,18855,17191,235,16485,549,101,8321,8193,1]
def isZero (z : ℕ) (e : PetersenEdge) : Bool := z.testBit (5*e.1.val + e.2.val)
def weights (z : ℕ) (e : PetersenEdge) : ℕ := if isZero z e then 0 else 1
def length (t : Fin 10) := weights (mask t)

/-- One row for each balanced contraction. Indices five and six both have six terminals. -/
def profile : Fin 10 → List ℕ := ![
  [1,6,15,20,15,6,1], [1,7,21,35,35,21,7], [1,8,28,56,70,54,21],
  [1,9,36,84,124,113,51], [1,10,45,120,205,222,125],
  [1,11,55,163,310,370,224], [1,11,55,163,309,368,225],
  [1,12,66,216,456,612,432], [1,13,78,280,648,948,720], [1,14,91,356,902,1448,1200]]

private def forbid (zero : List PetersenEdge) := zero.foldr (fun e w => wire edges e &&& w) word

private theorem members : ∀ e, e∈edges := by decide +kernel
private theorem no_duplicates : edges.Nodup := by decide +kernel

private theorem forbid_test (zero : List PetersenEdge) (S : Finset PetersenEdge) :
    (forbid zero).testBit (code edges S) = true ↔
      PositiveChains.KernelSurvives S ∧ ∀ e∈zero, e∉S := by
  induction zero with
  | nil =>
    have h : word.testBit (code edges S) = true ↔ PositiveChains.KernelSurvives S := word_iff S
    change word.testBit (code edges S) = true ↔ _
    rw [h]
    simp
  | cons a rest ih =>
    change (wire edges a &&& forbid rest).testBit _ = true ↔ _
    rw [Nat.testBit_and,Bool.and_eq_true,wire_test edges a (members a),decide_eq_true_eq,ih]
    simp only [List.forall_mem_cons]
    tauto

private def restricted (z : ℕ) := forbid (edges.filter (isZero z))

private theorem eligible (z : ℕ) (S : Finset PetersenEdge) :
    (restricted z).testBit (code edges S) = true ↔
      PositiveChains.KernelSurvives S ∧ ∀ e ∈ S, isZero z e = false := by
  rw [restricted,forbid_test]
  apply and_congr_right
  intro _
  constructor
  · intro h e he
    cases hzero : isZero z e with
    | false => rfl
    | true => exact False.elim (h e (List.mem_filter.mpr ⟨members e,hzero⟩) he)
  · intro h e hz hs
    have ht := (List.mem_filter.mp hz).2
    rw [h e hs] at ht
    contradiction

theorem masked_tally (z k : ℕ) :
    tally 15 k (restricted z) = PositiveChains.deletionCoefficient (weights z) k := by
  classical
  have all : edges.toFinset = univ := eq_univ_of_forall (fun e => by simpa using members e)
  have ht := tally_eq edges no_duplicates k (restricted z)
  rw [all] at ht
  change tally edges.length k (restricted z) = _
  rw [ht,PositiveChains.deletionCoefficient,Finset.sum_filter]
  apply sum_congr rfl
  intro S _
  by_cases hc : PositiveChains.KernelSurvives S
  · rw [if_pos hc]
    by_cases hs : ∀ e ∈ S, isZero z e = false
    · rw [if_pos ((eligible z S).mpr ⟨hc,hs⟩)]
      exact (prod_eq_one (fun e he => by simp [weights,hs e he])).symm
    · rw [if_neg (fun h => hs ((eligible z S).mp h).2)]
      push Not at hs
      obtain ⟨e,he,hz⟩ := hs
      exact (Finset.prod_eq_zero he (by simp [weights,hz])).symm
  · rw [if_neg hc,if_neg (fun h => hc ((eligible z S).mp h).1)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem counted (t : Fin 10) :
    (List.range 7).map (fun k => tally 15 k (restricted (mask t))) = profile t := by
  fin_cases t <;> decide +kernel

theorem certified_profile (t : Fin 10) :
    (List.range 7).map (PositiveChains.deletionCoefficient (length t)) = profile t := by
  simpa only [masked_tally,length] using counted t

theorem coefficient (t : Fin 10) (k : ℕ) :
    PositiveChains.deletionCoefficient (length t) k = (profile t).getD k 0 := by
  by_cases hk : k < 7
  · have h := congrArg (fun l : List ℕ => l[k]?) (certified_profile t)
    simp only [List.getElem?_map,List.getElem?_range hk,Option.map_some] at h
    simp [List.getD_eq_getElem?_getD,← h]
  · have size : (profile t).length = 7 := by fin_cases t <;> rfl
    rw [PositiveChains.deletionCoefficient_eq_zero (by omega)]
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (show (profile t).length ≤ k by omega)]

end OMA.S_arxiv_2407_20217.TemplateProfiles

#print axioms OMA.S_arxiv_2407_20217.TemplateProfiles.coefficient
