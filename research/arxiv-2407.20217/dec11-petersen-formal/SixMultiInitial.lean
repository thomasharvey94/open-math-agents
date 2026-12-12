import SixMultiFamily

namespace OMA.S_arxiv_2407_20217.SixMulti
open SixSimple
open PetersenCounts (full)

def CheckWord (q s : ℕ) : Prop :=
  let R := base q s
  (closed R (finalRow R) = true ∧ read (finalRow R) root = full edges.length) ∧
    baseWord q s = word R

instance (q s : ℕ) : Decidable (CheckWord q s) := by unfold CheckWord; infer_instance

theorem represents_of_check {q s : ℕ} (h : CheckWord q s) : Represents (base q s) (baseWord q s) := by
  rw [h.2]
  exact word_iff _ h.1

set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem initial_9_0 : CheckWord 9 0 := by decide +kernel
private theorem initial_9_1 : CheckWord 9 1 := by decide +kernel
private theorem initial_9_2 : CheckWord 9 2 := by decide +kernel
private theorem initial_9_3 : CheckWord 9 3 := by decide +kernel
private theorem initial_9_4 : CheckWord 9 4 := by decide +kernel
private theorem initial_9_5 : CheckWord 9 5 := by decide +kernel
private theorem initial_9_6 : CheckWord 9 6 := by decide +kernel
private theorem initial_9_7 : CheckWord 9 7 := by decide +kernel
private theorem initial_9_8 : CheckWord 9 8 := by decide +kernel
private theorem initial_9_9 : CheckWord 9 9 := by decide +kernel
private theorem initial_9_10 : CheckWord 9 10 := by decide +kernel
private theorem initial_9_11 : CheckWord 9 11 := by decide +kernel
private theorem initial_9_12 : CheckWord 9 12 := by decide +kernel
private theorem initial_9_13 : CheckWord 9 13 := by decide +kernel
private theorem initial_9_14 : CheckWord 9 14 := by decide +kernel
private theorem initial_9_15 : CheckWord 9 15 := by decide +kernel
private theorem initial_9_16 : CheckWord 9 16 := by decide +kernel
private theorem initial_9_17 : CheckWord 9 17 := by decide +kernel
private theorem initial_9_18 : CheckWord 9 18 := by decide +kernel
private theorem initial_9_19 : CheckWord 9 19 := by decide +kernel
private theorem initial_9_20 : CheckWord 9 20 := by decide +kernel

theorem initial_9 (s : Fin (size 9)) : CheckWord 9 s.val := by
  fin_cases s
  · exact initial_9_0
  · exact initial_9_1
  · exact initial_9_2
  · exact initial_9_3
  · exact initial_9_4
  · exact initial_9_5
  · exact initial_9_6
  · exact initial_9_7
  · exact initial_9_8
  · exact initial_9_9
  · exact initial_9_10
  · exact initial_9_11
  · exact initial_9_12
  · exact initial_9_13
  · exact initial_9_14
  · exact initial_9_15
  · exact initial_9_16
  · exact initial_9_17
  · exact initial_9_18
  · exact initial_9_19
  · exact initial_9_20

private theorem initial_8_0 : CheckWord 8 0 := by decide +kernel
private theorem initial_8_1 : CheckWord 8 1 := by decide +kernel
private theorem initial_8_2 : CheckWord 8 2 := by decide +kernel
private theorem initial_8_3 : CheckWord 8 3 := by decide +kernel
private theorem initial_8_4 : CheckWord 8 4 := by decide +kernel
private theorem initial_8_5 : CheckWord 8 5 := by decide +kernel
private theorem initial_8_6 : CheckWord 8 6 := by decide +kernel
private theorem initial_8_7 : CheckWord 8 7 := by decide +kernel
private theorem initial_8_8 : CheckWord 8 8 := by decide +kernel
private theorem initial_8_9 : CheckWord 8 9 := by decide +kernel
private theorem initial_8_10 : CheckWord 8 10 := by decide +kernel
private theorem initial_8_11 : CheckWord 8 11 := by decide +kernel
private theorem initial_8_12 : CheckWord 8 12 := by decide +kernel
private theorem initial_8_13 : CheckWord 8 13 := by decide +kernel
private theorem initial_8_14 : CheckWord 8 14 := by decide +kernel
private theorem initial_8_15 : CheckWord 8 15 := by decide +kernel
private theorem initial_8_16 : CheckWord 8 16 := by decide +kernel
private theorem initial_8_17 : CheckWord 8 17 := by decide +kernel
private theorem initial_8_18 : CheckWord 8 18 := by decide +kernel
private theorem initial_8_19 : CheckWord 8 19 := by decide +kernel
private theorem initial_8_20 : CheckWord 8 20 := by decide +kernel
private theorem initial_8_21 : CheckWord 8 21 := by decide +kernel
private theorem initial_8_22 : CheckWord 8 22 := by decide +kernel
private theorem initial_8_23 : CheckWord 8 23 := by decide +kernel

theorem initial_8 (s : Fin (size 8)) : CheckWord 8 s.val := by
  fin_cases s
  · exact initial_8_0
  · exact initial_8_1
  · exact initial_8_2
  · exact initial_8_3
  · exact initial_8_4
  · exact initial_8_5
  · exact initial_8_6
  · exact initial_8_7
  · exact initial_8_8
  · exact initial_8_9
  · exact initial_8_10
  · exact initial_8_11
  · exact initial_8_12
  · exact initial_8_13
  · exact initial_8_14
  · exact initial_8_15
  · exact initial_8_16
  · exact initial_8_17
  · exact initial_8_18
  · exact initial_8_19
  · exact initial_8_20
  · exact initial_8_21
  · exact initial_8_22
  · exact initial_8_23

private theorem initial_7_0 : CheckWord 7 0 := by decide +kernel
private theorem initial_7_1 : CheckWord 7 1 := by decide +kernel
private theorem initial_7_2 : CheckWord 7 2 := by decide +kernel
private theorem initial_7_3 : CheckWord 7 3 := by decide +kernel
private theorem initial_7_4 : CheckWord 7 4 := by decide +kernel
private theorem initial_7_5 : CheckWord 7 5 := by decide +kernel
private theorem initial_7_6 : CheckWord 7 6 := by decide +kernel
private theorem initial_7_7 : CheckWord 7 7 := by decide +kernel
private theorem initial_7_8 : CheckWord 7 8 := by decide +kernel
private theorem initial_7_9 : CheckWord 7 9 := by decide +kernel
private theorem initial_7_10 : CheckWord 7 10 := by decide +kernel
private theorem initial_7_11 : CheckWord 7 11 := by decide +kernel
private theorem initial_7_12 : CheckWord 7 12 := by decide +kernel
private theorem initial_7_13 : CheckWord 7 13 := by decide +kernel
private theorem initial_7_14 : CheckWord 7 14 := by decide +kernel
private theorem initial_7_15 : CheckWord 7 15 := by decide +kernel
private theorem initial_7_16 : CheckWord 7 16 := by decide +kernel
private theorem initial_7_17 : CheckWord 7 17 := by decide +kernel
private theorem initial_7_18 : CheckWord 7 18 := by decide +kernel
private theorem initial_7_19 : CheckWord 7 19 := by decide +kernel
private theorem initial_7_20 : CheckWord 7 20 := by decide +kernel
private theorem initial_7_21 : CheckWord 7 21 := by decide +kernel
private theorem initial_7_22 : CheckWord 7 22 := by decide +kernel
private theorem initial_7_23 : CheckWord 7 23 := by decide +kernel

theorem initial_7 (s : Fin (size 7)) : CheckWord 7 s.val := by
  fin_cases s
  · exact initial_7_0
  · exact initial_7_1
  · exact initial_7_2
  · exact initial_7_3
  · exact initial_7_4
  · exact initial_7_5
  · exact initial_7_6
  · exact initial_7_7
  · exact initial_7_8
  · exact initial_7_9
  · exact initial_7_10
  · exact initial_7_11
  · exact initial_7_12
  · exact initial_7_13
  · exact initial_7_14
  · exact initial_7_15
  · exact initial_7_16
  · exact initial_7_17
  · exact initial_7_18
  · exact initial_7_19
  · exact initial_7_20
  · exact initial_7_21
  · exact initial_7_22
  · exact initial_7_23

private theorem initial_6_0 : CheckWord 6 0 := by decide +kernel
private theorem initial_6_1 : CheckWord 6 1 := by decide +kernel
private theorem initial_6_2 : CheckWord 6 2 := by decide +kernel
private theorem initial_6_3 : CheckWord 6 3 := by decide +kernel
private theorem initial_6_4 : CheckWord 6 4 := by decide +kernel
private theorem initial_6_5 : CheckWord 6 5 := by decide +kernel
private theorem initial_6_6 : CheckWord 6 6 := by decide +kernel
private theorem initial_6_7 : CheckWord 6 7 := by decide +kernel
private theorem initial_6_8 : CheckWord 6 8 := by decide +kernel
private theorem initial_6_9 : CheckWord 6 9 := by decide +kernel
private theorem initial_6_10 : CheckWord 6 10 := by decide +kernel
private theorem initial_6_11 : CheckWord 6 11 := by decide +kernel
private theorem initial_6_12 : CheckWord 6 12 := by decide +kernel
private theorem initial_6_13 : CheckWord 6 13 := by decide +kernel
private theorem initial_6_14 : CheckWord 6 14 := by decide +kernel
private theorem initial_6_15 : CheckWord 6 15 := by decide +kernel
private theorem initial_6_16 : CheckWord 6 16 := by decide +kernel
private theorem initial_6_17 : CheckWord 6 17 := by decide +kernel
private theorem initial_6_18 : CheckWord 6 18 := by decide +kernel
private theorem initial_6_19 : CheckWord 6 19 := by decide +kernel
private theorem initial_6_20 : CheckWord 6 20 := by decide +kernel

theorem initial_6 (s : Fin (size 6)) : CheckWord 6 s.val := by
  fin_cases s
  · exact initial_6_0
  · exact initial_6_1
  · exact initial_6_2
  · exact initial_6_3
  · exact initial_6_4
  · exact initial_6_5
  · exact initial_6_6
  · exact initial_6_7
  · exact initial_6_8
  · exact initial_6_9
  · exact initial_6_10
  · exact initial_6_11
  · exact initial_6_12
  · exact initial_6_13
  · exact initial_6_14
  · exact initial_6_15
  · exact initial_6_16
  · exact initial_6_17
  · exact initial_6_18
  · exact initial_6_19
  · exact initial_6_20

private theorem initial_5_0 : CheckWord 5 0 := by decide +kernel
private theorem initial_5_1 : CheckWord 5 1 := by decide +kernel
private theorem initial_5_2 : CheckWord 5 2 := by decide +kernel
private theorem initial_5_3 : CheckWord 5 3 := by decide +kernel
private theorem initial_5_4 : CheckWord 5 4 := by decide +kernel
private theorem initial_5_5 : CheckWord 5 5 := by decide +kernel
private theorem initial_5_6 : CheckWord 5 6 := by decide +kernel
private theorem initial_5_7 : CheckWord 5 7 := by decide +kernel
private theorem initial_5_8 : CheckWord 5 8 := by decide +kernel
private theorem initial_5_9 : CheckWord 5 9 := by decide +kernel
private theorem initial_5_10 : CheckWord 5 10 := by decide +kernel
private theorem initial_5_11 : CheckWord 5 11 := by decide +kernel
private theorem initial_5_12 : CheckWord 5 12 := by decide +kernel
private theorem initial_5_13 : CheckWord 5 13 := by decide +kernel
private theorem initial_5_14 : CheckWord 5 14 := by decide +kernel

theorem initial_5 (s : Fin (size 5)) : CheckWord 5 s.val := by
  fin_cases s
  · exact initial_5_0
  · exact initial_5_1
  · exact initial_5_2
  · exact initial_5_3
  · exact initial_5_4
  · exact initial_5_5
  · exact initial_5_6
  · exact initial_5_7
  · exact initial_5_8
  · exact initial_5_9
  · exact initial_5_10
  · exact initial_5_11
  · exact initial_5_12
  · exact initial_5_13
  · exact initial_5_14

end OMA.S_arxiv_2407_20217.SixMulti
#print axioms OMA.S_arxiv_2407_20217.SixMulti.initial_5
