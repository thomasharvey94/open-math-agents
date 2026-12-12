import SixMultiCover

namespace OMA.S_arxiv_2407_20217.SixMulti

set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem move_10_0 : ∀ e : Fin 11, Correct 10 0 e.val := by decide +kernel
private theorem move_10_1 : ∀ e : Fin 11, Correct 10 1 e.val := by decide +kernel
private theorem move_10_2 : ∀ e : Fin 11, Correct 10 2 e.val := by decide +kernel
private theorem move_10_3 : ∀ e : Fin 11, Correct 10 3 e.val := by decide +kernel
private theorem move_10_4 : ∀ e : Fin 11, Correct 10 4 e.val := by decide +kernel
private theorem move_10_5 : ∀ e : Fin 11, Correct 10 5 e.val := by decide +kernel
private theorem move_10_6 : ∀ e : Fin 11, Correct 10 6 e.val := by decide +kernel
private theorem move_10_7 : ∀ e : Fin 11, Correct 10 7 e.val := by decide +kernel
private theorem move_10_8 : ∀ e : Fin 11, Correct 10 8 e.val := by decide +kernel

theorem move_10 (s : Fin (size 11)) : ∀ e : Fin 11, Correct 10 s.val e.val := by
  fin_cases s
  · exact move_10_0
  · exact move_10_1
  · exact move_10_2
  · exact move_10_3
  · exact move_10_4
  · exact move_10_5
  · exact move_10_6
  · exact move_10_7
  · exact move_10_8

private theorem move_9_0 : ∀ e : Fin 10, Correct 9 0 e.val := by decide +kernel
private theorem move_9_1 : ∀ e : Fin 10, Correct 9 1 e.val := by decide +kernel
private theorem move_9_2 : ∀ e : Fin 10, Correct 9 2 e.val := by decide +kernel
private theorem move_9_3 : ∀ e : Fin 10, Correct 9 3 e.val := by decide +kernel
private theorem move_9_4 : ∀ e : Fin 10, Correct 9 4 e.val := by decide +kernel
private theorem move_9_5 : ∀ e : Fin 10, Correct 9 5 e.val := by decide +kernel
private theorem move_9_6 : ∀ e : Fin 10, Correct 9 6 e.val := by decide +kernel
private theorem move_9_7 : ∀ e : Fin 10, Correct 9 7 e.val := by decide +kernel
private theorem move_9_8 : ∀ e : Fin 10, Correct 9 8 e.val := by decide +kernel
private theorem move_9_9 : ∀ e : Fin 10, Correct 9 9 e.val := by decide +kernel
private theorem move_9_10 : ∀ e : Fin 10, Correct 9 10 e.val := by decide +kernel
private theorem move_9_11 : ∀ e : Fin 10, Correct 9 11 e.val := by decide +kernel
private theorem move_9_12 : ∀ e : Fin 10, Correct 9 12 e.val := by decide +kernel
private theorem move_9_13 : ∀ e : Fin 10, Correct 9 13 e.val := by decide +kernel
private theorem move_9_14 : ∀ e : Fin 10, Correct 9 14 e.val := by decide +kernel

theorem move_9 (s : Fin (size 10)) : ∀ e : Fin 10, Correct 9 s.val e.val := by
  fin_cases s
  · exact move_9_0
  · exact move_9_1
  · exact move_9_2
  · exact move_9_3
  · exact move_9_4
  · exact move_9_5
  · exact move_9_6
  · exact move_9_7
  · exact move_9_8
  · exact move_9_9
  · exact move_9_10
  · exact move_9_11
  · exact move_9_12
  · exact move_9_13
  · exact move_9_14

private theorem move_8_0 : ∀ e : Fin 9, Correct 8 0 e.val := by decide +kernel
private theorem move_8_1 : ∀ e : Fin 9, Correct 8 1 e.val := by decide +kernel
private theorem move_8_2 : ∀ e : Fin 9, Correct 8 2 e.val := by decide +kernel
private theorem move_8_3 : ∀ e : Fin 9, Correct 8 3 e.val := by decide +kernel
private theorem move_8_4 : ∀ e : Fin 9, Correct 8 4 e.val := by decide +kernel
private theorem move_8_5 : ∀ e : Fin 9, Correct 8 5 e.val := by decide +kernel
private theorem move_8_6 : ∀ e : Fin 9, Correct 8 6 e.val := by decide +kernel
private theorem move_8_7 : ∀ e : Fin 9, Correct 8 7 e.val := by decide +kernel
private theorem move_8_8 : ∀ e : Fin 9, Correct 8 8 e.val := by decide +kernel
private theorem move_8_9 : ∀ e : Fin 9, Correct 8 9 e.val := by decide +kernel
private theorem move_8_10 : ∀ e : Fin 9, Correct 8 10 e.val := by decide +kernel
private theorem move_8_11 : ∀ e : Fin 9, Correct 8 11 e.val := by decide +kernel
private theorem move_8_12 : ∀ e : Fin 9, Correct 8 12 e.val := by decide +kernel
private theorem move_8_13 : ∀ e : Fin 9, Correct 8 13 e.val := by decide +kernel
private theorem move_8_14 : ∀ e : Fin 9, Correct 8 14 e.val := by decide +kernel
private theorem move_8_15 : ∀ e : Fin 9, Correct 8 15 e.val := by decide +kernel
private theorem move_8_16 : ∀ e : Fin 9, Correct 8 16 e.val := by decide +kernel
private theorem move_8_17 : ∀ e : Fin 9, Correct 8 17 e.val := by decide +kernel
private theorem move_8_18 : ∀ e : Fin 9, Correct 8 18 e.val := by decide +kernel
private theorem move_8_19 : ∀ e : Fin 9, Correct 8 19 e.val := by decide +kernel
private theorem move_8_20 : ∀ e : Fin 9, Correct 8 20 e.val := by decide +kernel

theorem move_8 (s : Fin (size 9)) : ∀ e : Fin 9, Correct 8 s.val e.val := by
  fin_cases s
  · exact move_8_0
  · exact move_8_1
  · exact move_8_2
  · exact move_8_3
  · exact move_8_4
  · exact move_8_5
  · exact move_8_6
  · exact move_8_7
  · exact move_8_8
  · exact move_8_9
  · exact move_8_10
  · exact move_8_11
  · exact move_8_12
  · exact move_8_13
  · exact move_8_14
  · exact move_8_15
  · exact move_8_16
  · exact move_8_17
  · exact move_8_18
  · exact move_8_19
  · exact move_8_20

private theorem move_7_0 : ∀ e : Fin 8, Correct 7 0 e.val := by decide +kernel
private theorem move_7_1 : ∀ e : Fin 8, Correct 7 1 e.val := by decide +kernel
private theorem move_7_2 : ∀ e : Fin 8, Correct 7 2 e.val := by decide +kernel
private theorem move_7_3 : ∀ e : Fin 8, Correct 7 3 e.val := by decide +kernel
private theorem move_7_4 : ∀ e : Fin 8, Correct 7 4 e.val := by decide +kernel
private theorem move_7_5 : ∀ e : Fin 8, Correct 7 5 e.val := by decide +kernel
private theorem move_7_6 : ∀ e : Fin 8, Correct 7 6 e.val := by decide +kernel
private theorem move_7_7 : ∀ e : Fin 8, Correct 7 7 e.val := by decide +kernel
private theorem move_7_8 : ∀ e : Fin 8, Correct 7 8 e.val := by decide +kernel
private theorem move_7_9 : ∀ e : Fin 8, Correct 7 9 e.val := by decide +kernel
private theorem move_7_10 : ∀ e : Fin 8, Correct 7 10 e.val := by decide +kernel
private theorem move_7_11 : ∀ e : Fin 8, Correct 7 11 e.val := by decide +kernel
private theorem move_7_12 : ∀ e : Fin 8, Correct 7 12 e.val := by decide +kernel
private theorem move_7_13 : ∀ e : Fin 8, Correct 7 13 e.val := by decide +kernel
private theorem move_7_14 : ∀ e : Fin 8, Correct 7 14 e.val := by decide +kernel
private theorem move_7_15 : ∀ e : Fin 8, Correct 7 15 e.val := by decide +kernel
private theorem move_7_16 : ∀ e : Fin 8, Correct 7 16 e.val := by decide +kernel
private theorem move_7_17 : ∀ e : Fin 8, Correct 7 17 e.val := by decide +kernel
private theorem move_7_18 : ∀ e : Fin 8, Correct 7 18 e.val := by decide +kernel
private theorem move_7_19 : ∀ e : Fin 8, Correct 7 19 e.val := by decide +kernel
private theorem move_7_20 : ∀ e : Fin 8, Correct 7 20 e.val := by decide +kernel
private theorem move_7_21 : ∀ e : Fin 8, Correct 7 21 e.val := by decide +kernel
private theorem move_7_22 : ∀ e : Fin 8, Correct 7 22 e.val := by decide +kernel
private theorem move_7_23 : ∀ e : Fin 8, Correct 7 23 e.val := by decide +kernel

theorem move_7 (s : Fin (size 8)) : ∀ e : Fin 8, Correct 7 s.val e.val := by
  fin_cases s
  · exact move_7_0
  · exact move_7_1
  · exact move_7_2
  · exact move_7_3
  · exact move_7_4
  · exact move_7_5
  · exact move_7_6
  · exact move_7_7
  · exact move_7_8
  · exact move_7_9
  · exact move_7_10
  · exact move_7_11
  · exact move_7_12
  · exact move_7_13
  · exact move_7_14
  · exact move_7_15
  · exact move_7_16
  · exact move_7_17
  · exact move_7_18
  · exact move_7_19
  · exact move_7_20
  · exact move_7_21
  · exact move_7_22
  · exact move_7_23

private theorem move_6_0 : ∀ e : Fin 7, Correct 6 0 e.val := by decide +kernel
private theorem move_6_1 : ∀ e : Fin 7, Correct 6 1 e.val := by decide +kernel
private theorem move_6_2 : ∀ e : Fin 7, Correct 6 2 e.val := by decide +kernel
private theorem move_6_3 : ∀ e : Fin 7, Correct 6 3 e.val := by decide +kernel
private theorem move_6_4 : ∀ e : Fin 7, Correct 6 4 e.val := by decide +kernel
private theorem move_6_5 : ∀ e : Fin 7, Correct 6 5 e.val := by decide +kernel
private theorem move_6_6 : ∀ e : Fin 7, Correct 6 6 e.val := by decide +kernel
private theorem move_6_7 : ∀ e : Fin 7, Correct 6 7 e.val := by decide +kernel
private theorem move_6_8 : ∀ e : Fin 7, Correct 6 8 e.val := by decide +kernel
private theorem move_6_9 : ∀ e : Fin 7, Correct 6 9 e.val := by decide +kernel
private theorem move_6_10 : ∀ e : Fin 7, Correct 6 10 e.val := by decide +kernel
private theorem move_6_11 : ∀ e : Fin 7, Correct 6 11 e.val := by decide +kernel
private theorem move_6_12 : ∀ e : Fin 7, Correct 6 12 e.val := by decide +kernel
private theorem move_6_13 : ∀ e : Fin 7, Correct 6 13 e.val := by decide +kernel
private theorem move_6_14 : ∀ e : Fin 7, Correct 6 14 e.val := by decide +kernel
private theorem move_6_15 : ∀ e : Fin 7, Correct 6 15 e.val := by decide +kernel
private theorem move_6_16 : ∀ e : Fin 7, Correct 6 16 e.val := by decide +kernel
private theorem move_6_17 : ∀ e : Fin 7, Correct 6 17 e.val := by decide +kernel
private theorem move_6_18 : ∀ e : Fin 7, Correct 6 18 e.val := by decide +kernel
private theorem move_6_19 : ∀ e : Fin 7, Correct 6 19 e.val := by decide +kernel
private theorem move_6_20 : ∀ e : Fin 7, Correct 6 20 e.val := by decide +kernel
private theorem move_6_21 : ∀ e : Fin 7, Correct 6 21 e.val := by decide +kernel
private theorem move_6_22 : ∀ e : Fin 7, Correct 6 22 e.val := by decide +kernel
private theorem move_6_23 : ∀ e : Fin 7, Correct 6 23 e.val := by decide +kernel

theorem move_6 (s : Fin (size 7)) : ∀ e : Fin 7, Correct 6 s.val e.val := by
  fin_cases s
  · exact move_6_0
  · exact move_6_1
  · exact move_6_2
  · exact move_6_3
  · exact move_6_4
  · exact move_6_5
  · exact move_6_6
  · exact move_6_7
  · exact move_6_8
  · exact move_6_9
  · exact move_6_10
  · exact move_6_11
  · exact move_6_12
  · exact move_6_13
  · exact move_6_14
  · exact move_6_15
  · exact move_6_16
  · exact move_6_17
  · exact move_6_18
  · exact move_6_19
  · exact move_6_20
  · exact move_6_21
  · exact move_6_22
  · exact move_6_23

private theorem move_5_0 : ∀ e : Fin 6, Correct 5 0 e.val := by decide +kernel
private theorem move_5_1 : ∀ e : Fin 6, Correct 5 1 e.val := by decide +kernel
private theorem move_5_2 : ∀ e : Fin 6, Correct 5 2 e.val := by decide +kernel
private theorem move_5_3 : ∀ e : Fin 6, Correct 5 3 e.val := by decide +kernel
private theorem move_5_4 : ∀ e : Fin 6, Correct 5 4 e.val := by decide +kernel
private theorem move_5_5 : ∀ e : Fin 6, Correct 5 5 e.val := by decide +kernel
private theorem move_5_6 : ∀ e : Fin 6, Correct 5 6 e.val := by decide +kernel
private theorem move_5_7 : ∀ e : Fin 6, Correct 5 7 e.val := by decide +kernel
private theorem move_5_8 : ∀ e : Fin 6, Correct 5 8 e.val := by decide +kernel
private theorem move_5_9 : ∀ e : Fin 6, Correct 5 9 e.val := by decide +kernel
private theorem move_5_10 : ∀ e : Fin 6, Correct 5 10 e.val := by decide +kernel
private theorem move_5_11 : ∀ e : Fin 6, Correct 5 11 e.val := by decide +kernel
private theorem move_5_12 : ∀ e : Fin 6, Correct 5 12 e.val := by decide +kernel
private theorem move_5_13 : ∀ e : Fin 6, Correct 5 13 e.val := by decide +kernel
private theorem move_5_14 : ∀ e : Fin 6, Correct 5 14 e.val := by decide +kernel
private theorem move_5_15 : ∀ e : Fin 6, Correct 5 15 e.val := by decide +kernel
private theorem move_5_16 : ∀ e : Fin 6, Correct 5 16 e.val := by decide +kernel
private theorem move_5_17 : ∀ e : Fin 6, Correct 5 17 e.val := by decide +kernel
private theorem move_5_18 : ∀ e : Fin 6, Correct 5 18 e.val := by decide +kernel
private theorem move_5_19 : ∀ e : Fin 6, Correct 5 19 e.val := by decide +kernel
private theorem move_5_20 : ∀ e : Fin 6, Correct 5 20 e.val := by decide +kernel

theorem move_5 (s : Fin (size 6)) : ∀ e : Fin 6, Correct 5 s.val e.val := by
  fin_cases s
  · exact move_5_0
  · exact move_5_1
  · exact move_5_2
  · exact move_5_3
  · exact move_5_4
  · exact move_5_5
  · exact move_5_6
  · exact move_5_7
  · exact move_5_8
  · exact move_5_9
  · exact move_5_10
  · exact move_5_11
  · exact move_5_12
  · exact move_5_13
  · exact move_5_14
  · exact move_5_15
  · exact move_5_16
  · exact move_5_17
  · exact move_5_18
  · exact move_5_19
  · exact move_5_20

theorem complete_10 : Complete 10 := descend (by decide) top move_10
theorem complete_9 : Complete 9 := descend (by decide) complete_10 move_9
theorem complete_8 : Complete 8 := descend (by decide) complete_9 move_8
theorem complete_7 : Complete 7 := descend (by decide) complete_8 move_7
theorem complete_6 : Complete 6 := descend (by decide) complete_7 move_6
theorem complete_5 : Complete 5 := descend (by decide) complete_6 move_5

end OMA.S_arxiv_2407_20217.SixMulti
#print axioms OMA.S_arxiv_2407_20217.SixMulti.complete_5
