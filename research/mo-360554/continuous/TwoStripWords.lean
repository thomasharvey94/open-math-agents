import ExecutableProbability
import PhaseWords

namespace OMA.S_mo_360554.TwoStripWords

private def word {k : ℕ} (c : Fin k → Fin 2) : List Bool :=
  List.ofFn (fun i => finTwoEquiv (c i))

private theorem arrival_canonical {k : ℕ} (i : Fin k) (c : Fin 2) :
    PhaseWords.arrival 1 (WordCount.canonical i, finTwoEquiv c) =
      (c.val : ℝ) + WordCount.canonical i := by
  fin_cases c <;> norm_num [PhaseWords.arrival, finTwoEquiv]

private theorem window_iff_word_hits (n k : ℕ) (c : Fin k → Fin 2) :
    window 2 1 n k (fun i => ((c i).val : ℝ) + WordCount.canonical i) ↔
      PhaseWords.hits n 0 (word c) = true := by
  classical
  let xs := List.ofFn (fun i => (WordCount.canonical i, finTwoEquiv (c i)))
  have hsorted : xs.Pairwise (fun a b => a.1 < b.1) := by
    dsimp only [xs]
    rw [List.pairwise_ofFn]
    intro i j hij
    have hval : (i.val : ℝ) < (j.val : ℝ) := by
      exact_mod_cast (show i.val < j.val from hij)
    simp only [WordCount.canonical, div_lt_div_iff_of_pos_right
      (show (0 : ℝ) < (k : ℝ) + 1 by positivity)]
    linarith
  have hbounds : ∀ a ∈ xs, 0 < a.1 ∧ a.1 ≤ 1 := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    have hi : (i.val : ℝ) < (k : ℝ) := by exact_mod_cast i.isLt
    change 0 < WordCount.canonical i ∧ WordCount.canonical i ≤ 1
    unfold WordCount.canonical
    constructor
    · positivity
    · rw [div_le_iff₀ (show (0 : ℝ) < (k : ℝ) + 1 by positivity)]
      linarith
  have hword : xs.map Prod.snd = word c := by
    simp [xs, word, List.map_ofFn, Function.comp_def]
  have hcount (t : ℝ) : PhaseWords.windowCount 1 t xs =
      (Finset.univ.filter (fun i : Fin k =>
        t < ((c i).val : ℝ) + WordCount.canonical i ∧
          ((c i).val : ℝ) + WordCount.canonical i ≤ t + 1)).card := by
    simp only [PhaseWords.windowCount, xs, List.ofFn_eq_map, List.filter_map, List.length_map]
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _),
      List.toFinset_filter, List.toFinset_finRange]
    simp [arrival_canonical]
  rw [← hword, ← PhaseWords.scan_iff_hits 1 (by norm_num) xs n hsorted hbounds]
  simp only [window, hcount]
  constructor
  · rintro ⟨t, ht, hT, hn⟩
    exact ⟨t, ⟨ht, by linarith⟩, hn⟩
  · rintro ⟨t, ⟨ht, hT⟩, hn⟩
    exact ⟨t, ht, by linarith, hn⟩

/-- Connect the canonical grid event to the kernel-checked phase-word enumeration. -/
theorem hitWords_card (n k : ℕ) : (WordCount.hitWords 2 1 n k WordCount.canonical).card =
    ((PhaseWords.words k).filter (PhaseWords.hits n 0)).length := by
  classical
  let words := (PhaseWords.words k).filter (PhaseWords.hits n 0)
  have hcard : (WordCount.hitWords 2 1 n k WordCount.canonical).card =
      words.toFinset.card := by
    apply Finset.card_nbij word
    · intro c hc
      have hh := (window_iff_word_hits n k c).mp
        (by simpa only [Nat.cast_ofNat, Nat.cast_one] using
          (WordCount.mem_hitWords 2 1 n k WordCount.canonical c).mp hc)
      change word c ∈ words.toFinset
      simp only [words, List.mem_toFinset, List.mem_filter, PhaseWords.mem_words]
      exact ⟨List.length_ofFn, hh⟩
    · intro c _ d _ h
      have h' : (fun i => finTwoEquiv (c i)) = (fun i => finTwoEquiv (d i)) :=
        List.ofFn_injective h
      exact funext (fun i => finTwoEquiv.injective (congrFun h' i))
    · intro w hw
      have hw' : w.length = k ∧ PhaseWords.hits n 0 w = true := by
        change w ∈ words.toFinset at hw
        simpa [words, PhaseWords.mem_words] using hw
      obtain ⟨j, f, rfl⟩ : ∃ (j : ℕ) (f : Fin j → Bool), List.ofFn f = w :=
        ⟨w.length, w.get, List.ofFn_get w⟩
      have hj : j = k := by simpa only [List.length_ofFn] using hw'.1
      subst j
      let c : Fin k → Fin 2 := fun i => finTwoEquiv.symm (f i)
      have hword : word c = List.ofFn f := by simp [word, c]
      refine ⟨c, ?_, hword⟩
      apply (WordCount.mem_hitWords 2 1 n k WordCount.canonical c).mpr
      simpa only [Nat.cast_ofNat, Nat.cast_one] using
        (window_iff_word_hits n k c).mpr (hword.symm ▸ hw'.2)
  rw [hcard, List.toFinset_card_of_nodup ((PhaseWords.nodup_words k).filter _)]

/-- The executable two-strip count can use a phase-word algorithm. -/
theorem good_eq_hits (n k : ℕ) :
    IntegerScan.good 2 1 n k = ((PhaseWords.words k).filter (PhaseWords.hits n 0)).length := by
  rw [← canonical_card, hitWords_card]

#print axioms good_eq_hits

end OMA.S_mo_360554.TwoStripWords

