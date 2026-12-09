import Mathlib

namespace PhaseWords

/-- A false label has arrival time p, a true label has time τ+p. -/
def arrival (τ : ℝ) (p : ℝ × Bool) : ℝ := if p.2 then τ + p.1 else p.1

theorem inside_iff (τ t : ℝ) (p : ℝ × Bool)
    (hp : 0 < p.1 ∧ p.1 ≤ τ) (ht : 0 ≤ t ∧ t ≤ τ) :
    (t < arrival τ p ∧ arrival τ p ≤ t + τ) ↔
      (if p.1 ≤ t then p.2 = true else p.2 = false) := by
  rcases p with ⟨p, b⟩
  change 0 < p ∧ p ≤ τ at hp
  have a : t < τ + p := by linarith [hp.1, ht.2]
  have c : p ≤ t + τ := by linarith [hp.2, ht.1]
  have e : τ + p ≤ t + τ ↔ p ≤ t := by constructor <;> intro h <;> linarith
  cases b <;> by_cases h : p ≤ t <;> simp [arrival, a, c, e, h, ← not_le]

noncomputable def windowCount (τ t : ℝ) (events : List (ℝ × Bool)) : ℕ :=
  (events.filter (fun p => decide (t < arrival τ p ∧ arrival τ p ≤ t + τ))).length

def level (past future : List Bool) : ℕ := past.count true + future.count false

theorem windowCount_at_split (τ t : ℝ) (past future : List (ℝ × Bool))
    (ht : 0 ≤ t ∧ t ≤ τ)
    (hp : ∀ p ∈ past, (0 < p.1 ∧ p.1 ≤ τ) ∧ p.1 ≤ t)
    (hf : ∀ p ∈ future, (0 < p.1 ∧ p.1 ≤ τ) ∧ t < p.1) :
    windowCount τ t (past ++ future) = level (past.map Prod.snd) (future.map Prod.snd) := by
  have count_side (xs : List (ℝ × Bool)) (b : Bool)
      (hs : ∀ p ∈ xs, (t < arrival τ p ∧ arrival τ p ≤ t + τ) ↔ p.2 = b) :
      windowCount τ t xs = (xs.map Prod.snd).count b := by
    induction xs with
    | nil => simp [windowCount]
    | cons x xs ih =>
      have hx := hs x (by simp)
      have hx' := ih (fun p hm => hs p (by simp [hm]))
      by_cases hb : x.2 = b
      · simp [windowCount, hx.mpr hb, hb] at hx' ⊢
        omega
      · simp [windowCount, mt hx.mp hb, hb] at hx' ⊢
        omega
  have left := count_side past true (fun p hm => by
    simpa [(hp p hm).2] using inside_iff τ t p (hp p hm).1 ht)
  have right := count_side future false (fun p hm => by
    simpa [not_le.mpr (hf p hm).2] using inside_iff τ t p (hf p hm).1 ht)
  simpa [level, windowCount] using congrArg₂ (· + ·) left right

theorem leaves (past future : List Bool) :
    level (past ++ [false]) future + 1 = level past (false :: future) := by
  simp [level, Nat.add_assoc]

theorem enters (past future : List Bool) :
    level (past ++ [true]) future = level past (true :: future) + 1 := by
  simp [level]
  omega

/-- At each step the remaining false labels still lie in the window. -/
def hits (n seen : ℕ) : List Bool → Bool
  | [] => seen == n
  | b :: ws => (seen + (b :: ws).count false == n) || hits n (seen + b.toNat) ws

theorem hits_iff_split (n seen : ℕ) (w : List Bool) :
    hits n seen w = true ↔ ∃ p s, w = p ++ s ∧ seen + level p s = n := by
  induction w generalizing seen with
  | nil => simp [hits, level]
  | cons b w ih =>
    simp only [hits, Bool.or_eq_true, beq_iff_eq, ih]
    constructor
    · rintro (h | ⟨p, s, h, hlevel⟩)
      · exact ⟨[], _, rfl, by simpa [level] using h⟩
      · refine ⟨b :: p, s, by simp [h], ?_⟩
        cases b <;> simp [level] at hlevel ⊢ <;> omega
    · rintro ⟨p, s, hw, hl⟩
      cases p with
      | nil =>
        simp only [List.nil_append] at hw
        subst s
        exact Or.inl (by simpa [level] using hl)
      | cons a p =>
        injection hw with ha htail
        subst a
        right
        refine ⟨p, s, htail, ?_⟩
        cases b <;> simp [level] at hl ⊢ <;> omega

private theorem split_at_time (t : ℝ) (xs : List (ℝ × Bool))
    (ordered : xs.Pairwise (fun a b => a.1 < b.1)) :
    ∃ p s, xs = p ++ s ∧ (∀ a ∈ p, a.1 ≤ t) ∧ (∀ a ∈ s, t < a.1) := by
  induction xs with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons a xs ih =>
    obtain ⟨ha, hs⟩ := List.pairwise_cons.mp ordered
    by_cases h : a.1 ≤ t
    · obtain ⟨p, s, rfl, hleft, hright⟩ := ih hs
      exact ⟨a :: p, s, rfl, by simpa [h] using hleft, hright⟩
    · refine ⟨[], a :: xs, rfl, by simp, ?_⟩
      simpa [lt_of_not_ge h] using fun z hz => (lt_of_not_ge h).trans (ha z hz)

/-- Distinct ordered phases in (0,τ] encode the full scan on a horizon of 2τ. -/
theorem scan_iff_hits (τ : ℝ) (hτ : 0 ≤ τ) (xs : List (ℝ × Bool)) (n : ℕ)
    (ordered : xs.Pairwise (fun a b => a.1 < b.1))
    (bounds : ∀ a ∈ xs, 0 < a.1 ∧ a.1 ≤ τ) :
    (∃ t, (0 ≤ t ∧ t ≤ τ) ∧ windowCount τ t xs = n) ↔
      hits n 0 (xs.map Prod.snd) = true := by
  rw [hits_iff_split]
  simp only [Nat.zero_add]
  constructor
  · rintro ⟨t, ht, hn⟩
    obtain ⟨p, s, rfl, hp, hs⟩ := split_at_time t xs ordered
    refine ⟨p.map Prod.snd, s.map Prod.snd, List.map_append, ?_⟩
    rw [← hn, windowCount_at_split τ t p s ht]
    · exact fun a h => ⟨bounds a (List.mem_append_left _ h), hp a h⟩
    · exact fun a h => ⟨bounds a (List.mem_append_right _ h), hs a h⟩
  · rintro ⟨p, s, hw, hn⟩
    obtain ⟨l, r, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hw
    let starts := insert 0 ((l.map Prod.fst).toFinset)
    have hz : (0 : ℝ) ∈ starts := Finset.mem_insert_self _ _
    let t := starts.max' ⟨0, hz⟩
    have hmem : t ∈ starts := Finset.max'_mem _ _
    have hcases : t = 0 ∨ ∃ a ∈ l, a.1 = t := by simpa [starts] using hmem
    have ht : 0 ≤ t ∧ t ≤ τ := by
      refine ⟨Finset.le_max' _ _ hz, ?_⟩
      rcases hcases with h | ⟨a, ha, h⟩
      · simpa [h] using hτ
      · exact h ▸ (bounds a (List.mem_append_left _ ha)).2
    refine ⟨t, ht, (windowCount_at_split τ t l r ht ?_ ?_).trans hn⟩
    · intro a ha
      refine ⟨bounds a (List.mem_append_left _ ha), Finset.le_max' _ _ ?_⟩
      exact Finset.mem_insert_of_mem (by simpa using List.mem_map_of_mem ha (f := Prod.fst))
    · intro b hb
      obtain ⟨hpositive, hbound⟩ := bounds b (List.mem_append_right _ hb)
      refine ⟨⟨hpositive, hbound⟩, ?_⟩
      rcases hcases with h | ⟨a, ha, h⟩
      · simpa [h] using hpositive
      · exact h ▸ (List.pairwise_append.mp ordered).2.2 a ha b hb

def words : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (words k).map (false :: ·) ++ (words k).map (true :: ·)

theorem mem_words (w : List Bool) (k : ℕ) : w ∈ words k ↔ w.length = k := by
  induction k generalizing w with
  | zero => simp [words]
  | succ k ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words, ih]

theorem nodup_words (k : ℕ) : (words k).Nodup := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words, List.nodup_append']
    refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
      ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    intro w hw hw'
    simp only [List.mem_map] at hw hw'
    obtain ⟨a, _, rfl⟩ := hw
    obtain ⟨b, _, h⟩ := hw'
    exact Bool.noConfusion (List.cons.inj h).1

theorem words_length (k : ℕ) : (words k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [words, ih, pow_succ, Nat.mul_two]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem hits_twelve : ((words 12).filter (hits 10 0)).length = 620 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem initial_twelve :
    ((words 12).filter (fun w => w.count false == 10)).length = 66 := by decide +kernel

theorem scan_fraction :
    (((words 12).filter (hits 10 0)).length : ℚ) / (words 12).length = 155/1024 := by
  rw [hits_twelve, words_length]
  norm_num

theorem initial_fraction :
    (((words 12).filter (fun w => w.count false == 10)).length : ℚ) /
      (words 12).length = 33/2048 := by
  rw [initial_twelve, words_length]
  norm_num

end PhaseWords

#print axioms PhaseWords.scan_iff_hits
#print axioms PhaseWords.scan_fraction
#print axioms PhaseWords.initial_fraction
