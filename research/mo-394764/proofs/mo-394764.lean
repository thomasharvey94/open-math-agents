import OMAStatements.S_mo_394764

-- Credit: @thomasharvey94
namespace OMA.S_mo_394764

theorem side_along (c s : Chord) (t : ℝ) :
    side c (along s t) = (1 - t) * side c s.a + t * side c s.b := by
  simp only [side, along]
  ring

theorem side_self (c : Chord) (t : ℝ) : side c (along c t) = 0 := by
  simp only [side, along]; ring

/-- The finite corridor, including its endpoints, is hit at wire-piece parameter `t`. -/
def Hit (c s : Chord) (t : ℝ) : Prop :=
  t ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ u ∈ Set.Icc (0 : ℝ) 1, along s t = along c u

private theorem convex_bounds {a b t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    min a b ≤ (1 - t) * a + t * b ∧ (1 - t) * a + t * b ≤ max a b := by
  have h₁ : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  constructor
  · calc
      min a b = (1 - t) * min a b + t * min a b := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) h₁)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) ht.1)
  · calc
      _ ≤ (1 - t) * max a b + t * max a b := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) h₁)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1)
      _ = _ := by ring

private theorem brackets_of_hit {c s : Chord} {t : ℝ} (h : Hit c s t) : Brackets c s := by
  obtain ⟨ht,u,_,e⟩ := h
  have v := congrArg (side c) e
  rw [side_self, side_along] at v
  simpa [Brackets, v] using convex_bounds (a := side c s.a) (b := side c s.b) ht

theorem hit_straddles_both {c s : Chord} {t : ℝ} (h : Hit c s t) :
    Brackets c s ∧ Brackets s c := by
  refine ⟨brackets_of_hit h, ?_⟩
  obtain ⟨ht,u,hu,e⟩ := h
  exact brackets_of_hit (t := u) ⟨hu,t,ht,e.symm⟩

def Opposite (a b : ℝ) : Prop := (a < 0 ∧ 0 < b) ∨ (b < 0 ∧ 0 < a)

private theorem ratio_inside {a b : ℝ} (h : Opposite a b) : a / (a - b) ∈ Set.Ioo (0:ℝ) 1 := by
  rcases h with h | h
  · have d : a - b < 0 := by linarith [h.1,h.2]
    exact ⟨div_pos_of_neg_of_neg h.1 d, (div_lt_iff_of_neg d).mpr (by linarith [h.2])⟩
  · have d : 0 < a - b := by linarith [h.1,h.2]
    exact ⟨div_pos h.2 d, (div_lt_iff₀ d).mpr (by linarith [h.1])⟩

/-- Two strict sign changes produce an actual crossing in the interiors of both
finite pieces, with their exact signed-determinant interpolation parameters. -/
theorem strict_straddles_cross {c s : Chord}
    (hs : Opposite (side c s.a) (side c s.b)) (hc : Opposite (side s c.a) (side s c.b)) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, ∃ u ∈ Set.Ioo (0:ℝ) 1, along s t = along c u := by
  refine ⟨_,ratio_inside hs,_,ratio_inside hc,?_⟩
  have swap : side s c.a - side s c.b = -(side c s.a - side c s.b) := by unfold side; ring
  have nonzero : side c s.a - side c s.b ≠ 0 := by
    rcases hs with h | h <;> linarith [h.1,h.2]
  rw [swap]
  apply Prod.ext
  all_goals
    simp only [along]
    field_simp [nonzero]
    unfold side
    ring

/-- A straight piece not supported on the cut line contributes at most one hit. -/
theorem parameter_unique {c s : Chord} {x y : ℝ}
    (hproper : ¬ (side c s.a = 0 ∧ side c s.b = 0)) (hx : Hit c s x) (hy : Hit c s y) :
    x = y := by
  obtain ⟨_,u,_,eu⟩ := hx
  obtain ⟨_,v,_,ev⟩ := hy
  have hu := congrArg (side c) eu
  have hv := congrArg (side c) ev
  rw [side_self, side_along] at hu hv
  have prod : (x-y) * (side c s.b - side c s.a) = 0 := by linear_combination hu - hv
  rcases mul_eq_zero.mp prod with h | h
  · exact sub_eq_zero.mp h
  · have eq := sub_eq_zero.mp h
    rw [eq] at hu
    have hz : side c s.a = 0 := by linear_combination hu
    exact (hproper ⟨hz, eq.trans hz⟩).elim

/-- Any finite collection of distinct (piece, parameter) hits is bounded by the
number of pieces retained by the two affine half-plane tests. This permits repeated
crossings by a single trace, and counts shared vertices conservatively. -/
theorem count_hits_le_candidates {ι : Type*} (c : Chord) (wire : ι → Chord) (pieces : Finset ι)
    (proper : ∀ i ∈ pieces, ¬ (side c (wire i).a = 0 ∧ side c (wire i).b = 0))
    (records : Finset (ι × ℝ))
    (valid : ∀ z ∈ records, z.1 ∈ pieces ∧ Hit c (wire z.1) z.2) :
    records.card ≤ (candidates c wire pieces).card := by
  classical
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro z hz
    exact Finset.mem_filter.mpr ⟨(valid z hz).1, hit_straddles_both (valid z hz).2⟩
  · rintro ⟨i,x⟩ hx ⟨j,y⟩ hy eq
    change i = j at eq
    subst j
    exact Prod.ext rfl (parameter_unique (proper i (valid _ hx).1) (valid _ hx).2 (valid _ hy).2)

theorem side_inside {c : Chord} {T : Triangle} {p : Point} (hp : Inside p T) :
    side c p ∈ Set.Icc (low c T) (high c T) := by
  obtain ⟨a,b,d,ha,hb,hd,hs,hx,hy⟩ := hp
  have he : side c p = a * side c T.a + b * side c T.b + d * side c T.d := by
    unfold side; rw [hx,hy]
    linear_combination (c.b.1*c.a.2-c.b.2*c.a.1)*hs
  rw [he]
  have hl₁ : low c T ≤ side c T.a := min_le_left ..
  have hl₂ : low c T ≤ side c T.b := (min_le_right ..).trans (min_le_left ..)
  have hl₃ : low c T ≤ side c T.d := (min_le_right ..).trans (min_le_right ..)
  have hh₁ : side c T.a ≤ high c T := le_max_left ..
  have hh₂ : side c T.b ≤ high c T := (le_max_left ..).trans (le_max_right ..)
  have hh₃ : side c T.d ≤ high c T := (le_max_right ..).trans (le_max_right ..)
  constructor
  · calc
      low c T = a*low c T + b*low c T + d*low c T := by linear_combination -(low c T)*hs
      _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hl₁ ha) (mul_le_mul_of_nonneg_left hl₂ hb))
        (mul_le_mul_of_nonneg_left hl₃ hd)
  · calc
      _ ≤ a*high c T + b*high c T + d*high c T := add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hh₁ ha) (mul_le_mul_of_nonneg_left hh₂ hb))
        (mul_le_mul_of_nonneg_left hh₃ hd)
      _ = high c T := by linear_combination (high c T)*hs

/-- A candidate corridor's complete drawing-crossing count is bounded using just
triangle occupancy and the signed ranges of the triangle vertices. No positions
of individual ports along the triangle edges are used in the bound. -/
theorem count_hits_le_triangle_load {ι τ : Type*} [DecidableEq τ]
    (c : Chord) (wire : ι → Chord) (pieces : Finset ι) (triangle : τ → Triangle) (faces : Finset τ)
    (owner : ι → τ) (incidence : ∀ i ∈ pieces, owner i ∈ faces ∧
      Inside (wire i).a (triangle (owner i)) ∧ Inside (wire i).b (triangle (owner i)))
    (proper : ∀ i ∈ pieces, ¬ (side c (wire i).a = 0 ∧ side c (wire i).b = 0))
    (records : Finset (ι × ℝ)) (valid : ∀ z ∈ records, z.1 ∈ pieces ∧ Hit c (wire z.1) z.2) :
    records.card ≤ ∑ j ∈ strip c triangle faces, (pieces.filter (fun i => owner i = j)).card := by
  classical
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  apply (count_hits_le_candidates c wire pieces proper records valid).trans
  apply Finset.card_le_card
  intro i hi
  have hi' := Finset.mem_filter.mp (show i ∈ pieces.filter (fun k => Brackets c (wire k) ∧ Brackets (wire k) c) from hi)
  obtain ⟨hf, hap, hbp⟩ := incidence i hi'.1
  have ha := side_inside (c:=c) hap
  have hb := side_inside (c:=c) hbp
  exact Finset.mem_filter.mpr ⟨hi'.1, Finset.mem_filter.mpr ⟨hf,
    (le_min ha.1 hb.1).trans hi'.2.1.1, hi'.2.1.2.trans (max_le ha.2 hb.2)⟩⟩

private theorem self_class {W P F : Type*} (M : Sketch W P F) (w : W) :
    SameClass M.pins (M.path w) (M.path w) := by
  refine ⟨fun st => M.path w st.2, (M.continuous w).comp continuous_snd.continuousOn ?_, ?_, ?_, ?_⟩
  · intro x hx; exact hx.2
  · intro t ht; exact ⟨rfl,rfl⟩
  · intro s hs; exact ⟨rfl,rfl⟩
  · intro s hs t ht; exact M.avoids w t ht

theorem minimum_le_chord_bound {W P F : Type*} (M : Sketch W P F) (c : Chord) (proper : ProperFor M c) :
    (possibleCounts M.pins M.path c).Nonempty ∧ minCrossings M.pins M.path c ≤ (candidates c M.chord M.pieces).card := by
  classical
  let chosen : P → ℝ := fun i => if h : ∃ s, Hit c (M.chord i) s then h.choose else 0
  let encode : P → W × ℝ := fun i => (M.net i, M.timeOf i (chosen i))
  let A := candidates c M.chord M.pieces
  have record : CrossingEvents c M.path ⊆ (↑(A.image encode) : Set (W × ℝ)) := by
    rintro ⟨w,t⟩ ⟨ht,u,hu,hit⟩
    obtain ⟨i,hi,hw,s,hs,htime,hpoint⟩ := M.follows w t ht
    have hs' : Hit c (M.chord i) s := ⟨hs,u,hu,hpoint.symm.trans hit⟩
    have ex : ∃ z, Hit c (M.chord i) z := ⟨s,hs'⟩
    have hc : chosen i = s := by
      dsimp only [chosen]
      rw [dif_pos ex]
      exact parameter_unique (proper i hi) ex.choose_spec hs'
    apply Finset.mem_image.mpr
    refine ⟨i,Finset.mem_filter.mpr ⟨hi,hit_straddles_both hs'⟩, ?_⟩
    exact Prod.ext hw (by simpa [encode,hc] using htime)
  have finite := (A.image encode).finite_toSet.subset record
  have member : (CrossingEvents c M.path).ncard ∈ possibleCounts M.pins M.path c := ⟨M.path,self_class M,finite,rfl⟩
  refine ⟨⟨_,member⟩,?_⟩
  calc
    minCrossings M.pins M.path c ≤ (CrossingEvents c M.path).ncard := Nat.sInf_le member
    _ ≤ (↑(A.image encode) : Set (W × ℝ)).ncard := Set.ncard_le_ncard record (A.image encode).finite_toSet
    _ = (A.image encode).card := Set.ncard_coe_finset _
    _ ≤ A.card := Finset.card_image_le

theorem chord_bound_le_triangle_bound {W P F : Type*} [DecidableEq F] (M : Sketch W P F) (c : Chord) :
    (candidates c M.chord M.pieces).card ≤ triangleLoad M c := by
  classical
  unfold triangleLoad
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  apply Finset.card_le_card
  intro i hi
  have hi' := Finset.mem_filter.mp (show i ∈ M.pieces.filter (fun k => Brackets c (M.chord k) ∧ Brackets (M.chord k) c) from hi)
  obtain ⟨hf,hap,hbp⟩ := M.inFace i hi'.1
  have ha := side_inside (c:=c) hap
  have hb := side_inside (c:=c) hbp
  exact Finset.mem_filter.mpr ⟨hi'.1,Finset.mem_filter.mpr ⟨hf,
    (le_min ha.1 hb.1).trans hi'.2.1.1, hi'.2.1.2.trans (max_le ha.2 hb.2)⟩⟩

theorem screening_equivalence {W P F : Type*} [DecidableEq F] (M : Sketch W P F) {width : ℝ} (hw : 0 ≤ width)
    (radius : Point → ℝ) :
    (∀ c, Visible M.pins c → Safe M width radius c) ↔
    (∀ c, Visible M.pins c → ¬ Screened M width radius c → Safe M width radius c) := by
  constructor
  · intro h c hv _; exact h c hv
  · intro h c hv
    by_cases hs : Screened M width radius c
    · obtain ⟨hex,bound⟩ := minimum_le_chord_bound M c hs.1
      refine ⟨hex,?_⟩
      rcases hs.2 with ht | hc
      · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (bound.trans (chord_bound_le_triangle_bound M c))) hw).trans ht
      · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr bound) hw).trans hc
    · exact h c hv hs

end OMA.S_mo_394764

open OMA.S_mo_394764 in
theorem OMA.solution : type_of% @OMA.S_mo_394764.main := by
  intro W P F hF M width hw radius
  refine ⟨?_,screening_equivalence M hw.le radius⟩
  intro c hp
  obtain ⟨hfinite,hbound⟩ := minimum_le_chord_bound M c hp
  exact ⟨hfinite,le_min hbound (hbound.trans (chord_bound_le_triangle_bound M c))⟩
