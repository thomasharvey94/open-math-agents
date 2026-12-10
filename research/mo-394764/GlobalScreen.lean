import CorridorScreen

namespace CorridorScreen

/-- A homotopy of a wire fixes both endpoints. Every interior point of every
intermediate path avoids all pin centers. The parameter square is closed. -/
def SameClass (pins : Set Point) (γ δ : ℝ → Point) : Prop :=
  ∃ H : (ℝ × ℝ) → Point,
    ContinuousOn H ((Set.Icc (0:ℝ) 1) ×ˢ (Set.Icc (0:ℝ) 1)) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, H (0,t) = γ t ∧ H (1,t) = δ t) ∧
    (∀ s ∈ Set.Icc (0:ℝ) 1, H (s,0) = γ 0 ∧ H (s,1) = γ 1) ∧
    ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Ioo (0:ℝ) 1, H (s,t) ∉ pins

def CrossingEvents {W : Type*} (c : Chord) (γ : W → ℝ → Point) : Set (W × ℝ) :=
  {z | z.2 ∈ Set.Ioo (0:ℝ) 1 ∧ ∃ u ∈ Set.Icc (0:ℝ) 1, γ z.1 z.2 = along c u}

/-- Finite crossing totals possible when each wire varies in its own fixed-endpoint
homotopy class. Wire labels distinguish hits at the same location. -/
def possibleCounts {W : Type*} (pins : Set Point) (γ : W → ℝ → Point) (c : Chord) : Set ℕ :=
  {n | ∃ δ : W → ℝ → Point, (∀ w, SameClass pins (γ w) (δ w)) ∧
    (CrossingEvents c δ).Finite ∧ n = (CrossingEvents c δ).ncard}

noncomputable def minCrossings {W : Type*} (pins : Set Point) (γ : W → ℝ → Point) (c : Chord) : ℕ :=
  sInf (possibleCounts pins γ c)

structure Sketch (W P F : Type*) where
  pins : Set Point
  finitePins : pins.Finite
  path : W → ℝ → Point
  continuous : ∀ w, ContinuousOn (path w) (Set.Icc (0:ℝ) 1)
  terminals : ∀ w, path w 0 ∈ pins ∧ path w 1 ∈ pins
  avoids : ∀ w, ∀ t ∈ Set.Ioo (0:ℝ) 1, path w t ∉ pins
  disjointInteriors : Set.InjOn (fun z : W × ℝ => path z.1 z.2) {z | z.2 ∈ Set.Ioo (0:ℝ) 1}
  pieces : Finset P
  chord : P → Chord
  faces : Finset F
  triangle : F → Triangle
  face : P → F
  net : P → W
  /-- Global wire parameter of a local chord parameter. -/
  timeOf : P → ℝ → ℝ
  /-- Every point of each wire is represented by a straight piece in the sketch. -/
  follows : ∀ w, ∀ t ∈ Set.Ioo (0:ℝ) 1, ∃ i ∈ pieces, net i = w ∧
    ∃ s ∈ Set.Icc (0:ℝ) 1, timeOf i s = t ∧ path w t = along (chord i) s
  inFace : ∀ i ∈ pieces, face i ∈ faces ∧ Inside (chord i).a (triangle (face i)) ∧
    Inside (chord i).b (triangle (face i))

def Visible (pins : Set Point) (c : Chord) : Prop :=
  c.a ≠ c.b ∧ c.a ∈ pins ∧ c.b ∈ pins ∧ ∀ t ∈ Set.Ioo (0:ℝ) 1, along c t ∉ pins

noncomputable def gap (radius : Point → ℝ) (c : Chord) : ℝ :=
  Real.sqrt ((c.b.1-c.a.1)^2 + (c.b.2-c.a.2)^2) - radius c.a - radius c.b

noncomputable def triangleLoad {W P F : Type*} [DecidableEq F] (M : Sketch W P F) (c : Chord) : ℕ :=
  ∑ j ∈ strip c M.triangle M.faces, (M.pieces.filter (fun i => M.face i = j)).card

def ProperFor {W P F : Type*} (M : Sketch W P F) (c : Chord) : Prop :=
  ∀ i ∈ M.pieces, ¬ (side c (M.chord i).a = 0 ∧ side c (M.chord i).b = 0)

/-- A router may use the precomputed triangle loads or the individual chord signs. -/
def Screened {W P F : Type*} [DecidableEq F] (M : Sketch W P F) (width : ℝ)
    (radius : Point → ℝ) (c : Chord) : Prop :=
  ProperFor M c ∧ (width * (triangleLoad M c : ℝ) ≤ gap radius c ∨
    width * ((candidates c M.chord M.pieces).card : ℝ) ≤ gap radius c)

def Safe {W P F : Type*} (M : Sketch W P F) (width : ℝ) (radius : Point → ℝ) (c : Chord) : Prop :=
  (possibleCounts M.pins M.path c).Nonempty ∧ width * (minCrossings M.pins M.path c : ℝ) ≤ gap radius c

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

end CorridorScreen
