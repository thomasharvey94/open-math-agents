import Mathlib

/-!
# Certified corridor-constraint pruning for single-layer PCB routing

Source: https://mathoverflow.net/questions/394764 (Patrick Li, including router.pdf).
Credit: @thomasharvey94

The source asks for a conservative test that removes redundant capacity constraints
for thick traces in a topological router. For arbitrary finite pin sets and polygonal
sketches, the theorem justifies two computable upper bounds on homotopy-minimal cut
load and proves the remaining visible-corridor constraints suffice to check the
entire family. Li's gap rule subtracts endpoint pad radii from pin-center distance.
Gao et al. (1988), Theorem 1, give the separate physical realizability equivalence for
equal pin diameter and trace width; that classical equivalence is outside this formalization.
-/

namespace OMA.S_mo_394764

abbrev Point := ℝ × ℝ

structure Chord where
  a : Point
  b : Point

def along (s : Chord) (t : ℝ) : Point :=
  ((1 - t) * s.a.1 + t * s.b.1, (1 - t) * s.a.2 + t * s.b.2)

/-- The signed determinant against the oriented line of the candidate corridor. -/
def side (c : Chord) (p : Point) : ℝ :=
  (c.b.1 - c.a.1) * (p.2 - c.a.2) - (c.b.2 - c.a.2) * (p.1 - c.a.1)

def Brackets (c s : Chord) : Prop :=
  min (side c s.a) (side c s.b) ≤ 0 ∧ 0 ≤ max (side c s.a) (side c s.b)

noncomputable def candidates {ι : Type*} (c : Chord) (wire : ι → Chord) (pieces : Finset ι) : Finset ι := by
  classical exact pieces.filter fun i => Brackets c (wire i) ∧ Brackets (wire i) c

structure Triangle where
  a : Point
  b : Point
  d : Point

/-- Closed barycentric triangle, allowing ports on edges or vertices. -/
def Inside (p : Point) (T : Triangle) : Prop :=
  ∃ a b d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ d ∧ a+b+d=1 ∧
    p.1=a*T.a.1+b*T.b.1+d*T.d.1 ∧ p.2=a*T.a.2+b*T.b.2+d*T.d.2

def low (c : Chord) (T : Triangle) : ℝ := min (side c T.a) (min (side c T.b) (side c T.d))
def high (c : Chord) (T : Triangle) : ℝ := max (side c T.a) (max (side c T.b) (side c T.d))

noncomputable def strip {τ : Type*} (c : Chord) (triangle : τ → Triangle) (faces : Finset τ) : Finset τ := by
  classical exact faces.filter (fun j => low c (triangle j) ≤ 0 ∧ 0 ≤ high c (triangle j))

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

/-- Quantitative homotopy-density bound and lossless removal of certified visible
cuts. Both screening bounds only require the given finite triangulated sketch. -/
theorem main : ∀ {W P F : Type} [DecidableEq F] (M : Sketch W P F) (width : ℝ), 0 < width →
    ∀ radius : Point → ℝ,
    (∀ c, ProperFor M c → (possibleCounts M.pins M.path c).Nonempty ∧
      minCrossings M.pins M.path c ≤ min (candidates c M.chord M.pieces).card (triangleLoad M c)) ∧
    ((∀ c, Visible M.pins c → Safe M width radius c) ↔
     (∀ c, Visible M.pins c → ¬ Screened M width radius c → Safe M width radius c)) := by
  sorry

end OMA.S_mo_394764
