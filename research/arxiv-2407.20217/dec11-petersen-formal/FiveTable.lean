import Mathlib

namespace OMA.S_arxiv_2407_20217.FiveSites.Arithmetic

/-- Contributions of the 15 two-block, 25 three-block, and 10 four-block partitions.
The ten non-loop multiplicities are in lexicographic order, and l counts self-loops. -/
def two (w : ℕ → ℕ) (a b c d e f g h i j l : ℕ) : ℕ :=
  w (l+a+b+c+e+f+h) + w (l+d+e+f+h) + w (l+b+c+g+h) + w (l+a+d+g+h) +
  w (l+a+c+f+i) + w (l+b+d+f+i) + w (l+c+e+g+i) + w (l+a+b+d+e+g+i) +
  w (l+a+b+e+j) + w (l+c+d+e+j) + w (l+b+f+g+j) + w (l+a+c+d+f+g+j) +
  w (l+a+h+i+j) + w (l+b+c+d+h+i+j) + w (l+e+f+g+h+i+j)

def three (w : ℕ → ℕ) (a b c d e f g h i j l : ℕ) : ℕ :=
  w (l+a+b+e) + w (l+c+e) + w (l+d+e) + w (l+b+f) +
  w (l+a+c+f) + w (l+d+f) + w (l+b+g) + w (l+c+g) +
  w (l+a+d+g) + w (l+a+h) + w (l+b+c+h) + w (l+d+h) +
  w (l+e+f+h) + w (l+g+h) + w (l+a+i) + w (l+c+i) +
  w (l+b+d+i) + w (l+f+i) + w (l+e+g+i) + w (l+a+j) +
  w (l+b+j) + w (l+c+d+j) + w (l+e+j) + w (l+f+g+j) +
  w (l+h+i+j)

def four (w : ℕ → ℕ) (a b c d e f g h i j l : ℕ) : ℕ :=
  w (l+a) + w (l+b) + w (l+c) + w (l+d) +
  w (l+e) + w (l+f) + w (l+g) + w (l+h) +
  w (l+i) + w (l+j)

def weight (n : ℕ) := n.choose 4 + 256*n.choose 5 + 65536*n.choose 6

def lookup : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 1
  | 5 => 261
  | 6 => 67087
  | 7 => 464163
  | 8 => 1849414
  | 9 => 5537406
  | 10 => 13827282
  | _ => 0

theorem lookup_ok (n : ℕ) (hn : n ≤ 10) : lookup n = weight n := by
  interval_cases n <;> decide

def packed (w : ℕ → ℕ) (a b c d e f g h i j l : ℕ) :=
  (w 10+2*three w a b c d e f g h i j l+24*w l) -
    (two w a b c d e f g h i j l+6*four w a b c d e f g h i j l)

def outcome (a b c d e f g h i j l : ℕ) : Prop :=
  let z := packed lookup a b c d e f g h i j l
  z%256 ≤ 125 ∧ z/256%256 ≤ 222 ∧ z/65536 ≤ 205 ∧
   (125 ≤ z%256 → a=1 ∧ b=1 ∧ c=1 ∧ d=1 ∧ e=1 ∧ f=1 ∧ g=1 ∧ h=1 ∧ i=1 ∧ j=1 ∧ l=0)

private instance (a b c d e f g h i j l : ℕ) : Decidable (outcome a b c d e f g h i j l) := by
  unfold outcome
  infer_instance

def Row (a b c d : ℕ) : Prop :=
  ∀ e : Fin (11-a-b-c-d),
  ∀ f : Fin (11-a-b-c-d-e.val),
  ∀ g : Fin (11-a-b-c-d-e.val-f.val),
  ∀ h : Fin (11-a-b-c-d-e.val-f.val-g.val),
  ∀ i : Fin (11-a-b-c-d-e.val-f.val-g.val-h.val),
  ∀ j : Fin (11-a-b-c-d-e.val-f.val-g.val-h.val-i.val),
    outcome a b c d e f g h i j (10-a-b-c-d-e.val-f.val-g.val-h.val-i.val-j.val)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row0000 : Row 0 0 0 0 := by unfold Row; decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row0001 : Row 0 0 0 1 := by unfold Row; decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row0002 : Row 0 0 0 2 := by unfold Row; decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row0003 : Row 0 0 0 3 := by unfold Row; decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row0004 : Row 0 0 0 4 := by unfold Row; decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row0011 : Row 0 0 1 1 := by unfold Row; decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row0012 : Row 0 0 1 2 := by unfold Row; decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row0013 : Row 0 0 1 3 := by unfold Row; decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row0022 : Row 0 0 2 2 := by unfold Row; decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row0111 : Row 0 1 1 1 := by unfold Row; decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row0112 : Row 0 1 1 2 := by unfold Row; decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row1111 : Row 1 1 1 1 := by unfold Row; decide

end OMA.S_arxiv_2407_20217.FiveSites.Arithmetic
