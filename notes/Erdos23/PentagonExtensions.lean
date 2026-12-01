import Mathlib

/-! Twenty edge-disjoint pentagons survive all six matching deletions. -/
namespace TwentyThreePacking
open Finset SimpleGraph

def part (v : Fin 23) : ℕ :=
  if v.val<4 then 0 else if v.val<9 then 1 else if v.val<13 then 2 else if v.val<18 then 3 else 4

def wire (m : Fin 6) (x y : Fin 23) : Bool :=
  let a := part x
  let b := part y
  let missing (u v : Fin 23) := decide (13 ≤ u.val ∧ u.val < 13 + m.val ∧ v.val = u.val+5)
  decide ((a+1)%5=b ∨ (b+1)%5=a) && !(missing x y || missing y x)

theorem symmetric : ∀ m x y, wire m x y=wire m y x := by decide +kernel
theorem diag : ∀ m x,wire m x x=false := by decide +kernel
def graph (m : Fin 6) : SimpleGraph (Fin 23) where
  Adj x y := wire m x y=true
  symm := ⟨fun x y h => by rwa [←symmetric m x y]⟩
  loopless := ⟨fun x h => by simpa [diag] using h⟩
instance (m) : DecidableRel (graph m).Adj := fun _ _ => inferInstanceAs (Decidable (_=true))

theorem triangleFree (m : Fin 6) : (graph m).CliqueFree 3 := by
  have noTriangle : ∀ m x y z, wire m x y=true → wire m x z=true → wire m y z=false := by decide +kernel
  intro s bad
  obtain ⟨x,y,z,xy,xz,yz,_⟩ := is3Clique_iff.mp bad
  exact Bool.noConfusion ((noTriangle m x y z xy xz).symm.trans yz)

def vertex (q : Fin 20) : Fin 5 → Fin 23 :=
  let i := q.val/5
  let j := q.val%5
  ![⟨i,by dsimp [i];omega⟩,⟨4+j,by dsimp [j];omega⟩,⟨9+i,by dsimp [i];omega⟩,
    ⟨13+j,by dsimp [j];omega⟩,⟨18+(i+j+1)%5,by omega⟩]

def edge (p : Fin 20 × Fin 5) : Fin 23 × Fin 23 :=
  let a := vertex p.1 p.2
  let b := vertex p.1 (p.2+1)
  if p.2.val=4 then (b,a) else (a,b)

theorem distinct : Function.Injective edge := by decide +kernel
theorem onEdge : ∀ m p,(edge p).1 < (edge p).2 ∧ wire m (edge p).1 (edge p).2=true := by decide +kernel
theorem oddCycle : ∀ d : Fin 5 → Bool,∃ i,d i=d (i+1) := by decide +kernel

def loss (m : Fin 6) (c : Fin 23 → Bool) (p : Fin 23 × Fin 23) : ℕ :=
  if p.1<p.2 ∧ (graph m).Adj p.1 p.2 ∧ c p.1=c p.2 then 1 else 0

set_option maxHeartbeats 1000000 in
theorem atLeast (m : Fin 6) (c : Fin 23 → Bool) :
    20 ≤ ∑ i,∑ j,loss m c (i,j) := by
  classical
  have per (q : Fin 20) : 1 ≤ ∑ t, loss m c (edge (q,t)) := by
    obtain ⟨t,ht⟩ := oddCycle (c ∘ vertex q)
    change c (vertex q t)=c (vertex q (t+1)) at ht
    have paint : c (edge (q,t)).1=c (edge (q,t)).2 := by
      by_cases last : t.val=4
      · simpa only [edge,if_pos last] using ht.symm
      · simpa only [edge,if_neg last] using ht
    have h := onEdge m (q,t)
    have one : loss m c (edge (q,t))=1 := if_pos ⟨h.1,h.2,paint⟩
    rw [←one]
    exact single_le_sum (f:=fun z : Fin 5 => loss m c (edge (q,z))) (fun _ _ => Nat.zero_le _) (mem_univ t)
  calc
    20 = ∑ _ : Fin 20, (1 : ℕ) := by simp
    _ ≤ ∑ q,∑ t,loss m c (edge (q,t)) := sum_le_sum fun q _ => per q
    _ = ∑ p : Fin 20 × Fin 5,loss m c (edge p) := (Fintype.sum_prod_type (fun p => loss m c (edge p))).symm
    _ = ∑ p ∈ univ.image edge,loss m c p := (sum_image (fun _ _ _ _ h => distinct h)).symm
    _ ≤ ∑ p : Fin 23 × Fin 23,loss m c p := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := Fintype.sum_prod_type _

def paint (x : Fin 23) : Bool := decide (part x=2 ∨ part x=4)
theorem sharp : ∀ m : Fin 6,(∑ i,∑ j,loss m paint (i,j))=20 := by decide +kernel
theorem edgeCounts : ∀ m : Fin 6,(∑ x : Fin 23,∑ y : Fin 23,if x<y ∧ (graph m).Adj x y then (1:ℕ) else 0)=105-m.val := by decide +kernel
end TwentyThreePacking
#print axioms TwentyThreePacking.atLeast
#print axioms TwentyThreePacking.sharp
#print axioms TwentyThreePacking.triangleFree
#print axioms TwentyThreePacking.edgeCounts

/-! Every triangle-free one-vertex extension of a McKay 23-vertex extremal
graph has a cut leaving exactly twenty edges. -/
namespace ExtremalExtension
open Finset TwentyThreePacking

abbrev V := Fin 23
abbrev C := Fin 5

def cell (v : V) : C := Fin.ofNat 5 (part v)
def near (i j : C) : Bool := decide (i+1=j ∨ j+1=i)
def ordinary (i : C) : Finset V := univ.filter fun x => near (cell x) i
def exceptional (j : C) : Finset V := univ.filter fun x =>
  cell x = 1 ∨ x.val = 13+j.val ∨ x.val = 18+j.val
def Independent (m : Fin 6) (s : Finset V) := ∀ x ∈ s, ∀ y ∈ s, wire m x y = false

set_option maxHeartbeats 0 in
theorem cover (m : Fin 6) (s : Finset V) (hs : Independent m s) :
    (∃ i, s ⊆ ordinary i) ∨ (∃ j : C, j.val < m.val ∧ s ⊆ exceptional j) := by
  classical
  by_cases pair : ∃ x ∈ s, ∃ y ∈ s, near (cell x) (cell y) = true
  · obtain ⟨x,hx,y,hy,adj⟩ := pair
    have exceptions : ∀ (m : Fin 6) (x y : V), near (cell x) (cell y) = true →
        wire m x y = false → ∃ j : C, j.val < m.val ∧
          ∀ z : V, wire m x z = false → wire m y z = false → z ∈ exceptional j := by
      decide +kernel
    obtain ⟨j,jm,hj⟩ := exceptions m x y adj (hs x hx y hy)
    exact Or.inr ⟨j,jm,fun z hz => hj z (hs x hx z hz) (hs y hy z hz)⟩
  · let t := s.image cell
    have parts : ∀ a ∈ t, ∀ b ∈ t, near a b = false := by
      intro a ha b hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      cases h : near (cell x) (cell y)
      · rfl
      · exact False.elim (pair ⟨x,hx,y,hy,h⟩)
    have pentagon : ∀ t : Finset C, (∀ a ∈ t, ∀ b ∈ t, near a b = false) →
        ∃ i : C, ∀ a ∈ t, near a i = true := by decide +kernel
    obtain ⟨i,hi⟩ := pentagon t parts
    exact Or.inl ⟨i,fun x hx => mem_filter.mpr ⟨mem_univ _,hi _ (mem_image_of_mem _ hx)⟩⟩

def interface (i : C) (v : V) : Bool :=
  decide ((((cell v).val + 9 - i.val) % 5) % 2 = 1)
def flipped (j : C) (v : V) : Bool :=
  if v.val = 13 + j.val then !(interface 2 v) else interface 2 v
def coreCost (m : Fin 6) (c : V → Bool) := ∑ x, ∑ y, loss m c (x,y)
def incidentCost (s : Finset V) (c : V → Bool) (b : Bool) :=
  (s.filter (fun v => c v = b)).card

set_option maxHeartbeats 0 in
theorem ordinaryCut : ∀ (m : Fin 6) (i : C), ∃ j : C, ∃ b : Bool,
    coreCost m (interface j) = 20 ∧ ∀ x ∈ ordinary i, interface j x ≠ b := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem exceptionalCut : ∀ (m : Fin 6) (j : C), j.val < m.val →
    coreCost m (flipped j) = 20 ∧ ∀ x ∈ exceptional j, flipped j x ≠ false := by
  decide +kernel

theorem free (m : Fin 6) (s : Finset V) (hs : Independent m s) :
    ∃ c : V → Bool, ∃ b : Bool, coreCost m c = 20 ∧ ∀ x ∈ s, c x ≠ b := by
  rcases cover m s hs with ⟨i,h⟩ | ⟨j,hj,h⟩
  · obtain ⟨a,b,cost,mono⟩ := ordinaryCut m i
    exact ⟨_,b,cost,fun x hx => mono x (h hx)⟩
  · obtain ⟨cost,mono⟩ := exceptionalCut m j hj
    exact ⟨_,false,cost,fun x hx => mono x (h hx)⟩

theorem exactOne (m : Fin 6) (s : Finset V) (hs : Independent m s) :
    (∀ c b, 20 ≤ coreCost m c + incidentCost s c b) ∧
      ∃ c b, coreCost m c + incidentCost s c b = 20 := by
  refine ⟨fun c _ => (atLeast m c).trans (Nat.le_add_right _ _),?_⟩
  obtain ⟨c,b,h,f⟩ := free m s hs
  have empty : s.filter (fun x => c x = b) = ∅ := by
    ext x
    simp only [mem_filter,notMem_empty,iff_false,not_and]
    exact f x
  exact ⟨c,b,by simp [incidentCost,empty,h]⟩
end ExtremalExtension
#print axioms ExtremalExtension.exactOne

namespace ExtremalExtension
open Finset TwentyThreePacking

def between (e b d : Bool) : ℕ := if e && (b == d) then 1 else 0
def twoCost (m : Fin 6) (s t : Finset V) (e : Bool) (c : V → Bool) (b d : Bool) :=
  coreCost m c + incidentCost s c b + incidentCost t c d + between e b d
def compatible (s t : Finset V) (e : Bool) := e = true → Disjoint s t
def balanced (m : Fin 6) (s t : Finset V) (e : Bool) :=
  m = 0 ∧ e = false ∧ ((s = ordinary 0 ∧ t = ordinary 2) ∨ (s = ordinary 2 ∧ t = ordinary 0))

private theorem partition (s : Finset V) (c : V → Bool) :
    incidentCost s c true + incidentCost s c false = s.card := by
  simpa [incidentCost] using (card_filter_add_card_filter_not (s:=s) (fun v => c v = true))

theorem cheap (m : Fin 6) (s t : Finset V) (e : Bool) (hs : Independent m s)
    (ht : t.card + e.toNat ≤ 9) : ∃ c b d, twoCost m s t e c b d ≤ 24 := by
  obtain ⟨c,b,h,f⟩ := free m s hs
  have empty : s.filter (fun x => c x = b) = ∅ := by
    ext x
    simp only [mem_filter,notMem_empty,iff_false,not_and]
    exact f x
  have z : incidentCost s c b = 0 := by simp [incidentCost,empty]
  have split := partition t c
  have bd : between e b true + between e b false = e.toNat := by cases e <;> cases b <;> decide
  by_cases test : incidentCost t c true + between e b true ≤ 4
  · exact ⟨c,b,true,by simp only [twoCost,h,z]; omega⟩
  · exact ⟨c,b,false,by simp only [twoCost,h,z]; omega⟩

theorem smallFirst (m : Fin 6) (s t : Finset V) (e : Bool) (ht : Independent m t)
    (hs : s.card + e.toNat ≤ 9) : ∃ c b d, twoCost m s t e c b d ≤ 24 := by
  obtain ⟨c,d,b,h⟩ := cheap m t s e ht hs
  have equiv : between e b d = between e d b := by cases e <;> cases b <;> cases d <;> rfl
  exact ⟨c,b,d,by unfold twoCost at *; rw [equiv]; omega⟩

theorem highKind (m : Fin 6) (s : Finset V) (ind : Independent m s) (h : 9 ≤ s.card) :
    ∃ i : C, s ⊆ ordinary i := by
  rcases cover m s ind with good | ⟨j,_,bad⟩
  · exact good
  · have size : ∀ j : C, (exceptional j).card = 7 := by decide +kernel
    have := card_le_card bad
    rw [size] at this
    omega

theorem typesCompatible (s t : Finset V) (i j : C) (si : s ⊆ ordinary i)
    (tj : t ⊆ ordinary j) (hs : 9 ≤ s.card) (ht : 9 ≤ t.card) (hd : Disjoint s t) :
    near i j = true := by
  have cap : ∀ i j : C, near i j = false → (ordinary i ∪ ordinary j).card ≤ 15 := by
    decide +kernel
  cases h : near i j
  · have upper := (card_le_card (union_subset_union si tj)).trans (cap i j h)
    rw [card_union_of_disjoint hd] at upper
    omega
  · rfl

def tag (q i : C) : Bool := decide (((i.val + 9 - q.val) % 5) % 2 = 1)
def baseValue (m : Fin 6) (q : C) : ℕ := if q = 3 then 25-m.val else 20
set_option maxHeartbeats 0 in
theorem baseValue_eq : ∀ m q, coreCost m (interface q) = baseValue m q := by decide +kernel
def score (m : Fin 6) (s t : Finset V) (e : Bool) (i j q : C) : ℕ :=
  baseValue m q + incidentCost s (interface q) (tag q i) +
    incidentCost t (interface q) (tag q j) + between e (tag q i) (tag q j)

theorem score_mono (m : Fin 6) {s t s' t' : Finset V} (ss : s ⊆ s') (tt : t ⊆ t')
    (e : Bool) (i j q : C) :
    twoCost m s t e (interface q) (tag q i) (tag q j) ≤ score m s' t' e i j q := by
  have h₁ := card_le_card (filter_subset_filter (p:=fun x => interface q x = tag q i) ss)
  have h₂ := card_le_card (filter_subset_filter (p:=fun x => interface q x = tag q j) tt)
  simp only [twoCost,score,incidentCost,baseValue_eq]
  omega

set_option maxHeartbeats 0 in
theorem hostTables : ∀ (m : Fin 6) (i j : C) (e : Bool), (e = true → near i j = true) →
    (∃ q : C, score m (ordinary i) (ordinary j) e i j q ≤ 24) ∨
      (m = 0 ∧ e = false ∧ ((i=0 ∧ j=2) ∨ (i=2 ∧ j=0))) := by decide +kernel

set_option maxHeartbeats 0 in
theorem omitted : ∀ (i j : C), ((i=0 ∧ j=2) ∨ (i=2 ∧ j=0)) →
    (∀ x ∈ ordinary i, ∃ q : C, score 0 ((ordinary i).erase x) (ordinary j) false i j q ≤ 24) ∧
    (∀ y ∈ ordinary j, ∃ q : C, score 0 (ordinary i) ((ordinary j).erase y) false i j q ≤ 24) := by
  decide +kernel

theorem strictOrBalanced (m : Fin 6) (s t : Finset V) (e : Bool)
    (hs : Independent m s) (ht : Independent m t) (valid : compatible s t e) :
    (∃ c b d, twoCost m s t e c b d ≤ 24) ∨ balanced m s t e := by
  by_cases ls : s.card + e.toNat ≤ 9
  · exact Or.inl (smallFirst m s t e ht ls)
  by_cases lt : t.card + e.toNat ≤ 9
  · exact Or.inl (cheap m s t e hs lt)
  have eb : e.toNat ≤ 1 := by cases e <;> decide
  have sn : 9 ≤ s.card := by omega
  have tn : 9 ≤ t.card := by omega
  obtain ⟨i,si⟩ := highKind m s hs sn
  obtain ⟨j,tj⟩ := highKind m t ht tn
  rcases hostTables m i j e (fun he => typesCompatible s t i j si tj sn tn (valid he)) with ⟨q,hq⟩ | ⟨rfl,rfl,types⟩
  · exact Or.inl ⟨_,_,_,(score_mono m si tj e i j q).trans hq⟩
  · by_cases es : ordinary i ⊆ s
    · by_cases et : ordinary j ⊆ t
      · rw [Subset.antisymm si es,Subset.antisymm tj et]
        exact Or.inr ⟨rfl,rfl,types.elim (fun ⟨a,b⟩ => Or.inl ⟨a ▸ rfl,b ▸ rfl⟩)
          (fun ⟨a,b⟩ => Or.inr ⟨a ▸ rfl,b ▸ rfl⟩)⟩
      · obtain ⟨y,hy,nyt⟩ := not_subset.mp et
        obtain ⟨q,hq⟩ := (omitted i j types).2 y hy
        exact Or.inl ⟨_,_,_,(score_mono 0 si (subset_erase.mpr ⟨tj,nyt⟩) false i j q).trans hq⟩
    · obtain ⟨x,hx,nxs⟩ := not_subset.mp es
      obtain ⟨q,hq⟩ := (omitted i j types).1 x hx
      exact Or.inl ⟨_,_,_,(score_mono 0 (subset_erase.mpr ⟨si,nxs⟩) tj false i j q).trans hq⟩
end ExtremalExtension
#print axioms ExtremalExtension.strictOrBalanced

namespace ExtremalExtension
open Finset TwentyThreePacking
namespace BalancedPacking

abbrev Node := V ⊕ Bool
abbrev Slot := (V × V) ⊕ (Bool × V)
def step (q : Fin 25) : C → Node :=
  let i := q.val / 5
  let j := q.val % 5
  ![if i=4 then .inr false else .inl ⟨i,by dsimp [i]; omega⟩,
    .inl ⟨4+j,by omega⟩,
    if i=4 then .inr true else .inl ⟨9+i,by dsimp [i]; omega⟩,
    .inl ⟨13+j,by omega⟩, .inl ⟨18+(i+j)%5,by omega⟩]

def slot : Node → Node → Slot
  | .inl x, .inl y => .inl (min x y,max x y)
  | .inl x, .inr b | .inr b, .inl x => .inr (b,x)
  | .inr _, .inr _ => .inl (0,0)
def edgeSlot (p : Fin 25 × C) := slot (step p.1 p.2) (step p.1 (p.2+1))
def ends : Slot → Node × Node
  | .inl (x,y) => (.inl x,.inl y)
  | .inr (b,x) => (.inr b,.inl x)
def nb (a : Bool) := ordinary (if a then 2 else 0)
def active : Slot → Bool
  | .inl (x,y) => decide (x<y) && wire 0 x y
  | .inr (a,x) => decide (x ∈ nb a)
def charge (f : Node → Bool) (k : Slot) : ℕ :=
  if active k = true ∧ f (ends k).1 = f (ends k).2 then 1 else 0

set_option maxHeartbeats 0 in
theorem slots : Function.Injective edgeSlot ∧
    ∀ p : Fin 25 × C, active (edgeSlot p) = true ∧
      (ends (edgeSlot p) = (step p.1 p.2,step p.1 (p.2+1)) ∨
       ends (edgeSlot p) = (step p.1 (p.2+1),step p.1 p.2)) := by decide +kernel

attribute [local irreducible] step edgeSlot active ends in
set_option maxHeartbeats 900000 in
theorem packed (f : Node → Bool) : 25 ≤ ∑ k : Slot,charge f k := by
  classical
  have per (q : Fin 25) : 1 ≤ ∑ t,charge f (edgeSlot (q,t)) := by
    obtain ⟨t,ht⟩ := oddCycle (f ∘ step q)
    change f (step q t) = f (step q (t+1)) at ht
    obtain ⟨yes,orient⟩ := slots.2 (q,t)
    have color : f (ends (edgeSlot (q,t))).1 = f (ends (edgeSlot (q,t))).2 := by
      rcases orient with h|h
      · rw [h]; exact ht
      · rw [h]; exact ht.symm
    have one : charge f (edgeSlot (q,t)) = 1 := if_pos ⟨yes,color⟩
    rw [←one]
    exact single_le_sum (f:=fun z : C => charge f (edgeSlot (q,z))) (fun _ _ => Nat.zero_le _) (mem_univ t)
  calc
    25 = ∑ _ : Fin 25, (1 : ℕ) := by simp
    _ ≤ ∑ q,∑ t,charge f (edgeSlot (q,t)) := sum_le_sum fun q _ => per q
    _ = ∑ p : Fin 25 × C,charge f (edgeSlot p) := (Fintype.sum_prod_type (fun p => charge f (edgeSlot p))).symm
    _ = ∑ k ∈ univ.image edgeSlot,charge f k := (sum_image (fun _ _ _ _ h => slots.1 h)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

def paintAll (c : V → Bool) (b d : Bool) : Node → Bool
  | .inl x => c x
  | .inr a => if a then d else b

theorem coreCharge (c : V → Bool) (b d : Bool) (x y : V) :
    charge (paintAll c b d) (.inl (x,y)) = loss 0 c (x,y) := by
  simp [charge,active,ends,paintAll,loss,graph,and_assoc]; rfl

theorem boundaryCharge (c : V → Bool) (b d a : Bool) :
      (∑ x : V, charge (paintAll c b d) (.inr (a,x))) =
      incidentCost (nb a) c (if a then d else b) := by
  change (∑ x : V, if decide (x ∈ nb a) = true ∧ (if a then d else b) = c x then 1 else 0) = _
  simp only [decide_eq_true_eq,incidentCost]
  rw [Finset.sum_boole]
  apply congrArg Finset.card
  ext x
  simp [and_comm,eq_comm]

attribute [local irreducible] coreCost ordinary cell wire loss charge incidentCost in
theorem amount (c : V → Bool) (b d : Bool) :
    (∑ k : Slot, charge (paintAll c b d) k) = twoCost 0 (ordinary 0) (ordinary 2) false c b d := by
  rw [Fintype.sum_sum_type]
  have hcore : (∑ p : V × V, charge (paintAll c b d) (.inl p)) = coreCost 0 c := by
    rw [Fintype.sum_prod_type]
    simp only [coreCharge,coreCost]
  have hbd : (∑ p : Bool × V, charge (paintAll c b d) (.inr p)) =
      incidentCost (ordinary 2) c d + incidentCost (ordinary 0) c b := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [boundaryCharge]
    rfl
  rw [hcore,hbd]
  simp only [twoCost,between,Bool.false_and,Bool.false_eq_true,if_false,Nat.add_zero]
  omega

theorem exactCost (c : V → Bool) (b d : Bool) : 25 ≤ twoCost 0 (ordinary 0) (ordinary 2) false c b d := by
  rw [←amount]
  exact packed _

theorem attained : ∃ b d, twoCost 0 (ordinary 0) (ordinary 2) false (interface 0) b d = 25 := by decide +kernel
end BalancedPacking

theorem exactTwo (m : Fin 6) (s t : Finset V) (e : Bool)
    (hs : Independent m s) (ht : Independent m t) (valid : compatible s t e) :
    (∃ c b d, twoCost m s t e c b d ≤ 24) ∨
      (balanced m s t e ∧ (∀ c b d, 25 ≤ twoCost m s t e c b d) ∧
        ∃ c b d, twoCost m s t e c b d = 25) := by
  rcases strictOrBalanced m s t e hs ht valid with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h,?_⟩
    obtain ⟨rfl,rfl,types⟩ := h
    obtain ⟨b,d,att⟩ := BalancedPacking.attained
    rcases types with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨BalancedPacking.exactCost,_,b,d,att⟩
    · have swap (c : V → Bool) (b d : Bool) :
          twoCost 0 (ordinary 2) (ordinary 0) false c b d =
          twoCost 0 (ordinary 0) (ordinary 2) false c d b := by
        simp only [twoCost,between,Bool.false_and,Bool.false_eq_true,if_false,Nat.add_zero]
        omega
      exact ⟨fun c b d => (swap c b d) ▸ BalancedPacking.exactCost c d b,
        _,d,b,(swap _ _ _).trans att⟩
end ExtremalExtension
#print axioms ExtremalExtension.BalancedPacking.exactCost
#print axioms ExtremalExtension.exactTwo
