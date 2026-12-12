import Lattice

namespace OMA.S_mo_462058.Fold
abbrev Image := Vertex → Bool

def weight (f : Image) (v : Vertex) : ℤ := (f v).toNat
def mirror (f : Image) (v : Vertex) : Bool := f v.swap

@[simp] theorem mirror_mirror (f : Image) : mirror (mirror f) = f := rfl
@[simp] theorem weight_mirror (f : Image) (v : Vertex) :
    weight (mirror f) v = weight f v.swap := rfl

theorem weight_sq (f : Image) (v : Vertex) : weight f v ^ 2 = weight f v := by
  unfold weight
  cases f v <;> decide

def fan (F : Vertex → ℤ) (v : Vertex) :=
  (((neighbors v : List Vertex) : Multiset Vertex).map F).sum

theorem fan_eq (F : Vertex → ℤ) (x y : ℕ) :
    fan F (x,y) = F (x+1,y) + F (x,y+1) + (if x=0 then 0 else F (x-1,y)) +
      (if y=0 then 0 else F (x,y-1)) := by
  by_cases a : x=0 <;> by_cases b : y=0 <;> simp [fan,neighbors,a,b,add_assoc]

theorem fan_add (F G : Vertex → ℤ) (v : Vertex) :
    fan (fun w => F w + G w) v = fan F v + fan G v := by
  obtain ⟨x,y⟩ := v
  rw [fan_eq,fan_eq,fan_eq]
  split_ifs <;> ring

theorem fan_sub (F G : Vertex → ℤ) (v : Vertex) :
    fan (fun w => F w - G w) v = fan F v - fan G v := by
  obtain ⟨x,y⟩ := v
  rw [fan_eq,fan_eq,fan_eq]
  split_ifs <;> ring

theorem fan_swap (F : Vertex → ℤ) (v : Vertex) :
    fan F v.swap = fan (fun w => F w.swap) v := by
  obtain ⟨x,y⟩ := v
  simp only [Prod.swap_prod_mk,fan_eq]
  ring

def count (m : ℕ) (v : Vertex) : ℤ := (walkSums (fun _ => false) m v).card
def first (f : Image) (m : ℕ) (v : Vertex) : ℤ :=
  ((walkSums f m v).map (fun x : ℕ => (x : ℤ))).sum
def second (f : Image) (m : ℕ) (v : Vertex) : ℤ :=
  ((walkSums f m v).map (fun x : ℕ => (x : ℤ)^2)).sum

theorem card_eq (f : Image) (m : ℕ) (v : Vertex) :
    ((walkSums f m v).card : ℤ) = count m v := by
  unfold count
  suffices (walkSums f m v).card = (walkSums (fun _ => false) m v).card by rw [this]
  induction m generalizing v with
  | zero => by_cases h : v = (0,0) <;> simp [walkSums,h]
  | succ m ih => simp only [walkSums,Multiset.card_map,Multiset.card_bind,Function.comp_apply,ih]

private theorem map_shift (c : ℕ) (s : Multiset ℕ) :
    (s.map (fun x => ((c+x : ℕ) : ℤ))).sum =
      (s.map (fun x : ℕ => (x : ℤ))).sum + c * (s.card : ℤ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,ih]
    push_cast
    ring

private theorem square_shift (c : ℕ) (s : Multiset ℕ) :
    (s.map (fun x => ((c+x : ℕ) : ℤ)^2)).sum =
      (s.map (fun x : ℕ => (x : ℤ)^2)).sum +
        2*c*(s.map (fun x : ℕ => (x : ℤ))).sum + (c : ℤ)^2 * s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,ih]
    push_cast
    ring

theorem count_step (m : ℕ) (v : Vertex) : count (m+1) v = fan (count m) v := by
  rcases v with ⟨x,y⟩
  rw [fan_eq]
  change ((walkSums _ (m+1) _).card : ℤ) = _
  rw [walkSums,Multiset.card_map,Multiset.card_bind]
  by_cases a : x=0 <;> by_cases b : y=0 <;> simp [count,neighbors,a,b,add_assoc]

theorem first_step (f : Image) (m : ℕ) (v : Vertex) :
    first f (m+1) v = fan (first f m) v + weight f v * count (m+1) v := by
  unfold first
  rw [walkSums,Multiset.map_map]
  simp only [Function.comp_def,map_shift]
  rw [Multiset.map_bind,Multiset.sum_bind]
  have card := card_eq f (m+1) v
  rw [walkSums,Multiset.card_map] at card
  rw [card]
  rfl

theorem second_step (f : Image) (m : ℕ) (v : Vertex) :
    second f (m+1) v = fan (second f m) v + 2*weight f v*fan (first f m) v +
      weight f v ^ 2 * count (m+1) v := by
  unfold second
  rw [walkSums,Multiset.map_map]
  simp only [Function.comp_def,square_shift]
  rw [Multiset.map_bind,Multiset.sum_bind,Multiset.map_bind,Multiset.sum_bind]
  have card := card_eq f (m+1) v
  rw [walkSums,Multiset.card_map] at card
  rw [card]
  rfl

theorem count_swap (m : ℕ) (v : Vertex) : count m v.swap = count m v := by
  induction m generalizing v with
  | zero =>
    obtain ⟨x,y⟩ := v
    simp [count,walkSums,and_comm]
  | succ m ih => simp only [count_step,fan_swap,ih]

theorem first_swap (f : Image) (m : ℕ) (v : Vertex) :
    first f m v.swap = first (mirror f) m v := by
  induction m generalizing v with
  | zero =>
    obtain ⟨x,y⟩ := v
    simp [first,walkSums,mirror,and_comm]
  | succ m ih => simp only [first_step,fan_swap,ih,weight_mirror,count_swap]

theorem second_swap (f : Image) (m : ℕ) (v : Vertex) :
    second f m v.swap = second (mirror f) m v := by
  induction m generalizing v with
  | zero =>
    obtain ⟨x,y⟩ := v
    simp [second,walkSums,mirror,and_comm]
  | succ m ih => simp only [second_step,fan_swap,ih,first_swap,weight_mirror,count_swap]

end OMA.S_mo_462058.Fold
