import Front

/-! Sum the neighbour operator over diagonal shells of the quadrant. -/
namespace OMA.S_mo_462058.Fold
open Finset
abbrev Field2 := Vertex → ℤ

def layer (i : ℕ) (F : Field2) := ∑ x ∈ range (i+1), F (x,i-x)
def ballSum (M : ℕ) (F : Field2) := ∑ i ∈ range (M+1), layer i F

theorem layer_zero {i : ℕ} {F : Field2} (zero : ∀ v, depth v = i → F v = 0) :
    layer i F = 0 := by
  apply sum_eq_zero
  intro x hx
  exact zero _ (by have := mem_range.mp hx; simp only [depth]; omega)

theorem ball_zero {M : ℕ} {F : Field2} (zero : ∀ v, depth v ≤ M → F v = 0) :
    ballSum M F = 0 := by
  apply sum_eq_zero
  intro i hi
  exact layer_zero fun v hd => zero v (by have := mem_range.mp hi; omega)

theorem ball_one {M i : ℕ} {F : Field2} (le : i ≤ M)
    (zero : ∀ v, depth v ≠ i → F v = 0) :
    ballSum M F = layer i F := by
  apply sum_eq_single_of_mem i (mem_range.mpr (by omega))
  intro j _ ne
  exact layer_zero fun v hd => zero v (by omega)

theorem ball_add (M : ℕ) (F G : Field2) :
    ballSum M (fun v => F v + G v) = ballSum M F + ballSum M G := by
  simp only [ballSum,layer,sum_add_distrib]

def up (G : Field2) (v : Vertex) := G (v.1+1,v.2)+G (v.1,v.2+1)
def down (G : Field2) (v : Vertex) :=
  (if v.1=0 then 0 else G (v.1-1,v.2)) + (if v.2=0 then 0 else G (v.1,v.2-1))

theorem split_fan (G : Field2) (v : Vertex) : fan G v = up G v + down G v := by
  obtain ⟨x,y⟩ := v
  rw [fan_eq]
  simp only [up,down,add_assoc]

theorem up_down (F G : Field2) (i : ℕ) :
    layer i (fun v => F v * up G v) = layer (i+1) (fun v => G v * down F v) := by
  simp only [layer,up,down,mul_add,sum_add_distrib]
  congr 1
  · rw [sum_range_succ' _ (i+1)]
    simp only [Nat.succ_ne_zero,if_false,if_true,mul_zero,add_zero,Nat.add_sub_add_right]
    apply sum_congr rfl
    intro x _
    simp [mul_comm]
  · rw [sum_range_succ _ (i+1)]
    simp only [Nat.sub_self,if_true,mul_zero,add_zero]
    apply sum_congr rfl
    intro x hx
    have := mem_range.mp hx
    rw [if_neg (by omega : i+1-x ≠ 0),show i+1-x = i-x+1 by omega,Nat.add_sub_cancel]
    exact mul_comm _ _

theorem ball_up_down (F G : Field2) (M : ℕ) (cut : ∀ v, M < depth v → G v = 0) :
    ballSum M (fun v => F v * up G v) = ballSum M (fun v => G v * down F v) := by
  have end_zero : layer M (fun v => F v * up G v) = 0 := by
    apply layer_zero
    intro v hv
    unfold up
    unfold depth at hv
    rw [cut _ (by simp only [depth]; omega),cut (v.1,v.2+1) (by simp only [depth]; omega)]
    simp
  have start_zero : layer 0 (fun v => G v * down F v) = 0 := by simp [layer,down]
  unfold ballSum
  rw [sum_range_succ,end_zero,add_zero,sum_range_succ' (fun i => layer i (fun v => G v * down F v)) M,
      start_zero,add_zero]
  exact sum_congr rfl (fun i _ => up_down F G i)

theorem ball_transfer (F G : Field2) (M : ℕ) (f : ∀ v, M < depth v → F v = 0)
    (g : ∀ v, M < depth v → G v = 0) :
    ballSum M (fun v => F v * fan G v) = ballSum M (fun v => fan F v * G v) := by
  simp only [split_fan,mul_add,add_mul,ball_add]
  rw [ball_up_down F G M g,← ball_up_down G F M f]
  simp only [mul_comm,add_comm]

theorem count_off (m : ℕ) (v : Vertex) (one : m = depth v + 1) : count m v = 0 := by
  induction m generalizing v with
  | zero => omega
  | succ m ih =>
    rw [count_step]
    have vanish : ∀ w ∈ neighbors v, count m w = 0 := by
      intro w hw
      have near := adjacent_cost hw v
      by_cases far : m < depth w
      · exact count_short far
      apply ih
      obtain ⟨x,y⟩ := v
      obtain ⟨a,b⟩ := w
      simp only [depth] at one far ⊢
      by_cases xx : x=0 <;> by_cases yy : y=0 <;>
        simp [neighbors,xx,yy] at hw <;> omega
    unfold fan
    rw [Multiset.map_congr rfl (g := fun _ => (0:ℤ))
      (fun w hw => vanish w (Multiset.mem_coe.mp hw))]
    simp

end OMA.S_mo_462058.Fold
#print axioms OMA.S_mo_462058.Fold.ball_transfer
