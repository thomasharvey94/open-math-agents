import Mathlib

/-!
# Quadratic equations as a linear image of a decomposable tensor

Supplement to https://mathoverflow.net/questions/282000 (Turbo, CC BY-SA 3.0).
The theorem gives the explicit bilinearization for every commutative ring,
including integers and finite fields. The input has tensor order two.
-/

namespace TensorDecomposition

open Matrix Finset

abbrev Index (ι κ : Type*) := Option ι ⊕ κ
abbrev Output (ι κ : Type*) := Option (ι ⊕ κ)

variable {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def pointed (z : ι → R) : Option ι → R := Option.elim' 1 z

def form {I : Type*} [Fintype I] (Q : Matrix I I R) (x y : I → R) : R :=
  ∑ a, ∑ b, x a * y b * Q a b

def linearImage {I J : Type*} [Fintype I]
    (T : Matrix (I × I) J R) (x y : I → R) (c : J) : R :=
  ∑ ab, (x ab.1 * y ab.2) * T ab c

def padded (Q : Matrix (Option ι) (Option ι) R) : Matrix (Index ι κ) (Index ι κ) R :=
  Matrix.of fun a b => match a,b with
    | Sum.inl a,Sum.inl b => Q a b
    | _,_ => 0

def columns (Q : κ → Matrix (Option ι) (Option ι) R) :
    Output ι κ → Matrix (Index ι κ) (Index ι κ) R
  | none => Matrix.single (.inl none) (.inl none) 1
  | some (.inl i) => Matrix.single (.inl (some i)) (.inl none) 1 -
      Matrix.single (.inl none) (.inl (some i)) 1
  | some (.inr j) => padded (Q j)

def encoded (Q : κ → Matrix (Option ι) (Option ι) R) :
    Matrix (Index ι κ × Index ι κ) (Output ι κ) R :=
  Matrix.of fun ab c => columns Q c ab.1 ab.2

def target (v : κ → R) : Output ι κ → R
  | none => 1
  | some (.inl _) => 0
  | some (.inr j) => v j

private theorem image_columns (Q : κ → Matrix (Option ι) (Option ι) R)
    (x y : Index ι κ → R) (c : Output ι κ) :
    linearImage (encoded Q) x y c = form (columns Q c) x y := by
  simp [linearImage,encoded,form,Fintype.sum_prod_type]

private theorem single_form {I : Type*} [Fintype I] [DecidableEq I] (a b : I) (x y : I → R) :
    form (Matrix.single a b 1) x y = x a * y b := by
  simp [form,Matrix.single_apply,ite_and,mul_ite]

private theorem weighted_single {I : Type*} [Fintype I] [DecidableEq I]
    (a b : I) (c : R) (x y : I → R) :
    form (Matrix.single a b c) x y = x a * y b * c := by
  simp [form,Matrix.single_apply,ite_and,mul_ite]

private theorem add_form {I : Type*} [Fintype I] (A B : Matrix I I R) (x y : I → R) :
    form (A+B) x y = form A x y + form B x y := by
  simp [form,mul_add,Finset.sum_add_distrib]

private theorem sub_form {I : Type*} [Fintype I] (A B : Matrix I I R) (x y : I → R) :
    form (A-B) x y = form A x y - form B x y := by
  simp [form,mul_sub,Finset.sum_sub_distrib]

omit [DecidableEq ι] [DecidableEq κ] in
private theorem padded_form (A : Matrix (Option ι) (Option ι) R) (x y : Index ι κ → R) :
    form (padded A) x y = form A (x ∘ Sum.inl) (y ∘ Sum.inl) := by
  simp [form,padded,Fintype.sum_sum_type]

omit [DecidableEq ι] [DecidableEq κ] in
/-- The output matrix has exactly n columns and n² rows, where n=1+#ι+#κ.
Hence at least one variable or equation suffices for the required strict inequality. -/
theorem strict_dimensions (h : 0 < Fintype.card ι + Fintype.card κ) :
    Fintype.card (Output ι κ) < Fintype.card (Index ι κ × Index ι κ) := by
  simp only [Output,Index,Fintype.card_option,Fintype.card_sum,Fintype.card_prod]
  nlinarith [Nat.zero_le (Fintype.card ι), Nat.zero_le (Fintype.card κ),
    Nat.mul_self_le_mul_self h]

/-- A finite system of inhomogeneous quadratics has a common solution iff the
target belongs to the linear image of a pure order-two tensor. -/
theorem quadratic_iff_tensor (Q : κ → Matrix (Option ι) (Option ι) R) (v : κ → R) :
    (∃ z : ι → R, ∀ j, form (Q j) (pointed z) (pointed z) = v j) ↔
    ∃ x y : Index ι κ → R, ∀ c, linearImage (encoded Q) x y c = target v c := by
  constructor
  · rintro ⟨z,hz⟩
    let w : Index ι κ → R := Sum.elim (pointed z) (fun _ => 0)
    refine ⟨w,w,fun c => ?_⟩
    rw [image_columns]
    rcases c with _ | (i|j)
    · simp [columns,single_form,target,w,pointed]
    · simp [columns,sub_form,single_form,target,w,pointed]
    · exact (padded_form (Q j) w w).trans (hz j)
  · rintro ⟨x,y,h⟩
    simp only [image_columns] at h
    let a : Index ι κ := .inl none
    let z (i : ι) := x (.inl (some i)) * y a
    have anchor : x a * y a = 1 := by simpa [a,columns,single_form,target] using h none
    have tie (i : ι) : x (.inl (some i)) * y a = x a * y (.inl (some i)) := by
      exact sub_eq_zero.mp (by simpa [a,columns,sub_form,single_form,target] using h (some (.inl i)))
    have hx (i : Option ι) : x (.inl i)*y a = pointed z i := by
      cases i with | none => exact anchor | some i => rfl
    have hy (i : Option ι) : x a*y (.inl i) = pointed z i := by
      cases i with | none => exact anchor | some i => exact (tie i).symm
    have pair (i j : Option ι) : x (.inl i)*y (.inl j) = pointed z i * pointed z j := by
      rw [← hx i,← hy j]
      calc
        _ = (x (.inl i)*y (.inl j)) * (x a*y a) := by rw [anchor,mul_one]
        _ = _ := by ring
    refine ⟨z,fun j => ?_⟩
    have hj := h (some (.inr j))
    change form (padded (Q j)) x y = v j at hj
    rw [padded_form] at hj
    simpa only [form,Function.comp_apply,pair] using hj

/-- Gates suffice to express polynomial evaluation and Boolean circuits. -/
inductive Gate (ι R : Type*) where
  | constant (out : ι) (value : R)
  | add (out left right : ι)
  | multiply (out left right : ι)
  | negate (out input : ι)
  | bit (input : ι)

def Gate.holds (z : ι → R) : Gate ι R → Prop
  | .constant t c => z t=c
  | .add t i j => z t=z i+z j
  | .multiply t i j => z t=z i*z j
  | .negate t i => z t= -z i
  | .bit i => z i*z i=z i

def Gate.matrix : Gate ι R → Matrix (Option ι) (Option ι) R
  | .constant t c => Matrix.single (some t) none 1 - Matrix.single none none c
  | .add t i j => Matrix.single (some t) none 1 -
      (Matrix.single (some i) none 1 + Matrix.single (some j) none 1)
  | .multiply t i j => Matrix.single (some t) none 1 - Matrix.single (some i) (some j) 1
  | .negate t i => Matrix.single (some t) none 1 + Matrix.single (some i) none 1
  | .bit i => Matrix.single (some i) (some i) 1 - Matrix.single (some i) none 1

omit [DecidableEq κ] in
theorem Gate.holds_iff (z : ι → R) (g : Gate ι R) :
    g.holds z ↔ form g.matrix (pointed z) (pointed z) = 0 := by
  cases g <;>
    simp [Gate.holds,Gate.matrix,add_form,sub_form,weighted_single,pointed,
      sub_eq_zero,add_eq_zero_iff_eq_neg]

theorem gate_system_iff_tensor (g : κ → Gate ι R) :
    (∃ z : ι → R, ∀ j, (g j).holds z) ↔
    ∃ x y : Index ι κ → R, ∀ c,
      linearImage (encoded (fun j => (g j).matrix)) x y c = target (fun _ => (0:R)) c := by
  simpa only [Gate.holds_iff] using quadratic_iff_tensor (fun j => (g j).matrix) (fun _ => (0:R))

theorem field_bit {K : Type*} [Field K] (z : K) : z*z=z ↔ z=0 ∨ z=1 := by
  rw [← sub_eq_zero,← mul_sub_one, mul_eq_zero, sub_eq_zero]

/-- An anchored integer witness for d repeated squarings has the claimed
double-exponential coordinate, independently of the choice of anchor unit. -/
theorem iterated_square_output (d : ℕ) (a b : ℤ) (x : ℕ → ℤ) (anchor : a*b=1)
    (start : x 0*b=2) (step : ∀ i < d, x (i+1)*b=(x i*b)^2) :
    |x d|=(2:ℤ)^(2^d) := by
  have value (i : ℕ) (hi : i ≤ d) : x i*b=(2:ℤ)^(2^i) := by
    induction i with
    | zero => simpa using start
    | succ i ih => rw [step i (by omega),ih (by omega),← pow_mul,Nat.pow_succ]
  have v := congrArg abs (value d le_rfl)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' anchor with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
    simpa using v

end TensorDecomposition

#print axioms TensorDecomposition.strict_dimensions
#print axioms TensorDecomposition.quadratic_iff_tensor
#print axioms TensorDecomposition.gate_system_iff_tensor
#print axioms TensorDecomposition.field_bit
#print axioms TensorDecomposition.iterated_square_output
