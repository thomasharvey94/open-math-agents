import Mathlib

/-!
# Exact least-squares decoding on a finite-memory real channel
Source: Alexander Chervov, https://mathoverflow.net/questions/89035, CC BY-SA 3.0.
The dynamic program is the maximum-likelihood sequence estimator of G.D. Forney,
IEEE Transactions on Information Theory, 1972, for independent white Gaussian
noise. An arbitrary terminal predicate supports both known padding and
tail-biting closure.
-/
namespace FiniteChannel
open Finset Matrix
noncomputable section
abbrev Memory (L : ℕ) := Fin L → ℝ
def shift {L} (s : Memory L) (a : ℝ) : Memory L := fun i =>
  if i.val=0 then a else s ⟨i.val-1,by omega⟩
def loss {L} (h₀ : ℝ) (h : Fin L → ℝ) (y : ℝ) (s : Memory L) (a : ℝ) :=
  (y-(h₀*a+∑ i,h i*s i))^2

def lastState {L} {A : Type*} (symbol : A → ℝ) (s : Memory L) : List A → Memory L
  | [] => s
  | a::xs => lastState symbol (shift s (symbol a)) xs

def score {L} {A : Type*} (symbol : A → ℝ) (h₀ : ℝ) (h : Fin L → ℝ) (s : Memory L) :
    List ℝ → List A → ℝ
  | y::ys,a::xs => loss h₀ h y s (symbol a)+score symbol h₀ h (shift s (symbol a)) ys xs
  | _,_ => 0

def best {L} {A : Type*} [Fintype A] [Nonempty A] (symbol : A → ℝ)
    (h₀ : ℝ) (h : Fin L → ℝ) (term : Memory L → Prop) [DecidablePred term] :
    List ℝ → Memory L → WithTop ℝ
  | [],s => if term s then 0 else ⊤
  | y::ys,s => Finset.univ.inf' Finset.univ_nonempty (fun a : A =>
      (loss h₀ h y s (symbol a) : WithTop ℝ)+best symbol h₀ h term ys (shift s (symbol a)))

private theorem add_shift (x r : ℝ) (v : WithTop ℝ) :
    (x:WithTop ℝ)+v≤(r:WithTop ℝ) ↔ v≤((r-x:ℝ):WithTop ℝ) := by
  cases v using WithTop.recTopCoe with
  | top => simp
  | coe z =>
    rw [← WithTop.coe_add,WithTop.coe_le_coe,WithTop.coe_le_coe,le_sub_iff_add_le,add_comm]

/-- The computed value passes a finite budget precisely when there is an
actual symbol word of the right length with the exact advertised squared loss. -/
theorem optimum {L} {A : Type*} [Fintype A] [Nonempty A] (symbol : A → ℝ)
    (h₀ : ℝ) (h : Fin L → ℝ) (term : Memory L → Prop) [DecidablePred term] (ys : List ℝ)
    (s : Memory L) (r : ℝ) :
    best symbol h₀ h term ys s ≤ (r:WithTop ℝ) ↔
      ∃ xs : List A, xs.length=ys.length ∧ term (lastState symbol s xs) ∧
        score symbol h₀ h s ys xs ≤ r := by
  induction ys generalizing s r with
  | nil => by_cases ht : term s <;> simp [best,ht,lastState,score]
  | cons y ys ih =>
    simp only [best,Finset.inf'_le_iff,Finset.mem_univ,true_and,add_shift,ih]
    constructor
    · rintro ⟨a,xs,hlen,ht,hc⟩
      exact ⟨a::xs,by simpa using hlen,ht,by change _+_≤r; linarith only [hc]⟩
    · rintro ⟨xs,hlen,ht,hc⟩
      cases xs with
      | nil => simp at hlen
      | cons a xs =>
        exact ⟨a,xs,by simpa using hlen,ht,by
          change _+_≤r at hc
          linarith only [hc]⟩

def cyclicBest {L} {A : Type*} [Fintype A] [Nonempty A] (symbol : A → ℝ)
    (h₀ : ℝ) (h : Fin L → ℝ) (ys : List ℝ) : WithTop ℝ := by
  classical
  exact Finset.univ.inf' Finset.univ_nonempty (fun boundary : Fin L → A =>
    best symbol h₀ h (fun t => t= symbol ∘ boundary) ys (symbol ∘ boundary))

theorem cyclic_optimum {L} {A : Type*} [Fintype A] [Nonempty A] (symbol : A → ℝ)
    (h₀ : ℝ) (h : Fin L → ℝ) (ys : List ℝ) (r : ℝ) :
    cyclicBest symbol h₀ h ys ≤ (r:WithTop ℝ) ↔
    ∃ (boundary : Fin L → A) (xs : List A),
      xs.length=ys.length ∧ lastState symbol (symbol ∘ boundary) xs=symbol ∘ boundary ∧
        score symbol h₀ h (symbol ∘ boundary) ys xs ≤ r := by
  classical
  simp [cyclicBest,optimum]

def history {N} (L : ℕ) (w : ZMod N → ℝ) (t : ZMod N) : Memory L :=
  fun i => w (t-((i.val:ZMod N)+1))

theorem shift_history {N L} (w : ZMod N → ℝ) (t : ZMod N) :
    shift (history L w t) (w t) = history L w (t+1) := by
  funext i
  by_cases h : i.val=0
  · simp [shift,history,h]
  · simp only [shift,h,if_false,history]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ i.val),Nat.cast_one]; ring

def periodicWord {N} (w : ZMod N → ℝ) (t : ZMod N) : ℕ → List ℝ
  | 0 => []
  | k+1 => periodicWord w t k ++ [w (t+k)]

private theorem append_last {L} (s : Memory L) (xs : List ℝ) (a : ℝ) :
    lastState id s (xs++[a])=shift (lastState id s xs) a := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih _

/-- After k steps, the k most recent memory slots equal the periodic word's
actual preceding symbols, independently of how the initial state was chosen. -/
theorem forget {N L} (s : Memory L) (w : ZMod N → ℝ) (t : ZMod N) (k : ℕ) (i : Fin L)
    (hi : i.val<k) :
    lastState id s (periodicWord w t k) i=history L w (t+k) i := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [periodicWord,append_last,Nat.cast_succ,← add_assoc,← shift_history]
    by_cases h : i.val=0
    · simp [shift,h]
    · simp only [shift,h,if_false]
      apply ih; dsimp; omega

theorem periodic_end {N L} (w : ZMod N → ℝ) (t : ZMod N) (k : ℕ) :
    lastState id (history L w t) (periodicWord w t k)=history L w (t+k) := by
  induction k with
  | zero => simp [periodicWord,lastState]
  | succ k ih => rw [periodicWord,append_last,ih,shift_history,Nat.cast_succ,add_assoc]

/-- For blocks at least as long as the memory, the unique closed boundary
is exactly the periodized prehistory, so a closed trellis really decodes
circular convolution. -/
theorem circular_boundary {N L} (h : L≤N) (s : Memory L) (w : ZMod N → ℝ) :
    lastState id s (periodicWord w 0 N)=s ↔ s=history L w 0 := by
  constructor
  · intro e; funext i
    have z := forget s w 0 N i (lt_of_lt_of_le i.isLt h)
    simpa [e] using z
  · rintro rfl; simpa using periodic_end (L:=L) w 0 N

private theorem word_add {N} (w : ZMod N → ℝ) (t : ZMod N) (k l : ℕ) :
    periodicWord w t (k+l) = periodicWord w t k ++ periodicWord w (t+k) l := by
  induction l with
  | zero => simp [periodicWord]
  | succ l ih => simp [periodicWord, Nat.add_succ,ih,add_assoc,List.append_assoc]

private theorem state_append {L} (s : Memory L) (x y : List ℝ) :
    lastState id s (x++y)=lastState id (lastState id s x) y := by
  induction x generalizing s with
  | nil => rfl
  | cons a x ih => exact ih _

/-- Arbitrarily short nonempty circular blocks also have the unique periodic
prehistory. Repeat the closed path enough times to flush every memory slot. -/
theorem circular_boundary_all {N L} (hN : 0<N) (s : Memory L) (w : ZMod N → ℝ) :
    lastState id s (periodicWord w 0 N)=s ↔ s=history L w 0 := by
  constructor
  · intro e
    have iterate (k : ℕ) : lastState id s (periodicWord w 0 (k*N))=s := by
      induction k with
      | zero => simp [periodicWord,lastState]
      | succ k ih => rw [Nat.succ_mul,word_add,state_append,ih]; simpa using e
    funext i
    have hi := lt_of_lt_of_le i.isLt (Nat.le_mul_of_pos_right L hN)
    have z := forget s w 0 (L*N) i hi
    simpa [iterate] using z
  · rintro rfl; simpa using periodic_end (L:=L) w 0 N

/-- A checked coordinate box for the full-column-rank integer search. -/
theorem candidate_box {m n} (H : Matrix (Fin m) (Fin n) ℝ) (J : Matrix (Fin n) (Fin m) ℝ)
    (hJ : J*H=1) (y : Fin m → ℝ) (z : Fin n → ℤ) (R : ℝ)
    (hr : ∑ j, ((H *ᵥ fun i => (z i:ℝ)) j-y j)^2 ≤ R^2) (i : Fin n) :
    ((z i:ℝ)-(J *ᵥ y) i)^2 ≤ (∑ j, (J i j)^2)*R^2 := by
  let e : Fin m → ℝ := (H *ᵥ fun i => (z i:ℝ))-y
  have eq : (J *ᵥ e) i=(z i:ℝ)-(J *ᵥ y) i := by
    simp [e,Matrix.mulVec_sub,Matrix.mulVec_mulVec,hJ]
  rw [← eq]
  exact (Finset.sum_mul_sq_le_sq_mul_sq univ (J i) e).trans
    (mul_le_mul_of_nonneg_left hr (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end
end FiniteChannel

#print axioms FiniteChannel.optimum
#print axioms FiniteChannel.cyclic_optimum
#print axioms FiniteChannel.circular_boundary
#print axioms FiniteChannel.circular_boundary_all
#print axioms FiniteChannel.candidate_box
