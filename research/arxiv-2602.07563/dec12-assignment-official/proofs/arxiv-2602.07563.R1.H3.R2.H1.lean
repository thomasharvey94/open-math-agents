import OMAReductions.R_arxiv_2602_07563_R1_H3_R2

-- Credit: @thomasharvey94
-- Wästlund, arXiv:2602.07563, recursion (41).

namespace Assignment

/-- The division-free equation (41), matching the H3 reduction. -/
structure Table (k m n : ℕ) (z : ℂ) (L : ℕ → ℕ → ℂ) : Prop where
  start : L 0 0 = 1
  off : (∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j < i →
          (((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) - ((i - j : ℕ) : ℂ) * z) * L i j =
            ((n - k + i : ℕ) : ℂ) * L (i - 1) j +
              if j = 0 then 0
              else ((i - j + 1 : ℕ) : ℂ) * ((m - j : ℕ) : ℂ) * z * L i (j - 1) +
                ((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) * L (i - 1) (j - 1))
  diag : (∀ i : ℕ, 1 ≤ i → i ≤ k →
          ((n - k + i : ℕ) : ℂ) * L i i =
            z * L i (i - 1) + ((n - k + i : ℕ) : ℂ) * L (i - 1) (i - 1))

end Assignment

namespace Assignment

noncomputable section

/-- Solve a single row from left to right. Only indices through i are used. -/
private def nextRow (k m n : ℕ) (z : ℂ) (i : ℕ) (prev : ℕ → ℂ) : ℕ → ℂ
  | 0 => (((n-k+i : ℕ) : ℂ) * prev 0) /
      (((m-0 : ℕ) : ℂ) * ((n-k+i : ℕ) : ℂ) - ((i-0 : ℕ) : ℂ) * z)
  | j+1 =>
    if j+1 = i then
      (z * nextRow k m n z i prev j + ((n-k+i : ℕ) : ℂ) * prev j) /
        ((n-k+i : ℕ) : ℂ)
    else
      (((n-k+i : ℕ) : ℂ) * prev (j+1) +
        (((i-(j+1)+1 : ℕ) : ℂ) * ((m-(j+1) : ℕ) : ℂ) * z * nextRow k m n z i prev j +
        ((m-(j+1) : ℕ) : ℂ) * ((n-k+i : ℕ) : ℂ) * prev j)) /
      (((m-(j+1) : ℕ) : ℂ) * ((n-k+i : ℕ) : ℂ) - ((i-(j+1) : ℕ) : ℂ) * z)

private def build (k m n : ℕ) (z : ℂ) : ℕ → ℕ → ℂ
  | 0 => fun _ => 1
  | i+1 => nextRow k m n z (i+1) (build k m n z i)

private theorem diag_ne {k n i : ℕ} (hn : k ≤ n) (hi : 1 ≤ i) :
    ((n-k+i : ℕ) : ℂ) ≠ 0 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left]
  exact_mod_cast (show d+i ≠ 0 by omega)

/-- Forward substitution gives a table whenever the off-diagonal factors are nonzero. -/
theorem exists_table {k m n : ℕ} {z : ℂ} (hn : k ≤ n)
    (den : ∀ i, 1 ≤ i → i ≤ k → ∀ j, j < i →
      (((m-j : ℕ) : ℂ) * ((n-k+i : ℕ) : ℂ) - ((i-j : ℕ) : ℂ) * z) ≠ 0) :
    ∃ L, Table k m n z L := by
  refine ⟨build k m n z, rfl, ?_, ?_⟩
  · intro i hi ik j ji
    have h := den i hi ik j ji
    cases i with
    | zero => omega
    | succ i =>
      cases j with
      | zero =>
        rw [build, nextRow, if_pos rfl, Nat.succ_sub_one, add_zero, mul_comm, div_mul_cancel₀ _ h]
      | succ j =>
        rw [build, nextRow, if_neg (ne_of_lt ji), if_neg (Nat.succ_ne_zero _),
          Nat.succ_sub_one, Nat.succ_sub_one, mul_comm, div_mul_cancel₀ _ h]
  · intro i hi ik
    cases i with
    | zero => omega
    | succ i =>
      rw [build, nextRow, if_pos rfl, Nat.succ_sub_one, mul_comm,
        div_mul_cancel₀ _ (diag_ne hn hi)]

/-- Every two solutions agree on the entire prescribed triangle.
Values outside the triangle are unconstrained by the recurrence. -/
theorem unique_table {k m n : ℕ} {z : ℂ} (hn : k ≤ n)
    (den : ∀ i, 1 ≤ i → i ≤ k → ∀ j, j < i →
      (((m-j : ℕ) : ℂ) * ((n-k+i : ℕ) : ℂ) - ((i-j : ℕ) : ℂ) * z) ≠ 0)
    {L R : ℕ → ℕ → ℂ} (hL : Table k m n z L) (hR : Table k m n z R) :
    ∀ i, i ≤ k → ∀ j, j ≤ i → L i j = R i j := by
  intro i
  induction i with
  | zero =>
    intro _ j hj
    obtain rfl : j = 0 := by omega
    exact hL.start.trans hR.start.symm
  | succ i prev =>
    intro ik j
    have hi : 1 ≤ i+1 := by omega
    have last := prev (by omega)
    induction j with
    | zero =>
      intro _
      apply mul_left_cancel₀ (den (i+1) hi ik 0 hi)
      rw [hL.off _ hi ik 0 hi, hR.off _ hi ik 0 hi, if_pos rfl, if_pos rfl,
        Nat.succ_sub_one, last 0 (by omega)]
    | succ j left =>
      intro ji
      by_cases diag : j+1 = i+1
      · have eq : j = i := by omega
        subst j
        apply mul_left_cancel₀ (diag_ne hn hi)
        rw [hL.diag _ hi ik, hR.diag _ hi ik, Nat.succ_sub_one, left (by omega), last i le_rfl]
      · have off : j+1 < i+1 := by omega
        apply mul_left_cancel₀ (den (i+1) hi ik (j+1) off)
        rw [hL.off _ hi ik _ off, hR.off _ hi ik _ off, if_neg (Nat.succ_ne_zero _),
          if_neg (Nat.succ_ne_zero _), Nat.succ_sub_one, Nat.succ_sub_one,
          last (j+1) (by omega), left (by omega), last j (by omega)]

end
end Assignment

namespace Assignment
noncomputable section

def diagFactor (a b h : ℕ) (z : ℂ) := 1 - (h:ℂ)*z / ((a:ℂ)*b)

theorem Table.balance {k m n i j : ℕ} {z : ℂ} {L : ℕ → ℕ → ℂ}
    (t : Table k m n z L) (km : k ≤ m) (ji : j ≤ i) (ik : i ≤ k) :
    diagFactor (m-j) (n-k+i) (i-j) z * L i j =
      (if j < i then L (i-1) j / ((m-j:ℕ):ℂ) else 0) +
      (if 0 < j then ((i-j+1:ℕ):ℂ) * z * L i (j-1) / ((n-k+i:ℕ):ℂ) +
        L (i-1) (j-1) else 0) + (if i = 0 then 1 else 0) := by
  unfold diagFactor
  by_cases zero : i = 0
  · subst i
    have : j = 0 := by omega
    simp [this, t.start]
  have hi : 1 ≤ i := by omega
  have b : ((n-k+i:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show n-k+i ≠ 0 by omega)
  rw [if_neg zero,add_zero]
  rcases ji.eq_or_lt with rfl | lt
  · have H := t.diag j hi ik
    simp only [tsub_self,Nat.cast_zero,zero_mul,zero_div,sub_zero,one_mul,
      lt_self_iff_false,ite_false,if_pos (show 0 < j by omega),zero_add,Nat.cast_one]
    field_simp
    linear_combination H
  · have a : ((m-j:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show m-j ≠ 0 by omega)
    have H := t.off i hi ik j lt
    rw [if_pos lt]
    by_cases hz : j = 0
    · rw [if_neg (by omega : ¬ 0 < j)]
      rw [if_pos hz] at H
      field_simp
      linear_combination H
    · rw [if_pos (by omega : 0 < j)]
      rw [if_neg hz] at H
      field_simp
      linear_combination H

namespace Flux

def weight (z : ℂ) (h : ℕ) := (Nat.factorial h:ℂ) * z^h

theorem succ (z : ℂ) (h : ℕ) : weight z (h+1) = weight z h * (↑(h+1:ℕ):ℂ) * z := by
  simp only [weight,Nat.factorial_succ,Nat.cast_mul,pow_succ]
  ring

def V (k m : ℕ) (z : ℂ) (L T : ℕ → ℕ → ℂ) (i j : ℕ) :=
  weight z (i-j+1) * L i j * T (k-j) (k-(i+1)) / ((m-j:ℕ):ℂ)

def H (k n : ℕ) (z : ℂ) (L T : ℕ → ℕ → ℂ) (i j : ℕ) :=
  weight z (i-j) * L i j * T (k-(j+1)) (k-i) / ((n-k+i:ℕ):ℂ)

def D (k : ℕ) (z : ℂ) (L T : ℕ → ℕ → ℂ) (i j : ℕ) :=
  weight z (i-j) * L i j * T (k-(j+1)) (k-(i+1))

def mid (k m n : ℕ) (z : ℂ) (L T : ℕ → ℕ → ℂ) (i j : ℕ) :=
  weight z (i-j) * (diagFactor (m-j) (n-k+i) (i-j) z * L i j) * T (k-j) (k-i)

end Flux
end
end Assignment

namespace Assignment.Flux
open Finset
noncomputable section
variable {k m n i j : ℕ} {z : ℂ} {L T : ℕ → ℕ → ℂ}

theorem enter (tab : Table k m n z L) (km : k ≤ m) (ji : j ≤ i) (ik : i ≤ k) :
    mid k m n z L T i j =
    (if j < i then V k m z L T (i-1) j else 0) +
    (if 0 < j then H k n z L T i (j-1) + D k z L T (i-1) (j-1) else 0) +
    (if i = 0 then T k k else 0) := by
  unfold mid
  rw [tab.balance km ji ik,mul_add,add_mul,mul_add,add_mul]
  congr 1
  · congr 1
    · split_ifs with h
      · unfold V
        rw [show i-1-j+1 = i-j by omega,show i-1+1=i by omega]
        ring
      · ring
    · split_ifs with h
      · unfold H D
        rw [show j-1+1 = j by omega,show i-1+1 = i by omega,show i-(j-1) = i-j+1 by omega,
          show i-1-(j-1) = i-j by omega, succ]
        ring
      · ring
  · split_ifs with h
    · subst i
      have : j = 0 := by omega
      simp [this,weight]
    · ring

theorem leave (tab : Table k n m z T) (km : k ≤ m) (kn : k ≤ n)
    (ji : j ≤ i) (ik : i ≤ k) :
    mid k m n z L T i j =
    (if j < i then H k n z L T i j else 0) +
    (if i < k then V k m z L T i j + D k z L T i j else 0) +
    (if j = k then L k k else 0) := by
  have diag : diagFactor (m-j) (n-k+i) (i-j) z =
      diagFactor (n-(k-i)) (m-k+(k-j)) (k-j-(k-i)) z := by
    rw [show n-(k-i)=n-k+i by omega, show m-k+(k-j)=m-j by omega,show k-j-(k-i)=i-j by omega]
    unfold diagFactor
    rw [mul_comm (↑(n-k+i:ℕ):ℂ)]
  unfold mid
  rw [diag,show ∀ a b c d : ℂ, a*(b*c)*d = a*c*(b*d) from fun _ _ _ _ => by ring,
    tab.balance kn (by omega) (by omega),mul_add,mul_add]
  congr 1
  · congr 1
    · simp only [show k-i < k-j ↔ j < i by omega]
      split_ifs
      · unfold H
        rw [show k-j-1=k-(j+1) by omega, show n-(k-i)=n-k+i by omega]
        ring
      · ring
    · simp only [show 0 < k-i ↔ i < k by omega]
      split_ifs
      · unfold V D
        rw [show k-j-(k-i)+1=i-j+1 by omega,show m-k+(k-j)=m-j by omega,
          show k-i-1=k-(i+1) by omega,show k-j-1=k-(j+1) by omega,succ]
        ring
      · ring
  · simp only [show k-j=0 ↔ j=k by omega]
    split_ifs with h
    · have : i = k := by omega
      simp [h,this,weight]
    · ring

end
end Assignment.Flux

namespace Assignment.Flux
noncomputable section
open Finset

variable {k i m n : ℕ} {z : ℂ} {L T : ℕ → ℕ → ℂ}

private theorem before (i : ℕ) (f : ℕ → ℂ) :
    (∑ j ∈ range (i+1), if j < i then f j else 0) = ∑ j ∈ range i, f j := by
  rw [sum_range_succ,if_neg (lt_irrefl _),add_zero]
  exact sum_congr rfl (fun j hj => if_pos (mem_range.mp hj))

private theorem after (i : ℕ) (f : ℕ → ℂ) :
    (∑ j ∈ range (i+1), if 0 < j then f (j-1) else 0) = ∑ j ∈ range i, f j := by
  rw [sum_range_succ']
  simp

def flow (k m : ℕ) (z : ℂ) (L T : ℕ → ℕ → ℂ) (i : ℕ) :=
  (∑ j ∈ range (i+1), V k m z L T i j) + ∑ j ∈ range (i+1), D k z L T i j

theorem row (a : Table k m n z L) (b : Table k n m z T)
    (km : k ≤ m) (kn : k ≤ n) (ik : i ≤ k) :
    (if i = 0 then T k k else flow k m z L T (i-1)) =
      (if i < k then flow k m z L T i else L k k) := by
  have e := sum_congr (s₁:=range (i+1)) rfl (fun j hj =>
    (enter (T:=T) a km (Nat.le_of_lt_succ (mem_range.mp hj)) ik).symm.trans
    (leave b km kn (Nat.le_of_lt_succ (mem_range.mp hj)) ik))
  simp only [sum_add_distrib,before] at e
  rw [after i (fun j => H k n z L T i j + D k z L T (i-1) j), sum_add_distrib] at e
  have endpt : (∑ j ∈ range (i+1), if j = k then L k k else 0) =
      if i = k then L k k else 0 := by
    simp [mem_range,show k < i+1 ↔ i=k by omega]
  rw [endpt] at e
  have src : (∑ _j ∈ range (i+1), if i = 0 then T k k else 0) =
      if i = 0 then T k k else 0 := by
    by_cases h : i = 0
    · simp [h]
    · simp [h]
  rw [src] at e
  have out : (∑ j ∈ range (i+1), if i < k then V k m z L T i j + D k z L T i j else 0) =
      if i < k then flow k m z L T i else 0 := by
    by_cases h : i < k <;> simp [h,flow,sum_add_distrib]
  rw [out] at e
  have prev : (∑ j ∈ range i, V k m z L T (i-1) j) + (∑ j ∈ range i, D k z L T (i-1) j)
      + (if i=0 then T k k else 0) = (if i=0 then T k k else flow k m z L T (i-1)) := by
    cases i <;> simp [flow]
  rw [← prev]
  rcases ik.eq_or_lt with eq|lt
  · rw [if_neg (by omega : ¬i < k),if_pos eq] at e
    rw [if_neg (by omega : ¬i < k)]
    linear_combination e
  · rw [if_pos lt,if_neg lt.ne] at e
    rw [if_pos lt]
    linear_combination e

end
end Assignment.Flux

namespace Assignment
theorem Table.transpose {k m n : ℕ} {z : ℂ} {L T : ℕ → ℕ → ℂ}
    (a : Table k m n z L) (b : Table k n m z T) (km : k ≤ m) (kn : k ≤ n) :
    L k k = T k k := by
  have ind (i : ℕ) (hi : i ≤ k) :
      T k k = if i < k then Flux.flow k m z L T i else L k k := by
    induction i with
    | zero => simpa using Flux.row a b km kn hi
    | succ i ih =>
      have old := ih (by omega)
      rw [if_pos (show i < k by omega)] at old
      exact old.trans (by simpa using Flux.row a b km kn hi)
  simpa using (ind k le_rfl).symm
end Assignment

theorem OMA.solution : OMA.R_arxiv_2602_07563_R1_H3_R2.H1 := by
  intro k m n hk km kn z hz
  intro tab L hl
  have a : Assignment.Table k m n z L := ⟨hl.1,hl.2.1,hl.2.2⟩
  have hswap : ‖z‖ < (n:ℝ)*m/k := by rwa [mul_comm (n:ℝ)]
  obtain ⟨T,b⟩ := Assignment.exists_table (z:=z) (m:=n) km
    (fun _ _ hi _ hji => OMA.R_arxiv_2602_07563_R1.rec_denom_ne_zero
      (by omega) kn km hi hji hswap)
  exact ⟨T,⟨b.start,b.off,b.diag⟩,a.transpose b km kn⟩
