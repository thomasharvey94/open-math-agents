import Mathlib

/-!
# Residual certificates for a sparse block iteration

Source problem: https://mathoverflow.net/questions/317311
Credit: @thomasharvey94
-/

open scoped BigOperators

namespace BlockIteration

def left (L N j : ℝ) : ℝ := j*(1+N*(L+1-j))

def right (L N j : ℝ) : ℝ := (L+1-j)*(1+N*j)

theorem boundary (L N : ℝ) : left L N 0 = 0 ∧ right L N (L+1) = 0 := by
  simp [left,right]

theorem mean_lifetime (L N j : ℝ) (hN : 0 ≤ N) :
    left L N j = 1 + (N*right L N j + left L N (j-1))/(N+1) ∧
    right L N j = 1 + (N*left L N j + right L N (j+1))/(N+1) := by
  have hd : N+1 ≠ 0 := by positivity
  constructor <;> unfold left right <;> field_simp <;> ring

theorem prefix_difference (α β a b ap bn f g : ℝ) (hs : α+β=1)
    (ha : a=f+β*b+α*ap) (hb : b=g+β*a+α*bn) :
    α*((a-bn)-(ap-b)) = f+g ∧ a-ap = f-β*(ap-b) := by
  have he : β = 1-α := by linarith only [hs]
  rw [he] at ha hb ⊢
  constructor <;> nlinarith only [ha,hb]

section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem sharp_residual (K : Matrix ι ι ℝ) (w e : ι → ℝ) (R : ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hw : ∀ i, 0 < w i)
    (hmean : ∀ i, w i - ∑ j, K i j * w j = 1)
    (hr : ∀ i, |e i - ∑ j, K i j * e j| ≤ R) :
    ∀ i, |e i| ≤ R*w i := by
  classical
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image
    (Finset.univ : Finset ι) (fun i => |e i|/w i) Finset.univ_nonempty
  let M := |e k|/w k
  have hcontrol (i : ι) : |e i| ≤ M*w i :=
    (div_le_iff₀ (hw i)).mp (hk i (Finset.mem_univ i))
  have hM : M*w k = |e k| := div_mul_cancel₀ _ (hw k).ne'
  have ht : |∑ j, K k j*e j| ≤ M*(w k-1) := by
    calc
      _ ≤ ∑ j, |K k j*e j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, M*(K k j*w j) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_of_nonneg (hK k j)]
        have h := mul_le_mul_of_nonneg_left (hcontrol j) (hK k j)
        nlinarith only [h]
      _ = _ := by
        rw [← Finset.mul_sum]
        congr 1
        linarith only [hmean k]
  have herr : |e k| ≤ R+M*(w k-1) := by
    have h := abs_add_le (e k-∑ j, K k j*e j) (∑ j, K k j*e j)
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add (hr k) ht)
  have hR : M ≤ R := by nlinarith only [herr,hM]
  intro i
  exact (hcontrol i).trans (mul_le_mul_of_nonneg_right hR (hw i).le)

theorem eigen_bound (K : Matrix ι ι ℝ) (w : ι → ℝ) (W : ℝ)
    (z : ι → ℂ) (lam : ℂ) (hz : ∃ i, z i ≠ 0)
    (hK : ∀ i j, 0 ≤ K i j) (hw : ∀ i, 0 < w i)
    (hW : ∀ i, w i ≤ W)
    (hmean : ∀ i, w i - ∑ j, K i j * w j = 1)
    (he : ∀ i, (∑ j, (K i j : ℂ) * z j) = lam*z i) :
    ‖lam‖ ≤ 1-1/W := by
  classical
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image
    (Finset.univ : Finset ι) (fun i => ‖z i‖/w i) Finset.univ_nonempty
  let M := ‖z k‖/w k
  have hcontrol (i : ι) : ‖z i‖ ≤ M*w i :=
    (div_le_iff₀ (hw i)).mp (hk i (Finset.mem_univ i))
  obtain ⟨i,hi⟩ := hz
  have hM : 0 < M := by
    have hn : 0 < ‖z i‖/w i := div_pos (norm_pos_iff.mpr hi) (hw i)
    exact hn.trans_le (hk i (Finset.mem_univ i))
  have hmk : M*w k = ‖z k‖ := div_mul_cancel₀ _ (hw k).ne'
  have hb : ‖lam‖*(M*w k) ≤ M*(w k-1) := by
    rw [hmk, ← norm_mul, ← he]
    calc
      _ ≤ ∑ j, ‖(K k j : ℂ)*z j‖ := norm_sum_le _ _
      _ ≤ ∑ j, M*(K k j*w j) := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hK k j)]
        have h := mul_le_mul_of_nonneg_left (hcontrol j) (hK k j)
        nlinarith only [h]
      _ = _ := by
        rw [← Finset.mul_sum]
        congr 1
        linarith only [hmean k]
  have hm : ‖lam‖*w k ≤ w k-1 := by
    by_contra! h
    have hc := mul_lt_mul_of_pos_right h hM
    nlinarith only [hb,hc]
  calc
    ‖lam‖ ≤ (w k-1)/w k := (le_div_iff₀ (hw k)).mpr hm
    _ = 1-1/w k := by rw [sub_div, div_self (hw k).ne']
    _ ≤ 1-1/W :=
      sub_le_sub_left (one_div_le_one_div_of_le (hw k) (hW k)) _

end

end BlockIteration

#print axioms BlockIteration.mean_lifetime
#print axioms BlockIteration.prefix_difference
#print axioms BlockIteration.sharp_residual
#print axioms BlockIteration.eigen_bound
