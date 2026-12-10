import OMAStatements.S_mo_250904

open scoped BigOperators

namespace OMA.S_mo_250904

theorem midpoint_period (N p k m : ℕ) (hN : 0 < N) :
    sample N (p+2*N*m) k = (-1 : ℝ)^m * sample N p k := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have ho : Odd (2*k+1) := ⟨k, by omega⟩
  unfold sample
  have angle : ((p+2*N*m : ℕ) : ℝ)*Real.pi*(2*(k : ℝ)+1)/(2*N) =
      (p : ℝ)*Real.pi*(2*(k : ℝ)+1)/(2*N) + ((2*k+1)*m : ℕ)*Real.pi := by
    push_cast
    field_simp
  rw [angle, Real.sin_add_nat_mul_pi, pow_mul,ho.neg_one_pow]

theorem midpoint_reflect (N p k : ℕ) (hN : 0 < N) (hp : p ≤ 2*N) :
    sample N (2*N-p) k = sample N p k := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have ho : Odd (2*k+1) := ⟨k, by omega⟩
  unfold sample
  have angle : ((2*N-p : ℕ) : ℝ)*Real.pi*(2*(k : ℝ)+1)/(2*N) =
      ((2*k+1 : ℕ) : ℝ)*Real.pi - (p : ℝ)*Real.pi*(2*(k : ℝ)+1)/(2*N) := by
    rw [Nat.cast_sub hp]
    push_cast
    field_simp
  rw [angle, Real.sin_nat_mul_pi_sub,ho.neg_one_pow]
  ring

theorem midpoint_stencil (N p : ℕ) (_hN : 0 < N) (k : ℝ) :
    sample N p (k-1)-2*sample N p k+sample N p (k+1) =
      -4*Real.sin ((p : ℝ)*Real.pi/(2*N))^2*sample N p k := by
  let θ := (p : ℝ)*Real.pi/(2*N)
  have he (x : ℝ) : sample N p x = Real.sin (θ*(2*x+1)) := by
    unfold sample θ
    congr 1
    ring
  simp only [he]
  have hminus : θ*(2*(k-1)+1) = θ*(2*k+1)-2*θ := by ring
  have hplus : θ*(2*(k+1)+1) = θ*(2*k+1)+2*θ := by ring
  rw [hminus,hplus,Real.sin_sub,Real.sin_add,Real.cos_two_mul']
  change _ = -4*Real.sin θ^2*Real.sin (θ*(2*k+1))
  linear_combination (2*Real.sin (θ*(2*k+1))) * Real.sin_sq_add_cos_sq θ

theorem frequencyWeight_mono (i j p q : ℕ) (hi : i ≤ p) (hj : j ≤ q) :
    frequencyWeight i j ≤ frequencyWeight p q := by
  have h1 : (i : ℝ) ≤ p := by exact_mod_cast hi
  have h2 : (j : ℝ) ≤ q := by exact_mod_cast hj
  unfold frequencyWeight
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) h2 _)
    (pow_le_pow_left₀ (by positivity) (add_le_add
      (pow_le_pow_left₀ (by positivity) h1 _)
      (pow_le_pow_left₀ (by positivity) h2 _)) _)
    (by positivity) (by positivity)

theorem frequencyWeight_block (N i j p q m : ℕ) (hi : i ≤ N) (hj : j ≤ N)
    (hp : m*N ≤ p) :
    (m : ℝ)^6 * frequencyWeight i j ≤
      8*(j : ℝ)^4*((p : ℝ)^2+(q : ℝ)^2)^3 := by
  have hiR : (i : ℝ) ≤ N := by exact_mod_cast hi
  have hjR : (j : ℝ) ≤ N := by exact_mod_cast hj
  have hpR : (m : ℝ)*N ≤ p := by exact_mod_cast hp
  have hI : (i : ℝ)^2 ≤ (N : ℝ)^2 := pow_le_pow_left₀ (by positivity) hiR 2
  have hJ : (j : ℝ)^2 ≤ (N : ℝ)^2 := pow_le_pow_left₀ (by positivity) hjR 2
  have hP : ((m : ℝ)*N)^2 ≤ (p : ℝ)^2 := pow_le_pow_left₀ (by positivity) hpR 2
  have hbase : (m : ℝ)^2*((i : ℝ)^2+(j : ℝ)^2) ≤ 2*((p : ℝ)^2+(q : ℝ)^2) := by
    have h := mul_le_mul_of_nonneg_left
      (show (i : ℝ)^2+(j : ℝ)^2 ≤ 2*(N : ℝ)^2 by linarith only [hI,hJ])
      (show 0 ≤ (m : ℝ)^2 by positivity)
    nlinarith only [h,hP,sq_nonneg (q : ℝ)]
  have hc := pow_le_pow_left₀ (by positivity) hbase 3
  have hout := mul_le_mul_of_nonneg_left hc (show 0 ≤ (j : ℝ)^4 by positivity)
  unfold frequencyWeight
  calc
    _ = (j : ℝ)^4*((m : ℝ)^2*((i : ℝ)^2+(j : ℝ)^2))^3 := by ring
    _ ≤ (j : ℝ)^4*(2*((p : ℝ)^2+(q : ℝ)^2))^3 := hout
    _ = _ := by ring

theorem weighted_cauchy_schwarz {α : Type*} (s : Finset α)
    (f w : α → ℝ) (hw : ∀ a ∈ s, 0 < w a) :
    (∑ a ∈ s, f a)^2 ≤ (∑ a ∈ s, (w a)⁻¹) * (∑ a ∈ s, w a*(f a)^2) := by
  let u (a : α) := (Real.sqrt (w a))⁻¹
  let v (a : α) := Real.sqrt (w a)*f a
  have hU : (∑ a ∈ s, (u a)^2) = ∑ a ∈ s, (w a)⁻¹ := by
    apply Finset.sum_congr rfl
    intro a ha
    simp [u,inv_pow,Real.sq_sqrt (hw a ha).le]
  have hV : (∑ a ∈ s, (v a)^2) = ∑ a ∈ s, w a*(f a)^2 := by
    apply Finset.sum_congr rfl
    intro a ha
    simp [v,mul_pow,Real.sq_sqrt (hw a ha).le]
  have hUV : (∑ a ∈ s, u a*v a) = ∑ a ∈ s, f a := by
    apply Finset.sum_congr rfl
    intro a ha
    dsimp [u,v]
    rw [← mul_assoc,inv_mul_cancel₀ (Real.sqrt_pos.2 (hw a ha)).ne',one_mul]
  rw [← hUV, ← hU, ← hV]
  exact Finset.sum_mul_sq_le_sq_mul_sq s u v

theorem fold_energy {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (fold : α → β) (sign coefficients sourceWeight : α → ℝ)
    (meshWeight : β → ℝ) (C : ℝ)
    (hs : ∀ a, |sign a| ≤ 1) (hw : ∀ a, 0 < sourceWeight a)
    (hm : ∀ b, 0 ≤ meshWeight b)
    (hC : ∀ b, meshWeight b * (∑ a ∈ Finset.univ.filter (fun a => fold a = b),
      (sourceWeight a)⁻¹) ≤ C) :
    (∑ b, meshWeight b * (aliases fold sign coefficients b)^2) ≤
      C * ∑ a, sourceWeight a * (coefficients a)^2 := by
  classical
  let g (a : α) := sourceWeight a * (coefficients a)^2
  have hlocal (b : β) :
      meshWeight b * (aliases fold sign coefficients b)^2 ≤
        C * ∑ a ∈ Finset.univ.filter (fun a => fold a = b), g a := by
    let s := Finset.univ.filter (fun a => fold a = b)
    let signed (a : α) := sign a * coefficients a
    have hc := weighted_cauchy_schwarz s signed sourceWeight (fun a _ => hw a)
    have hnorm : (∑ a ∈ s, sourceWeight a*(signed a)^2) ≤ ∑ a ∈ s, g a := by
      apply Finset.sum_le_sum
      intro a _
      have hsg : (sign a)^2 ≤ 1 := by
        have ht := (sq_le_sq₀ (abs_nonneg (sign a)) (by norm_num)).mpr (hs a)
        simpa using ht
      have hsq : (signed a)^2 ≤ (coefficients a)^2 := by
        rw [show (signed a)^2 = (sign a)^2 * (coefficients a)^2 by unfold signed; ring]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hsg (sq_nonneg (coefficients a))
      exact mul_le_mul_of_nonneg_left hsq (hw a).le
    have hnon : 0 ≤ ∑ a ∈ s, (sourceWeight a)⁻¹ :=
      Finset.sum_nonneg fun a _ => inv_nonneg.mpr (hw a).le
    calc
      _ ≤ meshWeight b * ((∑ a ∈ s, (sourceWeight a)⁻¹) * (∑ a ∈ s, g a)) :=
        mul_le_mul_of_nonneg_left
          (hc.trans (mul_le_mul_of_nonneg_left hnorm hnon)) (hm b)
      _ = (meshWeight b * ∑ a ∈ s, (sourceWeight a)⁻¹) * ∑ a ∈ s, g a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hC b)
        (Finset.sum_nonneg fun a _ => mul_nonneg (hw a).le (sq_nonneg _))
  calc
    _ ≤ ∑ b, C * ∑ a ∈ Finset.univ.filter (fun a => fold a = b), g a :=
      Finset.sum_le_sum fun b _ => hlocal b
    _ = C * ∑ a, g a := by
      rw [← Finset.mul_sum, Finset.sum_fiberwise]

end OMA.S_mo_250904

open OMA.S_mo_250904

theorem OMA.solution : type_of% @OMA.S_mo_250904.main := by
  exact ⟨midpoint_period, midpoint_reflect, midpoint_stencil, frequencyWeight_mono,
    frequencyWeight_block, fold_energy⟩
