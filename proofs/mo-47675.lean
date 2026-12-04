import OMAStatements.S_mo_47675

/-! Source: Pascal Orosco, https://mathoverflow.net/questions/47675 (CC BY-SA 2.5),
and Bretthorst (1992), https://bayes.wustl.edu/glb/deconvolution.pdf.
Credit: @thomasharvey94. -/
open Finset Filter Matrix OMA.S_mo_47675
open scoped Topology BigOperators Matrix
noncomputable section
namespace GridRefinementProof


theorem green_diff (m k i : ℤ) (hm : 0 ≤ m) :
    2*G m k i - G m (k-1) i - G m (k+1) i = if k=i then 1 else 0 := by
  have hd : (m:ℝ) + L + R ≠ 0 := by unfold L R; positivity
  by_cases h : k=i
  · subst i
    simp only [G, min_self, max_self, if_true, min_eq_left (by linarith : (k:ℝ)-1 ≤ k),
      max_eq_right (by linarith : (k:ℝ)-1 ≤ k),min_eq_right (by linarith : (k:ℝ) ≤ k+1),
      max_eq_left (by linarith : (k:ℝ) ≤ k+1)]
    field_simp; ring
  · rw [if_neg h]
    rcases lt_or_gt_of_ne h with h | h
    · have hki : (k:ℝ)+1 ≤ i := by exact_mod_cast (by omega : k+1 ≤ i)
      simp only [G,min_eq_left (by linarith : (k:ℝ) ≤ i),max_eq_right (by linarith : (k:ℝ) ≤ i),
        min_eq_left (by linarith : (k:ℝ)-1 ≤ i),max_eq_right (by linarith : (k:ℝ)-1 ≤ i),
        min_eq_left hki,max_eq_right hki]
      ring
    · have hik : (i:ℝ) ≤ k-1 := by exact_mod_cast (by omega : i ≤ k-1)
      simp only [G,min_eq_right (by linarith : (i:ℝ) ≤ k),max_eq_left (by linarith : (i:ℝ) ≤ k),
        min_eq_right (by linarith : (i:ℝ) ≤ k+1),max_eq_left (by linarith : (i:ℝ) ≤ k+1),
        min_eq_right hik,max_eq_left hik]
      ring

theorem green_boundary (m i : ℕ) (hi : i ≤ m) :
    G m (-1) i = (999/1000 : ℝ)*G m 0 i ∧ G m (m+1) i = G m m i/b := by
  have hi' : (i:ℝ) ≤ m := by exact_mod_cast hi
  have hi0 : 0 ≤ (i:ℝ) := by positivity
  simp only [G, min_eq_left (by linarith : (-1:ℝ) ≤ i),max_eq_right (by linarith : (-1:ℝ) ≤ i),
    min_eq_left hi0,max_eq_right hi0,min_eq_right hi',max_eq_left hi',
    min_eq_right (by linarith : (i:ℝ) ≤ m+1),max_eq_left (by linarith : (i:ℝ) ≤ m+1),L,R,b]
  constructor <;> ring

theorem prefix_sum (a c d : ℝ) (n : ℕ) :
    (∑ j ∈ range n, (a*j^2+c*j+d)) = powerSum a c d n := by
  induction n with
  | zero => simp [powerSum]
  | succ n ih => rw [sum_range_succ, ih]; push_cast; unfold powerSum; ring

theorem prefix_band (a c d : ℝ) {n k : ℕ} (h : n ≤ k) :
    (∑ j ∈ Ico n k, (a*j^2+c*j+d)) = powerSum a c d k - powerSum a c d n := by
  rw [sum_Ico_eq_sub _ h, prefix_sum, prefix_sum]

theorem solve_physical (m k : ℕ) (hk : k ≤ m) (z : ℕ → ℝ) :
    2*potential m z k - potential m z (k-1) - potential m z (k+1) = z k := by
  have h : ∀ i : ℕ, (2*G m k i - G m (k-1) i - G m (k+1) i) = if k=i then 1 else 0 := by
    intro i
    simpa only [Int.cast_natCast, Int.ofNat_inj] using green_diff (m:ℤ) (k:ℤ) (i:ℤ) (by omega)
  simp only [potential, mul_sum, ← sum_sub_distrib]
  calc
    _ = ∑ i ∈ range (m+1), (2*G m k i - G m (k-1) i - G m (k+1) i)*z i := by
      apply sum_congr rfl; intro i _; ring
    _ = z k := by simp [h,mem_range.mpr (by omega : k < m+1)]

theorem solve_boundary (m : ℕ) (z : ℕ → ℝ) :
    potential m z (-1) = (999/1000 : ℝ)*potential m z 0 ∧
      potential m z (m+1) = potential m z m/b := by
  constructor
  · rw [potential,potential,mul_sum]; apply sum_congr rfl
    intro i hi
    rw [(green_boundary m i (by have := mem_range.mp hi; omega)).1]; ring
  · rw [potential,potential,Finset.sum_div]; apply sum_congr rfl
    intro i hi
    rw [(green_boundary m i (by have := mem_range.mp hi; omega)).2]; ring

theorem correct_recovery (m : ℕ) (z : ℕ → ℝ) (left right : ℝ) :
    let u := recover m z left right
    (u (-1) - (999/1000 : ℝ)*u 0 = left) ∧ (u m-b*u (m+1) = right) ∧
    ∀ k : ℕ, k ≤ m → 2*u k-u (k-1)-u (k+1) = z k := by
  let w := fun i : ℕ => z i + (if i=0 then left else 0) - (if i=m then right/b else 0)
  obtain ⟨hL,hR⟩ := solve_boundary m w
  have hm : 0 ≤ (m:ℝ) := by positivity
  have hb : b ≠ 0 := by norm_num [b]
  dsimp only
  constructor
  · simp only [recover,show (0:ℝ) ≠ -1 by norm_num,show (-1:ℝ) ≠ m+1 by linarith,
      show (0:ℝ) ≠ m+1 by linarith,if_true,if_false,sub_zero,add_zero]
    change potential m w (-1)+left-(999/1000 : ℝ)*potential m w 0 = left
    linarith
  constructor
  · simp only [recover,show (m:ℝ) ≠ -1 by linarith,show (m:ℝ) ≠ m+1 by linarith,
      show (m:ℝ)+1 ≠ -1 by linarith,if_true,if_false,sub_zero,add_zero]
    change potential m w m-b*(potential m w (m+1)-right/b) = right
    rw [hR]; field_simp; ring
  · intro k hk
    have hk' : (k:ℝ) ≤ m := by exact_mod_cast hk
    have hk0 : 0 ≤ (k:ℝ) := by positivity
    have hs := solve_physical m k hk w
    have ha : ((k:ℝ)-1=-1) ↔ k=0 := by
      constructor
      · intro h; exact_mod_cast (by linarith : (k:ℝ)=0)
      · rintro rfl; simp
    have hz : ((k:ℝ)+1=m+1) ↔ k=m := by
      constructor
      · intro h; exact_mod_cast (by linarith : (k:ℝ)=m)
      · rintro rfl; simp
    simp only [recover,show (k:ℝ) ≠ -1 by linarith,show (k:ℝ) ≠ m+1 by linarith,show (k:ℝ)-1 ≠ m+1 by linarith,
      show (k:ℝ)+1 ≠ -1 by linarith,ha,hz,if_false,sub_zero,add_zero]
    change 2*potential m w k - (potential m w (k-1) + (if k=0 then left else 0)) -
      (potential m w (k+1)-(if k=m then right/b else 0)) = z k
    dsimp only [w] at hs
    linarith

theorem cov_fast (m k l : ℕ) (hkl : k ≤ l) (hlm : l ≤ m) : cov m k l = fast m k l := by
  let U := (m:ℝ) + R
  let D := (m:ℝ) + L + R
  have hD : D ≠ 0 := by dsimp [D,L,R]; positivity
  have hkl' : (k:ℝ) ≤ l := by exact_mod_cast hkl
  have hlm' : (l:ℝ) ≤ m := by exact_mod_cast hlm
  have first : (∑ i ∈ range (k+1), G m k i * G m l i) =
      ((U-k)*(U-l)/D^2)*powerSum 1 (2*L) (L^2) (k+1) := by
    have hp := prefix_sum 1 (2*L) (L^2) (k+1)
    push_cast at hp
    rw [← hp, mul_sum]
    apply sum_congr rfl
    intro i hi
    have hik : (i:ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    have hil : (i:ℝ) ≤ l := hik.trans hkl'
    simp only [G,min_eq_right hik,max_eq_left hik,min_eq_right hil,max_eq_left hil]
    dsimp [U,D]; field_simp [show (m:ℝ)+L+R≠0 from hD]; ring
  have middle : (∑ i ∈ Ico (k+1) (l+1), G m k i * G m l i) =
      ((k+L)*(U-l)/D^2)*(powerSum (-1) (U-L) (U*L) (l+1)-powerSum (-1) (U-L) (U*L) (k+1)) := by
    have hp := prefix_band (-1) (U-L) (U*L) (Nat.succ_le_succ hkl)
    push_cast at hp
    rw [← hp, mul_sum]
    apply sum_congr rfl
    intro i hi
    have ha := mem_Ico.mp hi
    have hki : (k:ℝ) ≤ i := by exact_mod_cast (by omega : k ≤ i)
    have hil : (i:ℝ) ≤ l := by exact_mod_cast (by omega : i ≤ l)
    simp only [G,min_eq_left hki,max_eq_right hki,min_eq_right hil,max_eq_left hil]
    dsimp [U,D]; field_simp [show (m:ℝ)+L+R≠0 from hD]; ring
  have last : (∑ i ∈ Ico (l+1) (m+1), G m k i * G m l i) =
      ((k+L)*(l+L)/D^2)*(powerSum 1 (-2*U) (U^2) (m+1)-powerSum 1 (-2*U) (U^2) (l+1)) := by
    have hp := prefix_band 1 (-2*U) (U^2) (Nat.succ_le_succ hlm)
    push_cast at hp
    rw [← hp, mul_sum]
    apply sum_congr rfl
    intro i hi
    have ha := mem_Ico.mp hi
    have hli : (l:ℝ) ≤ i := by exact_mod_cast (by omega : l ≤ i)
    have hki := hkl'.trans hli
    simp only [G,min_eq_left hki,max_eq_right hki,min_eq_left hli,max_eq_right hli]
    dsimp [U,D]; field_simp [show (m:ℝ)+L+R≠0 from hD]; ring
  have hsum : (∑ i ∈ range (m+1), G m k i * G m l i) =
      (∑ i ∈ range (k+1), G m k i * G m l i) +
      (∑ i ∈ Ico (k+1) (l+1), G m k i * G m l i) + (∑ i ∈ Ico (l+1) (m+1), G m k i * G m l i) := by
    rw [sum_range_add_sum_Ico _ (Nat.succ_le_succ hkl),sum_range_add_sum_Ico _ (Nat.succ_le_succ hlm)]
  have hk0 : 0 ≤ (k:ℝ) := by positivity
  have hl0 : 0 ≤ (l:ℝ) := by positivity
  have hkm' := hkl'.trans hlm'
  rw [cov,hsum,first,middle,last]
  simp only [fast, G, min_eq_right hk0,max_eq_left hk0,min_eq_right hl0,max_eq_left hl0,
    min_eq_left hkm',max_eq_right hkm',min_eq_left hlm',max_eq_right hlm']
  dsimp [U,D]; field_simp [show (m:ℝ)+L+R≠0 from hD]; ring

def normA (h : ℝ) := ((3004006004001)*h^3 + (3015012512006/3)*h^2 + (1002500001)*h^1 + (1000000/3)*h^0) / (1+2001*h)^2
def normB (h : ℝ) := ((3004002000000)*h^3 + (3015010001000/3)*h^2 + (1001500500)*h^1 + (500500/3)*h^0) / (1+2001*h)^2
def normD (h : ℝ) := ((3004006004001)*h^3 + (6030019032013/6)*h^2 + (2007004003/2)*h^1 + (1002001/3)*h^0) / (1+2001*h)^2
def normE (h : ℝ) := ((3004002000000)*h^4 + (3015011250500/3)*h^3 + (1252375375)*h^2 + (3001625/6)*h^1 + (125/2)*h^0) / (1+2001*h)^2
def normF (h : ℝ) := ((3004002000000)*h^4 + (12060039010001/12)*h^3 + (5011505501/4)*h^2 + (24035011/48)*h^1 + (1001/16)*h^0) / (1+2001*h)^2
def normJ (h : ℝ) := ((3004002000000)*h^5 + (12060044008001/12)*h^4 + (12024009335/8)*h^3 + (6673335/8)*h^2 + (3335/16)*h^1 + (1/48)*h^0) / (1+2001*h)^2

theorem normalized_A (m : ℝ) (hm : 0 < m) : (fast m 0 0 + 1) / m^1 = normA m⁻¹ := by
  have hd : m + 1000 + 1001 ≠ 0 := by linarith
  have he : 1 + 2001*m⁻¹ ≠ 0 := by positivity
  simp only [fast, powerSum, normA, L, R, b]
  field_simp [hm.ne',hd,he] <;> ring

theorem normalized_B (m : ℝ) (hm : 0 < m) : (fast m 0 m) / m^1 = normB m⁻¹ := by
  have hd : m + 1000 + 1001 ≠ 0 := by linarith
  have he : 1 + 2001*m⁻¹ ≠ 0 := by positivity
  simp only [fast, powerSum, normB, L, R, b]
  field_simp [hm.ne',hd,he] <;> ring

theorem normalized_D (m : ℝ) (hm : 0 < m) : (fast m m m + 1) / m^1 = normD m⁻¹ := by
  have hd : m + 1000 + 1001 ≠ 0 := by linarith
  have he : 1 + 2001*m⁻¹ ≠ 0 := by positivity
  simp only [fast, powerSum, normD, L, R, b]
  field_simp [hm.ne',hd,he] <;> ring

theorem normalized_E (m : ℝ) (hm : 0 < m) : (fast m 0 (m/2)) / m^2 = normE m⁻¹ := by
  have hd : m + 1000 + 1001 ≠ 0 := by linarith
  have he : 1 + 2001*m⁻¹ ≠ 0 := by positivity
  simp only [fast, powerSum, normE, L, R, b]
  field_simp [hm.ne',hd,he] <;> ring

theorem normalized_F (m : ℝ) (hm : 0 < m) : (fast m (m/2) m) / m^2 = normF m⁻¹ := by
  have hd : m + 1000 + 1001 ≠ 0 := by linarith
  have he : 1 + 2001*m⁻¹ ≠ 0 := by positivity
  simp only [fast, powerSum, normF, L, R, b]
  field_simp [hm.ne',hd,he] <;> ring

theorem normalized_J (m : ℝ) (hm : 0 < m) : (fast m (m/2) (m/2)) / m^3 = normJ m⁻¹ := by
  have hd : m + 1000 + 1001 ≠ 0 := by linarith
  have he : 1 + 2001*m⁻¹ ≠ 0 := by positivity
  simp only [fast, powerSum, normJ, L, R, b]
  field_simp [hm.ne',hd,he] <;> ring

private theorem blend_add (m u v) (F H : ℕ → ℕ → ℝ) :
    blend m u v (fun k l => F k l + H k l) = blend m u v F + blend m u v H := by
  simp [blend,mul_add,sum_add_distrib]

private theorem blend_sum (m u v) (s : Finset ℕ) (F : ℕ → ℕ → ℕ → ℝ) :
    blend m u v (fun k l => ∑ i ∈ s, F i k l) = ∑ i ∈ s, blend m u v (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [blend]
  | insert a s ha ih => simp only [sum_insert ha,blend_add,ih]

private theorem blend_product (m u v) (p q : ℕ → ℝ) :
    blend m u v (fun k l => p k*q l) =
      (∑ k ∈ range (m+1), u k*p k)*(∑ l ∈ range (m+1), v l*q l) := by
  unfold blend
  rw [sum_mul]
  apply sum_congr rfl; intro k _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl; intro l _; ring

private theorem blend_div (m u v) (C : ℕ → ℕ → ℝ) (r : ℝ) :
    blend m u v (fun k l => C k l/r) = blend m u v C/r := by
  simp only [blend,sum_div,mul_div_assoc]

theorem convolution_gram (m : ℕ) (u v : ℕ → ℝ) :
    blend m u v (cov m) = (∑ i ∈ range (m+1), filtered m u i * filtered m v i) +
        filtered m u 0 * filtered m v 0 + filtered m u m * filtered m v m / b^2 := by
  change blend m u v (fun k l => _ + _ + _) = _
  rw [blend_add,blend_add,blend_sum,blend_product,blend_div,blend_product]
  simp only [blend_product,filtered,Nat.cast_zero]

theorem common_units {N : ℕ} (y c : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (r j s : ℝ)
    (hs : 0 < s) (hdet : (A+r • (1 : Matrix (Fin N) (Fin N) ℝ)).det ≠ 0) :
    filterParameters y (s*r) (s • A) (s • c) (s*j) = filterParameters y r A c j := by
  letI := invertibleOfNonzero hs.ne'
  have hh : s • A + (s*r) • (1 : Matrix (Fin N) (Fin N) ℝ) = s • (A+r • 1) := by
    rw [smul_add,smul_smul]
  simp only [filterParameters,hh,Matrix.inv_smul _ s (isUnit_iff_ne_zero.mpr hdet),invOf_eq_inv,
    Matrix.smul_mulVec,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  congr 1 <;> field_simp [hs.ne'] <;> ring

private theorem dot_tendsto {N : ℕ} {u v : ℕ → Fin N → ℝ} {a b : Fin N → ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun n => u n ⬝ᵥ v n) atTop (𝓝 (a ⬝ᵥ b)) := by
  exact tendsto_finsetSum _ (fun i _ => (tendsto_pi_nhds.mp hu i).mul (tendsto_pi_nhds.mp hv i))

private theorem mulvec_tendsto {N : ℕ} {T : ℕ → Matrix (Fin N) (Fin N) ℝ} {U : Matrix (Fin N) (Fin N) ℝ}
    {v : ℕ → Fin N → ℝ} {c : Fin N → ℝ} (ht : Tendsto T atTop (𝓝 U)) (hv : Tendsto v atTop (𝓝 c)) :
    Tendsto (fun n => T n *ᵥ v n) atTop (𝓝 (U *ᵥ c)) := by
  exact tendsto_pi_nhds.mpr (fun i => dot_tendsto (tendsto_pi_nhds.mp ht i) hv)

theorem filter_limit {N : ℕ} (y : Fin N → ℝ)
    (η j : ℕ → ℝ) (A : ℕ → Matrix (Fin N) (Fin N) ℝ) (c : ℕ → Fin N → ℝ)
    (A₀ : Matrix (Fin N) (Fin N) ℝ) (c₀ : Fin N → ℝ) (j₀ : ℝ)
    (hr : Tendsto η atTop (𝓝 0)) (hA : Tendsto A atTop (𝓝 A₀))
    (hc : Tendsto c atTop (𝓝 c₀)) (hj : Tendsto j atTop (𝓝 j₀)) (hd : A₀.det ≠ 0) :
    Tendsto (fun n => filterParameters y (η n) (A n) (c n) (j n)) atTop
      (𝓝 (filterParameters y 0 A₀ c₀ j₀)) := by
  have hmat : Tendsto (fun n => A n + η n • (1 : Matrix (Fin N) (Fin N) ℝ)) atTop (𝓝 A₀) := by
    simpa using hA.add (hr.smul (tendsto_const_nhds (x:= (1 : Matrix (Fin N) (Fin N) ℝ))))
  have hinv : ContinuousAt Ring.inverse A₀.det := by simpa [Ring.inverse_eq_inv] using (continuousAt_inv₀ hd)
  have hpinv := (continuousAt_matrix_inv A₀ hinv).tendsto.comp hmat
  have ha := mulvec_tendsto hpinv (tendsto_const_nhds (x:=y))
  have hb := mulvec_tendsto hpinv hc
  have hμ := dot_tendsto hc ha
  have hq := ((dot_tendsto (tendsto_const_nhds (x:=y)) ha).mul (hj.sub (dot_tendsto hc hb))).div_const ((N:ℝ)-1)
  simpa [filterParameters,Function.comp_def] using hμ.prodMk_nhds hq

def det (h : ℝ) := normA h * normD h - normB h^2
def res (h : ℝ) := (normA h + normD h - 2*normB h) / det h

def midLocation (h : ℝ) := pointLocation (normA h) (normB h) (normD h) (normE h) (normF h)
def midScale (h : ℝ) := pointScaleSq (normA h) (normB h) (normD h) (normE h) (normF h) (normJ h)
def endLocation (h : ℝ) := 1 - h*(normD h - normB h)/det h
def endScale (h : ℝ) := h*res h*(1-h*normD h/det h)

private theorem rescale_mid {m a b d e f j : ℝ} (hm : m ≠ 0) :
    pointLocation (m*a) (m*b) (m*d) (m^2*e) (m^2*f) / m = pointLocation a b d e f ∧
    pointScaleSq (m*a) (m*b) (m*d) (m^2*e) (m^2*f) (m^3*j) / m^2 = pointScaleSq a b d e f j := by
  have hd : (m*a)*(m*d)-(m*b)^2 = m^2*(a*d-b^2) := by ring
  simp only [pointLocation, pointScaleSq, hd]
  by_cases hp : a*d-b^2 = 0
  · simp [hp]
  · constructor <;> field_simp [hm,hp] <;> ring

private theorem rescale_end {m a b d : ℝ} (hm : m ≠ 0) (hp : a*d-b^2 ≠ 0) :
    pointLocation (m*a) (m*b) (m*d) (m*a-1) (m*b) = 1-m⁻¹*(d-b)/(a*d-b^2) ∧
    pointScaleSq (m*a) (m*b) (m*d) (m*a-1) (m*b) (m*a-1) =
      m⁻¹*((a+d-2*b)/(a*d-b^2))*(1-m⁻¹*d/(a*d-b^2)) := by
  have hd : (m*a)*(m*d)-(m*b)^2 = m^2*(a*d-b^2) := by ring
  simp only [pointLocation, pointScaleSq, hd]
  have hp' : d*a-b^2 ≠ 0 := by rwa [mul_comm d a]
  constructor <;> field_simp [hm,hp,hp'] <;> ring_nf <;> field_simp [hm,hp,hp'] <;> ring

private theorem conv_inv : Tendsto (fun n : ℕ => (2*(n:ℝ))⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (2:ℝ)*n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  exact tendsto_inv_atTop_zero.comp h

private theorem contA : ContinuousAt normA 0 := by unfold normA; fun_prop (disch := norm_num)
private theorem contB : ContinuousAt normB 0 := by unfold normB; fun_prop (disch := norm_num)
private theorem contD : ContinuousAt normD 0 := by unfold normD; fun_prop (disch := norm_num)
private theorem contE : ContinuousAt normE 0 := by unfold normE; fun_prop (disch := norm_num)
private theorem contF : ContinuousAt normF 0 := by unfold normF; fun_prop (disch := norm_num)
private theorem contJ : ContinuousAt normJ 0 := by unfold normJ; fun_prop (disch := norm_num)
private theorem det_zero : det 0 ≠ 0 := by norm_num [det,normA,normB,normD]
private theorem contDet : ContinuousAt det 0 := by exact (contA.mul contD).sub (contB.pow 2)
private theorem eventual_det : ∀ᶠ n : ℕ in atTop, det ((2*(n:ℝ))⁻¹) ≠ 0 :=
  (contDet.tendsto.comp conv_inv).eventually_ne det_zero

private theorem limit_functions :
    Tendsto (fun n : ℕ => endLocation ((2*(n:ℝ))⁻¹)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => endScale ((2*(n:ℝ))⁻¹)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => midLocation ((2*(n:ℝ))⁻¹)) atTop (𝓝 ((1/L+1/R)/8)) ∧
    Tendsto (fun n : ℕ => midScale ((2*(n:ℝ))⁻¹)) atTop (𝓝 ((1/L^2-1/(L*R)+1/R^2)/48)) := by
  have c₁ : ContinuousAt endLocation 0 := by
    unfold endLocation
    exact continuousAt_const.sub ((continuousAt_id.mul (contD.sub contB)).div contDet det_zero)
  have c₂ : ContinuousAt endScale 0 := by
    have cr : ContinuousAt res 0 := ((contA.add contD).sub (continuousAt_const.mul contB)).div contDet det_zero
    exact (continuousAt_id.mul cr).mul (continuousAt_const.sub ((continuousAt_id.mul contD).div contDet det_zero))
  have c₃ : ContinuousAt midLocation 0 := by
    exact (((contD.sub contB).mul contE).add ((contA.sub contB).mul contF)).div contDet det_zero
  have c₄ : ContinuousAt midScale 0 := by
    have cr : ContinuousAt res 0 := ((contA.add contD).sub (continuousAt_const.mul contB)).div contDet det_zero
    exact cr.mul (contJ.sub ((((contD.mul (contE.pow 2)).sub (((continuousAt_const.mul contB).mul contE).mul contF)).add (contA.mul (contF.pow 2))).div contDet det_zero))
  have v₁ : endLocation 0 = 1 := by simp [endLocation]
  have v₂ : endScale 0 = 0 := by simp [endScale]
  have v₃ : midLocation 0 = (1/L+1/R)/8 := by norm_num [midLocation,pointLocation,normA,normB,normD,normE,normF,L,R]
  have v₄ : midScale 0 = (1/L^2-1/(L*R)+1/R^2)/48 := by norm_num [midScale,pointScaleSq,normA,normB,normD,normE,normF,normJ,L,R]
  exact ⟨v₁ ▸ c₁.tendsto.comp conv_inv, v₂ ▸ c₂.tendsto.comp conv_inv,
    v₃ ▸ c₃.tendsto.comp conv_inv, v₄ ▸ c₄.tendsto.comp conv_inv⟩

private theorem actuals (n : ℕ) (hn : 0 < n) (hd : det ((2*(n:ℝ))⁻¹) ≠ 0) :
    let h := (2*(n:ℝ))⁻¹
    (parameters (2*n) 0).1 = endLocation h ∧
    (parameters (2*n) 0).2 = endScale h ∧
    (parameters (2*n) n).1 / (2*n:ℝ) = midLocation h ∧
    (parameters (2*n) n).2 / (2*n:ℝ)^2 = midScale h := by
  let m : ℝ := 2*n
  let h := m⁻¹
  have hm : 0 < m := by dsimp [m]; positivity
  have h0 : ((2*n:ℕ):ℝ) = m := by simp [m]
  have hhalf : m/2 = (n:ℝ) := by dsimp [m]; ring
  have ha : cov (2*n) 0 0 = m*normA h - 1 := by
    rw [cov_fast _ _ _ (by omega) (by omega),h0]
    have hh := normalized_A m hm
    simp only [pow_one] at hh
    have hp := (div_eq_iff hm.ne').mp hh
    push_cast
    linarith [mul_comm m (normA h)]
  have hb : cov (2*n) 0 (2*n) = m*normB h := by
    rw [cov_fast _ _ _ (by omega) (by omega),h0]
    simpa only [Nat.cast_zero,pow_one,mul_comm] using (div_eq_iff (pow_ne_zero 1 hm.ne')).mp (normalized_B m hm)
  have hd' : cov (2*n) (2*n) (2*n) = m*normD h - 1 := by
    rw [cov_fast _ _ _ (by omega) (by omega),h0]
    have hp := (div_eq_iff (pow_ne_zero 1 hm.ne')).mp (normalized_D m hm)
    simp only [pow_one] at hp
    linarith [mul_comm m (normD h)]
  have he : cov (2*n) 0 n = m^2*normE h := by
    rw [cov_fast _ _ _ (by omega) (by omega),h0]
    simpa only [Nat.cast_zero,hhalf,mul_comm] using (div_eq_iff (pow_ne_zero 2 hm.ne')).mp (normalized_E m hm)
  have hf : cov (2*n) n (2*n) = m^2*normF h := by
    rw [cov_fast _ _ _ (by omega) (by omega),h0]
    simpa only [hhalf,mul_comm] using (div_eq_iff (pow_ne_zero 2 hm.ne')).mp (normalized_F m hm)
  have hj : cov (2*n) n n = m^3*normJ h := by
    rw [cov_fast _ _ _ (by omega) (by omega),h0]
    simpa only [hhalf,mul_comm] using (div_eq_iff (pow_ne_zero 3 hm.ne')).mp (normalized_J m hm)
  have H := rescale_end (a:=normA h) (b:=normB h) (d:=normD h) hm.ne' hd
  have K := rescale_mid (a:=normA h) (b:=normB h) (d:=normD h) (e:=normE h) (f:=normF h) (j:=normJ h) hm.ne'
  simp only [parameters,ha,hb,hd',he,hf,hj,sub_add_cancel]
  exact ⟨H.1,H.2,K⟩

theorem fixed_regularizer_limits :
    Tendsto (fun n : ℕ => (parameters (2*n) 0).1) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (parameters (2*n) 0).2) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (parameters (2*n) n).1 / (2*n:ℝ)) atTop (𝓝 ((1/L+1/R)/8)) ∧
    Tendsto (fun n : ℕ => (parameters (2*n) n).2 / (2*n:ℝ)^2) atTop (𝓝 ((1/L^2-1/(L*R)+1/R^2)/48)) := by
  have he := eventually_ge_atTop (1:ℕ)
  have ha := (he.and eventual_det).mono (fun n hn => actuals n (by omega) hn.2)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := limit_functions
  exact ⟨h₁.congr' (ha.mono (fun _ h => h.1.symm)), h₂.congr' (ha.mono (fun _ h => h.2.1.symm)),
    h₃.congr' (ha.mono (fun _ h => h.2.2.1.symm)),h₄.congr' (ha.mono (fun _ h => h.2.2.2.symm))⟩

end GridRefinementProof

open GridRefinementProof in
theorem OMA.solution : type_of% @OMA.S_mo_47675.main := by
  exact ⟨correct_recovery, cov_fast, convolution_gram, fixed_regularizer_limits,
    fun _ => common_units, fun _ => filter_limit⟩
