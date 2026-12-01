import Mathlib

/-! Irreducibility for the arbitrary-degree signed-path extension to MathOverflow 40465.
The proof compares the real parts of all roots with their sum, with multiplicities. -/

namespace SignedPathDegree
open Polynomial

noncomputable section

def trinomial {R : Type*} [Ring R] (n : ℕ) (q : R) : R[X] :=
  X^(n+1) - C q * X^n + 1

private theorem degree_tri {R : Type*} [CommRing R] [IsDomain R] (n : ℕ) (q : R) :
    (trinomial n q).natDegree = n+1 := by
  unfold trinomial
  compute_degree <;> simp_all

private theorem monic_tri {R : Type*} [CommRing R] [IsDomain R] (n : ℕ) (q : R) : (trinomial n q).Monic := by
  change (trinomial n q).coeff (trinomial n q).natDegree = 1
  rw [degree_tri]
  simp [trinomial,coeff_one]

private theorem unit_product (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ < 1) :
    ‖s.prod‖ ≤ 1 ∧ (s ≠ 0 → ‖s.prod‖ < 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hz := h z (Multiset.mem_cons_self ..)
    have hs := (ih (fun w hw => h w (Multiset.mem_cons_of_mem hw))).1
    have hp : ‖z‖*‖s.prod‖ < 1 := by
      calc
        _ ≤ ‖z‖*1 := mul_le_mul_of_nonneg_left hs (norm_nonneg _)
        _ < 1 := by simpa using hz
    simp [hp,hp.le]

private theorem trace_lower (s : Multiset ℂ) (h : ∀ z ∈ s, -1 ≤ z.re) :
    -(s.card : ℝ) ≤ s.sum.re := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hz := h z (Multiset.mem_cons_self ..)
    have hs := ih (fun w hw => h w (Multiset.mem_cons_of_mem hw))
    simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.sum_cons, Complex.add_re]
    linarith

private theorem factor_trace (q : ℕ) (s : Multiset ℂ) (hs : s ≠ 0) (hprod : 1 ≤ ‖s.prod‖)
    (hroots : ∀ z ∈ s, 1 ≤ ‖z‖ → (q:ℝ)-1 ≤ z.re) :
    (q:ℝ) ≤ s.sum.re+s.card := by
  have outer : ∃ z ∈ s, 1 ≤ ‖z‖ := by
    by_contra! h
    exact (not_lt_of_ge hprod) ((unit_product s h).2 hs)
  obtain ⟨z,hz,hl⟩ := outer
  obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem hz
  subst s
  have hz' := hroots z (Multiset.mem_cons_self ..) hl
  have ht' := trace_lower t (fun w hw => by
    by_cases h : 1 ≤ ‖w‖
    · have := hroots w (Multiset.mem_cons_of_mem hw) h
      linarith [show 0 ≤ (q:ℝ) by positivity]
    · have := Complex.abs_re_le_norm w
      rw [abs_le] at this
      linarith [this.1])
  simp only [Multiset.sum_cons, Complex.add_re,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
  linarith

private theorem root_near (n q : ℕ) (z : ℂ) (hz : (trinomial n (q:ℂ)).IsRoot z)
    (hl : 1 ≤ ‖z‖) : (q:ℝ)-1 ≤ z.re := by
  have eq : z^n*((q:ℂ)-z) = 1 := by
    simp [Polynomial.IsRoot,trinomial,pow_succ] at hz
    linear_combination -hz
  have he := congrArg (fun w : ℂ => ‖w‖) eq
  simp only [norm_mul,norm_pow,norm_one] at he
  have hh := one_le_pow₀ hl (n := n)
  have hnd : ‖(q:ℂ)-z‖ ≤ 1 := by nlinarith [norm_nonneg ((q:ℂ)-z)]
  have hr := Complex.abs_re_le_norm ((q:ℂ)-z)
  simp only [Complex.sub_re,Complex.natCast_re] at hr
  exact sub_le_iff_le_add.mp (le_trans (le_abs_self _) (hr.trans hnd)) |> fun h => by linarith

private def complexify (f : ℤ[X]) := f.map (Int.castRingHom ℂ)

private theorem integral_trace (n q : ℕ) (f : ℤ[X]) (hm : f.Monic) (hd : f.natDegree ≠ 0)
    (hc : f.coeff 0 = 1 ∨ f.coeff 0 = -1) (hdiv : f ∣ trinomial n (q:ℤ)) :
    (q:ℝ) ≤ (complexify f).roots.sum.re + (complexify f).roots.card := by
  let F := complexify f
  have hF : F.Monic := hm.map _
  have hS : F.Splits := IsAlgClosed.splits _
  apply factor_trace
  · intro he
    apply hd
    have hc := hS.natDegree_eq_card_roots
    rw [he,Multiset.card_zero] at hc
    simpa [F,complexify,hm.natDegree_map] using hc
  · have eq := congrArg (fun z : ℂ => ‖z‖) (hS.coeff_zero_eq_prod_roots_of_monic hF)
    have h1 : ‖F.coeff 0‖ = 1 := by
      rcases hc with h|h <;> simp [F,complexify,coeff_map,h]
    simpa [norm_mul,h1] using eq.le
  · intro z hz hl
    apply root_near n q z _ hl
    have hr := (mem_roots hF.ne_zero).mp hz
    apply hr.dvd
    obtain ⟨g,hg⟩ := hdiv
    use complexify g
    have hmap := congrArg complexify hg
    simpa [F,complexify,trinomial] using hmap

/-- A sufficient irreducibility bound obtained only from root products and traces. -/
theorem irreducible_trinomial (n q : ℕ) (hn : 0 < n) (hq : n+1 < q) :
    Irreducible (trinomial n (q:ℚ)) := by
  let P := trinomial n (q:ℤ)
  have hm : P.Monic := monic_tri _ _
  have hpc : complexify P = trinomial n (q:ℂ) := by simp [P,complexify,trinomial]
  suffices hi : Irreducible P by
    have hc := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hi
    simpa [P,trinomial] using hc
  apply hm.irreducible_iff_natDegree.mpr
  refine ⟨?_,?_⟩
  · intro h
    have hh := congrArg Polynomial.natDegree h
    simp [P,degree_tri] at hh
  intro f g hf hg he
  by_contra! bad
  have hc : f.coeff 0 * g.coeff 0 = 1 := by
    have hz := congrArg (fun p : ℤ[X] => p.coeff 0) he
    simpa [P,trinomial,coeff_X_pow,coeff_C_mul_X_pow,Ne.symm hn.ne'] using hz
  have hft := integral_trace n q f hf bad.1 (Int.eq_one_or_neg_one_of_mul_eq_one hc) ⟨g,he.symm⟩
  have gc : g.coeff 0 * f.coeff 0 = 1 := (mul_comm ..).trans hc
  have hgt := integral_trace n q g hg bad.2 (Int.eq_one_or_neg_one_of_mul_eq_one gc)
    ⟨f,by rw [mul_comm,he]⟩
  let T := trinomial n (q:ℂ)
  have hT : T.Splits := IsAlgClosed.splits _
  have roots_eq : T.roots = (complexify f).roots + (complexify g).roots := by
    change (trinomial n (q:ℂ)).roots = _
    rw [← hpc,← he]
    simp only [complexify,Polynomial.map_mul]
    exact roots_mul (mul_ne_zero ((hf.map _).ne_zero) ((hg.map _).ne_zero))
  have trace : T.roots.sum = (q:ℂ) := by
    have ht := hT.nextCoeff_eq_neg_sum_roots_of_monic (monic_tri _ _)
    have next : T.nextCoeff = -(q:ℂ) := by
      unfold T nextCoeff
      rw [degree_tri]
      simp [trinomial,coeff_X_pow,coeff_one,hn.ne']
    rw [next] at ht
    exact neg_injective ht.symm
  have deg : T.roots.card = n+1 := hT.natDegree_eq_card_roots.symm.trans (degree_tri ..)
  rw [roots_eq,Multiset.sum_add] at trace
  rw [roots_eq,Multiset.card_add] at deg
  have re := congrArg Complex.re trace
  simp only [Complex.add_re,Complex.natCast_re] at re
  have degree_cast : ((complexify f).roots.card : ℝ) + (complexify g).roots.card = (n:ℝ)+1 := by exact_mod_cast deg
  have hq' : (n:ℝ)+1 < q := by exact_mod_cast hq
  linarith

/-- The polynomial of the signed-window construction has the full claimed algebraic degree. -/
theorem signed_path_irreducible (m : ℕ) (hm : 2 ≤ m) :
    Irreducible ((X:ℚ[X])^m - C ((3:ℚ)^(2*(m-1))) * X^(m-1) + 1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have big (j : ℕ) (hj : 0 < j) : j+1 < 3^(2*j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hz : j=0
      · subst j; decide
      · have H := ih (by omega)
        rw [Nat.mul_succ,pow_add]
        omega
  have h := irreducible_trinomial n (3^(2*n)) (by omega) (big n (by omega))
  simpa [trinomial] using h

#print axioms signed_path_irreducible

/-- Every root in a characteristic-zero field generates an extension of exact degree `m`. -/
theorem signed_path_root_degree {K : Type*} [Field K] [CharZero K] (m : ℕ) (hm : 2 ≤ m)
    (y : K) (hy : y^m - (3:K)^(2*(m-1))*y^(m-1)+1=0) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({y} : Set K)) = m := by
  let P : ℚ[X] := X^m - C ((3:ℚ)^(2*(m-1))) * X^(m-1) + 1
  have he : aeval y P=0 := by simpa [P] using hy
  have hP : P=trinomial (m-1) ((3:ℚ)^(2*(m-1))) := by
    have eq : m-1+1=m := by omega
    simp [P,trinomial,eq]
  have hM : P.Monic := hP ▸ monic_tri _ _
  have hmin := minpoly.eq_of_irreducible_of_monic (signed_path_irreducible m hm) he hM
  rw [IntermediateField.adjoin.finrank (show IsIntegral ℚ y from ⟨P,hM,he⟩), ← hmin]
  change P.natDegree=m
  rw [hP,degree_tri]
  omega

#print axioms signed_path_root_degree

/-- The fractional-linear transformation relating the generating-function value `v` to its
auxiliary root `y` preserves the full degree. The relation follows from
`T=q/y`, `H=T/(m-(m-1)*T)` and `v=3*(H-1)`. -/
theorem signed_path_value_degree {K : Type*} [Field K] [CharZero K] (m : ℕ) (hm : 2 ≤ m)
    (y v : K) (hy : y^m - (3:K)^(2*(m-1))*y^(m-1)+1=0)
    (hv : (v+3)*((m:K)*y-((m-1:ℕ):K)*3^(2*(m-1))) = 3*3^(2*(m-1))) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({v} : Set K)) = m := by
  let q : K := 3^(2*(m-1))
  let d := (m:K)*y-((m-1:ℕ):K)*q
  change (v+3)*d=3*q at hv
  have h3 : (3:K) ≠ 0 := by norm_num
  have hq : q ≠ 0 := pow_ne_zero _ h3
  have hvd : (v+3)*d ≠ 0 := hv ▸ mul_ne_zero h3 hq
  have hv3 := left_ne_zero_of_mul hvd
  have hd := right_ne_zero_of_mul hvd
  have hm' : (m:K) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have mem3 (E : IntermediateField ℚ K) : (3:K) ∈ E := by exact_mod_cast E.natCast_mem 3
  have qmem (E : IntermediateField ℚ K) : q ∈ E := pow_mem (mem3 E) _
  have ev : v=3*q/d-3 := by
    have := (eq_div_iff hd).2 hv
    linear_combination this
  have ey : y=(3*q/(v+3)+((m-1:ℕ):K)*q)/(m:K) := by
    apply (eq_div_iff hm').2
    have he : d=3*q/(v+3) := (eq_div_iff hv3).2 ((mul_comm ..).trans hv)
    unfold d at he
    linear_combination he
  have fields : IntermediateField.adjoin ℚ ({v}:Set K) = IntermediateField.adjoin ℚ ({y}:Set K) := by
    apply le_antisymm <;> apply IntermediateField.adjoin_simple_le_iff.mpr
    · let E := IntermediateField.adjoin ℚ ({y}:Set K)
      have hyy := IntermediateField.mem_adjoin_simple_self ℚ y
      rw [ev]
      exact E.sub_mem (E.div_mem (E.mul_mem (mem3 E) (qmem E))
        (E.sub_mem (E.mul_mem (E.natCast_mem m) hyy) (E.mul_mem (E.natCast_mem _) (qmem E)))) (mem3 E)
    · let E := IntermediateField.adjoin ℚ ({v}:Set K)
      have hvv := IntermediateField.mem_adjoin_simple_self ℚ v
      rw [ey]
      exact E.div_mem (E.add_mem (E.div_mem (E.mul_mem (mem3 E) (qmem E))
        (E.add_mem hvv (mem3 E))) (E.mul_mem (E.natCast_mem _) (qmem E))) (E.natCast_mem _)
  rw [fields]
  exact signed_path_root_degree m hm y hy

#print axioms signed_path_value_degree

end
end SignedPathDegree
