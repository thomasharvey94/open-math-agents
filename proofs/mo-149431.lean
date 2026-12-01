import OMAStatements.S_mo_149431

/-!
# Greedy polynomial interpolation of continuous functions

Source: https://mathoverflow.net/questions/149431
Contributor: @thomasharvey94

At each stage choose any fresh maximizer of the absolute residual and
interpolate at every point selected so far. For an identically zero
residual every fresh point is allowed and interpolation stays exact.
The norm on continuous functions on the compact interval is the supremum
norm. The main conjecture is the source's first, universal continuous
claim. The source also asks a distinct question about inputs with
holomorphic extensions to a neighborhood of the interval.
-/

section
namespace GreedyContinuous
open Finset Set Polynomial
noncomputable section

theorem trajectory_interp_agree (f : X) {v w : ℕ→K} {n : ℕ}
    (h : ∀ i<n,v i=w i) : interp f v n=interp f w n := by
  unfold interp
  simp only [Lagrange.interpolate_apply]
  apply sum_congr rfl
  intro i hi
  have eqi := h i (mem_range.mp hi)
  rw [eqi]
  congr 1
  unfold Lagrange.basis
  apply prod_congr rfl
  intro k hk
  dsimp only
  rw [eqi,h k (mem_range.mp (mem_erase.mp hk).2)]

theorem trajectory_residual_agree (f : X) {v w : ℕ→K} {n : ℕ}
    (h : ∀ i<n,v i=w i) : residual f v n=residual f w n := by
  unfold residual
  rw [trajectory_interp_agree f h]

theorem trajectory_legal_agree (f : X) {v w : ℕ→K} {n : ℕ}
    (h : ∀ i<n,v i=w i) (hv : Legal f v n) : Legal f w n := by
  refine ⟨?_,?_⟩
  · intro a ha b hb eqw
    apply hv.1 ha hb
    rwa [h a (mem_range.mp ha),h b (mem_range.mp hb)]
  · intro i hi x
    rw [←trajectory_residual_agree f (fun k hk => h k (lt_trans hk hi)),←h i hi]
    exact hv.2 i hi x

theorem trajectory_zero_at_node (f : X) (v : ℕ→K) {n i : ℕ}
    (inj : Set.InjOn v (Finset.range n)) (hi : i<n) : residual f v n (v i)=0 := by
  have hi' : Set.InjOn (fun j => (v j).val) (Finset.range n) :=
    fun j hj k hk eqjk => inj hj hk (Subtype.ext eqjk)
  change f (v i)-(interp f v n).eval (v i).val=0
  unfold interp
  rw [Lagrange.eval_interpolate_at_node (fun i => f (v i)) hi' (Finset.mem_range.mpr hi),sub_self]

/-- There is always a fresh maximizer. If the residual vanishes on the
entire interval, every point maximizes it and the finite prefix can be avoided. -/
theorem fresh_maximizer (f : X) (v : ℕ→K) {n : ℕ} (hv : Legal f v n) :
    ∃ a : K,(∀ i<n,v i≠a) ∧ ∀ x : K,|residual f v n x|≤|residual f v n a| := by
  classical
  let _ : Nonempty K := ⟨⟨0,by constructor <;> norm_num⟩⟩
  let _ : Infinite K := Set.infinite_coe_iff.mpr (Set.Icc_infinite (by norm_num : (-1:ℝ)<1))
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (Set.univ : Set K).Nonempty) (residual f v n).continuous.abs.continuousOn
  have mx (x : K) : |residual f v n x|≤|residual f v n a| := ha (Set.mem_univ x)
  by_cases hp : 0 < |residual f v n a|
  · refine ⟨a,?_,mx⟩
    intro i hi eqi
    rw [←eqi,trajectory_zero_at_node f v hv.1 hi,abs_zero] at hp
    exact (lt_irrefl _ hp)
  · obtain ⟨b,hb⟩ := exists_notMem ((Finset.range n).image v)
    refine ⟨b,fun i hi h => hb (mem_image.mpr ⟨i,mem_range.mpr hi,h⟩),?_⟩
    intro x
    exact (mx x).trans ((le_of_not_gt hp).trans (abs_nonneg _))

private def added (v : ℕ→K) (n : ℕ) (a : K) (i : ℕ) := if i=n then a else v i

private theorem legal_added (f : X) {v : ℕ→K} {n : ℕ} {a : K}
    (old : Legal f v n) (fresh : ∀ i<n,v i≠a)
    (mx : ∀ x : K,|residual f v n x|≤|residual f v n a|) :
    Legal f (added v n a) (n+1) := by
  have agree {i : ℕ} (hi : i<n) : added v n a i=v i := if_neg (Nat.ne_of_lt hi)
  constructor
  · intro i hi j hj h
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    by_cases iold : i<n
    · by_cases jold : j<n
      · apply old.1 (mem_range.mpr iold) (mem_range.mpr jold)
        rwa [←agree iold,←agree jold]
      · have je : j=n := by omega
        subst j
        simp [added,Nat.ne_of_lt iold] at h
        exact (fresh i iold h).elim
    · have ie : i=n := by omega
      subst i
      by_cases jold : j<n
      · simp [added,Nat.ne_of_lt jold] at h
        exact (fresh j jold h.symm).elim
      · omega
  · intro i hi x
    by_cases ilt : i<n
    · rw [trajectory_residual_agree f (fun k hk => agree (lt_trans hk ilt)),agree ilt]
      exact old.2 i ilt x
    · have ie : i=n := by omega
      subst i
      rw [trajectory_residual_agree f (fun k hk => agree hk)]
      simpa [added] using mx x

/-- Every continuous real function on the closed interval has an
infinite legal greedy interpolation trajectory, including polynomials. -/
theorem exists_trajectory (f : X) : ∃ v : ℕ→K, ∀ N, Legal f v N := by
  classical
  let base : ℕ→K := fun _ => ⟨0,by constructor <;> norm_num⟩
  let rows (n : ℕ) : {v : ℕ→K // Legal f v n} := Nat.rec
    (motive:=fun n => {v : ℕ→K // Legal f v n}) ⟨base,by simp [Legal]⟩
    (fun n h =>
      let m := fresh_maximizer f h.val h.property
      ⟨added h.val n (Classical.choose m),legal_added f h.property (Classical.choose_spec m).1 (Classical.choose_spec m).2⟩) n
  let v (n : ℕ) := (rows (n+1)).val n
  have step (N i : ℕ) (hi : i<N) : (rows (N+1)).val i=(rows N).val i := by
    change (if i=N then _ else _) = _
    exact if_neg (Nat.ne_of_lt hi)
  have agree (N i : ℕ) (hi : i<N) : (rows N).val i=v i := by
    induction N with
    | zero => omega
    | succ N ih =>
      by_cases old : i<N
      · exact (step N i old).trans (ih old)
      · have eq : N=i := by omega
        subst N
        rfl
  exact ⟨v,fun N => trajectory_legal_agree f (agree N) (rows N).property⟩

end
end GreedyContinuous

end

section

open Filter Set Polynomial Finset
open scoped Topology
namespace GreedyContinuous

private theorem residual_formula (f : X) (v : ℕ → K) (n : ℕ) (x : K) :
    residual f v n x = f x - ∑ i ∈ range n, f (v i) *
      ∏ j ∈ (range n).erase i, ((v i).val - (v j).val)⁻¹ * (x.val - (v j).val) := by
  change f x - Polynomial.eval x.val (interp f v n) = _
  simp only [interp, Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Lagrange.basis, Polynomial.eval_prod,
    Lagrange.basisDivisor, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C]

private theorem residual_tendsto {F : ℕ → X} {f : X} {V : ℕ → ℕ → K} {v : ℕ → K}
    {Z : ℕ → K} {z : K} {n : ℕ} (hF : Tendsto F atTop (𝓝 f))
    (hV : ∀ i, Tendsto (fun b => V b i) atTop (𝓝 (v i)))
    (hZ : Tendsto Z atTop (𝓝 z)) (hv : InjOn v (Finset.range n)) :
    Tendsto (fun b => residual (F b) (V b) n (Z b)) atTop (𝓝 (residual f v n z)) := by
  have ev {a : ℕ → K} {y : K} (h : Tendsto a atTop (𝓝 y)) :
      Tendsto (fun b => F b (a b)) atTop (𝓝 (f y)) :=
    (ContinuousEval.continuous_eval (F := X)).continuousAt.tendsto.comp (hF.prodMk_nhds h)
  have val {a : ℕ → K} {y : K} (h : Tendsto a atTop (𝓝 y)) :
      Tendsto (fun b => (a b).val) atTop (𝓝 y.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp h
  simp only [residual_formula]
  apply (ev hZ).sub
  apply tendsto_finsetSum
  intro i hi
  apply (ev (hV i)).mul
  apply tendsto_finsetProd
  intro j hj
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  have hd : (v i).val - (v j).val ≠ 0 :=
    sub_ne_zero.mpr (fun e => hne (hv hi hj (Subtype.ext e)).symm)
  exact (((val (hV i)).sub (val (hV j))).inv₀ hd).mul ((val hZ).sub (val (hV j)))

private theorem residual_node {f : X} {v : ℕ → K} {i j : ℕ}
    (hv : InjOn v (Finset.range i)) (hj : j < i) : residual f v i (v j) = 0 := by
  change f (v j) - Polynomial.eval (v j).val (interp f v i) = 0
  apply sub_eq_zero.mpr
  symm
  apply Lagrange.eval_interpolate_at_node (s := Finset.range i) (v := fun a => (v a).val)
    (i := j) (fun a => f (v a))
  · exact fun a ha b hb e => hv ha hb (Subtype.ext e)
  · exact mem_range.mpr hj

private theorem legal_limit {F : ℕ → X} {f : X} {V : ℕ → ℕ → K} {v : ℕ → K}
    {N : ℕ} (hF : Tendsto F atTop (𝓝 f))
    (hV : ∀ i, Tendsto (fun b => V b i) atTop (𝓝 (v i)))
    (hnp : ∀ p : ℝ[X], p.degree < ((N-1 : ℕ) : WithBot ℕ) → f ≠ polyMap p)
    (hist : ∀ b, Legal (F b) (V b) N) : Legal f v N := by
  have allPrefixes : ∀ i ≤ N, Legal f v i := by
    intro i
    induction i with
    | zero => simp [Legal]
    | succ i ih =>
      intro hi
      obtain ⟨hv,hprev⟩ := ih (by omega)
      have hmax (x : K) : |residual f v i x| ≤ |residual f v i (v i)| := by
        apply le_of_tendsto_of_tendsto
          (residual_tendsto hF hV (tendsto_const_nhds (x := x)) hv).abs
          (residual_tendsto hF hV (hV i) hv).abs
        exact Eventually.of_forall fun b => (hist b).2 i (by omega) x
      constructor
      · rw [Finset.range_add_one,Finset.coe_insert,Set.injOn_insert (by simp)]
        refine ⟨hv,?_⟩
        rintro ⟨j,hj,he⟩
        have hzero : residual f v i (v i) = 0 := he ▸ residual_node hv (mem_range.mp hj)
        apply hnp (interp f v i)
        · have hd := Lagrange.degree_interpolate_lt (s := Finset.range i)
            (v := fun a => (v a).val) (fun a => f (v a))
            (fun a ha b hb e => hv ha hb (Subtype.ext e))
          simp only [Finset.card_range] at hd
          exact hd.trans_le (by exact_mod_cast (show i ≤ N-1 by omega))
        ext x
        have h := hmax x
        rw [hzero,abs_zero,abs_nonpos_iff] at h
        exact sub_eq_zero.mp h
      · intro j hj x
        rcases Nat.lt_or_eq_of_le (by omega : j ≤ i) with hj|rfl
        · exact hprev j hj x
        · exact hmax x
  exact allPrefixes N le_rfl

theorem large_interior_of_degree {f : X} {N : ℕ} {M : ℝ}
    (hf : ∀ p : ℝ[X], p.degree < (N : WithBot ℕ) → f ≠ polyMap p)
    (h : f ∈ AllLarge M N) : f ∈ interior (AllLarge M N) := by
  classical
  by_contra hnot
  have hc : f ∈ closure (AllLarge M N)ᶜ := by rwa [closure_compl]
  obtain ⟨F,hFbad,hF⟩ := mem_closure_iff_seq_limit.mp hc
  have bad (b : ℕ) : ∃ w, Legal (F b) w N ∧ ‖residual (F b) w N‖ ≤ M := by
    have hb := hFbad b
    simpa [AllLarge] using hb
  choose V hleg hnorm using bad
  obtain ⟨v,_,φ,hφ,hV⟩ := isCompact_univ.tendsto_subseq (x := V) (fun _ => trivial)
  have hF' := hF.comp hφ.tendsto_atTop
  have hV' := tendsto_pi_nhds.mp hV
  have hv := legal_limit hF' hV'
    (fun p hp => hf p (hp.trans_le (by exact_mod_cast (Nat.sub_le N 1))))
    (fun b => hleg (φ b))
  apply (not_lt_of_ge (show ‖residual f v N‖ ≤ M from ?_)) (h v hv)
  apply (ContinuousMap.norm_le _ ((norm_nonneg _).trans (hnorm 0))).mpr
  intro x
  apply le_of_tendsto_of_tendsto
    (residual_tendsto hF' hV' (tendsto_const_nhds (x := x)) hv.1).norm tendsto_const_nhds
  exact Eventually.of_forall fun b =>
    (ContinuousMap.norm_coe_le_norm (residual (F (φ b)) (V (φ b)) N) x).trans (hnorm (φ b))

theorem large_interior {f : X} {N : ℕ} {M : ℝ} (hf : NonPolynomial f)
    (h : f ∈ AllLarge M N) : f ∈ interior (AllLarge M N) :=
  large_interior_of_degree (fun p _ => hf p) h

theorem large_interior_of_legal {f : X} {N : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {w : ℕ → K} (hw : Legal f w N) (h : f ∈ AllLarge M N) : f ∈ interior (AllLarge M N) := by
  apply large_interior_of_degree _ h
  intro p hp he
  have eq : p = interp f w N := by
    apply Lagrange.eq_interpolate_of_eval_eq (s := Finset.range N) (v := fun i => (w i).val)
    · exact fun a ha b hb e => hw.1 ha hb (Subtype.ext e)
    · simpa using hp
    · intro i _
      rw [he]
      rfl
  have hz : residual f w N = 0 := by rw [residual,←eq,←he,sub_self]
  have hh := h w hw
  rw [hz,norm_zero] at hh
  linarith

def AllSmall (ε : ℝ) (N : ℕ) : Set X :=
  {f | ∀ v : ℕ → K, Legal f v N → ‖residual f v N‖ < ε}

private theorem attain_abs (f : X) : ∃ x : K, |f x| = ‖f‖ := by
  let z : K := ⟨0,by constructor <;> norm_num⟩
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn (f := fun x => |f x|)
    (show (Set.univ : Set K).Nonempty from ⟨z,trivial⟩) f.continuous.abs.continuousOn
  exact ⟨x,le_antisymm (f.norm_coe_le_norm x)
    ((ContinuousMap.norm_le _ (abs_nonneg _)).mpr fun y => hx (Set.mem_univ y))⟩

theorem small_interior_of_degree {f : X} {N : ℕ} {ε : ℝ}
    (hf : ∀ p : ℝ[X], p.degree < ((N-1 : ℕ) : WithBot ℕ) → f ≠ polyMap p)
    (h : f ∈ AllSmall ε N) : f ∈ interior (AllSmall ε N) := by
  classical
  by_contra hnot
  have hc : f ∈ closure (AllSmall ε N)ᶜ := by rwa [closure_compl]
  obtain ⟨F,hbad,hF⟩ := mem_closure_iff_seq_limit.mp hc
  have bad (b : ℕ) : ∃ w, Legal (F b) w N ∧ ε ≤ ‖residual (F b) w N‖ := by
    simpa [AllSmall] using hbad b
  choose V hleg hnorm using bad
  choose Z hZ using fun b => attain_abs (residual (F b) (V b) N)
  let pairs (b : ℕ) := (V b,Z b)
  obtain ⟨⟨v,z⟩,_,φ,hφ,hvz⟩ := isCompact_univ.tendsto_subseq (x := pairs) (fun _ => trivial)
  have hF' := hF.comp hφ.tendsto_atTop
  have hpair : Tendsto (fun b => (V (φ b), Z (φ b))) atTop (𝓝 (v,z)) := hvz
  have hfirst := continuous_fst.continuousAt.tendsto.comp hpair
  have hV' : ∀ i, Tendsto (fun b => V (φ b) i) atTop (𝓝 (v i)) := tendsto_pi_nhds.mp hfirst
  have hz' : Tendsto (fun b => Z (φ b)) atTop (𝓝 z) := continuous_snd.continuousAt.tendsto.comp hpair
  have hv := legal_limit hF' hV' hf (fun b => hleg (φ b))
  have low : ε ≤ |residual f v N z| := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds (residual_tendsto hF' hV' hz' hv.1).abs
    exact Eventually.of_forall fun b => (hnorm (φ b)).trans_eq (hZ (φ b)).symm
  exact (not_lt_of_ge (low.trans ((residual f v N).norm_coe_le_norm z))) (h v hv)

theorem poly_small_interior {p : ℝ[X]} (hp : p ≠ 0) {ε : ℝ} (he : 0 < ε) :
    polyMap p ∈ interior (AllSmall ε (p.natDegree+1)) := by
  apply small_interior_of_degree
  · intro q hq heq
    have eq : p = q := p.eq_of_infinite_eval_eq q ((Set.Icc_infinite (by norm_num :
      (-1:ℝ) < 1)).mono (fun t ht => congrArg (fun f : X => f ⟨t,ht⟩) heq))
    subst q
    simpa [Polynomial.degree_eq_natDegree hp] using hq
  · intro v hv
    have eq : p = interp (polyMap p) v (p.natDegree+1) := by
      apply Lagrange.eq_interpolate (s := Finset.range (p.natDegree+1)) (v := fun i => (v i).val)
      · exact fun a ha b hb eq => hv.1 ha hb (Subtype.ext eq)
      · rw [Finset.card_range,Polynomial.degree_eq_natDegree hp]
        exact_mod_cast Nat.lt_succ_self p.natDegree
    simpa [residual,←eq] using he

end GreedyContinuous

end

section

open Polynomial Set Metric
namespace GreedyContinuous

def leftEnd : K := ⟨-1,by constructor <;> norm_num⟩
def rightEnd : K := ⟨1,by constructor <;> norm_num⟩
instance : Nonempty K := ⟨leftEnd⟩

theorem K_infinite : (Set.Icc (-1:ℝ) 1).Infinite := Set.Icc_infinite (by norm_num)

private lemma eval_exists_ne_zero (q : ℝ[X]) (hq : q ≠ 0) : ∃ x : K, q.eval x.val ≠ 0 := by
  by_contra! h
  apply K_infinite.not_finite
  apply (q.roots.toFinset.finite_toSet).subset
  intro x hx
  simpa [Polynomial.mem_roots hq,Polynomial.IsRoot] using h ⟨x,hx⟩

def Sharp (p : ℝ[X]) (a : K) : Prop :=
  0 < |p.eval a.val| ∧ ∀ x : K, x ≠ a → |p.eval x.val| < |p.eval a.val|

theorem sharp_degree {p : ℝ[X]} {a : K} (hs : Sharp p a) : 0 < p.natDegree := by
  by_contra! hn
  have he := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hn)
  have hdiff : leftEnd ≠ rightEnd := by intro hh; have := congrArg Subtype.val hh; norm_num [leftEnd,rightEnd] at this
  obtain ht | ht := eq_or_ne a rightEnd
  · have h := hs.2 leftEnd (by rwa [ht])
    rw [he] at h; simpa using h
  · have h := hs.2 rightEnd ht.symm
    rw [he] at h; simpa using h

theorem sharp_dense (f : X) {r : ℝ} (hr : 0 < r) :
    ∃ (p : ℝ[X]) (a : K), ‖polyMap p - f‖ < r ∧ Sharp p a := by
  classical
  obtain ⟨q,hq⟩ := exists_polynomial_near_continuousMap (-1) 1 f (r/4) (by positivity)
  change ‖polyMap q-f‖ < r/4 at hq
  obtain ⟨q,hq0,hq⟩ : ∃ q : ℝ[X], q ≠ 0 ∧ ‖polyMap q - f‖ < r/2 := by
    by_cases hzero : q = 0
    · subst q
      refine ⟨C (r/8),by simp [hr.ne'],?_⟩
      apply (ContinuousMap.norm_lt_iff _ (by positivity)).2
      intro x
      have he := (ContinuousMap.norm_lt_iff _ (by positivity)).1 hq x
      change ‖(0 : ℝ[X]).eval x.val - f x‖ < _ at he
      change ‖(C (r/8)).eval x.val - f x‖ < _
      simp only [eval_zero,zero_sub,norm_neg,Real.norm_eq_abs,eval_C] at *
      rw [abs_lt] at *
      constructor <;> linarith
    · exact ⟨q,hzero,by linarith⟩
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty : (Set.univ : Set K).Nonempty)
    (show ContinuousOn (fun x : K => |q.eval x.val|) univ from
      (q.continuous.comp continuous_subtype_val).abs.continuousOn)
  have ham (x : K) : |q.eval x.val| ≤ |q.eval a.val| := ha (Set.mem_univ x)
  obtain ⟨z,hz⟩ := eval_exists_ne_zero q hq0
  have hapos : 0 < |q.eval a.val| := (abs_pos.mpr hz).trans_le (ham z)
  let d := min (1/8:ℝ) (r/(16*(|q.eval a.val|+1)))
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have hd1 : d ≤ 1/8 := min_le_left _ _
  have hdr : d*(16*(|q.eval a.val|+1)) ≤ r := by
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let p := q * (1 - C d * (Polynomial.X-C a.val)^2)
  have hev (x : K) : p.eval x.val = q.eval x.val * (1-d*(x.val-a.val)^2) := by simp [p]
  have hb (x : K) : (x.val-a.val)^2 ≤ 4 := by
    have h1 := mul_nonneg (by linarith [x.property.1,a.property.2] : 0 ≤ x.val-a.val+2)
      (by linarith [x.property.2,a.property.1] : 0 ≤ 2-(x.val-a.val))
    nlinarith
  have hscale (x : K) : 0 ≤ 1-d*(x.val-a.val)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (hb x) hd.le]
  refine ⟨p,a,?_,?_⟩
  · have close : ‖polyMap p - polyMap q‖ < r/2 := by
      apply (ContinuousMap.norm_lt_iff _ (by positivity)).2
      intro x
      change |p.eval x.val-q.eval x.val| < _
      rw [hev,show q.eval x.val*(1-d*(x.val-a.val)^2)-q.eval x.val =
        -(q.eval x.val*(d*(x.val-a.val)^2)) by ring,abs_neg,abs_mul,
        abs_of_nonneg (mul_nonneg hd.le (sq_nonneg _))]
      have hh := mul_le_mul_of_nonneg_left (hb x) hd.le
      have hh' := mul_le_mul (ham x) hh (mul_nonneg hd.le (sq_nonneg _)) (abs_nonneg _)
      nlinarith
    have ht := norm_add_le (polyMap p-polyMap q) (polyMap q-f)
    rw [sub_add_sub_cancel] at ht
    linarith
  · have hpa : p.eval a.val = q.eval a.val := by simp [hev]
    refine ⟨by rwa [hpa],?_⟩
    intro x hx
    rw [hev,hpa,abs_mul,abs_of_nonneg (hscale x)]
    have hdif : x.val-a.val ≠ 0 := sub_ne_zero.mpr (fun h => hx (Subtype.ext h))
    have hlt : 1-d*(x.val-a.val)^2 < 1 := by nlinarith [mul_pos hd (sq_pos_of_ne_zero hdif)]
    calc
      _ ≤ |q.eval a.val| * (1-d*(x.val-a.val)^2) :=
        mul_le_mul_of_nonneg_right (ham x) (hscale x)
      _ < |q.eval a.val| := by nlinarith [mul_lt_mul_of_pos_left hlt hapos]

end GreedyContinuous

end

section

open Polynomial Set
namespace GreedyContinuous

theorem Legal.mono {f : X} {v : ℕ → K} {n N : ℕ} (h : Legal f v N) (hn : n ≤ N) :
    Legal f v n :=
  ⟨h.1.mono (by intro i hi; exact Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hn)),
    fun i hi => h.2 i (hi.trans_le hn)⟩

def MaxNodes (p : ℝ[X]) : Set K := {x | ∀ y : K, |p.eval y.val| ≤ |p.eval x.val|}

theorem maxNodes_finite {p : ℝ[X]} (hp : 0 < p.natDegree) : (MaxNodes p).Finite := by
  classical
  let m := ‖polyMap p‖
  let T := (p-C m).roots.toFinset ∪ (p-C (-m)).roots.toFinset
  have hpre : (Subtype.val ⁻¹' (↑T : Set ℝ) : Set K).Finite :=
    T.finite_toSet.preimage Subtype.val_injective.injOn
  apply hpre.subset
  intro x hx
  have hnorm : |p.eval x.val| = m := by
    apply le_antisymm ((polyMap p).norm_coe_le_norm x)
    exact (ContinuousMap.norm_le _ (abs_nonneg _)).2 hx
  have hne (c : ℝ) : p - C c ≠ 0 := by
    intro he
    have hpc := sub_eq_zero.mp he
    rw [hpc,natDegree_C] at hp
    omega
  change x.val ∈ T
  rcases eq_or_eq_neg_of_abs_eq hnorm with ht | ht
  · exact Finset.mem_union_left _ (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (hne m)).2 (by simp [Polynomial.IsRoot,ht])))
  · exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (hne (-m))).2 (by simp [Polynomial.IsRoot,ht])))

def Prefixes (f : X) (n : ℕ) : Set (Fin n → K) :=
  {w | ∃ v : ℕ → K, Legal f v n ∧ w = fun i => v i.val}

noncomputable def prefixPoly {n : ℕ} (f : X) (w : Fin n → K) : ℝ[X] :=
  Lagrange.interpolate Finset.univ (fun i => (w i).val) (fun i => f (w i))

theorem coord_inj {v : ℕ → K} {n : ℕ} (hv : Set.InjOn v (Finset.range n)) :
    Set.InjOn (fun i => (v i).val) (Finset.range n) :=
  fun _ hi _ hj h => hv hi hj (Subtype.ext h)

theorem prefix_interp {f : X} {v : ℕ → K} {n : ℕ} (h : Legal f v n) :
    interp f v n = prefixPoly f (fun i : Fin n => v i.val) := by
  have hc := coord_inj h.1
  have hi : Function.Injective (fun i : Fin n => (v i.val).val) :=
    fun i j he => Fin.ext (hc (Finset.mem_range.mpr i.isLt) (Finset.mem_range.mpr j.isLt) he)
  apply Lagrange.eq_interpolate_of_eval_eq _ hi.injOn
  · simpa [interp] using Lagrange.degree_interpolate_lt (fun i => f (v i)) hc
  · intro i _
    exact Lagrange.eval_interpolate_at_node _ hc (Finset.mem_range.mpr i.isLt)

theorem residual_degree {p : ℝ[X]} {v : ℕ → K} {n : ℕ} (h : Legal (polyMap p) v n)
    (hn : n ≤ p.natDegree) (hp : 0 < p.natDegree) :
    (p - interp (polyMap p) v n).natDegree = p.natDegree := by
  have hdeg := Lagrange.degree_interpolate_lt (fun i => polyMap p (v i)) (coord_inj h.1)
  have hlt : (interp (polyMap p) v n).degree < p.degree := by
    rw [degree_eq_natDegree (ne_zero_of_natDegree_gt hp)]
    apply hdeg.trans_le
    simpa using hn
  exact natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hlt)

theorem prefixes_finite {p : ℝ[X]} (hp : 0 < p.natDegree) :
    ∀ n, n ≤ p.natDegree + 1 → (Prefixes (polyMap p) n).Finite := by
  classical
  intro n
  induction n with
  | zero => intro _; exact Set.toFinite _
  | succ n ih =>
    intro hn
    have hprev := ih (by omega)
    let Q := fun w : Fin n → K => p-prefixPoly (polyMap p) w
    have hmax (w) (hw : w ∈ Prefixes (polyMap p) n) : (MaxNodes (Q w)).Finite := by
      obtain ⟨v,hv,rfl⟩ := hw
      apply maxNodes_finite
      dsimp [Q]
      rw [← prefix_interp hv,residual_degree hv (by omega) hp]
      exact hp
    let possible := ⋃ w ∈ Prefixes (polyMap p) n,
      (Fin.snoc (α:=fun _ : Fin (n+1) => K) w) '' MaxNodes (Q w)
    have hs : possible.Finite := hprev.biUnion fun w hw => (hmax w hw).image _
    apply hs.subset
    rintro w ⟨v,hv,rfl⟩
    have h := hv.mono (Nat.le_succ n)
    apply Set.mem_iUnion₂.mpr
    refine ⟨fun i : Fin n => v i.val,⟨v,h,rfl⟩,v n,?_,?_⟩
    · intro y
      dsimp [Q]
      rw [← prefix_interp h]
      simp only [eval_sub]
      exact hv.2 n (Nat.lt_succ_self _) y
    · funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

end GreedyContinuous

end

section

open Set Polynomial Metric
namespace GreedyContinuous

theorem first_node {p : ℝ[X]} {a : K} (ha : Sharp p a) {n : ℕ} {v : ℕ → K}
    (hv : Legal (polyMap p) v n) (hn : 0 < n) : v 0 = a := by
  by_contra h
  have hmax := hv.2 0 hn a
  change |p.eval a.val - (interp (polyMap p) v 0).eval a.val| ≤
    |p.eval (v 0).val - (interp (polyMap p) v 0).eval (v 0).val| at hmax
  simp [interp] at hmax
  exact (ha.2 _ h).not_ge hmax

theorem norm_poly_pos {p : ℝ[X]} (hp : p ≠ 0) : 0 < ‖polyMap p‖ := by
  by_contra! h
  have hh : polyMap p = 0 := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  apply K_infinite.not_finite
  apply p.roots.toFinset.finite_toSet.subset
  intro x hx
  have hv := congrArg (fun f : X => f ⟨x,hx⟩) hh
  simpa [Polynomial.mem_roots hp,Polynomial.IsRoot,polyMap] using hv

theorem residual_family {p : ℝ[X]} {a : K} (ha : Sharp p a) :
    ∃ T : Finset ℝ[X], (∀ q ∈ T, q.eval a.val = 0 ∧ 0 < ‖polyMap q‖) ∧
    ∀ {v : ℕ → K} {n : ℕ}, 0 < n → n ≤ p.natDegree → Legal (polyMap p) v n →
      p - interp (polyMap p) v n ∈ T := by
  classical
  have hp := sharp_degree ha
  let T := ⋃ n ∈ (↑(Finset.Icc 1 p.natDegree) : Set ℕ),
    (fun w => p-prefixPoly (polyMap p) w) '' Prefixes (polyMap p) n
  have hTf : T.Finite := (Finset.Icc 1 p.natDegree).finite_toSet.biUnion fun n hn =>
    (prefixes_finite hp n (by obtain ⟨_,h⟩ := Finset.mem_Icc.mp hn; omega)).image _
  refine ⟨hTf.toFinset,?_,?_⟩
  · intro q hq
    obtain ⟨n,hn,w,⟨v,hv,rfl⟩,rfl⟩ := Set.mem_iUnion₂.mp (hTf.mem_toFinset.mp hq)
    obtain ⟨hn0,hnd⟩ := Finset.mem_Icc.mp hn
    dsimp only
    rw [← prefix_interp hv]
    constructor
    · have hi : 0 ∈ Finset.range n := Finset.mem_range.mpr hn0
      have h0 := first_node ha hv hn0
      rw [eval_sub,← h0]
      rw [interp,Lagrange.eval_interpolate_at_node _ (coord_inj hv.1) hi]
      exact sub_self _
    · apply norm_poly_pos
      apply Polynomial.ne_zero_of_natDegree_gt
      rwa [residual_degree hv hnd hp]
  · intro v n h0 hd hv
    rw [hTf.mem_toFinset]
    apply Set.mem_iUnion₂.mpr
    exact ⟨n, Finset.mem_Icc.mpr ⟨h0,hd⟩,_,⟨v,hv,rfl⟩, (congrArg (fun q => p-q) (prefix_interp hv)).symm⟩

private theorem margin_one {q : ℝ[X]} {a : K} (h0 : q.eval a.val = 0)
    (hc : 0 < ‖polyMap q‖) :
    ∃ e > 0, ∃ r > 0, ∀ x : K, dist x a < r → |q.eval x.val| + e < ‖polyMap q‖ := by
  obtain ⟨r,hr,hh⟩ := (Metric.continuousAt_iff.mp
    (show ContinuousAt (fun x : K => q.eval x.val) a from
      (q.continuous.comp continuous_subtype_val).continuousAt)) (‖polyMap q‖/2) (by positivity)
  refine ⟨‖polyMap q‖/4,by positivity,r,hr,?_⟩
  intro x hx
  have he := hh hx
  simp only [h0,dist_zero_right,Real.norm_eq_abs] at he
  linarith

theorem finite_margin {a : K} (T : Finset ℝ[X]) :
    (∀ q ∈ T, q.eval a.val = 0 ∧ 0 < ‖polyMap q‖) →
    ∃ e > 0, ∃ r > 0, ∀ q ∈ T, ∀ x : K, dist x a < r →
      |q.eval x.val| + e < ‖polyMap q‖ := by
  classical
  induction T using Finset.induction_on with
  | empty => intro _; exact ⟨1,by norm_num,1,by norm_num,by simp⟩
  | @insert q T hq ih =>
    intro h
    obtain ⟨h0,hc⟩ := h q (Finset.mem_insert_self _ _)
    obtain ⟨e,he,r,hr,hh⟩ := margin_one h0 hc
    obtain ⟨e',he',r',hr',hh'⟩ := ih (fun q' hm => h q' (Finset.mem_insert_of_mem hm))
    refine ⟨min e e',lt_min he he',min r r',lt_min hr hr',?_⟩
    intro q' hm x hx
    rcases Finset.mem_insert.mp hm with rfl|hm
    · exact lt_of_le_of_lt (add_le_add_right (min_le_left _ _) _) (hh x (hx.trans_le (min_le_left _ _)))
    · exact lt_of_le_of_lt (add_le_add_right (min_le_right _ _) _) (hh' q' hm x (hx.trans_le (min_le_right _ _)))

end GreedyContinuous

end

section

open Set Polynomial Metric
namespace GreedyContinuous

theorem exists_abs_eq_norm (q : ℝ[X]) : ∃ x : K, |q.eval x.val| = ‖polyMap q‖ := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty : (univ:Set K).Nonempty)
    ((q.continuous.comp continuous_subtype_val).abs.continuousOn)
  refine ⟨x,le_antisymm ((polyMap q).norm_coe_le_norm x) ?_⟩
  exact (ContinuousMap.norm_le _ (abs_nonneg _)).2 fun y => hx (mem_univ y)

private theorem sign_preserves {c u b E : ℝ} (hc : 0 < |c|) (hb : c*b ≤ 0)
    (hcu : |u-c| < |c|/3) (hE : |b| ≤ E) (hEc : E ≤ |c|/3) : |u+b| ≤ |u| := by
  rw [abs_lt] at hcu
  have hb' := abs_le.mp hE
  rcases lt_trichotomy c 0 with hc' | rfl | hc'
  · rw [abs_of_neg hc'] at hcu hEc
    have hb0 : 0 ≤ b := by
      by_contra! hb'
      exact (mul_pos_of_neg_of_neg hc' hb').not_ge hb
    rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
    linarith
  · norm_num at hc
  · rw [abs_of_pos hc'] at hcu hEc
    have hb0 : b ≤ 0 := by
      by_contra! hb'
      exact (mul_pos hc' hb').not_ge hb
    rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
    linarith

theorem preserve_polynomial {p : ℝ[X]} {a : K} (ha : Sharp p a) :
    ∃ cap > 0, ∃ r > 0, ∀ (ψ : X), ‖ψ‖ ≤ cap → ψ a = 0 →
    (∀ x : K, r ≤ dist x a → ψ x = 0) → (∀ x : K, p.eval a.val * ψ x ≤ 0) →
    ∀ (v : ℕ → K), ∀ n ≤ p.natDegree+1, Legal (polyMap p+ψ) v n →
      Legal (polyMap p) v n ∧ ∀ i < n, ψ (v i) = 0 := by
  obtain ⟨T,hT,hcover⟩ := residual_family ha
  obtain ⟨e,he,r,hr,hm⟩ := finite_margin T hT
  obtain ⟨r',hr',hpcont⟩ := (Metric.continuousAt_iff.mp
    (show ContinuousAt (fun x : K => p.eval x.val) a from
      (p.continuous.comp continuous_subtype_val).continuousAt)) (|p.eval a.val|/3) (by linarith [ha.1])
  refine ⟨min e (|p.eval a.val|/3),lt_min he (by linarith [ha.1]),min r r',lt_min hr hr',?_⟩
  intro ψ hψ hψa hsupp hsign v n
  have hnorm (x : K) : |ψ x| ≤ min e (|p.eval a.val|/3) := (ψ.norm_coe_le_norm x).trans hψ
  induction n with
  | zero =>
    intro _ h
    exact ⟨⟨h.1,by simp⟩,by simp⟩
  | succ n ih =>
    intro hn hg
    obtain ⟨hprev,hz⟩ := ih (by omega) (hg.mono (Nat.le_succ n))
    have hi : interp (polyMap p+ψ) v n = interp (polyMap p) v n := by
      apply Lagrange.interpolate_eq_of_values_eq_on
      intro i h
      simp [hz _ (Finset.mem_range.mp h)]
    let q := p-interp (polyMap p) v n
    have hres (x : K) : residual (polyMap p+ψ) v n x = q.eval x.val + ψ x := by
      change (p.eval x.val+ψ x)-(interp (polyMap p+ψ) v n).eval x.val = _
      rw [hi]; dsimp [q]; rw [eval_sub]; ring
    have hmax (y : K) : |q.eval y.val+ψ y| ≤ |q.eval (v n).val+ψ (v n)| := by
      simpa only [hres] using hg.2 n (Nat.lt_succ_self _) y
    obtain ⟨hz',hnew⟩ : ψ (v n) = 0 ∧ ∀ y : K, |q.eval y.val| ≤ |q.eval (v n).val| := by
      by_cases hn0 : n = 0
      · subst n
        have hq : q = p := by simp [q,interp]
        have hpres (x : K) : |p.eval x.val+ψ x| ≤ |p.eval x.val| := by
          by_cases near : dist x a < min r r'
          · apply sign_preserves ha.1 (hsign x) _ (hnorm x) (min_le_right _ _)
            exact hpcont (near.trans_le (min_le_right _ _))
          · rw [hsupp x (le_of_not_gt near),add_zero]
        have haf := hmax a
        rw [hq,hψa,add_zero] at haf
        have hv : v 0 = a := by
          by_contra hn
          exact (ha.2 _ hn).not_ge (haf.trans (hpres _))
        rw [hv,hq]
        exact ⟨hψa, fun y => (eq_or_ne y a).elim (fun h => by rw [h]) (fun h => (ha.2 _ h).le)⟩
      · have hmem : q ∈ T := hcover (by omega) (by omega) hprev
        obtain ⟨y,hy⟩ := exists_abs_eq_norm q
        have hfar : min r r' ≤ dist y a := by
          by_contra! hy'
          have := hm q hmem y (hy'.trans_le (min_le_left _ _))
          linarith
        have hh := hmax y
        rw [hsupp _ hfar,add_zero,hy] at hh
        have hfar' : min r r' ≤ dist (v n) a := by
          by_contra! hsmall
          have hnear := hm q hmem (v n) (hsmall.trans_le (min_le_left _ _))
          have hne := (hnorm (v n)).trans (min_le_left _ _)
          linarith [abs_add_le (q.eval (v n).val) (ψ (v n))]
        have hz' := hsupp (v n) hfar'
        rw [hz',add_zero] at hh
        exact ⟨hz',fun y => ((polyMap q).norm_coe_le_norm y).trans hh⟩
    refine ⟨⟨hg.1,?_⟩,?_⟩
    · intro i hi y
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
      · exact hprev.2 i hi y
      · have hh := hnew y
        simp only [q,eval_sub] at hh
        exact hh
    · intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
      · exact hz i hi
      · exact hz'

end GreedyContinuous

end

section

open Polynomial
namespace GreedyContinuous

theorem forced_next {p : ℝ[X]} {ψ : X} {v : ℕ→K} {s : K}
    (hlegal : Legal (polyMap p+ψ) v (p.natDegree+1+1))
    (hzero : ∀ i < p.natDegree+1, ψ (v i)=0)
    (hpeak : ∀ x:K, x≠s → |ψ x| < |ψ s|) :
    v (p.natDegree+1) = s := by
  let n := p.natDegree+1
  have hv := (hlegal.mono (Nat.le_succ n)).1
  have hi : interp (polyMap p+ψ) v n = p := by
    symm
    apply Lagrange.eq_interpolate_of_eval_eq _ (coord_inj hv)
    · simp only [Finset.card_range]
      exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_self p.natDegree)
    · intro i hi
      change p.eval (v i).val = p.eval (v i).val + ψ (v i)
      rw [hzero _ (Finset.mem_range.mp hi),add_zero]
  have hr (x : K) : residual (polyMap p+ψ) v n x = ψ x := by
    change p.eval x.val+ψ x-(interp (polyMap p+ψ) v n).eval x.val=ψ x
    rw [hi]; ring
  have he := hlegal.2 n (Nat.lt_succ_self n) s
  rw [hr,hr] at he
  by_contra! h
  exact (hpeak _ h).not_ge he

end GreedyContinuous

end

section
namespace GreedyContinuous
open Set Metric
noncomputable section

theorem interval_near (a : K) {η : ℝ} (hη : 0<η) :
    ∃ s : K, 0<dist s a ∧ dist s a<η := by
  by_cases h : a.val<1
  · let t := min (1-a.val) (η/2)
    have tp : 0<t := lt_min (by linarith) (by positivity)
    have t1 : t≤1-a.val := min_le_left _ _
    have tη : t≤η/2 := min_le_right _ _
    let s : K := ⟨a.val+t,by constructor <;> linarith [a.property.1]⟩
    have ds : dist s a=t := by
      change |a.val+t-a.val|=t
      rw [add_sub_cancel_left,abs_of_pos tp]
    exact ⟨s,ds ▸ tp,ds ▸ (by linarith)⟩
  · have av : a.val=1 := le_antisymm a.property.2 (le_of_not_gt h)
    let t := min 1 (η/2)
    have tp : 0<t := lt_min (by norm_num) (by positivity)
    have t1 : t≤1 := min_le_left _ _
    have tη : t≤η/2 := min_le_right _ _
    let s : K := ⟨1-t,by constructor <;> linarith⟩
    have ds : dist s a=t := by
      change |1-t-a.val|=t
      rw [av,show 1-t-1= -t by ring,abs_neg,abs_of_pos tp]
    exact ⟨s,ds ▸ tp,ds ▸ (by linarith)⟩

/-- A signed tent of prescribed height, with unique peak arbitrarily close
to the anchor and support in its prescribed neighborhood. -/
theorem localized_tent (a : K) {c Fe r d : ℝ} (hc : c≠0) (hFe : 0<Fe) (hr : 0<r) (hd : 0<d) :
    ∃ s : K, ∃ ψ : X, 0<dist s a ∧ dist s a<d ∧ ‖ψ‖=Fe ∧ |ψ s|=Fe ∧
      (∀ x : K,x≠s → |ψ x|<Fe) ∧ ψ a=0 ∧
      (∀ x : K,r≤dist x a → ψ x=0) ∧ (∀ x : K,c*ψ x≤0) := by
  obtain ⟨s,dpos,dsa⟩ := interval_near a (lt_min hd (show 0<r/2 by positivity))
  have sd := dsa.trans_le (min_le_left _ _)
  have sr := dsa.trans_le (min_le_right _ _)
  let R := dist s a/2
  have rp : 0<R := by dsimp [R]; positivity
  let dir : ℝ := if 0<c then -1 else 1
  have signabs : |dir|=1 := by dsimp [dir]; split_ifs <;> norm_num
  have signprod : c*dir≤0 := by dsimp [dir]; split_ifs <;> linarith
  let shape (x : K) := max 0 (1-dist x s/R)
  let ψ : X := ⟨fun x => dir*Fe*shape x,by dsimp [shape]; fun_prop⟩
  have nn (x : K) : 0 ≤ shape x := le_max_left _ _
  have le (x : K) : shape x ≤ 1 :=
    max_le (by norm_num) (sub_le_self _ (div_nonneg dist_nonneg rp.le))
  have val (x : K) : |ψ x|=Fe*shape x := by
    change |dir*Fe*shape x|=_
    rw [abs_mul,abs_mul,signabs,abs_of_pos hFe,abs_of_nonneg (nn x),one_mul]
  have peak : |ψ s|=Fe := by simp [val,shape]
  have strict (x : K) (hx : x≠s) : |ψ x|<Fe := by
    rw [val]
    have h : shape x<1 := max_lt (by norm_num) (sub_lt_self _ (div_pos (dist_pos.mpr hx) rp))
    simpa using mul_lt_mul_of_pos_left h hFe
  have zero (x : K) (hx : R≤dist x s) : ψ x=0 := by
    change dir*Fe*max 0 (1-dist x s/R)=0
    have rat : 1≤dist x s/R := (one_le_div rp).mpr hx
    rw [max_eq_left (by linarith),mul_zero]
  refine ⟨s,ψ,dpos,sd,?_,peak,strict,?_,?_,?_⟩
  · apply le_antisymm
    · apply (ContinuousMap.norm_le _ hFe.le).mpr
      intro x
      rw [Real.norm_eq_abs,val]
      simpa using mul_le_mul_of_nonneg_left (le x) hFe.le
    · have h := ContinuousMap.norm_coe_le_norm ψ s
      rwa [Real.norm_eq_abs,peak] at h
  · apply zero
    rw [dist_comm a s]
    dsimp [R]
    linarith
  · intro x hx
    apply zero
    have tri := dist_triangle x s a
    dsimp [R]
    linarith
  · intro x
    change c*(dir*Fe*shape x)≤0
    simpa only [mul_assoc] using mul_nonpos_of_nonpos_of_nonneg signprod (mul_nonneg hFe.le (nn x))

end
end GreedyContinuous

end

section

open Polynomial Finset Set
namespace GreedyContinuous

/-- When a perturbation vanishes on the old nodes, its interpolant after one
additional sample is a single multiple of the monic nodal polynomial. -/
theorem interp_one_perturbation {N : ℕ} (p : ℝ[X]) (ψ : X) (v : ℕ → K)
    (hp : p.degree < (N : WithBot ℕ)) (hv : Set.InjOn v (Finset.range (N+1)))
    (hz : ∀ i < N, ψ (v i) = 0) :
    let w := Lagrange.nodal (Finset.range N) (fun i => (v i).val)
    interp (polyMap p + ψ) v (N+1) = p + C (ψ (v N) / w.eval (v N).val) * w := by
  let w := Lagrange.nodal (Finset.range N) (fun i => (v i).val)
  change _ = p + C (ψ (v N) / w.eval (v N).val) * w
  have hcoords : Set.InjOn (fun i => (v i).val) (Finset.range (N+1)) :=
    fun a ha b hb e => hv ha hb (Subtype.ext e)
  have hwdeg : w.degree = (N : WithBot ℕ) := by simp [w,Lagrange.degree_nodal]
  have hwd : w.eval (v N).val ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro i hi e
    have he := hv (mem_range.mpr (Nat.lt_succ_self N))
      (mem_range.mpr (lt_trans (mem_range.mp hi) (Nat.lt_succ_self N))) (Subtype.ext e)
    exact (Nat.ne_of_lt (mem_range.mp hi)) he.symm
  symm
  apply Lagrange.eq_interpolate_of_eval_eq (s := Finset.range (N+1))
    (v := fun i => (v i).val) (r := fun i => (polyMap p + ψ) (v i)) hcoords
  · simp only [card_range]
    apply lt_of_le_of_lt (degree_add_le _ _)
    apply max_lt
    · exact hp.trans_le (by exact_mod_cast (Nat.le_succ N))
    · by_cases h : ψ (v N) / w.eval (v N).val = 0
      · simp [h]
      · rw [degree_mul,degree_C h,zero_add,hwdeg]
        exact_mod_cast Nat.lt_succ_self N
  · intro i hi
    simp only [eval_add,eval_mul,eval_C,ContinuousMap.add_apply]
    change _ = p.eval (v i).val + ψ (v i)
    congr 1
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (mem_range.mp hi)) with hi|rfl
    · rw [hz i hi,show w.eval (v i).val = 0 from
        Lagrange.eval_nodal_at_node (v := fun a => (v a).val) (mem_range.mpr hi),mul_zero]
    · exact div_mul_cancel₀ _ hwd

end GreedyContinuous

end

section
namespace GreedyContinuous
open Polynomial Finset Set
noncomputable section

def nodePoly (v : ℕ → K) (N : ℕ) : ℝ[X] :=
  Lagrange.nodal (range N) (fun i => (v i).val)

theorem abs_eval_nodePoly (v : ℕ → K) (N : ℕ) (x : K) :
    |(nodePoly v N).eval x.val| = ∏ i ∈ range N, |x.val-(v i).val| := by
  rw [nodePoly,Lagrange.eval_nodal,Finset.abs_prod]

/-- One of the evenly spaced test points stays at least half a mesh width
from every node, since an open half-mesh neighborhood fits only one test point. -/
theorem nodal_grid_floor (N : ℕ) (v : ℕ → K) :
    ∃ x : K, (((N : ℝ)+1)⁻¹/2)^N ≤ |(nodePoly v N).eval x.val| := by
  classical
  let e : ℝ := ((N : ℝ)+1)⁻¹
  have he : 0 < e := by dsimp [e]; positivity
  let grid (i : Fin (N+1)) : K := ⟨(i.val : ℝ)*e,by
    constructor
    · have : 0 ≤ (i.val : ℝ)*e := by positivity
      linarith
    · have hi : (i.val : ℝ) ≤ (N : ℝ)+1 := by exact_mod_cast i.isLt.le
      calc
        _ ≤ ((N : ℝ)+1)*e := mul_le_mul_of_nonneg_right hi he.le
        _ = 1 := by dsimp [e]; field_simp⟩
  have gap (i j : Fin (N+1)) (hij : i<j) : (grid i).val+e ≤ (grid j).val := by
    have hi : i.val+1 ≤ j.val := hij
    have hr : (i.val : ℝ)+1 ≤ (j.val : ℝ) := by exact_mod_cast hi
    have hm := mul_le_mul_of_nonneg_right hr he.le
    dsimp [grid]
    linarith
  have exists_sep : ∃ i : Fin (N+1),∀ j : Fin N, e/2 ≤ |(grid i).val-(v j.val).val| := by
    by_contra! h
    choose a ha using h
    obtain ⟨i,j,hij,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt a (by simp)
    have h1 := abs_lt.mp (ha i)
    have h2 := abs_lt.mp (ha j)
    rw [heq] at h1
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · linarith [gap i j hlt]
    · linarith [gap j i hgt]
  obtain ⟨i,hi⟩ := exists_sep
  refine ⟨grid i,?_⟩
  rw [abs_eval_nodePoly]
  have hb := Finset.prod_le_prod (s:=range N) (f:=fun _ => e/2)
    (g:=fun j => |(grid i).val-(v j).val|) (fun _ _ => by positivity)
    (fun j hj => hi ⟨j,mem_range.mp hj⟩)
  simpa only [prod_const,card_range,e] using hb

theorem exists_nodal_floor (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : ℕ → K, ∃ x : K, c ≤ |(nodePoly v N).eval x.val| :=
  ⟨_,by positivity, nodal_grid_floor N⟩

theorem nodal_at_next_le {N : ℕ} (h : 0 < N) (v : ℕ → K) :
    |(nodePoly v N).eval (v N).val| ≤ 2^N * dist (v N) (v 0) := by
  classical
  have hz : 0 ∈ range N := mem_range.mpr h
  let f (i : ℕ) := |(v N).val-(v i).val|
  have hb (i : ℕ) : f i ≤ 2 := by
    apply abs_le.mpr
    constructor <;> linarith [(v N).property.1,(v N).property.2,(v i).property.1,(v i).property.2]
  have hl := Finset.prod_le_prod (s:=(range N).erase 0) (f:=f) (g:=fun _ => (2 : ℝ))
    (fun i _ => abs_nonneg _) (fun i _ => hb i)
  have hp : ∏ i ∈ (range N).erase 0, f i ≤ (2 : ℝ)^N := by
    simp only [prod_const,Finset.card_erase_of_mem hz,card_range] at hl
    exact hl.trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
  rw [abs_eval_nodePoly]
  change ∏ i ∈ range N,f i ≤ (2:ℝ)^N*f 0
  rw [← (range N).prod_erase_mul f hz]
  exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)

end
end GreedyContinuous


end

section

open Polynomial Finset Set
namespace GreedyContinuous

theorem exists_blow_radius (p : ℝ[X]) {M e : ℝ} (he : 0 < e) :
    let N := p.natDegree + 1
    ∃ δ > 0, ∀ (ψ : X) (v : ℕ → K), Set.InjOn v (Finset.range (N+1)) →
      Legal (polyMap p) v N → (∀ i < N, ψ (v i) = 0) → |ψ (v N)| = e →
      ‖ψ‖ ≤ e → dist (v N) (v 0) < δ → M < ‖residual (polyMap p + ψ) v (N+1)‖ := by
  let N := p.natDegree + 1
  change ∃ δ > 0, ∀ (ψ : X) (v : ℕ → K), _ → _ → _ → _ → _ → _ → _
  obtain ⟨c,hc,hfloor⟩ := exists_nodal_floor N
  let B := |M| + e + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hpow : 0 < (2:ℝ)^N := by positivity
  refine ⟨(e*c) / ((2:ℝ)^N*B),by positivity,?_⟩
  intro ψ v hv _ hz hs hψ hdist
  let w := nodePoly v N
  let D := |w.eval (v N).val|
  have hnon : w.eval (v N).val ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node (v := fun i => (v i).val)
    intro i hi heq
    have he' := hv (mem_range.mpr (Nat.lt_succ_self N))
      (mem_range.mpr (lt_trans (mem_range.mp hi) (Nat.lt_succ_self N))) (Subtype.ext heq)
    exact (Nat.ne_of_lt (mem_range.mp hi)) he'.symm
  have hD : 0 < D := abs_pos.mpr hnon
  have hu : D ≤ (2:ℝ)^N * dist (v N) (v 0) := nodal_at_next_le (by dsimp [N]; omega) v
  have hden : D * B < e*c := by
    calc
      _ ≤ ((2:ℝ)^N * dist (v N) (v 0))*B := mul_le_mul_of_nonneg_right hu hB.le
      _ = dist (v N) (v 0) * ((2:ℝ)^N*B) := by ring
      _ < _ := (lt_div_iff₀ (mul_pos hpow hB)).mp hdist
  have hp : p.degree < (N : WithBot ℕ) := by
    apply lt_of_le_of_lt Polynomial.degree_le_natDegree
    exact_mod_cast Nat.lt_succ_self p.natDegree
  obtain ⟨x,hx⟩ := hfloor v
  let a := ψ (v N) / w.eval (v N).val
  have ha : |a| = e / D := by rw [abs_div,hs]
  have big : B < |a * w.eval x.val| := by
    rw [abs_mul,ha]
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hx (div_nonneg he.le hD.le))
    rw [div_mul_eq_mul_div,lt_div_iff₀ hD]
    linarith
  have update := interp_one_perturbation p ψ v hp hv hz
  have err : residual (polyMap p + ψ) v (N+1) x = ψ x - a*w.eval x.val := by
    change p.eval x.val + ψ x - (interp _ _ _).eval x.val = _
    rw [update,eval_add,eval_mul,eval_C]
    dsimp only [a,w,nodePoly]
    ring
  have habs : |a*w.eval x.val| ≤ |ψ x - a*w.eval x.val| + |ψ x| := by
    simpa only [sub_sub_cancel_left,abs_neg] using abs_sub (ψ x - a*w.eval x.val) (ψ x)
  have hpnt : |ψ x| ≤ e := (ψ.norm_coe_le_norm x).trans hψ
  have hr : |ψ x - a*w.eval x.val| ≤ ‖residual (polyMap p + ψ) v (N+1)‖ := by
    rw [←err]
    exact ContinuousMap.norm_coe_le_norm (residual (polyMap p + ψ) v (N+1)) x
  dsimp [B] at big
  linarith [le_abs_self M]

end GreedyContinuous

end

section
namespace GreedyContinuous
open Filter Set Metric
open scoped Topology
noncomputable section

def ForcedDense : Prop := ∀ (f : X) {r : ℝ}, 0 < r → ∀ M : ℕ,
    ∃ (g : X) (N : ℕ), dist g f < r ∧ g ∈ interior (AllLarge (M : ℝ) N)

def simultaneousDivergenceSet : Set X := ⋂ m : ℕ, ⋃ n : ℕ, interior (AllLarge (m : ℝ) n)

theorem residual_dense_gdelta (hd : ForcedDense) :
    IsGδ simultaneousDivergenceSet ∧ Dense simultaneousDivergenceSet := by
  have ho (m : ℕ) : IsOpen (⋃ n : ℕ, interior (AllLarge (m : ℝ) n)) :=
    isOpen_iUnion (fun _ => isOpen_interior)
  refine ⟨IsGδ.iInter_of_isOpen ho,dense_iInter_of_isOpen ho ?_⟩
  intro m
  apply Metric.dense_iff.mpr
  intro f r hr
  obtain ⟨g,N,hgf,hg⟩ := hd f hr m
  exact ⟨g,mem_ball.mpr hgf,mem_iUnion.mpr ⟨N,hg⟩⟩

theorem divergence_common_stage {f : X} (hf : f ∈ simultaneousDivergenceSet) (M : ℝ) :
    ∃ N, ∀ v, Legal f v N → M < ‖residual f v N‖ := by
  obtain ⟨m,hm⟩ := exists_nat_gt M
  obtain ⟨N,hN⟩ := mem_iUnion.mp ((mem_iInter.mp hf) m)
  exact ⟨N,fun v hv => hm.trans ((interior_subset hN : f ∈ AllLarge (m : ℝ) N) v hv)⟩

theorem divergent_trajectories (hd : ForcedDense) :
    ∃ f : X, (∃ v,∀ N,Legal f v N) ∧
      ∀ v,(∀ N,Legal f v N) → ∀ M : ℝ,∃ N : ℕ, M < ‖residual f v N‖ := by
  obtain ⟨f,hf⟩ := (residual_dense_gdelta hd).2.nonempty
  refine ⟨f,exists_trajectory f,?_⟩
  intro v hv M
  obtain ⟨N,hN⟩ := divergence_common_stage hf M
  exact ⟨N,hN v (hv N)⟩

theorem no_convergent_trajectory (hd : ForcedDense) :
    ¬ ∀ f : X, ∃ v, (∀ N,Legal f v N) ∧
      Tendsto (fun N => polyMap (interp f v N)) atTop (𝓝 f) := by
  intro h
  obtain ⟨f,_,hu⟩ := divergent_trajectories hd
  obtain ⟨v,hv,hlim⟩ := h f
  have hres : Tendsto (fun N => ‖residual f v N‖) atTop (𝓝 ‖f-f‖) :=
    (tendsto_const_nhds.sub hlim).norm
  obtain ⟨B,hB⟩ := hres.bddAbove_range
  obtain ⟨N,hN⟩ := hu v hv B
  exact (not_lt_of_ge (hB (mem_range_self N))) hN

end
end GreedyContinuous

end

section

open Polynomial Set
namespace GreedyContinuous

def Amplification : Prop := ∀ (p : ℝ[X]) {M e : ℝ}, 0 < e → ∃ δ > 0,
  ∀ (ψ : X) (v : ℕ → K), let N := p.natDegree+1
    Set.InjOn v (Finset.range (N+1)) → Legal (polyMap p) v N →
    (∀ i<N, ψ (v i)=0) → |ψ (v N)|=e → ‖ψ‖≤e → dist (v N) (v 0)<δ →
    M < ‖residual (polyMap p+ψ) v (N+1)‖

theorem fixed_stage_from_amplification (amp : Amplification) :
    ∀ (f:X) {r:ℝ}, 0<r → ∃ N:ℕ, ∀ M:ℝ, ∃ g:X,
      dist g f < r ∧ g ∈ interior (AllLarge M N) := by
  intro f r hr
  obtain ⟨p,a,hp,ha⟩ := sharp_dense f (r:=r/2) (by positivity)
  obtain ⟨cap,hcap,rad,hrad,hpres⟩ := preserve_polynomial ha
  let e := min cap (r/4)
  have he : 0 < e := lt_min hcap (by positivity)
  let N := p.natDegree+1
  refine ⟨N+1,?_⟩
  intro M
  obtain ⟨δ,hδ,hamp⟩ := amp p (M:=max M 0) he
  obtain ⟨s,ψ,_,hsd,hψ,hψs,hpeak,hψa,hsupp,hsign⟩ :=
    localized_tent a (abs_pos.mp ha.1) he hrad hδ
  let g := polyMap p+ψ
  refine ⟨g,?_,?_⟩
  · rw [dist_eq_norm]
    have htr := norm_add_le (polyMap p-f) ψ
    have hrewrite : g-f = (polyMap p-f)+ψ := by dsimp [g]; abel
    rw [hrewrite]
    have he' : e ≤ r/4 := min_le_right _ _
    linarith
  · obtain ⟨w,hw⟩ := exists_trajectory g
    apply interior_mono (s:=AllLarge (max M 0) (N+1)) (fun _ hg' v hv =>
      (le_max_left M 0).trans_lt (hg' v hv))
    apply large_interior_of_legal (le_max_right M 0) (hw (N+1))
    intro v hv
    have hpre := hv.mono (Nat.le_succ N)
    obtain ⟨hPv,hz⟩ := hpres ψ (hψ.le.trans (min_le_left _ _)) hψa hsupp hsign v N le_rfl hpre
    have h0 := first_node ha hPv (show 0<N by dsimp [N]; omega)
    have hs := forced_next hv hz (fun x hx => (hpeak x hx).trans_eq hψs.symm)
    exact hamp ψ v hv.1 hPv hz (by simpa only [hs] using hψs) hψ.le
      (by simpa only [hs,h0] using hsd)

theorem dense_from_amplification (amp : Amplification) : ForcedDense := by
  intro f r hr M
  obtain ⟨N,hN⟩ := fixed_stage_from_amplification amp f hr
  obtain ⟨g,hgf,hg⟩ := hN M
  exact ⟨g,N,hgf,hg⟩

end GreedyContinuous

end

section

open Filter Set
open scoped Topology
namespace GreedyContinuous

theorem amplification_valid : Amplification := fun p _ _ he => exists_blow_radius p he

theorem forced_dense_valid : ForcedDense := dense_from_amplification amplification_valid

theorem greedy_residual_unbounded :
    ∃ f : X, (∃ v, ∀ n, Legal f v n) ∧
      ∀ v, (∀ n, Legal f v n) → ∀ M:ℝ, ∃ n, M < ‖residual f v n‖ :=
  divergent_trajectories forced_dense_valid

theorem universal_continuous_false :
    ¬ ∀ (f : X) (v : ℕ → K), (∀ n, Legal f v n) →
      Tendsto (fun n => ‖residual f v n‖) atTop (𝓝 0) := by
  intro h
  obtain ⟨f,⟨v,hv⟩,hu⟩ := greedy_residual_unbounded
  obtain ⟨B,hB⟩ := (h f v hv).bddAbove_range
  obtain ⟨n,hn⟩ := hu v hv B
  exact hn.not_ge (hB (mem_range_self n))

end GreedyContinuous

end

section

open Polynomial
namespace GreedyContinuous

theorem high_degree_dense (f : X) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ∃ p : ℝ[X], k < p.natDegree ∧ ‖polyMap p-f‖ < r := by
  obtain ⟨q,hq⟩ := exists_polynomial_near_continuousMap (-1) 1 f (r/2) (by positivity)
  change ‖polyMap q-f‖ < r/2 at hq
  let d := max k q.natDegree+1
  let bump := C (r/4) * Polynomial.X^d
  have hb : bump.natDegree = d := natDegree_C_mul_X_pow _ _ (by positivity)
  refine ⟨q+bump,?_,?_⟩
  · rw [natDegree_add_eq_right_of_natDegree_lt (by rw [hb]; dsimp [d]; omega),hb]
    dsimp [d]; omega
  · have hh : ‖polyMap (q+bump) - polyMap q‖ < r/2 := by
      apply (ContinuousMap.norm_lt_iff _ (by positivity)).2
      intro x
      change |(q+bump).eval x.val-q.eval x.val| < r/2
      rw [eval_add,add_sub_cancel_left]
      simp only [bump,eval_mul,eval_C,eval_pow,eval_X,abs_mul,abs_pow,abs_of_pos (by positivity : 0<r/4)]
      have hx : |x.val| ≤ 1 := abs_le.mpr x.property
      nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ (n:=d) (abs_nonneg _) hx) (by positivity : 0≤r/4)]
    have ht := norm_add_le (polyMap (q+bump)-polyMap q) (polyMap q-f)
    rw [sub_add_sub_cancel] at ht
    linarith

end GreedyContinuous

end

section
namespace GreedyContinuous
open Filter Set Metric
open scoped Topology
noncomputable section

/-- The stage is fixed before the desired error threshold. -/
def FixedStageDense : Prop := ∀ (f : X) {r : ℝ}, 0 < r →
    ∃ N : ℕ, ∀ M : ℝ, ∃ g : X, dist g f < r ∧ g ∈ interior (AllLarge M N)

/-- The stage is chosen arbitrarily late and before the target accuracy. -/
def FixedSmallStageDense : Prop := ∀ (f : X) {r : ℝ}, 0 < r → ∀ k : ℕ,
    ∃ N : ℕ, k ≤ N ∧ ∀ ε : ℝ, 0 < ε →
      ∃ g : X, dist g f < r ∧ g ∈ interior (AllSmall ε N)

theorem FixedStageDense.forcedDense (hd : FixedStageDense) : ForcedDense := by
  intro f r hr m
  obtain ⟨N,hN⟩ := hd f hr
  obtain ⟨g,hg,hg'⟩ := hN m
  exact ⟨g,N,hg,hg'⟩

/-- One residual set follows a countable collection of prescribed upper and
lower rate profiles. At every witnessing stage the estimate holds for all
legal choices of the interpolation nodes. -/
theorem prescribed_oscillation (hd : FixedStageDense) (hs : FixedSmallStageDense)
    (A E : ℕ → ℕ → ℝ) (he : ∀ i n, 0 < E i n) :
    ∃ D : Set X, IsGδ D ∧ Dense D ∧ ∀ f ∈ D, ∀ i : ℕ,
      (∃ᶠ n : ℕ in atTop, ∀ v, Legal f v n → A i n < ‖residual f v n‖) ∧
      (∃ᶠ n : ℕ in atTop, ∀ v, Legal f v n → ‖residual f v n‖ < E i n) := by
  classical
  let high (p : ℕ × ℕ) : Set X :=
    ⋃ n : ℕ, interior (AllLarge (A p.1 n + p.2) n)
  let low (p : ℕ × ℕ) : Set X :=
    ⋃ n : ℕ, ⋃ (_ : p.2 ≤ n), interior (AllSmall (E p.1 n) n)
  have oh (p) : IsOpen (high p) := isOpen_iUnion fun _ => isOpen_interior
  have ol (p) : IsOpen (low p) := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior
  have dh (p : ℕ × ℕ) : Dense (high p) := by
    apply Metric.dense_iff.mpr
    intro f r hr
    obtain ⟨n,hn⟩ := hd f hr
    obtain ⟨g,hg,hg'⟩ := hn (A p.1 n + p.2)
    exact ⟨g,mem_ball.mpr hg,mem_iUnion.mpr ⟨n,hg'⟩⟩
  have dl (p : ℕ × ℕ) : Dense (low p) := by
    apply Metric.dense_iff.mpr
    intro f r hr
    obtain ⟨n,hn,H⟩ := hs f hr p.2
    obtain ⟨g,hg,hg'⟩ := H (E p.1 n) (he _ _)
    exact ⟨g,mem_ball.mpr hg,mem_iUnion₂.mpr ⟨n,hn,hg'⟩⟩
  have sopen (p) : IsOpen (high p ∩ low p) := (oh p).inter (ol p)
  refine ⟨⋂ p, high p ∩ low p,IsGδ.iInter_of_isOpen sopen,
    dense_iInter_of_isOpen sopen (fun p => (dh p).inter_of_isOpen_left (dl p) (oh p)),?_⟩
  intro f hf i
  obtain ⟨v,hv⟩ := exists_trajectory f
  constructor
  · apply frequently_atTop.mpr
    intro b
    let cost (n : ℕ) := ‖residual f v n‖ + |A i n|
    have nonneg (n) : 0 ≤ cost n := add_nonneg (norm_nonneg _) (abs_nonneg _)
    obtain ⟨k,hk⟩ := exists_nat_gt (∑ n ∈ Finset.range b, cost n)
    obtain ⟨n,hn⟩ := mem_iUnion.mp ((mem_iInter.mp hf (i,k)).1)
    have big : f ∈ AllLarge (A i n + k) n := interior_subset hn
    have hlate : b ≤ n := by
      by_contra! hnb
      have leSum : cost n ≤ ∑ j ∈ Finset.range b, cost j :=
        Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_range.mpr hnb)
      have hcost := leSum.trans_lt hk
      dsimp [cost] at hcost
      linarith [big v (hv n),neg_abs_le (A i n)]
    exact ⟨n,hlate,fun w hw => lt_of_le_of_lt (le_add_of_nonneg_right (Nat.cast_nonneg k)) (big w hw)⟩
  · apply frequently_atTop.mpr
    intro b
    obtain ⟨n,hn,hsmall⟩ := mem_iUnion₂.mp ((mem_iInter.mp hf (i,b)).2)
    exact ⟨n,hn,(interior_subset hsmall : f ∈ AllSmall (E i n) n)⟩

end
end GreedyContinuous

end

section

namespace GreedyContinuous

open Filter

theorem fixed_stage_dense_valid : FixedStageDense := fixed_stage_from_amplification amplification_valid

theorem fixed_small_dense_valid : FixedSmallStageDense := by
  intro f r hr k
  obtain ⟨p,hpk,hpf⟩ := high_degree_dense f hr k
  refine ⟨p.natDegree+1,by omega,?_⟩
  intro ε hε
  exact ⟨polyMap p,by rwa [dist_eq_norm],poly_small_interior
    (Polynomial.ne_zero_of_natDegree_gt (Nat.zero_le k |>.trans_lt hpk)) hε⟩

theorem generic_arbitrary_oscillation (A E : ℕ → ℕ → ℝ) (he : ∀ i n, 0 < E i n) :
    ∃ D : Set X, IsGδ D ∧ Dense D ∧ ∀ f ∈ D, ∀ i : ℕ,
      (∃ᶠ n : ℕ in atTop, ∀ v, Legal f v n → A i n < ‖residual f v n‖) ∧
      (∃ᶠ n : ℕ in atTop, ∀ v, Legal f v n → ‖residual f v n‖ < E i n) :=
  prescribed_oscillation fixed_stage_dense_valid fixed_small_dense_valid A E he


end GreedyContinuous

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_149431.main) :=
  GreedyContinuous.universal_continuous_false
