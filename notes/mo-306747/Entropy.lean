import Mathlib

/-!
# From Bernoulli decomposition and Gaussian Sudakov to empirical L1 entropy

Source: https://mathoverflow.net/questions/306747 (gradstudent, CC BY-SA 3.0).
The two probabilistic theorems are stated as hypotheses. The proof checks the
finite-dimensional geometry and cardinality estimate, for every radius.
Bednorz and Latała, Annals of Mathematics 180 (2014), Theorem 1.1.
-/
namespace EmpiricalEntropy
open Finset Set Metric MeasureTheory ProbabilityTheory
noncomputable section

abbrev V (n : ℕ) := PiLp 1 (fun _ : Fin n => ℝ)
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
def euclid {n} (v : V n) : E n := WithLp.toLp 2 (WithLp.ofLp v)
def sign (b : Bool) : ℝ := if b then 1 else -1
def B {n} {ι : Type*} (T : Finset ι) (h : T.Nonempty) (x : ι → V n) :=
  (∑ e : Fin n → Bool, T.sup' h (fun i => |∑ k, sign (e k)*x i k|))/(2^n)
def G {n} {ι : Type*} (T : Finset ι) (h : T.Nonempty) (d : ι → V n) :=
  ∫ g : E n, T.sup' h (fun i => inner ℝ g (euclid (d i))) ∂stdGaussian (E n)

private theorem l1_le {n} (x y : V n) :
    dist x y ≤ Real.sqrt n * dist (euclid x) (euclid y) := by
  simp only [dist_eq_norm]
  have h := Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) univ (fun _ : Fin n => (1:ℝ))
    (fun i => |x i-y i|)
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sq_abs] at h
  rw [PiLp.norm_eq_of_L1]
  simp only [PiLp.sub_apply,Real.norm_eq_abs]
  have hq := EuclideanSpace.real_norm_sq_eq (euclid x-euclid y)
  simp only [PiLp.sub_apply,euclid] at hq
  have hs := Real.sq_sqrt (show (0:ℝ)≤n by positivity)
  nlinarith only [h, hq, hs, norm_nonneg (euclid x-euclid y),Real.sqrt_nonneg (n:ℝ),
    mul_nonneg (Real.sqrt_nonneg (n:ℝ)) (norm_nonneg (euclid x-euclid y)),
    show (Real.sqrt n * ‖euclid x-euclid y‖)^2 = n*(∑ i,(x i-y i)^2) by
      rw [mul_pow, hs]; congr 1]

def Covers {F : Type*} [MetricSpace F] (r : ℝ) (S : Set F) (C : Finset F) :=
  (C : Set F) ⊆ S ∧ ∀ x∈S, ∃ y∈C, dist x y≤r

private theorem volume_cover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} {R ε : ℝ} (hR : 0 ≤ R) (he : 0 < ε)
    (large : S ⊆ closedBall 0 R) :
    ∃ C, Covers ε S C ∧ (C.card:ℝ) ≤ (1+2*R/ε)^(Module.finrank ℝ E) := by
  classical
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let μ := (Module.finBasis ℝ E).addHaar
  let d := Module.finrank ℝ E
  let M := μ.real (closedBall (0:E) 1)
  have Mpos : 0 < M := ENNReal.toReal_pos (measure_closedBall_pos μ 0 zero_lt_one).ne' measure_closedBall_lt_top.ne
  have vol (x:E) (r : ℝ) (hr : 0 ≤ r) : μ.real (closedBall x r) = r^d*M :=
    μ.addHaar_real_closedBall' x hr
  let Valid (C : Finset E) := ((C:Set E) ⊆ S) ∧ (C:Set E).Pairwise (fun x y => ε < dist x y)
  let K := (1+2*R/ε)^d
  have bound (C : Finset E) (hh : Valid C) : (C.card:ℝ) ≤ K := by
    let r := ε/2
    have rp : 0 < r := half_pos he
    have hd : (↑C:Set E).PairwiseDisjoint (fun z => closedBall z r) := by
      intro x hx y hy hxy
      apply closedBall_disjoint_closedBall
      simpa [r] using hh.2 hx hy hxy
    have sub : (⋃ z ∈ C, closedBall z r) ⊆ closedBall (0:E) (R+r) := by
      intro y hy
      obtain ⟨x,hx,hd⟩ := mem_iUnion₂.mp hy
      have hx' : dist x 0 ≤ R := large (hh.1 hx)
      exact (dist_triangle y x 0).trans (by linarith only [hx',show dist y x ≤ r from hd])
    have hsum := measureReal_mono (μ := μ) sub measure_closedBall_lt_top.ne
    rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_closedBall) (fun _ _ => measure_closedBall_lt_top.ne)] at hsum
    simp only [vol _ _ rp.le,vol _ _ (show 0 ≤ R+r by linarith),sum_const,nsmul_eq_mul] at hsum
    have hx : (C.card:ℝ)*r^d ≤ (R+r)^d := (mul_le_mul_iff_left₀ Mpos).1 (by linarith only [hsum])
    have h := (le_div_iff₀ (pow_pos rp d)).2 hx
    rw [← div_pow] at h
    have coeff : (R+r)/r=1+2*R/ε := by dsimp [r]; field_simp; ring
    simpa [K,coeff] using h
  let sizes : Set ℕ := {j | ∃ C : Finset E, Valid C ∧ C.card=j}
  have s0 : sizes.Nonempty := ⟨0,∅,by simp [Valid],rfl⟩
  obtain ⟨k,hk⟩ := exists_nat_ge K
  have sb : BddAbove sizes := ⟨k,by rintro j ⟨C,hC,rfl⟩; exact_mod_cast (bound C hC).trans hk⟩
  obtain ⟨C,hC,card⟩ := (s0.csSup_mem sb.finite : sSup sizes ∈ sizes)
  refine ⟨C,⟨hC.1,?_⟩,bound C hC⟩
  intro x hx
  by_contra! bad
  have notmem : x ∉ C := by intro h; have hh := bad x h; simp [not_lt_of_ge he.le] at hh
  have good : Valid (insert x C) := by
    constructor
    · intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact hx
      · exact hC.1 hz
    · intro z hz w hw ne
      rcases mem_insert.mp hz with hxz|hz
      · subst z
        have hw' : w ∈ C := (mem_insert.mp hw).resolve_left ne.symm
        exact bad w hw'
      · rcases mem_insert.mp hw with hxw|hw
        · subst w; simpa only [dist_comm] using bad z hz
        · exact hC.2 hz hw ne
  have out : (insert x C).card ∈ sizes := ⟨_,good,rfl⟩
  have imp := le_csSup sb out
  rw [card_insert_of_notMem notmem,← card] at imp
  omega

private theorem log_ball {n} {R r : ℝ} (hR : 0 ≤ R) (hr : 0<r) :
    ∃ C : Finset (V n), C.Nonempty ∧
      (∀ x : V n, ‖x‖ ≤ R → ∃ y∈C, dist x y ≤ r/4) ∧
      Real.log C.card ≤ 32*n*(R/r)^2 := by
  classical
  by_cases small : R ≤ r/4
  · refine ⟨{0},by simp,?_,by simp; positivity⟩
    intro x hx
    exact ⟨0,by simp,by simpa using hx.trans small⟩
  have he : 0<r/4 := by positivity
  obtain ⟨C,hc,hK⟩ := volume_cover (S:=closedBall (0:V n) R) hR he (by rfl)
  have ⟨c,hc',_⟩ := hc.2 0 (by simp [hR])
  have non : C.Nonempty := ⟨c,hc'⟩
  have rank : Module.finrank ℝ (V n)=n := by
    simpa using (WithLp.linearEquiv 1 ℝ (Fin n → ℝ)).finrank_eq
  rw [rank] at hK
  have h := Real.log_le_log (by exact_mod_cast Finset.card_pos.mpr non) hK
  rw [Real.log_pow] at h
  have coeff : 1+2*R/(r/4)=1+8*(R/r) := by ring
  rw [coeff] at h
  have q : 1/4 ≤ R/r := (le_div_iff₀ hr).mpr (by linarith)
  have hlog := Real.log_le_sub_one_of_pos (show 0<1+8*(R/r) by positivity)
  have hlog' : Real.log (1+8*(R/r)) ≤ 32*(R/r)^2 := by
    have hx := mul_nonneg (sub_nonneg.mpr q) (div_nonneg hR hr.le)
    nlinarith only [hlog,hx]
  refine ⟨C,non,fun x hx => hc.2 x (by simpa using hx),?_⟩
  nlinarith only [h,mul_le_mul_of_nonneg_left hlog' (show 0≤(n:ℝ) by positivity)]

/-- Finite empirical L1 packing bound. The first premise is the exact
finite restriction of the Bednorz--Latała decomposition. The second is
Gaussian Sudakov minoration on every Euclidean subpacking, with the Gaussian
width of the larger family (permitted by monotonicity). -/
theorem no_log_loss {n : ℕ} (hn : 0<n) {ι : Type*} (T : Finset ι) (hT : T.Nonempty)
    (x : ι → V n) {K C r : ℝ} (hK : 0≤K) (hC : 0≤C) (hr : 0<r)
    (decompose : ∃ d : ι → V n, (∀ i∈T, ‖x i-d i‖ ≤ K*B T hT x) ∧
      G T hT d ≤ K*B T hT x)
    (sudakov : ∀ (d : ι → V n) (U : Finset ι), U ⊆ T → ∀ δ : ℝ, 0<δ →
      (∀ i∈U,∀ j∈U,i≠j → δ<dist (euclid (d i)) (euclid (d j))) →
      Real.log U.card ≤ C*(max 0 (G T hT d)/δ)^2)
    (pack : ∀ i∈T,∀ j∈T,i≠j → r<dist (x i) (x j)) :
    Real.log T.card ≤ (32+4*C)*n*(K*B T hT x/r)^2 := by
  classical
  obtain ⟨d,hR,hG⟩ := decompose
  let H := K*B T hT x
  obtain ⟨i₀,hi₀⟩ := hT
  have hp : 0≤H := (norm_nonneg _).trans (hR i₀ hi₀)
  obtain ⟨net,hnet,hcover,hlog⟩ := log_ball (n:=n) hp hr
  let center (i : ι) := if hi : i∈T then (hcover _ (hR i hi)).choose else 0
  have covered {i} (hi : i∈T) : center i∈net ∧ dist (x i-d i) (center i) ≤ r/4 := by
    simpa [center,hi] using (hcover _ (hR i hi)).choose_spec
  let cell (c : V n) := T.filter (fun i => center i=c)
  let δ := r/(2*Real.sqrt n)
  have sqpos : 0<Real.sqrt (n:ℝ) := by positivity
  have dp : 0<δ := by dsimp [δ]; positivity
  have eh : Real.sqrt n*δ = r/2 := by dsimp [δ]; field_simp
  have hnreal := Real.sq_sqrt (show (0:ℝ)≤n by positivity)
  have cellbound (c : V n) : (cell c).card ≤ Real.exp (4*C*n*(H/r)^2) := by
    have sub : cell c⊆T := Finset.filter_subset _ _
    have sep (i) (hi : i∈cell c) (j) (hj : j∈cell c) (ne : i≠j) :
        δ < dist (euclid (d i)) (euclid (d j)) := by
      obtain ⟨hit,hic⟩ := Finset.mem_filter.mp hi
      obtain ⟨hjt,hjc⟩ := Finset.mem_filter.mp hj
      have hci := (covered hit).2
      have hcj := (covered hjt).2
      rw [hic] at hci
      rw [hjc] at hcj
      have hball : dist (x i-d i) (x j-d j) ≤ r/2 := by
        linarith only [dist_triangle (x i-d i) c (x j-d j),hci,hcj,dist_comm c (x j-d j)]
      have hadd : dist (x i) (x j) ≤ dist (x i-d i) (x j-d j)+dist (d i) (d j) := by
        simpa using dist_add_add_le (x i-d i) (d i) (x j-d j) (d j)
      by_contra! bad
      linarith only [pack i hit j hjt ne,hadd,hball,l1_le (d i) (d j),eh,
        mul_le_mul_of_nonneg_left bad sqpos.le]
    apply Real.le_exp_of_log_le
    have hg' : max 0 (G T ⟨i₀,hi₀⟩ d)≤H := max_le hp hG
    have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (div_nonneg (le_max_left _ _) dp.le) (div_le_div_of_nonneg_right hg' dp.le) 2) hC
    have e : C*(H/δ)^2=4*C*n*(H/r)^2 := by
      dsimp [δ]; field_simp; rw [hnreal]; ring
    exact (sudakov d _ sub δ dp sep).trans (hq.trans_eq e)
  have sumcard := Finset.card_eq_sum_card_fiberwise (s:=T) (t:=net)
    (f:=center) (fun i hi => (covered hi).1)
  have bound : (T.card:ℝ) ≤ (net.card:ℝ)*Real.exp (4*C*n*(H/r)^2) := by
    rw [sumcard,Nat.cast_sum]
    simpa [cell,nsmul_eq_mul] using Finset.sum_le_sum (s:=net) (fun c _ => cellbound c)
  have h := Real.log_le_log (by exact_mod_cast Finset.card_pos.mpr ⟨i₀,hi₀⟩) bound
  rw [Real.log_mul (by exact_mod_cast Finset.card_ne_zero.mpr hnet) (Real.exp_ne_zero _),
    Real.log_exp] at h
  change Real.log T.card ≤ (32+4*C)*n*(H/r)^2
  linarith only [h,hlog]

end
end EmpiricalEntropy

#print axioms EmpiricalEntropy.no_log_loss

