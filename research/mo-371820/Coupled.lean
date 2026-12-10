import OMAStatements.S_mo_371820

/-!
Cross-interference certificates for https://mathoverflow.net/questions/371820.
The source definitions are imported from the project. No result below uses the
statement module's unproved main theorem. The scalar gap calculation is adapted
from Connor Anderson's existing proof, PR #32567.
-/
namespace OMA.S_mo_371820.Coupled
open Finset
noncomputable section

def blockBound (k b t : ℝ) : ℝ :=
  k * Real.log (1 + t / (k * (1 + b*t)))

def link {n : ℕ} (β : Matrix (Fin n) (Fin n) ℝ) (x : Allocation n) (i : Fin n) : ℝ :=
  Real.log (1 + x i / (1 + ∑ j, β j i * x j))

theorem block_majorant {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty)
    (β : Matrix (Fin n) (Fin n) ℝ) (x : Allocation n) (b : ℝ)
    (hb : 0 ≤ b) (hβ : ∀ j i, 0 ≤ β j i) (hx : ∀ j, 0 ≤ x j)
    (hmin : ∀ j ∈ s, ∀ i ∈ s, b ≤ β j i) :
    ∑ i ∈ s, link β x i ≤ blockBound s.card b (∑ j ∈ s, x j) := by
  let t := ∑ j ∈ s, x j
  let k : ℝ := s.card
  let d := 1 + b*t
  let z := 1 + t/(k*d)
  have hk : 0 < k := by dsimp [k]; exact_mod_cast hs.card_pos
  have ht : 0 ≤ t := sum_nonneg (fun j _ => hx j)
  have hd : 0 < d := by dsimp [d]; positivity
  have hz : 0 < z := by dsimp [z]; positivity
  have hcompare (i : Fin n) (hi : i ∈ s) : d ≤ 1 + ∑ j, β j i*x j := by
    dsimp [d,t]
    rw [mul_sum]
    apply add_le_add_right
    exact (sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hmin j hj i hi) (hx j)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => mul_nonneg (hβ j i) (hx j))
  have hpoint (i : Fin n) (hi : i ∈ s) :
      link β x i ≤ Real.log z + ((1+x i/d)/z-1) := by
    have hden := hcompare i hi
    have hp : 0 < 1 + x i/d := by positivity [hx i]
    have hfrac := div_le_div_of_nonneg_left (hx i) hd hden
    have hraw : 0 < 1 + x i / (1 + ∑ j, β j i*x j) := by
      have hpos := hd.trans_le hden
      positivity [hx i]
    have hlog := Real.log_le_log hraw (add_le_add_right hfrac 1)
    have he := Real.log_le_sub_one_of_pos (div_pos hp hz)
    rw [Real.log_div hp.ne' hz.ne'] at he
    exact hlog.trans (by linarith)
  have hsum : (∑ i ∈ s, (1 + x i/d)) = k+t/d := by
    simp [sum_add_distrib, sum_div, k, t]
  have hzero : (∑ i ∈ s, ((1+x i/d)/z-1)) = 0 := by
    rw [sum_sub_distrib, ← sum_div, hsum]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    change (k+t/d)/z-k = 0
    dsimp [z]
    field_simp
    ring
  calc
    ∑ i ∈ s, link β x i ≤ ∑ i ∈ s, (Real.log z + ((1+x i/d)/z-1)) :=
      sum_le_sum hpoint
    _ = _ := by rw [sum_add_distrib, hzero]; simp [blockBound,z,d,t,k]

theorem block_monotone (k b : ℝ) (hk : 0 < k) (hb : 0 ≤ b) :
    MonotoneOn (blockBound k b) (Set.Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have dx : 0 < k*(1+b*x) := by positivity
  have dy : 0 < k*(1+b*y) := by positivity
  apply mul_le_mul_of_nonneg_left _ hk.le
  apply Real.log_le_log (by positivity)
  apply add_le_add_right
  apply (div_le_div_iff₀ dx dy).mpr
  nlinarith [mul_nonneg hk.le (sub_nonneg.mpr hxy)]

theorem block_concave (k b : ℝ) (hk : 0 < k) (hb : 0 ≤ b) :
    ConcaveOn ℝ (Set.Ici 0) (blockBound k b) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a c ha hc hac
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have dx : 0 < 1+b*x := by positivity
  have dy : 0 < 1+b*y := by positivity
  have dm : 0 < 1+b*(a*x+c*y) := by positivity
  let f := fun t : ℝ => 1+t/(k*(1+b*t))
  have fx : 0 < f x := by dsimp [f]; positivity
  have fy : 0 < f y := by dsimp [f]; positivity
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.mpr fx) (Set.mem_Ioi.mpr fy) ha hc hac
  change a*Real.log (f x) + c*Real.log (f y) ≤ Real.log (a*f x+c*f y) at hlog
  have hp : 0 < a*f x+c*f y := by
    rcases eq_or_lt_of_le ha with h|h
    · have hc1 : c=1 := by linarith
      simpa [← h, hc1] using fy
    · positivity
  have gap : f (a*x+c*y) - (a*f x+c*f y) =
      a*c*b*(x-y)^2/(k*(1+b*x)*(1+b*y)*(1+b*(a*x+c*y))) := by
    dsimp [f]
    have hc' : c=1-a := by linarith
    field_simp
    rw [hc']
    ring
  have hnon : 0 ≤ a*c*b*(x-y)^2/(k*(1+b*x)*(1+b*y)*(1+b*(a*x+c*y))) := by positivity
  have htotal := hlog.trans (Real.log_le_log hp (by linarith [gap] : a*f x+c*f y ≤ f (a*x+c*y)))
  change a*(k*Real.log (f x)) + c*(k*Real.log (f y)) ≤ k*Real.log (f (a*x+c*y))
  nlinarith [mul_le_mul_of_nonneg_left htotal hk.le]

end
end OMA.S_mo_371820.Coupled
namespace OMA.S_mo_371820.Coupled
open Finset
noncomputable section

theorem partition_majorant {n r : ℕ} (s : Fin r → Finset (Fin n))
    (hcover : univ.biUnion s = univ) (hdis : (↑(univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint s)
    (hs : ∀ g, (s g).Nonempty) (β : Matrix (Fin n) (Fin n) ℝ)
    (x : Allocation n) (b : Fin r → ℝ) (hb : ∀ g, 0 ≤ b g)
    (hβ : ∀ j i, 0 ≤ β j i) (hx : ∀ j, 0 ≤ x j)
    (hmin : ∀ g, ∀ j ∈ s g, ∀ i ∈ s g, b g ≤ β j i) :
    rate β x ≤ ∑ g, blockBound (s g).card (b g) (∑ j ∈ s g, x j) := by
  change ∑ i, link β x i ≤ _
  calc
    _ = ∑ g, ∑ i ∈ s g, link β x i := by
      rw [← sum_biUnion hdis, hcover]
    _ ≤ _ := sum_le_sum (fun g _ => block_majorant (s g) (hs g) β x (b g)
      (hb g) hβ hx (hmin g))

theorem partition_concave {n r : ℕ} (s : Fin r → Finset (Fin n))
    (hs : ∀ g, (s g).Nonempty) (b : Fin r → ℝ) (hb : ∀ g, 0 ≤ b g) :
    ConcaveOn ℝ {x : Allocation n | ∀ j, 0 ≤ x j}
      (fun x => ∑ g, blockBound (s g).card (b g) (∑ j ∈ s g, x j)) := by
  constructor
  · intro x hx y hy a c ha hc _
    exact fun j => add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hc (hy j))
  · intro x hx y hy a c ha hc hac
    change a*(∑ g, _) + c*(∑ g, _) ≤ _
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro g _
    have hk : (0 : ℝ) < (s g).card := by exact_mod_cast (hs g).card_pos
    have f := (block_concave _ (b g) hk (hb g)).2
      (Set.mem_Ici.mpr (sum_nonneg fun j (_ : j ∈ s g) => hx j))
      (Set.mem_Ici.mpr (sum_nonneg fun j (_ : j ∈ s g) => hy j)) ha hc hac
    change a * _ + c * _ ≤ blockBound _ _ (a*(∑ j ∈ s g, x j)+c*(∑ j ∈ s g, y j)) at f
    simpa only [mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using f

theorem homogeneous_capacity {n : ℕ} (hn : 0 < n) (b P : ℝ)
    (hb : 0 ≤ b) (hP : 0 ≤ P) :
    IsGreatest {v : ℝ | ∃ x : Allocation n,
        (∀ j, 0 ≤ x j) ∧ (∑ j, x j) ≤ P ∧ v = rate (fun _ _ => b) x}
      (blockBound n b P) := by
  have hk : (0 : ℝ) < n := by exact_mod_cast hn
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hpower : (∑ _ : Fin n, P/(n : ℝ)) = P := by
    simp
    field_simp
  constructor
  · refine ⟨fun _ => P/(n : ℝ), fun _ => div_nonneg hP hk.le, hpower.le, ?_⟩
    unfold rate blockBound
    simp only [← mul_sum, hpower, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [div_div]
  · rintro v ⟨x,hx,hpow,rfl⟩
    have h := block_majorant univ univ_nonempty (fun _ _ => b) x b hb
      (fun _ _ => hb) hx (fun _ _ _ _ => le_rfl)
    have hlim := block_monotone n b hk hb (Set.mem_Ici.mpr (sum_nonneg fun j _ => hx j))
      (Set.mem_Ici.mpr hP) hpow
    change ∑ i, link (fun _ _ => b) x i ≤ _
    simpa using h.trans (by simpa using hlim)

end
end OMA.S_mo_371820.Coupled

namespace OMA.S_mo_371820.Coupled
open Finset
noncomputable section

/-- Strong cross-interference telescopes even when every diagonal coefficient is zero. -/
theorem strong_cross {n : ℕ} (s : Finset (Fin n)) (β : Matrix (Fin n) (Fin n) ℝ)
    (x : Allocation n) (hβ : ∀ j i, 0 ≤ β j i) (hx : ∀ i, 0 ≤ x i)
    (hc : ∀ j ∈ s, ∀ i ∈ s, j ≠ i → 1 ≤ β j i) :
    ∑ i ∈ s, link β x i ≤ Real.log (1 + ∑ j ∈ s, x j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs (j : Fin n) (hj : j ∈ s) : j ∈ insert a s := mem_insert_of_mem hj
    have hprev := ih (fun j hj i hi hne => hc j (hs j hj) i (hs i hi) hne)
    have hmin (j : Fin n) (hj : j ∈ s) : 1 ≤ β j a :=
      hc j (hs j hj) a (mem_insert_self ..) (fun h => ha (h ▸ hj))
    let t := ∑ j ∈ s, x j
    have ht : 0 ≤ t := sum_nonneg fun j _ => hx j
    have hden : t ≤ ∑ j, β j a*x j := by
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ s)
        (fun j _ _ => mul_nonneg (hβ j a) (hx j)))
      exact sum_le_sum (fun j hj => by simpa using mul_le_mul_of_nonneg_right (hmin j hj) (hx j))
    have hd : 0 < 1+t := by positivity
    have hd' : 0 < 1 + ∑ j, β j a*x j := by linarith
    have hs' : link β x a ≤ Real.log (1 + x a/(1+t)) := by
      apply Real.log_le_log
      · have := hx a; positivity
      · apply add_le_add_right
        exact div_le_div_of_nonneg_left (hx a) hd (by linarith)
    have hp : 0 < 1+x a/(1+t) := by have := hx a; positivity
    rw [sum_insert ha, sum_insert ha]
    apply (add_le_add hs' hprev).trans
    change Real.log (1+x a/(1+t)) + Real.log (1+t) ≤ Real.log (1+(x a+t))
    rw [← Real.log_mul hp.ne' hd.ne']
    apply le_of_eq
    congr 1
    field_simp
    ring

theorem strong_cross_capacity {n : ℕ} (a : Fin n) (P : ℝ) (hP : 0 ≤ P)
    (β : Matrix (Fin n) (Fin n) ℝ) (hβ : ∀ j i, 0 ≤ β j i) (hself : β a a = 0)
    (hc : ∀ j i, j ≠ i → 1 ≤ β j i) :
    IsGreatest {v : ℝ | ∃ x : Allocation n, (∀ j, 0 ≤ x j) ∧
      (∑ j, x j) ≤ P ∧ v = rate β x} (Real.log (1+P)) := by
  constructor
  · let x : Allocation n := fun i => if i = a then P else 0
    have hx : ∀ j, 0 ≤ x j := by intro j; dsimp [x]; split <;> positivity
    have hsum : (∑ j, x j) = P := by simp [x]
    refine ⟨x,hx,hsum.le,?_⟩
    unfold rate
    rw [Finset.sum_eq_single a]
    · simp [x, mul_ite, hself]
    · intro i _ hia
      simp [x,hia]
    · simp
  · rintro v ⟨x,hx,hpow,rfl⟩
    have h := strong_cross univ β x hβ hx (fun j _ i _ hne => hc j i hne)
    exact h.trans (Real.log_le_log (by have := sum_nonneg (s := univ) (fun j _ => hx j); positivity)
      (by linarith))

end
end OMA.S_mo_371820.Coupled


namespace OMA.S_mo_371820.Coupled
open Finset
noncomputable section

/-- Subtract a common background gain and absorb it into the noise normalization. -/
theorem subtract_background {n : ℕ} (β : Matrix (Fin n) (Fin n) ℝ) (x : Allocation n)
    (e : ℝ) (he : 0 ≤ e) (hβ : ∀ j i, e ≤ β j i) (hx : ∀ i, 0 ≤ x i) :
    rate β x = rate (fun j i => β j i - e) (fun i => x i/(1+e*(∑ j, x j))) := by
  let t := ∑ j, x j
  have ht : 0 ≤ t := sum_nonneg fun j _ => hx j
  have hd : 0 < 1+e*t := by positivity
  apply sum_congr rfl
  intro i _
  have hmul : (∑ j, (β j i-e)*x j) = (∑ j, β j i*x j)-e*t := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, t]
  have hpos : 0 ≤ ∑ j, β j i*x j := sum_nonneg fun j _ => mul_nonneg (he.trans (hβ j i)) (hx j)
  have hden : 0 < 1+ ∑ j, β j i*x j := by linarith
  change Real.log (1+x i/(1+∑ j, β j i*x j)) =
    Real.log (1+(x i/(1+e*t))/(1+∑ j, (β j i-e)*(x j/(1+e*t))))
  simp only [← mul_div_assoc, ← sum_div, hmul]
  have hnew : 1 + ((∑ j, β j i*x j)-e*t)/(1+e*t) = (1+∑ j, β j i*x j)/(1+e*t) := by
    field_simp
    ring
  rw [hnew, div_div_div_cancel_right₀ hd.ne']

theorem strong_background_upper {n : ℕ} (β : Matrix (Fin n) (Fin n) ℝ) (x : Allocation n)
    (e : ℝ) (he : 0 ≤ e) (hβ : ∀ j i, e ≤ β j i) (hx : ∀ i, 0 ≤ x i)
    (hc : ∀ j i, j ≠ i → 1+e ≤ β j i) :
    rate β x ≤ blockBound 1 e (∑ j, x j) := by
  rw [subtract_background β x e he hβ hx]
  let d := 1+e*(∑ j, x j)
  have ht : 0 ≤ ∑ j, x j := sum_nonneg fun j _ => hx j
  have hd : 0 < d := by dsimp [d]; positivity
  have h := strong_cross univ (fun j i => β j i - e) (fun j => x j/d)
    (fun j i => sub_nonneg.mpr (hβ j i)) (fun i => div_nonneg (hx i) hd.le)
    (fun j _ i _ hne => by linarith [hc j i hne])
  simpa only [← sum_div, d, blockBound, one_mul, rate, link] using h

theorem strong_background_capacity {n : ℕ} (a : Fin n) (P e : ℝ) (hP : 0 ≤ P) (he : 0 ≤ e)
    (β : Matrix (Fin n) (Fin n) ℝ) (hβ : ∀ j i, e ≤ β j i) (hself : β a a = e)
    (hc : ∀ j i, j ≠ i → 1+e ≤ β j i) :
    IsGreatest {v : ℝ | ∃ x : Allocation n, (∀ j, 0 ≤ x j) ∧
      (∑ j, x j) ≤ P ∧ v = rate β x} (blockBound 1 e P) := by
  constructor
  · let x : Allocation n := fun i => if i = a then P else 0
    have hx : ∀ j, 0 ≤ x j := by intro j; dsimp [x]; split <;> positivity
    have hsum : (∑ j, x j) = P := by simp [x]
    refine ⟨x,hx,hsum.le,?_⟩
    unfold rate
    rw [Finset.sum_eq_single a]
    · simp [x, mul_ite, hself, blockBound]
    · intro i _ hia
      simp [x,hia]
    · simp
  · rintro v ⟨x,hx,hpow,rfl⟩
    exact (strong_background_upper β x e he hβ hx hc).trans
      (block_monotone 1 e zero_lt_one he (sum_nonneg fun j _ => hx j) hP hpow)

end
end OMA.S_mo_371820.Coupled
