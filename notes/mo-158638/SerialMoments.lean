import Mathlib

/-!
# Exact moments of a random ordering of normalized observations

Source question: https://mathoverflow.net/questions/158638, Paul, CC BY-SA 3.0.
This is the lag-one specialization of the exchangeable moment computation in
Dufour and Roy (1985), "Some robust exact results on sample autocorrelations
and tests of randomness", equations (2.2) and (2.3), following Moran.
-/
namespace SerialPermutation
open Finset
noncomputable section
abbrev Vec (m : ℕ) := Fin m → ℝ

def av {m} (a : Vec m) (f : Vec m → ℝ) :=
  (∑ p : Equiv.Perm (Fin m), f (a ∘ p)) / Fintype.card (Equiv.Perm (Fin m))

private lemma av_sum {m} {ι : Type*} (s : Finset ι) (a : Vec m) (f : ι → Vec m → ℝ) :
    av a (fun b => ∑ i∈s, f i b) = ∑ i∈s, av a (f i) := by
  simp only [av]
  rw [Finset.sum_comm,Finset.sum_div]

private lemma av_const {m} (a : Vec m) (c : ℝ) : av a (fun _ => c)=c := by
  simp [av]
private lemma av_congr {m} (a : Vec m) {f g : Vec m → ℝ}
    (h : ∀ p : Equiv.Perm (Fin m), f (a ∘ p)=g (a ∘ p)) : av a f=av a g := by
  unfold av
  simp_rw [h]
private lemma av_swap {m} (a : Vec m) (i j : Fin m) (f : Vec m → ℝ) :
    av a (fun b => f (b ∘ Equiv.swap i j))=av a f := by
  unfold av
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) (fun p : Equiv.Perm (Fin m) => f (a ∘ p))

/-- Sum one unused position while keeping the other coordinates fixed.
This is sampling without replacement for a uniformly random permutation. -/
private theorem next {m} (a : Vec m) (s : Finset (Fin m)) {j : Fin m} (hj : j ∉ s)
    (g : Vec m → ℝ) (hg : ∀ b c, (∀ i∈s,b i=c i) → g b=g c) (u : ℝ → ℝ) :
    ((m : ℝ)-s.card) * av a (fun b => g b*u (b j)) =
      av a (fun b => g b*((∑ i, u (a i)) - ∑ i∈s, u (b i))) := by
  classical
  have same (l : Fin m) (hl : l∉s) :
      av a (fun b => g b * u (b l)) = av a (fun b => g b * u (b j)) := by
    rw [← av_swap a j l (fun b => g b*u (b j))]
    apply av_congr
    intro p
    have e : g (a ∘ p) = g ((a ∘ p) ∘ Equiv.swap j l) := by
      apply hg
      intro i hi
      have h1 : i≠j := fun h => hj (h ▸ hi)
      have h2 : i≠l := fun h => hl (h ▸ hi)
      simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [e]
    simp
  have subc := Finset.card_le_univ s
  have cs : ((sᶜ.card : ℕ) : ℝ)=m-(s.card:ℝ) := by
    have hs : s.card ≤ m := by simpa using subc
    simp [Finset.card_compl, Nat.cast_sub hs]
  calc
    _ = ∑ l∈sᶜ, av a (fun b => g b*u (b l)) := by
      rw [Finset.sum_congr rfl (fun l hl => same l (Finset.mem_compl.mp hl))]
      simp [nsmul_eq_mul,cs]
    _ = av a (fun b => ∑ l∈sᶜ, g b*u (b l)) := (av_sum _ _ _).symm
    _ = _ := by
      apply av_congr
      intro p
      rw [← Finset.mul_sum]
      congr 1
      have tot : ∑ i, u ((a ∘ p) i) = ∑ i, u (a i) := Equiv.sum_comp p (fun i => u (a i))
      linarith only [Finset.sum_add_sum_compl s (fun i => u ((a ∘ p) i)),tot]

private lemma av_sub {m} (a : Vec m) (f g : Vec m → ℝ) :
    av a (fun b => f b-g b) = av a f-av a g := by
  simp [av, Finset.sum_sub_distrib, sub_div]
private lemma av_neg {m} (a : Vec m) (f : Vec m → ℝ) :
    av a (fun b => -f b) = -av a f := by simp [av, Finset.sum_neg_distrib, neg_div]

def fourth {m} (a : Vec m) := ∑ i, a i^4
private lemma single {m} (a : Vec m) (i : Fin m) (u : ℝ → ℝ) :
    (m:ℝ)*av a (fun b => u (b i)) = ∑ k, u (a k) := by
  have e := next a ∅ (j:=i) (by simp) (fun _ => 1) (by simp) u
  simpa [av_const] using e

private lemma m11 {m} (a : Vec m) (h0 : ∑ i, a i=0) (h2 : ∑ i, a i^2=1)
    (i j : Fin m) (h : j≠i) :
    (m:ℝ)*(m-1)*av a (fun b => b i*b j) = -1 := by
  have e := next a {i} (j:=j) (by simpa) (fun b => b i)
    (fun _ _ h => h i (by simp)) id
  simp [h0, ← sq, av_neg] at e
  have s := single a i (fun z => z^2)
  rw [h2] at s
  linear_combination (m:ℝ)*e - s

private lemma m31 {m} (a : Vec m) (h0 : ∑ i, a i=0)
    (i j : Fin m) (h : j≠i) :
    (m:ℝ)*(m-1)*av a (fun b => b i^3*b j) = -fourth a := by
  have e := next a {i} (j:=j) (by simpa) (fun b => b i^3)
    (fun _ _ h => by rw [h i (by simp)]) id
  simp [h0, ← pow_succ, av_neg] at e
  have s := single a i (fun z => z^4)
  change _=fourth a at s
  linear_combination (m:ℝ)*e - s

private lemma m22 {m} (a : Vec m) (h2 : ∑ i, a i^2=1) (i j : Fin m) (h : j≠i) :
    (m:ℝ)*(m-1)*av a (fun b => b i^2*b j^2) = 1-fourth a := by
  have e := next a {i} (j:=j) (by simpa) (fun b => b i^2)
    (fun _ _ h => by rw [h i (by simp)]) (fun z => z^2)
  have alg (x:ℝ) : x^2*(1-x^2)=x^2-x^4 := by ring
  simp [h2, alg, av_sub] at e
  have s := single a i (fun z => z^2)
  have t := single a i (fun z => z^4)
  rw [h2] at s
  change _=fourth a at t
  linear_combination (m:ℝ)*e + s - t

private lemma m211 {m} (a : Vec m) (h0 : ∑ i, a i=0) (h2 : ∑ i, a i^2=1)
    (i j k : Fin m) (hij : j≠i) (hik : k≠i) (hjk : k≠j) :
    (m:ℝ)*(m-1)*(m-2)*av a (fun b => b i^2*b j*b k) = 2*fourth a-1 := by
  have e := next a {i,j} (j:=k) (by simp [hik,hjk]) (fun b => b i^2*b j)
    (fun _ _ h => by rw [h i (by simp),h j (by simp)]) id
  have alg (x y:ℝ) : x^2*y* (-y + -x)= -(x^3*y) - x^2*y^2 := by ring
  simp [hij.symm,h0,alg,av_sub,av_neg] at e
  have s := m31 a h0 i j hij
  have t := m22 a h2 i j hij
  linear_combination (m:ℝ)*(m-1)*e - s - t

private lemma m1111 {m} (a : Vec m) (h0 : ∑ i, a i=0) (h2 : ∑ i, a i^2=1)
    (i j k l : Fin m) (hij : j≠i) (hik : k≠i) (hjk : k≠j)
    (hil : l≠i) (hjl : l≠j) (hkl : l≠k) :
    (m:ℝ)*(m-1)*(m-2)*(m-3)*av a (fun b => b i*b j*b k*b l) = 3-6*fourth a := by
  have e := next a {i,j,k} (j:=l) (by simp [hil,hjl,hkl]) (fun b => b i*b j*b k)
    (fun _ _ h => by rw [h i (by simp),h j (by simp),h k (by simp)]) id
  have alg (x y z:ℝ) : x*y*z* (-z + -y + -x)= -(x^2*y*z) - y^2*x*z - z^2*x*y := by ring
  simp [hij.symm,hik.symm,hjk.symm,h0,alg,av_sub,av_neg] at e
  have s := m211 a h0 h2 i j k hij hik hjk
  have t := m211 a h0 h2 j i k hij.symm hjk hik
  have q := m211 a h0 h2 k i j hik.symm hjk.symm hij
  linear_combination (m:ℝ)*(m-1)*(m-2)*e - s - t - q

def edge {n} (i : Fin n) (b : Vec (n+1)) := b i.castSucc*b i.succ
def path {n} (b : Vec (n+1)) := ∑ i, edge i b

private theorem edgeMoment {n} (a : Vec (n+1)) (h0 : ∑ i, a i=0) (h2 : ∑ i, a i^2=1)
    (i j : Fin n) :
    let m : ℝ := n+1
    let Q := fourth a
    let A := (1-Q)*(m-2)*(m-3)
    let B := (2*Q-1)*(m-3)
    let D := 3-6*Q
    m*(m-1)*(m-2)*(m-3)*av a (fun b => edge i b*edge j b) =
      D + (if i=j then A-D else 0) + (if i.val+1=j.val then B-D else 0) +
      (if j.val+1=i.val then B-D else 0) := by
  dsimp only
  have ii : i.succ≠i.castSucc := by simp [Fin.ext_iff]
  have jj : j.succ≠j.castSucc := by simp [Fin.ext_iff]
  by_cases h : i=j
  · subst j
    simp only [if_true, Nat.add_one_ne_self, if_false, add_zero]
    have e := m22 a h2 i.castSucc i.succ ii
    push_cast at e
    have re (b : Vec (n+1)) : edge i b*edge i b=b i.castSucc^2*b i.succ^2 := by unfold edge; ring
    simp_rw [re]
    linear_combination ((n:ℝ)+1-2)*((n:ℝ)+1-3)*e
  have hs : i.succ≠j.succ := by simpa
  have hc : i.castSucc≠j.castSucc := by simpa
  have fwd {p q : Fin n} (h : p.val+1=q.val) : p.succ=q.castSucc := Fin.ext h
  have not_fwd {p q : Fin n} (h : p.val+1≠q.val) : p.succ≠q.castSucc :=
    fun e => h (congrArg Fin.val e)
  by_cases h1 : i.val+1=j.val
  · have h2' : j.val+1≠i.val := by omega
    have e := m211 a h0 h2 i.succ i.castSucc j.succ ii.symm hs.symm (not_fwd h2')
    push_cast at e
    have re (b : Vec (n+1)) : edge i b*edge j b = b i.succ^2*b i.castSucc*b j.succ := by
      simp only [edge,← fwd h1]; ring
    simp only [if_neg h,if_pos h1,if_neg h2',add_zero,re]
    linear_combination ((n:ℝ)+1-3)*e
  by_cases h2' : j.val+1=i.val
  · have e := m211 a h0 h2 j.succ j.castSucc i.succ jj.symm hs (not_fwd h1)
    push_cast at e
    have re (b : Vec (n+1)) : edge i b*edge j b = b j.succ^2*b j.castSucc*b i.succ := by
      simp only [edge,← fwd h2']; ring
    simp only [if_neg h,if_neg h1,if_pos h2',add_zero,re]
    linear_combination ((n:ℝ)+1-3)*e
  have e := m1111 a h0 h2 i.castSucc i.succ j.castSucc j.succ
    ii hc.symm (not_fwd h1).symm (not_fwd h2') hs.symm jj
  push_cast at e
  simpa [h,h1,h2',edge,mul_assoc] using e

private theorem countStep (n : ℕ) (c : ℝ) :
    (∑ i : Fin (n+1), ∑ j : Fin (n+1), if i.val+1=j.val then c else 0)=n*c := by
  rw [Fin.sum_univ_castSucc]
  have e (i : Fin n) (j : Fin (n+1)) : i.castSucc.val+1=j.val ↔ j=i.succ := by
    simp [Fin.ext_iff,eq_comm]
  simp only [e]
  have last (j : Fin (n+1)) : n+1≠j.val := by omega
  simp [last,nsmul_eq_mul]

theorem exact_mean {n} (hn : 0<n) (a : Vec (n+1))
    (h0 : ∑ i, a i=0) (h2 : ∑ i, a i^2=1) :
    av a path = -1/(n+1) := by
  have e (i : Fin n) : ((n:ℝ)+1)*n*av a (edge i) = -1 := by
    have h := m11 a h0 h2 i.castSucc i.succ (by simp [Fin.ext_iff])
    change ((n:ℝ)+1)*n*av a (fun b => b i.castSucc*b i.succ) = -1
    simpa using h
  have ea (i : Fin n) : av a (edge i) = -1/(((n:ℝ)+1)*n) := by
    apply (eq_div_iff (by positivity)).2
    linarith only [e i]
  change av a (fun b => ∑ i, edge i b) = _
  rw [av_sum]
  simp [ea,nsmul_eq_mul]
  field_simp

theorem exact_second {n} (hn : 3≤n) (a : Vec (n+1))
    (h0 : ∑ i, a i=0) (h2 : ∑ i, a i^2=1) :
    (n:ℝ)*av a (fun b => path b^2) = 1-(1+1/((n:ℝ)+1))*fourth a := by
  cases n with
  | zero => omega
  | succ n =>
    let m : ℝ := (n:ℝ)+2
    let A := (1-fourth a)*(m-2)*(m-3)
    let B := (2*fourth a-1)*(m-3)
    let D := 3-6*fourth a
    let S := m*(m-1)*(m-2)*(m-3)
    have e (i j : Fin (n+1)) : S*av a (fun b => edge i b*edge j b) =
        D + (if i=j then A-D else 0)+(if i.val+1=j.val then B-D else 0)+
          (if j.val+1=i.val then B-D else 0) := by
      simpa [S,m,A,B,D,Nat.cast_add,add_assoc,one_add_one_eq_two] using edgeMoment a h0 h2 i j
    have countBack : (∑ i : Fin (n+1),∑ j : Fin (n+1), if j.val+1=i.val then B-D else 0)=n*(B-D) := by
      rw [Finset.sum_comm]
      exact countStep n _
    have pe (b : Vec (n+1+1)) : path b^2 = ∑ i,∑ j, edge i b*edge j b := by
      simp only [path,sq,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
    have total : S*av a (fun b => path b^2) =
        ((n:ℝ)+1)^2*D+((n:ℝ)+1)*(A-D)+2*n*(B-D) := by
      simp_rw [pe,av_sum,Finset.mul_sum,e,Finset.sum_add_distrib]
      rw [countStep,countBack]
      simp [nsmul_eq_mul]
      ring
    dsimp [A,B,D,S,m] at total
    push_cast
    field_simp
    have hp : (1:ℝ)<n := by exact_mod_cast (by omega : 1<n)
    have hf : 0<(n:ℝ)*((n:ℝ)-1) := mul_pos (by linarith) (sub_pos.mpr hp)
    apply (mul_left_cancel₀ hf.ne')
    linear_combination total

end
end SerialPermutation

#print axioms SerialPermutation.exact_mean
#print axioms SerialPermutation.exact_second

namespace SerialPermutation
open Finset
noncomputable section
def curr {n} (b : Vec (n+1)) := (∑ i : Fin n, b i.succ) / n
def sden {n} (b : Vec (n+1)) := ∑ i : Fin n, (b i.castSucc - curr b)^2
def snum {n} (b : Vec (n+1)) := ∑ i : Fin n, (b i.castSucc-curr b)*(b i.succ-curr b)
def ratio {n} (b : Vec (n+1)) := snum b / sden b

/-- The asymmetric sample-mean and denominator conventions introduce only
these two endpoint corrections on normalized observations. -/
theorem endpoint_eq {n} (hn : 0<n) (b : Vec (n+1))
    (h0 : ∑ i, b i=0) (h2 : ∑ i, b i^2=1) :
    curr b = -b 0/n ∧
    snum b = path b-b 0*b (Fin.last n)/n ∧
    sden b = 1-b (Fin.last n)^2+(b 0^2-2*b 0*b (Fin.last n))/n := by
  have e1 : ∑ i : Fin n, b i.succ = -b 0 := by rw [Fin.sum_univ_succ] at h0; linarith
  have e2 : ∑ i : Fin n, b i.castSucc = -b (Fin.last n) := by rw [Fin.sum_univ_castSucc] at h0; linarith
  have e3 : ∑ i : Fin n, b i.castSucc^2 = 1-b (Fin.last n)^2 := by
    rw [Fin.sum_univ_castSucc] at h2; linarith
  have hm : curr b = -b 0/n := by simp [curr,e1]
  refine ⟨hm,?_,?_⟩
  · simp only [snum, path, edge, sub_mul, mul_sub, sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      e1,e2,hm]
    field_simp
    ring
  · have alg (x y : ℝ) : (x-y)^2 = x^2-2*(x*y)+y^2 := by ring
    simp only [sden,alg,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,e2,e3,hm]
    field_simp
    ring

private lemma endpoint_prod {n} (a : Vec (n+1)) (M : ℝ) (hM : ∀ i, a i^2≤M) :
    |a 0*a (Fin.last n)| ≤ M := by
  rw [abs_le]
  constructor <;> nlinarith only [hM 0,hM (Fin.last n),
    sq_nonneg (a 0+a (Fin.last n)),sq_nonneg (a 0-a (Fin.last n))]

/-- Deterministic small-endpoint estimate behind the L² comparison. -/
theorem small_endpoint {n} (hn : 1 ≤ n) (b : Vec (n+1)) (M : ℝ)
    (h0 : ∑ i, b i=0) (h2 : ∑ i, b i^2=1)
    (hM : ∀ i, b i^2≤M) (hm : M≤1/8) :
    |ratio b-path b|≤ 8*M*|path b|+2*M/n := by
  have hn' : 0<(n:ℝ) := by positivity
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast hn
  obtain ⟨_,ht,hd⟩ := endpoint_eq (by omega) b h0 h2
  have hp := endpoint_prod b M hM
  obtain ⟨hp₁,hp₂⟩ := abs_le.mp hp
  let u := b 0
  let z := b (Fin.last n)
  have hu : u^2≤M := hM _
  have hz : z^2≤M := hM _
  have d : |sden b-1|≤4*M := by
    rw [hd,abs_le]
    constructor <;> field_simp <;> nlinarith only [hu,hz,hp₁,hp₂,sq_nonneg u,sq_nonneg z,
      mul_nonneg (sub_nonneg.mpr hn1) (sub_nonneg.mpr hz),
      mul_nonneg (sub_nonneg.mpr hn1) (le_trans (sq_nonneg u) hu),
      mul_nonneg (sub_nonneg.mpr hn1) (sq_nonneg z)]
  have dl : 1/2 ≤ sden b := by have := (abs_le.mp d).1; linarith
  have dp : 0<sden b := by linarith
  have eq : ratio b - path b =
      (-(b 0*b (Fin.last n))/n+path b*(1-sden b))/sden b := by
    unfold ratio; rw [ht]; field_simp; ring
  rw [eq,abs_div,abs_of_pos dp, div_le_iff₀ dp]
  calc
    _ ≤ |b 0*b (Fin.last n)| / n + |path b| * |sden b-1| := by
      simpa [abs_div,abs_of_pos hn',abs_mul,abs_sub_comm] using
        abs_add_le (-(b 0*b (Fin.last n))/(n:ℝ)) (path b*(1-sden b))
    _ ≤ M/n + |path b| * (4*M) := by gcongr
    _ ≤ _ := by
      have hMn : 0≤M/n := div_nonneg (le_trans (sq_nonneg u) hu) hn'.le
      have hpm := mul_nonneg (le_trans (sq_nonneg u) hu) (abs_nonneg (path b))
      rw [mul_div_assoc]
      nlinarith only [mul_nonneg (sub_nonneg.mpr dl) hMn,
        mul_nonneg (sub_nonneg.mpr dl) hpm]

/-- For fixed first and last labels, the last interior label is uniform.
Allow an arbitrary remaining edge sum for each label, provided it has the
path Cauchy--Schwarz bound. The squared ratio then averages at most four. -/
theorem conditional_bound {k} (z r : Vec k) (D t : ℝ) (hD : 0<D)
    (hr : ∀ i, |r i| ≤ D) (hz : ∑ i, z i^2 ≤ D) (ht : t^2 ≤ k*D) :
    (∑ i, ((r i+z i*t)/D)^2) ≤ 4*k := by
  have bound (i : Fin k) : (r i+z i*t)^2 ≤ 2*D^2+2*(z i^2*t^2) := by
    have er : r i^2 ≤ D^2 := by simpa using (sq_le_sq₀ (abs_nonneg _) hD.le).mpr (hr i)
    nlinarith only [er,sq_nonneg (r i-z i*t)]
  have e := Finset.sum_le_sum (fun i (_:i∈univ) => bound i)
  simp only [sum_add_distrib, sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul] at e
  simp only [div_pow,← Finset.sum_div]
  apply (div_le_iff₀ (sq_pos_of_pos hD)).2
  nlinarith only [e,mul_le_mul_of_nonneg_right hz (sq_nonneg t),
    mul_le_mul_of_nonneg_left ht hD.le]

theorem prefix_bound {k} (s : ℝ) (z : Vec k) :
    |∑ i : Fin k, (Fin.cons s z : Vec (k+1)) i.castSucc * z i| ≤ s^2 + ∑ i, z i^2 := by
  let w : Vec (k+1) := Fin.cons s z
  have all : ∑ j : Fin (k+1), w j^2 = s^2 + ∑ i,z i^2 := by simp [w,Fin.sum_univ_succ]
  have hpre : ∑ i : Fin k, w i.castSucc^2 ≤ s^2 + ∑ i,z i^2 := by
    rw [Fin.sum_univ_castSucc] at all
    linarith only [all,sq_nonneg (w (Fin.last k))]
  have minus := Finset.sum_nonneg (s:=univ) (fun (i : Fin k) _ => sq_nonneg (w i.castSucc-z i))
  have plus := Finset.sum_nonneg (s:=univ) (fun (i : Fin k) _ => sq_nonneg (w i.castSucc+z i))
  have alg (x y : ℝ) : (x-y)^2=x^2-2*(x*y)+y^2 := by ring
  have alg' (x y : ℝ) : (x+y)^2=x^2+2*(x*y)+y^2 := by ring
  simp only [alg,alg',sum_add_distrib,sum_sub_distrib,← Finset.mul_sum] at minus plus
  change |∑ i, w i.castSucc*z i| ≤ _
  rw [abs_le]
  constructor <;> linarith only [hpre,minus,plus,sq_nonneg s]

end
end SerialPermutation

#print axioms SerialPermutation.endpoint_eq
#print axioms SerialPermutation.small_endpoint
#print axioms SerialPermutation.conditional_bound
#print axioms SerialPermutation.prefix_bound
