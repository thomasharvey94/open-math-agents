import Mathlib

/-! Congruent folded sheets on a unit cube (Nandakumar, MathOverflow 494950).
Exact cubically aligned rectangle covers yield the belt counts below. Generic
coordinate sections have perimeter four. The length measure of the belts of
each type gives the two transverse-width identities. See also the explicit
5-by-5 and 7-by-7 cubical grid tilings and their independent verification. -/
namespace OMA.S_mo_494950
open Finset

def BeltCertificate (n : ℕ) (L W : ℝ) : Prop :=
  0 < L ∧ 0 < W ∧ n*L*W=6 ∧
  ∃ (S : Finset (ℕ × ℕ)) (mass : ℕ × ℕ → ℝ),
    (∀ p ∈ S, 0 < mass p ∧ (p.1:ℝ)*L+p.2*W=4) ∧
    (∑ p ∈ S, mass p)=3 ∧
    (∑ p ∈ S, mass p*p.1)=n*W ∧ (∑ p ∈ S, mass p*p.2)=n*L

abbrev Cell := ℤ × ℤ × ℤ

def coord (p : Cell) (a : ℕ) : ℤ :=
  if a=0 then p.1 else if a=1 then p.2.1 else p.2.2

def gridValue (m j : ℕ) : ℤ := 1-(m:ℤ)+2*j

def cubeCells (m : ℕ) : List Cell := Id.run do
  let mut out := []
  for i in List.range m do
    for j in List.range m do
      let x:=gridValue m i
      let y:=gridValue m j
      for t in [-(m:ℤ),(m:ℤ)] do
        out := out ++ [(t,x,y),(x,t,y),(x,y,t)]
  return out

structure Patch where
  firstAxis : ℕ
  firstSign : ℤ
  secondAxis : ℕ
  secondSign : ℤ
  cells : List Cell
deriving DecidableEq

def develop (m : ℕ) (t : Patch) (p : Cell) : ℤ × ℤ :=
  let a := t.firstAxis
  let b := t.secondAxis
  let c := 3-a-b
  if a=b then
    if a=0 then (coord p 1,coord p 2) else if a=1 then (coord p 0,coord p 2)
    else (coord p 0,coord p 1)
  else (coord p c, if coord p a=t.firstSign*m then -(m-t.secondSign*coord p b)
                   else m-t.firstSign*coord p a)

def rectAt (points : List (ℤ × ℤ)) (origin : ℤ × ℤ) (a b : ℕ) : Bool :=
  (List.range a).all (fun i => (List.range b).all
    (fun j => points.contains (origin.1+2*i,origin.2+2*j)))

def rectangular (m : ℕ) (t : Patch) : Bool :=
  let pts := t.cells.map (develop m t)
  t.firstAxis < 3 && t.secondAxis < 3 &&
  (t.firstSign==1 || t.firstSign== -1) && (t.secondSign==1 || t.secondSign== -1) &&
  t.cells.length==6 && t.cells.all (fun p =>
    coord p t.firstAxis==t.firstSign*m ||
    (t.firstAxis != t.secondAxis && coord p t.secondAxis==t.secondSign*m)) &&
  pts.any (fun o => rectAt pts o 2 3 || rectAt pts o 3 2)

def ExactGridCover (m : ℕ) (T : List Patch) : Prop :=
  T.length=m^2 ∧ T.all (rectangular m)=true ∧ (T.flatMap Patch.cells).Perm (cubeCells m)

private theorem two_pairs {n a b c d : ℕ} {L W : ℝ}
    (hL : 0 < L) (hW : 0 < W) (harea : n*L*W=6)
    (h1 : (a:ℝ)*L+b*W=4) (h2 : (c:ℝ)*L+d*W=4) (hdiff : c < a) :
    ∃ k : ℕ, 0 < k ∧ 8*n ∣ 3*k^2 ∧ 3*k ≤ 8*n := by
  have hac : (c:ℝ) < a := by exact_mod_cast hdiff
  have hbd : b < d := by
    by_contra! h
    have h' : (d:ℝ) ≤ b := by exact_mod_cast h
    nlinarith [mul_pos (sub_pos.mpr hac) hL,mul_nonneg (sub_nonneg.mpr h') hW.le]
  let s := a-c
  let r := d-b
  let k := a*r+b*s
  have hs : (s:ℝ)=a-c := Nat.cast_sub hdiff.le
  have hr : (r:ℝ)=d-b := Nat.cast_sub hbd.le
  have rel : (s:ℝ)*L=(r:ℝ)*W := by rw [hs,hr];linarith
  have kw : (k:ℝ)*W=4*s := by
    simp only [k,Nat.cast_add,Nat.cast_mul]
    linear_combination (s:ℝ)*h1-(a:ℝ)*rel
  have kl : (k:ℝ)*L=4*r := by
    simp only [k,Nat.cast_add,Nat.cast_mul]
    linear_combination (r:ℝ)*h1+(b:ℝ)*rel
  have hn : 3*k^2=8*n*r*s := by
    have eq : (3:ℝ)*(k:ℝ)^2=8*n*r*s := by
      linear_combination ((n:ℝ)*(k:ℝ)*W/2)*kl + ((n:ℝ)*2*r)*kw - ((k:ℝ)^2/2)*harea
    exact_mod_cast eq
  have hk : 0 < k := by
    have : 0 < r := Nat.sub_pos_of_lt hbd
    have : 0 < a := by omega
    dsimp [k];positivity
  have hsmall : r*s ≤ k := by
    have hsa : s ≤ a := Nat.sub_le _ _
    dsimp [k];nlinarith [Nat.mul_le_mul_left r hsa]
  refine ⟨k,hk,⟨r*s,by rw [hn];ring⟩,?_⟩
  have hk' : 3*k*k ≤ 8*n*k := by
    rw [show 3*k*k=3*k^2 by ring,hn]
    simpa only [mul_assoc] using Nat.mul_le_mul_left (8*n) hsmall
  exact Nat.le_of_mul_le_mul_right hk' hk

private theorem belt_result (n : ℕ) (_hn : 0 < n) (L W : ℝ)
    (h : BeltCertificate n L W) : 2 ∣ n ∨ 3 ∣ n ∨ ¬ Squarefree n := by
  obtain ⟨hl,hw,area,S,mass,hs,hm,ha,hb⟩ := h
  by_contra! bad
  obtain ⟨h2,h3,hsq⟩ := bad
  have hn3 : n.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
  have hn2 : n.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
  have non : S.Nonempty := by
    by_contra! he
    simp [he] at hm
  obtain ⟨x,hx⟩ := non
  by_cases same : ∀ y ∈ S, y=x
  · have heq : S={x} := by ext y;simp only [mem_singleton];exact ⟨same y,fun h => h ▸ hx⟩
    rw [heq,sum_singleton] at hm ha hb
    rw [hm] at ha hb
    have he : 3*x.1*x.2=2*n := by
      have eq : (3:ℝ)*x.1*x.2=2*n := by
        linear_combination ((x.2:ℝ))*ha+(n*W/3)*hb+(n/3)*area
      exact_mod_cast eq
    have dd : 3 ∣ 2*n := he ▸ dvd_mul_of_dvd_left (dvd_mul_right 3 x.1) x.2
    exact h3 ((Nat.prime_three.dvd_mul.mp dd).resolve_left (by decide))
  · push Not at same
    obtain ⟨y,hy,hyx⟩ := same
    have h1 := (hs x hx).2
    have h2' := (hs y hy).2
    have neq : x.1 ≠ y.1 := by
      intro hxy
      have eq : (x.2:ℝ)=y.2 := by rw [hxy] at h1;nlinarith only [h1,h2',hw]
      exact hyx (Prod.ext hxy.symm (by exact_mod_cast eq.symm))
    have ex : ∃ k : ℕ, 0 < k ∧ 8*n ∣ 3*k^2 ∧ 3*k ≤ 8*n := by
      rcases lt_or_gt_of_ne neq with hlt|hgt
      · exact two_pairs hl hw area h2' h1 hlt
      · exact two_pairs hl hw area h1 h2' hgt
    obtain ⟨k,hk,hdiv,hle⟩ := ex
    have nd : n ∣ 3*k^2 := (dvd_mul_left n 8).trans hdiv
    have nk2 : n ∣ k^2 := hn3.dvd_of_dvd_mul_left nd
    have nk : n ∣ k := by
      rw [← Nat.prod_primeFactors_of_squarefree hsq,Nat.prod_primeFactors_dvd_iff hk.ne']
      intro p hp
      obtain ⟨hpr,hpn⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primeFactors.mpr ⟨hpr,hpr.dvd_of_dvd_pow (hpn.1.trans nk2),hk.ne'⟩
    have kd : 8 ∣ k^2 := (show Nat.Coprime 8 3 by decide).dvd_of_dvd_mul_left
      ((dvd_mul_right 8 n).trans hdiv)
    have k4 : 4 ∣ k := by
      have z := Nat.mod_add_div k 4
      have rem : k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
      rcases rem with h|h|h|h
      · exact Nat.dvd_of_mod_eq_zero h
      all_goals
        obtain ⟨q,hq⟩ := kd

        have z' : k= k%4+4*(k/4) := z.symm
        rw [h] at z'
        rw [z'] at hq
        ring_nf at hq
        omega
    have n4 : n.Coprime 4 := by simpa using hn2.pow_right 2
    have big : n*4 ∣ k := n4.mul_dvd_of_dvd_of_dvd nk k4
    have := Nat.le_of_dvd hk big
    omega

private def cover5 : List Patch := [
  ⟨0,-1,0,-1,[(-5,-4,-4), (-5,-4,-2), (-5,-4,0), (-5,-2,-4), (-5,-2,-2), (-5,-2,0)]⟩,
  ⟨0,-1,1,-1,[(-5,-4,2), (-5,-4,4), (-4,-5,2), (-4,-5,4), (-2,-5,2), (-2,-5,4)]⟩,
  ⟨0,-1,0,-1,[(-5,-2,2), (-5,-2,4), (-5,0,2), (-5,0,4), (-5,2,2), (-5,2,4)]⟩,
  ⟨0,-1,0,-1,[(-5,0,-4), (-5,0,-2), (-5,0,0), (-5,2,-4), (-5,2,-2), (-5,2,0)]⟩,
  ⟨0,-1,1,1,[(-5,4,-4), (-5,4,-2), (-4,5,-4), (-4,5,-2), (-2,5,-4), (-2,5,-2)]⟩,
  ⟨0,-1,1,1,[(-5,4,0), (-5,4,2), (-5,4,4), (-4,5,0), (-4,5,2), (-4,5,4)]⟩,
  ⟨1,-1,1,-1,[(-4,-5,-4), (-4,-5,-2), (-4,-5,0), (-2,-5,-4), (-2,-5,-2), (-2,-5,0)]⟩,
  ⟨2,-1,2,-1,[(-4,-4,-5), (-4,-2,-5), (-4,0,-5), (-2,-4,-5), (-2,-2,-5), (-2,0,-5)]⟩,
  ⟨2,-1,2,-1,[(-4,2,-5), (-4,4,-5), (-2,2,-5), (-2,4,-5), (0,2,-5), (0,4,-5)]⟩,
  ⟨2,1,2,1,[(-4,-4,5), (-4,-2,5), (-2,-4,5), (-2,-2,5), (0,-4,5), (0,-2,5)]⟩,
  ⟨2,1,2,1,[(-4,0,5), (-4,2,5), (-4,4,5), (-2,0,5), (-2,2,5), (-2,4,5)]⟩,
  ⟨1,1,1,1,[(-2,5,0), (-2,5,2), (-2,5,4), (0,5,0), (0,5,2), (0,5,4)]⟩,
  ⟨1,1,1,1,[(0,5,-4), (0,5,-2), (2,5,-4), (2,5,-2), (4,5,-4), (4,5,-2)]⟩,
  ⟨1,-1,1,-1,[(0,-5,2), (0,-5,4), (2,-5,2), (2,-5,4), (4,-5,2), (4,-5,4)]⟩,
  ⟨1,-1,1,-1,[(0,-5,-2), (0,-5,0), (2,-5,-2), (2,-5,0), (4,-5,-2), (4,-5,0)]⟩,
  ⟨1,-1,2,-1,[(0,-5,-4), (0,-4,-5), (2,-5,-4), (2,-4,-5), (4,-5,-4), (4,-4,-5)]⟩,
  ⟨2,-1,2,-1,[(0,-2,-5), (0,0,-5), (2,-2,-5), (2,0,-5), (4,-2,-5), (4,0,-5)]⟩,
  ⟨0,1,2,-1,[(2,2,-5), (2,4,-5), (4,2,-5), (4,4,-5), (5,2,-4), (5,4,-4)]⟩,
  ⟨2,1,2,1,[(0,0,5), (0,2,5), (0,4,5), (2,0,5), (2,2,5), (2,4,5)]⟩,
  ⟨0,1,2,1,[(2,-4,5), (2,-2,5), (4,-4,5), (4,-2,5), (5,-4,4), (5,-2,4)]⟩,
  ⟨1,1,1,1,[(2,5,0), (2,5,2), (2,5,4), (4,5,0), (4,5,2), (4,5,4)]⟩,
  ⟨0,1,2,1,[(4,0,5), (4,2,5), (4,4,5), (5,0,4), (5,2,4), (5,4,4)]⟩,
  ⟨0,1,0,1,[(5,-4,-4), (5,-4,-2), (5,-2,-4), (5,-2,-2), (5,0,-4), (5,0,-2)]⟩,
  ⟨0,1,0,1,[(5,-4,0), (5,-4,2), (5,-2,0), (5,-2,2), (5,0,0), (5,0,2)]⟩,
  ⟨0,1,0,1,[(5,2,-2), (5,2,0), (5,2,2), (5,4,-2), (5,4,0), (5,4,2)]⟩
]

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem cert5 : ExactGridCover 5 cover5 := by unfold ExactGridCover; decide

private def cover7 : List Patch := [
  ⟨0,-1,0,-1,[(-7,-6,-6), (-7,-6,-4), (-7,-6,-2), (-7,-4,-6), (-7,-4,-4), (-7,-4,-2)]⟩,
  ⟨0,-1,1,-1,[(-7,-6,0), (-7,-6,2), (-6,-7,0), (-6,-7,2), (-4,-7,0), (-4,-7,2)]⟩,
  ⟨0,-1,0,-1,[(-7,-4,0), (-7,-4,2), (-7,-2,0), (-7,-2,2), (-7,0,0), (-7,0,2)]⟩,
  ⟨0,-1,0,-1,[(-7,-2,-4), (-7,-2,-2), (-7,0,-4), (-7,0,-2), (-7,2,-4), (-7,2,-2)]⟩,
  ⟨0,-1,2,-1,[(-7,-2,-6), (-7,0,-6), (-7,2,-6), (-6,-2,-7), (-6,0,-7), (-6,2,-7)]⟩,
  ⟨0,-1,0,-1,[(-7,2,0), (-7,2,2), (-7,4,0), (-7,4,2), (-7,6,0), (-7,6,2)]⟩,
  ⟨0,-1,0,-1,[(-7,4,-6), (-7,4,-4), (-7,4,-2), (-7,6,-6), (-7,6,-4), (-7,6,-2)]⟩,
  ⟨1,-1,1,-1,[(-6,-7,-6), (-6,-7,-4), (-6,-7,-2), (-4,-7,-6), (-4,-7,-4), (-4,-7,-2)]⟩,
  ⟨2,-1,2,-1,[(-6,-6,-7), (-6,-4,-7), (-4,-6,-7), (-4,-4,-7), (-2,-6,-7), (-2,-4,-7)]⟩,
  ⟨2,-1,2,-1,[(-6,4,-7), (-6,6,-7), (-4,4,-7), (-4,6,-7), (-2,4,-7), (-2,6,-7)]⟩,
  ⟨1,1,1,1,[(-6,7,-6), (-6,7,-4), (-4,7,-6), (-4,7,-4), (-2,7,-6), (-2,7,-4)]⟩,
  ⟨1,1,1,1,[(-6,7,-2), (-6,7,0), (-4,7,-2), (-4,7,0), (-2,7,-2), (-2,7,0)]⟩,
  ⟨1,1,1,1,[(-6,7,2), (-6,7,4), (-4,7,2), (-4,7,4), (-2,7,2), (-2,7,4)]⟩,
  ⟨0,-1,0,-1,[(-7,2,4), (-7,2,6), (-7,4,4), (-7,4,6), (-7,6,4), (-7,6,6)]⟩,
  ⟨0,-1,0,-1,[(-7,-4,4), (-7,-4,6), (-7,-2,4), (-7,-2,6), (-7,0,4), (-7,0,6)]⟩,
  ⟨0,-1,1,-1,[(-7,-6,4), (-7,-6,6), (-6,-7,4), (-6,-7,6), (-4,-7,4), (-4,-7,6)]⟩,
  ⟨2,1,2,1,[(-6,-6,7), (-6,-4,7), (-4,-6,7), (-4,-4,7), (-2,-6,7), (-2,-4,7)]⟩,
  ⟨2,1,2,1,[(-6,-2,7), (-6,0,7), (-4,-2,7), (-4,0,7), (-2,-2,7), (-2,0,7)]⟩,
  ⟨2,1,2,1,[(-6,2,7), (-6,4,7), (-4,2,7), (-4,4,7), (-2,2,7), (-2,4,7)]⟩,
  ⟨1,1,2,1,[(-6,6,7), (-6,7,6), (-4,6,7), (-4,7,6), (-2,6,7), (-2,7,6)]⟩,
  ⟨2,-1,2,-1,[(-4,-2,-7), (-4,0,-7), (-4,2,-7), (-2,-2,-7), (-2,0,-7), (-2,2,-7)]⟩,
  ⟨1,-1,1,-1,[(-2,-7,-6), (-2,-7,-4), (-2,-7,-2), (0,-7,-6), (0,-7,-4), (0,-7,-2)]⟩,
  ⟨1,-1,1,-1,[(-2,-7,0), (-2,-7,2), (0,-7,0), (0,-7,2), (2,-7,0), (2,-7,2)]⟩,
  ⟨1,-1,1,-1,[(-2,-7,4), (-2,-7,6), (0,-7,4), (0,-7,6), (2,-7,4), (2,-7,6)]⟩,
  ⟨2,-1,2,-1,[(0,-6,-7), (0,-4,-7), (0,-2,-7), (2,-6,-7), (2,-4,-7), (2,-2,-7)]⟩,
  ⟨2,1,2,1,[(0,-6,7), (0,-4,7), (0,-2,7), (2,-6,7), (2,-4,7), (2,-2,7)]⟩,
  ⟨2,-1,2,-1,[(0,0,-7), (0,2,-7), (0,4,-7), (2,0,-7), (2,2,-7), (2,4,-7)]⟩,
  ⟨2,1,2,1,[(0,0,7), (0,2,7), (0,4,7), (2,0,7), (2,2,7), (2,4,7)]⟩,
  ⟨1,1,2,-1,[(0,6,-7), (0,7,-6), (0,7,-4), (2,6,-7), (2,7,-6), (2,7,-4)]⟩,
  ⟨1,1,2,1,[(0,6,7), (0,7,4), (0,7,6), (2,6,7), (2,7,4), (2,7,6)]⟩,
  ⟨1,1,1,1,[(0,7,-2), (0,7,0), (0,7,2), (2,7,-2), (2,7,0), (2,7,2)]⟩,
  ⟨1,-1,1,-1,[(2,-7,-6), (2,-7,-4), (2,-7,-2), (4,-7,-6), (4,-7,-4), (4,-7,-2)]⟩,
  ⟨0,1,1,-1,[(4,-7,0), (4,-7,2), (6,-7,0), (6,-7,2), (7,-6,0), (7,-6,2)]⟩,
  ⟨1,-1,2,1,[(4,-7,4), (4,-7,6), (4,-6,7), (6,-7,4), (6,-7,6), (6,-6,7)]⟩,
  ⟨0,1,0,1,[(7,-6,4), (7,-6,6), (7,-4,4), (7,-4,6), (7,-2,4), (7,-2,6)]⟩,
  ⟨2,1,2,1,[(4,-4,7), (4,-2,7), (4,0,7), (6,-4,7), (6,-2,7), (6,0,7)]⟩,
  ⟨2,-1,2,-1,[(4,-6,-7), (4,-4,-7), (4,-2,-7), (6,-6,-7), (6,-4,-7), (6,-2,-7)]⟩,
  ⟨2,-1,2,-1,[(4,0,-7), (4,2,-7), (4,4,-7), (6,0,-7), (6,2,-7), (6,4,-7)]⟩,
  ⟨1,1,2,-1,[(4,6,-7), (4,7,-6), (4,7,-4), (6,6,-7), (6,7,-6), (6,7,-4)]⟩,
  ⟨2,1,2,1,[(4,2,7), (4,4,7), (4,6,7), (6,2,7), (6,4,7), (6,6,7)]⟩,
  ⟨1,1,1,1,[(4,7,-2), (4,7,0), (4,7,2), (6,7,-2), (6,7,0), (6,7,2)]⟩,
  ⟨0,1,1,1,[(4,7,4), (4,7,6), (6,7,4), (6,7,6), (7,6,4), (7,6,6)]⟩,
  ⟨0,1,1,-1,[(6,-7,-6), (6,-7,-4), (6,-7,-2), (7,-6,-6), (7,-6,-4), (7,-6,-2)]⟩,
  ⟨0,1,0,1,[(7,-4,-6), (7,-4,-4), (7,-2,-6), (7,-2,-4), (7,0,-6), (7,0,-4)]⟩,
  ⟨0,1,0,1,[(7,-4,-2), (7,-4,0), (7,-4,2), (7,-2,-2), (7,-2,0), (7,-2,2)]⟩,
  ⟨0,1,0,1,[(7,0,-2), (7,0,0), (7,0,2), (7,2,-2), (7,2,0), (7,2,2)]⟩,
  ⟨0,1,0,1,[(7,0,4), (7,0,6), (7,2,4), (7,2,6), (7,4,4), (7,4,6)]⟩,
  ⟨0,1,0,1,[(7,2,-6), (7,2,-4), (7,4,-6), (7,4,-4), (7,6,-6), (7,6,-4)]⟩,
  ⟨0,1,0,1,[(7,4,-2), (7,4,0), (7,4,2), (7,6,-2), (7,6,0), (7,6,2)]⟩
]

set_option maxRecDepth 9000 in
set_option maxHeartbeats 6000000 in
private theorem cert7 : ExactGridCover 7 cover7 := by unfold ExactGridCover; decide

#print axioms belt_result
#print axioms cert5
#print axioms cert7
end OMA.S_mo_494950
