import OMAStatements.S_mo_318747

/-! Uniform lattice-point bounds for spheres of fixed intrinsic dimension.
Proof contributed by thomasharvey94 for MathOverflow 318747. The target translation
is the statement proposed by huddster2000 in open-math-agents pull request 142360.
The theorem in SphereUniform strengthens it by making the estimate independent of
the ambient dimension, the affine plane and the center.
-/
/- SphereCoords -/
section
namespace LatticeSphere

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- An integer vector viewed in the standard Euclidean coordinates. -/
noncomputable def latticePoint {d : ℕ} (n : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i => (n i : ℝ))

@[simp] theorem latticePoint_apply {d : ℕ} (n : Fin d → ℤ) (i : Fin d) :
    latticePoint n i = (n i : ℝ) := rfl

end LatticeSphere
end

/- GramCircle -/
section
open scoped RealInnerProductSpace
namespace LatticeSphere
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def encode {R : Type*} [CommRing R] (A B C P Q : R) : R × R :=
  (A*(2*Q-C)-B*(2*P-A),2*P-A)

theorem encode_gram (A B C x y : ℝ)
    (eq : A*x^2+2*B*x*y+C*y^2=A*x+C*y) :
    let e := encode A B C (A*x+B*y) (B*x+C*y)
    e.1^2+(A*C-B^2)*e.2^2=A^2*C*(A+C-2*B) := by
  dsimp [encode]
  linear_combination 4*A*(A*C-B^2)*eq

theorem encode_injective {R : Type*} [CommRing R] [IsDomain R]
    (A B C : R) (ha:A≠0) (ht:(2:R)≠0) :
    Function.Injective (fun q:R×R=>encode A B C q.1 q.2) := by
  rintro ⟨p,q⟩ ⟨p',q'⟩ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp only [encode] at h1 h2
  have hp : p=p' := mul_left_cancel₀ ht (sub_left_inj.mp h2)
  subst p'
  have hq : q=q' := mul_left_cancel₀ ht (sub_left_inj.mp (mul_left_cancel₀ ha (sub_left_inj.mp h1)))
  exact Prod.ext rfl hq

private theorem circle_inner (p w : V) (h : ‖w-p‖=‖p‖) :
    2*(inner ℝ w p)=‖w‖^2 := by
  have e := norm_sub_sq_real w p
  rw [h] at e
  linarith

theorem plane_norm_identity (p u v w : V) (x y : ℝ) (hw:w=x • u+y • v)
    (hu : ‖u-p‖=‖p‖) (hv : ‖v-p‖=‖p‖) (hc : ‖w-p‖=‖p‖) :
    let A := (inner ℝ u u)
    let B := (inner ℝ u v)
    let C := (inner ℝ v v)
    let e := encode A B C (inner ℝ u w) (inner ℝ v w)
    e.1^2+(A*C-B^2)*e.2^2 = A^2*C*‖u-v‖^2 := by
  let A := (inner ℝ u u)
  let B := (inner ℝ u v)
  let C := (inner ℝ v v)
  have huu := circle_inner p u hu
  have hvv := circle_inner p v hv
  have hww := circle_inner p w hc
  rw [←real_inner_self_eq_norm_sq,hw] at hww
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,real_inner_comm u v] at hww
  have hG : A*x^2+2*B*x*y+C*y^2=A*x+C*y := by
    dsimp [A,B,C]
    rw [←real_inner_self_eq_norm_sq] at huu hvv
    linear_combination x*huu + y*hvv - hww
  have huv : ‖u-v‖^2 = A+C-2*B := by
    dsimp [A,B,C]
    rw [norm_sub_sq_real]
    simp only [real_inner_self_eq_norm_sq]
    ring
  dsimp only
  rw [hw,inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_smul_right,real_inner_smul_right,real_inner_comm u v,huv]
  convert encode_gram A B C x y hG using 1 <;> dsimp [A,B,C,encode] <;> ring

end
end LatticeSphere
end

/- EuclidGram -/
section
open Submodule
namespace LatticeSphere
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem sphere_not_on_line {p u v : E} (hu : u≠0) (hv : v≠0) (hne : v≠u)
    (huc : ‖u-p‖=‖p‖) (hvc : ‖v-p‖=‖p‖) : v∉Submodule.span ℝ {u} := by
  intro h
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp h
  have ueq := norm_sub_sq_real u p
  have veq := norm_sub_sq_real v p
  rw [huc] at ueq
  rw [hvc,←ht,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left] at veq
  have hpos : 0 < ‖u‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have ele : (t*(t-1))*‖u‖^2=0 := by linear_combination t*ueq-veq
  have hf := (mul_eq_zero.mp ele).resolve_right hpos.ne'
  rcases mul_eq_zero.mp hf with h0|h1
  · exact hv (by rw [←ht,h0,zero_smul])
  · exact hne (by rw [←ht,sub_eq_zero.mp h1,one_smul])

theorem span_two_eq [FiniteDimensional ℝ E] {U : Submodule ℝ E} {u v : E}
    (dim : Module.finrank ℝ U≤2) (hu : u∈U) (hv : v∈U)
    (hun : u≠0) (hvn : v∉Submodule.span ℝ {u}) : Submodule.span ℝ {u,v}=U := by
  let A := Submodule.span ℝ ({u}:Set E)
  let B := Submodule.span ℝ ({u,v}:Set E)
  have hA : u∈A := Submodule.subset_span (by simp)
  have hB : v∈B := Submodule.subset_span (by simp)
  have hab : A≤B := Submodule.span_mono (by simp)
  have h1 : (⊥ : Submodule ℝ E)<A := bot_lt_iff_ne_bot.mpr (by intro hh; rw [hh] at hA; exact hun hA)
  have h2 : A<B := lt_of_le_of_ne hab (by
    intro hh
    have hmem : v ∈ A := hh.symm ▸ hB
    exact hvn hmem)
  have r1 := Submodule.finrank_lt_finrank_of_lt h1
  have r2 := Submodule.finrank_lt_finrank_of_lt h2
  simp only [finrank_bot] at r1
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    intro x hx
    rcases (show x=u ∨ x=v by simpa using hx) with rfl|rfl
    · exact hu
    · exact hv
  · change Module.finrank ℝ U ≤ Module.finrank ℝ B
    omega

theorem gram_pos {u v : E} (hu : u≠0) (hv : v∉Submodule.span ℝ {u}) :
    0 < (inner ℝ u u)*(inner ℝ v v)-(inner ℝ u v)^2 := by
  let A := inner ℝ u u
  let B := inner ℝ u v
  have ha : 0<A := by dsimp [A]; rw [real_inner_self_eq_norm_sq]; positivity
  have hn : A • v-B • u≠0 := by
    intro he
    have hh := sub_eq_zero.mp he
    apply hv
    apply Submodule.mem_span_singleton.mpr
    refine ⟨A⁻¹*B,?_⟩
    rw [mul_smul,←hh,←mul_smul,inv_mul_cancel₀ ha.ne',one_smul]
  have hpos : 0 < inner ℝ (A • v-B • u) (A • v-B • u) :=
    real_inner_self_pos.mpr hn
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,real_inner_comm u v] at hpos
  have hprod : 0 < A*(A*inner ℝ v v-B^2) := by
    dsimp [A,B] at hpos ⊢
    nlinarith
  exact pos_of_mul_pos_right hprod ha.le

theorem coordinates_injective {u v w w' : E} (hw : w∈Submodule.span ℝ {u,v})
    (hw' : w'∈Submodule.span ℝ {u,v})
    (h1 : inner ℝ u w=inner ℝ u w') (h2 : inner ℝ v w=inner ℝ v w') : w=w' := by
  have h := (Submodule.span ℝ ({u,v}:Set E)).sub_mem hw hw'
  obtain ⟨a,b,he⟩ := Submodule.mem_span_pair.mp h
  have hzero : inner ℝ (w-w') (w-w')=0 := by
    nth_rw 1 [←he]
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,inner_sub_right,inner_sub_right,h1,h2]
    ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

end
end LatticeSphere
end

/- LatticeEncoding -/
section
open Finset
namespace LatticeSphere
noncomputable section
variable {d : ℕ}
abbrev ZPoint (d : ℕ) := Fin d → ℤ

theorem point_injective : Function.Injective (latticePoint (d:=d)) := by
  intro u v he
  funext i
  have h := congrArg (fun p:Space d=>p i) he
  simpa using h

@[simp] theorem point_zero : latticePoint (0:ZPoint d)=0 := by ext i; simp
@[simp] theorem point_sub (u v : ZPoint d) : latticePoint (u-v)=latticePoint u-latticePoint v := by
  ext i
  simp [Pi.sub_apply]

def dotZ (u v : ZPoint d) : ℤ := ∑ j,u j*v j
theorem dot_real (u v : ZPoint d) : (dotZ u v:ℝ)=inner ℝ (latticePoint u) (latticePoint v) := by
  simp [dotZ,PiLp.inner_apply,Real.inner_apply,mul_comm]

theorem dot_self (u : ZPoint d) : (dotZ u u:ℝ)=‖latticePoint u‖^2 := by
  rw [dot_real,real_inner_self_eq_norm_sq]

theorem dot_pos {u : ZPoint d} (hu : u ≠ 0) : 0 < dotZ u u := by
  have hh : latticePoint u≠0 := by
    intro hz
    exact hu (point_injective (hz.trans point_zero.symm))
  exact_mod_cast (show (0:ℝ)<dotZ u u by rw [dot_self]; exact sq_pos_of_pos (norm_pos_iff.mpr hh))

def discriminant (u v : ZPoint d) : ℤ := dotZ u u*dotZ v v-(dotZ u v)^2
def circleNumber (u v : ZPoint d) : ℤ := (dotZ u u)^2*dotZ v v*dotZ (u-v) (u-v)
def latticeCode (u v w : ZPoint d) : ℤ×ℤ := encode (dotZ u u) (dotZ u v) (dotZ v v) (dotZ u w) (dotZ v w)

theorem code_identity {p : Space d} {u v w : ZPoint d} (hw : latticePoint w∈Submodule.span ℝ {latticePoint u,latticePoint v})
    (hu : ‖latticePoint u-p‖=‖p‖) (hv : ‖latticePoint v-p‖=‖p‖) (hc : ‖latticePoint w-p‖=‖p‖) :
    (latticeCode u v w).1^2+discriminant u v*(latticeCode u v w).2^2=circleNumber u v := by
  obtain ⟨x,y,he⟩ := Submodule.mem_span_pair.mp hw
  have h := plane_norm_identity _ _ _ _ x y he.symm hu hv hc
  rw [←point_sub,←dot_self] at h
  simp only [←dot_real] at h
  dsimp only [encode] at h
  dsimp [latticeCode,discriminant,circleNumber,encode]
  exact_mod_cast h

theorem code_inj {u v w w' : ZPoint d} (hu : u≠0)
    (hw : latticePoint w∈Submodule.span ℝ {latticePoint u,latticePoint v})
    (hw' : latticePoint w'∈Submodule.span ℝ {latticePoint u,latticePoint v})
    (he : latticeCode u v w=latticeCode u v w') : w=w' := by
  have h := encode_injective _ _ _ (dot_pos hu).ne' (by norm_num) (show
    (fun q:ℤ×ℤ=>encode (dotZ u u) (dotZ u v) (dotZ v v) q.1 q.2) (dotZ u w,dotZ v w) =
    (fun q:ℤ×ℤ=>encode (dotZ u u) (dotZ u v) (dotZ v v) q.1 q.2) (dotZ u w',dotZ v w') from he)
  apply point_injective
  apply coordinates_injective hw hw'
  · simp only [←dot_real]; exact_mod_cast (Prod.mk.inj h).1
  · simp only [←dot_real]; exact_mod_cast (Prod.mk.inj h).2

theorem circleNumber_bound {u v : ZPoint d} {R : ℝ} (hR : 0≤R)
    (hu : ‖latticePoint u‖ ≤ 2*R) (hv : ‖latticePoint v‖ ≤ 2*R)
    (hw : ‖latticePoint (u-v)‖ ≤ 2*R) : (circleNumber u v:ℝ) ≤ (2*R)^8 := by
  unfold circleNumber
  push_cast
  simp only [dot_self]
  calc
    _ ≤ ((2*R)^2)^2*(2*R)^2*(2*R)^2 := by gcongr
    _ = _ := by ring

end
end LatticeSphere
end

/- RootResidues -/
section
open Finset
namespace LatticeSphere
noncomputable section

theorem ramified_split {d n a : ℕ} (hd : Squarefree d) (hn : 0 < n) (ha : n ∣ a^2+d) :
    ∃ g h : ℕ, n=g*h ∧ g.Coprime h ∧ ∀ x, n ∣ x^2+d → g ∣ x ∧ h.Coprime x := by
  let g := n.gcd d
  let h := n/g
  have hgn : g ∣ n := Nat.gcd_dvd_left _ _
  have hgd : g ∣ d := Nat.gcd_dvd_right _ _
  have hsq := Squarefree.squarefree_of_dvd hgd hd
  have hg (x : ℕ) (hx : n ∣ x^2+d) : g ∣ x :=
    (hsq.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp ((Nat.dvd_add_iff_left hgd).mpr (hgn.trans hx))
  have eq : g*h=n := Nat.mul_div_cancel' hgn
  have hu : g.Coprime h := by
    apply Nat.coprime_of_dvd
    intro p hp hpg hph
    have hpn : p*p ∣ n := eq ▸ mul_dvd_mul hpg hph
    have hpa : p*p ∣ a^2 := by simpa only [pow_two] using mul_dvd_mul (hpg.trans (hg a ha)) (hpg.trans (hg a ha))
    exact (Nat.squarefree_iff_prime_squarefree.mp hd p hp) ((Nat.dvd_add_iff_right hpa).mpr (hpn.trans ha))
  refine ⟨g,h,eq.symm,hu,fun x hx=>⟨hg x hx,?_⟩⟩
  apply Nat.coprime_of_dvd
  intro p hp hph hpx
  have hpn : p ∣ n := eq ▸ (hph.trans (dvd_mul_left h g))
  have hpd : p ∣ d := (Nat.dvd_add_iff_right (dvd_pow hpx (by decide : 2 ≠ 0))).mpr (hpn.trans hx)
  have hpg : p ∣ g := Nat.dvd_gcd hpn hpd
  have h1 : p ∣ 1 := by simpa only [Nat.Coprime.gcd_eq_one hu] using Nat.dvd_gcd hpg hph
  exact hp.not_dvd_one h1

theorem difference_factors {d n h x a : ℕ} (hh : h ∣ n) (hx : n ∣ x^2+d) (ha : n ∣ a^2+d) :
    ∃ l r : ℕ, l*r=h ∧ (l:ℤ) ∣ (x:ℤ)-a ∧ (r:ℤ) ∣ (x:ℤ)+a := by
  have h1 : (h:ℤ) ∣ (x:ℤ)^2+d := by exact_mod_cast hh.trans hx
  have h2 : (h:ℤ) ∣ (a:ℤ)^2+d := by exact_mod_cast hh.trans ha
  have h3 := dvd_sub h1 h2
  rw [show ((x:ℤ)^2+d)-((a:ℤ)^2+d)=((x:ℤ)-a)*((x:ℤ)+a) by ring] at h3
  have h4 := Int.natAbs_dvd_natAbs.mpr h3
  simp only [Int.natAbs_natCast,Int.natAbs_mul] at h4
  obtain ⟨l,r,hl,hr,he⟩ := Nat.dvd_mul.mp h4
  exact ⟨l,r,he,Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hl),
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hr)⟩

theorem same_factor_spacing {l r a x y : ℤ}
    (xl : l ∣ x-a) (yl : l ∣ y-a) (xr : r ∣ x+a) (yr : r ∣ y+a) :
    l*r ∣ a*(2*(x-y)) := by
  have u : l ∣ x-y := by simpa using dvd_sub xl yl
  have v : r ∣ x-y := by simpa using dvd_sub xr yr
  have h1 := mul_dvd_mul u xr
  have h2 := mul_dvd_mul xl v
  have h3 := dvd_sub h1 h2
  rw [show (x-y)*(x+a)-(x-a)*(x-y)=a*(2*(x-y)) by ring] at h3
  exact h3

theorem half_unique {n x y : ℕ} (hn : 0 < n) (hx : x<n) (hy : y<n)
    (hh : (2*x<n ↔ 2*y<n)) (h : (n:ℤ) ∣ 2*((x:ℤ)-y)) : x=y := by
  have hn' : 0<(n:ℤ) := by exact_mod_cast hn
  have lo : -((n:ℤ)) < 2*((x:ℤ)-y) := by omega
  have hi : 2*((x:ℤ)-y)<n := by omega
  obtain ⟨k,hk⟩ := h
  have h0 : k=0 := by
    by_contra! h
    rcases lt_or_gt_of_ne h with hneg|hpos
    · have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hn'.le
      omega
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hn'.le
      omega
  rw [h0,mul_zero] at hk
  omega

end
end LatticeSphere
end

/- QuadraticRoots -/
section
open Finset
namespace LatticeSphere
noncomputable section

/-- For squarefree d, the roots of -d modulo n admit an injective encoding
by a positive divisor of n and one bit. This uniform estimate avoids both
prime-power root counting and ideal factorization. -/
theorem quadratic_roots_card {d n : ℕ} (hd : Squarefree d) (hn : 0 < n) (s : Finset ℕ)
    (hs : ∀ x∈s, x<n ∧ n ∣ x^2+d) : s.card ≤ 2*n.divisors.card := by
  classical
  by_cases hem : s.Nonempty
  · obtain ⟨a,ha⟩ := hem
    obtain ⟨g,h,eq,hcop,hre⟩ := ramified_split hd hn (hs a ha).2
    have hh : h ∣ n := eq ▸ dvd_mul_left _ _
    have hpos : 0 < h := by
      by_contra! hz
      have hh0 : h=0 := by omega
      simp [hh0] at eq
      omega
    have hrs := fun x : ↥s => difference_factors hh (hs x.val x.property).2 (hs a ha).2
    choose l r he hl hr using hrs
    have hldiv (x : ↥s) : l x ∣ n := dvd_trans ⟨r x,(he x).symm⟩ hh
    let code (x : ↥s) : ↥n.divisors × Bool :=
      (⟨l x,Nat.mem_divisors.mpr ⟨hldiv x,hn.ne'⟩⟩,decide (2*x.val<n))
    have inj : Function.Injective code := by
      intro x y e
      have h1 : l x=l y := congrArg (fun b : ↥n.divisors × Bool=>b.1.val) e
      have h2 : (2*x.val<n ↔ 2*y.val<n) := by
        have hb : decide (2*x.val<n)=decide (2*y.val<n) := congrArg Prod.snd e
        simpa using hb
      have hlpos : 0 < l x := by
        by_contra! h0
        have hz : l x=0 := by omega
        have := he x
        simp [hz] at this
        omega
      have rxy : r x=r y := Nat.eq_of_mul_eq_mul_left hlpos (by rw [he x,h1,he y])
      have hdv := same_factor_spacing (hl x) (h1 ▸ hl y) (hr x) (rxy ▸ hr y)
      rw [←Nat.cast_mul,he x] at hdv
      have hv := (hre a (hs a ha).2).2.isCoprime.dvd_of_dvd_mul_left hdv
      have gx : (g:ℤ) ∣ (x.val:ℤ) := Int.natCast_dvd_natCast.mpr (hre _ (hs _ x.property).2).1
      have gy : (g:ℤ) ∣ (y.val:ℤ) := Int.natCast_dvd_natCast.mpr (hre _ (hs _ y.property).2).1
      have htotal := hcop.isCoprime.mul_dvd (dvd_mul_of_dvd_right (dvd_sub gx gy) 2) hv
      rw [←Nat.cast_mul,←eq] at htotal
      exact Subtype.ext (half_unique hn (hs _ x.property).1 (hs _ y.property).1 h2 htotal)
    simpa [Nat.mul_comm] using Fintype.card_le_of_injective code inj
  · simp [Finset.not_nonempty_iff_eq_empty.mp hem]

end
end LatticeSphere
end

/- NormFiber -/
section
namespace LatticeSphere
open Finset
noncomputable section

def normForm (d : ℤ) (p : ℤ×ℤ) : ℤ := p.1^2+d*p.2^2

def fiberMap (d : ℤ) (u p : ℤ×ℤ) : ℤ×ℤ :=
  (u.1*p.1+d*u.2*p.2, u.1*p.2-u.2*p.1)

theorem lagrange (d : ℤ) (u p : ℤ×ℤ) :
    normForm d (fiberMap d u p) = normForm d u * normForm d p := by
  dsimp [normForm,fiberMap]; ring

theorem fiberMap_injective {d : ℤ} {u : ℤ×ℤ} (hu : normForm d u ≠ 0) :
    Function.Injective (fiberMap d u) := by
  rintro ⟨x,y⟩ ⟨x',y'⟩ he
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  dsimp only [fiberMap] at h1 h2
  apply Prod.ext
  · apply mul_left_cancel₀ hu
    dsimp [normForm]
    linear_combination u.1*h1 - d*u.2*h2
  · apply mul_left_cancel₀ hu
    dsimp [normForm]
    linear_combination u.1*h2 + u.2*h1

theorem fiber_four {d m : ℤ} (hd : 0 < d) (hm : 0 < m) (u p : ℤ×ℤ)
    (hu : normForm d u=m) (hp : normForm d p=m) (hdiv : m ∣ (fiberMap d u p).2) :
    fiberMap d u p ∈ ({(m,0),(-m,0),(0,m),(0,-m)} : Finset (ℤ×ℤ)) := by
  obtain ⟨k,hk⟩ := hdiv
  let t := (fiberMap d u p).1
  have h := lagrange d u p
  rw [hu,hp] at h
  change t^2+d*(fiberMap d u p).2^2=m*m at h
  rw [hk,mul_pow] at h
  have hm2 : 0 < m^2 := sq_pos_of_pos hm
  have hdk : d*k^2 ≤ 1 := by
    by_contra! ho
    have hh := mul_lt_mul_of_pos_right ho hm2
    nlinarith [sq_nonneg t]
  have kk : k^2 ≤ 1 := by nlinarith [mul_nonneg (show 0 ≤ d-1 by omega) (sq_nonneg k)]
  have hh : k=0 ∨ k=1 ∨ k= -1 := by
    have ha : |k| ≤ 1 := by simpa using kk
    obtain ⟨hlo,hhi⟩ := abs_le.mp ha
    omega
  have e : fiberMap d u p = (t,m*k) := Prod.ext rfl hk
  rw [e]
  rcases hh with rfl|rfl|rfl
  · simp at h ⊢
    have ht : t=m ∨ t= -m := sq_eq_sq_iff_eq_or_eq_neg.mp (by nlinarith)
    exact ht.elim Or.inl (fun h=>Or.inr (Or.inl h))
  · have ht : t=0 := by norm_num at h; nlinarith [sq_nonneg t,mul_nonneg (show 0 ≤ d-1 by omega) hm2.le]
    simp [ht]
  · have ht : t=0 := by norm_num at h; nlinarith [sq_nonneg t,mul_nonneg (show 0 ≤ d-1 by omega) hm2.le]
    simp [ht]

theorem congruence_fiber_card {d m : ℤ} (hd : 0 < d) (hm : 0 < m) (s : Finset (ℤ×ℤ))
    (hn : ∀ p∈s,normForm d p=m) (hdiv : ∀u∈s,∀p∈s,m∣(fiberMap d u p).2) :
    s.card ≤ 4 := by
  classical
  by_cases h : s.Nonempty
  · obtain ⟨u,hu⟩ := h
    let t : Finset (ℤ×ℤ) := {(m,0),(-m,0),(0,m),(0,-m)}
    have ht : t.card ≤ 4 := by
      dsimp [t]
      calc
        _ ≤ _ := Finset.card_insert_le _ _
        _ ≤ _ := Nat.succ_le_succ (Finset.card_insert_le _ _)
        _ ≤ _ := Nat.succ_le_succ (Nat.succ_le_succ (Finset.card_insert_le _ _))
        _ = 4 := by simp
    apply le_trans _ ht
    exact Finset.card_le_card_of_injOn (fiberMap d u)
      (fun p hp=>fiber_four hd hm u p (hn u hu) (hn p hp) (hdiv u hu p hp))
      (fiberMap_injective (by rw [hn u hu]; omega)).injOn
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

end
end LatticeSphere
end

/- PrimitiveNorm -/
section
open Finset
namespace LatticeSphere
noncomputable section

def residueSlope (n : ℕ) (p : ℤ×ℤ) : ZMod n := (p.1:ZMod n)*(p.2:ZMod n)⁻¹

theorem slope_data {n d : ℕ} (hn : 0 < n) (p : ℤ×ℤ) (he : normForm d p=n)
    (hp : IsCoprime p.1 p.2) :
    (residueSlope n p).val<n ∧ n ∣ (residueSlope n p).val^2+d ∧
    (residueSlope n p)*(p.2:ZMod n)=(p.1:ZMod n) := by
  letI : NeZero n := ⟨hn.ne'⟩
  have hc : IsCoprime (n:ℤ) p.2 := by
    obtain ⟨u,v,heq⟩ := hp
    refine ⟨u^2,2*u*v*p.1+(v^2-u^2*d)*p.2,?_⟩
    rw [←he]
    dsimp [normForm]
    calc
      _ = (u*p.1+v*p.2)^2 := by ring
      _ = 1 := by rw [heq,one_pow]
  have hu := (ZMod.coe_int_isUnit_iff_isCoprime _ _).mpr hc
  have hh : (residueSlope n p)*(p.2:ZMod n)=(p.1:ZMod n) := by
    unfold residueSlope
    rw [mul_assoc,ZMod.inv_mul_of_unit _ hu,mul_one]
  have hz : (p.1:ZMod n)^2+(d:ZMod n)*(p.2:ZMod n)^2 = 0 := by
    have e := congrArg (fun t:ℤ=>(t:ZMod n)) he
    simpa [normForm] using e
  have hroot : (residueSlope n p)^2+(d:ZMod n) = 0 := by
    apply (hu.pow 2).mul_right_cancel
    rw [zero_mul,add_mul,←mul_pow,hh,hz]
  refine ⟨ZMod.val_lt _,?_,hh⟩
  apply Int.natCast_dvd_natCast.mp
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  simpa only [ZMod.natCast_zmod_val] using hroot

theorem primitive_norm_card {n d : ℕ} (hn : 0 < n) (hd : Squarefree d) (hpos:0 < d)
    (s : Finset (ℤ×ℤ)) (he : ∀p∈s, normForm d p=n) (hc : ∀p∈s, IsCoprime p.1 p.2) :
    s.card ≤ 8*n.divisors.card := by
  classical
  letI : NeZero n := ⟨hn.ne'⟩
  let f := fun p : ℤ×ℤ => (residueSlope n p).val
  have info (p) (hp:p∈s) := slope_data hn p (he p hp) (hc p hp)
  have hroot := quadratic_roots_card hd hn (s.image f) (by
    rintro r hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    exact ⟨(info p hp).1,(info p hp).2.1⟩)
  have hf (t:ℕ) : (s.filter (fun p=>f p=t)).card ≤ 4 := by
    apply congruence_fiber_card (d:=(d:ℤ)) (m:=(n:ℤ)) (by exact_mod_cast hpos) (by exact_mod_cast hn)
    · intro p hp; exact he p (mem_filter.mp hp).1
    intro u hu p hp
    obtain ⟨hu,hu'⟩ := mem_filter.mp hu
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    have eq : residueSlope n u=residueSlope n p := by
      simpa only [f,ZMod.natCast_zmod_val] using congrArg (fun k:ℕ=>(k:ZMod n)) (hu'.trans hp'.symm)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    dsimp only [fiberMap]
    push_cast
    rw [←(info u hu).2.2,←(info p hp).2.2,eq]
    ring
  calc
    _ = ∑ t∈s.image f,(s.filter (fun p=>f p=t)).card := Finset.card_eq_sum_card_fiberwise (fun p hp=>mem_image_of_mem _ hp)
    _ ≤ ∑ _t∈s.image f,4 := sum_le_sum (fun t _=>hf t)
    _ ≤ _ := by simp; omega

end
end LatticeSphere
end

/- AllNorms -/
section
open Finset
namespace LatticeSphere
noncomputable section

def content (p : ℤ×ℤ) : ℕ := p.1.gcd p.2
def divide (g : ℕ) (p : ℤ×ℤ) : ℤ×ℤ := (p.1/(g:ℤ),p.2/(g:ℤ))
def scalePair (g : ℕ) (p : ℤ×ℤ) : ℤ×ℤ := ((g:ℤ)*p.1,(g:ℤ)*p.2)

theorem normalize_pair {n d : ℕ} (hn : 0 < n) (p : ℤ×ℤ) (he : normForm d p=n) :
    let g := content p
    let q := divide g p
    0 < g ∧ g ∣ n ∧ 0 < n/g^2 ∧ n/g^2 ∣ n ∧
      scalePair g q=p ∧ IsCoprime q.1 q.2 ∧ normForm d q=(n/g^2 : ℕ) := by
  let g := content p
  let q := divide g p
  change 0 < g ∧ g ∣ n ∧ 0 < n/g^2 ∧ n/g^2 ∣ n ∧
    scalePair g q=p ∧ IsCoprime q.1 q.2 ∧ normForm d q=(n/g^2 : ℕ)
  have h1 : (g:ℤ) ∣ p.1 := Int.gcd_dvd_left _ _
  have h2 : (g:ℤ) ∣ p.2 := Int.gcd_dvd_right _ _
  have hx : (g:ℤ)*q.1=p.1 := by rw [mul_comm]; exact Int.ediv_mul_cancel h1
  have hy : (g:ℤ)*q.2=p.2 := by rw [mul_comm]; exact Int.ediv_mul_cancel h2
  have hnz : g≠0 := by
    intro hz
    rw [hz] at hx hy
    simp at hx hy
    simp [normForm,hx.symm,hy.symm] at he
    omega
  have hg : (g:ℤ)≠0 := by exact_mod_cast hnz
  have hpr : IsCoprime q.1 q.2 := by
    refine ⟨Int.gcdA p.1 p.2,Int.gcdB p.1 p.2,?_⟩
    apply mul_left_cancel₀ hg
    calc
      _ = p.1*Int.gcdA p.1 p.2+p.2*Int.gcdB p.1 p.2 := by rw [←hx,←hy]; ring
      _ = _ := by rw [mul_one]; exact (Int.gcd_eq_gcd_ab _ _).symm
  have hcalc : (n:ℤ)=(g:ℤ)^2*normForm d q := by
    rw [←he]
    unfold normForm
    rw [←hx,←hy];ring
  have hpos : 0 < normForm d q := by
    by_contra! h
    have hle := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (g:ℤ)) h
    omega
  let m := (normForm d q).toNat
  have hmq : (m:ℤ)=normForm d q := Int.toNat_of_nonneg hpos.le
  have hn' : n=g^2*m := by rw [←hmq] at hcalc; exact_mod_cast hcalc
  have hm : n/g^2=m := by rw [hn',Nat.mul_div_cancel_left _ (by positivity : 0 < g^2)]
  rw [hm]
  exact ⟨Nat.pos_of_ne_zero hnz,⟨g*m,by rw [hn',pow_two];ring⟩,by omega,
    ⟨g^2,by rw [hn',Nat.mul_comm]⟩,Prod.ext hx hy,hpr,hmq.symm⟩

theorem all_squarefree_card {n d : ℕ} (hn : 0 < n) (hd : Squarefree d) (hdp : 0 < d)
    (s : Finset (ℤ×ℤ)) (he : ∀p∈s, normForm d p=n) : s.card ≤ 8*n.divisors.card^2 := by
  classical
  have info (p) (hp:p∈s) := normalize_pair hn p (he p hp)
  have fiber (g) (hg:g∈n.divisors) : (s.filter (fun p=>content p=g)).card ≤ 8*n.divisors.card := by
    let f := s.filter (fun p=>content p=g)
    rcases f.eq_empty_or_nonempty with hf|hf
    · change f.card ≤ _; simp [hf]
    obtain ⟨p,hp⟩ := hf
    have get (x) (hx:x∈f) := (mem_filter.mp hx).2 ▸ info x (mem_filter.mp hx).1
    have hget (x) (hx:x∈f) : 0 < n/g^2 ∧ n/g^2 ∣ n ∧ scalePair g (divide g x)=x ∧
        IsCoprime (divide g x).1 (divide g x).2 ∧ normForm d (divide g x)=(n/g^2:ℕ) := by
      simpa only [(mem_filter.mp hx).2] using (info x (mem_filter.mp hx).1).2.2
    let t := f.image (divide g)
    have hcard : t.card=f.card := Finset.card_image_iff.mpr (fun x hx y hy hxy=>by
      rw [←(hget x hx).2.2.1,←(hget y hy).2.2.1, hxy])
    have bound := primitive_norm_card (hget p hp).1 hd hdp t
      (fun y hy=>by obtain ⟨x,hx,rfl⟩ := mem_image.mp hy; exact (hget x hx).2.2.2.2)
      (fun y hy=>by obtain ⟨x,hx,rfl⟩ := mem_image.mp hy; exact (hget x hx).2.2.2.1)
    have subset : (n/g^2).divisors ⊆ n.divisors := by
      intro x hx
      exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hx).1.trans (hget p hp).2.1,hn.ne'⟩
    change f.card ≤ _
    rw [←hcard]
    exact bound.trans (Nat.mul_le_mul_left 8 (card_le_card subset))
  calc
    _ = ∑ g∈n.divisors,(s.filter (fun p=>content p=g)).card := card_eq_sum_card_fiberwise
      (fun p hp=>Nat.mem_divisors.mpr ⟨(info p hp).2.1,hn.ne'⟩)
    _ ≤ ∑ _g∈n.divisors,8*n.divisors.card := sum_le_sum fiber
    _ = _ := by simp;ring

theorem all_norm_card {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (s : Finset (ℤ×ℤ)) (he : ∀p∈s,normForm d p=n) : s.card ≤ 8*n.divisors.card^2 := by
  obtain ⟨a,b,ha,hb,hab,hsq⟩ := Nat.sq_mul_squarefree_of_pos hd
  let f := fun p : ℤ×ℤ => (p.1,(b:ℤ)*p.2)
  have inj : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨z,w⟩ h
    change (x,(b:ℤ)*y)=(z,(b:ℤ)*w) at h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (mul_left_cancel₀ (by exact_mod_cast hb.ne' : (b:ℤ)≠0) h2)
  rw [←Finset.card_image_of_injective s inj]
  apply all_squarefree_card hn hsq ha
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  rw [←he q hq,←hab]
  dsimp [normForm,f]; push_cast; ring

end
end LatticeSphere
end

/- DivisorGrowth -/
section
open Finset
namespace LatticeSphere
noncomputable section

/-- An elementary uniform divisor bound. The implied constant only depends
on the exponent, and the proof gives an explicit choice of that constant. -/
theorem divisor_growth {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ K*(n:ℝ)^ε := by
  classical
  let t := (2:ℝ)^ε-1
  have ht : 0 < t := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hε)
  let C := max 1 t⁻¹
  have hc : 1 ≤ C := le_max_left _ _
  have hct : 1 ≤ C*t := by
    calc
      1 = t⁻¹*t := (inv_mul_cancel₀ ht.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le
  obtain ⟨P,hP⟩ := exists_nat_gt ((2:ℝ)^(ε⁻¹))
  refine ⟨C^P, pow_pos (lt_of_lt_of_le zero_lt_one hc) _,?_⟩
  intro n hn
  let w := fun p : ℕ => if p<P then C else 1
  have each (p e : ℕ) (hp : 2 ≤ p) : (e:ℝ)+1 ≤ w p*((p:ℝ)^e)^ε := by
    have hpp : (2:ℝ) ≤ p := by exact_mod_cast hp
    have hg : 0 ≤ (p:ℝ) := by positivity
    have hre : ((p:ℝ)^e)^ε = ((p:ℝ)^ε)^e := by
      rw [←Real.rpow_natCast,←Real.rpow_mul hg,mul_comm,Real.rpow_mul hg,Real.rpow_natCast]
    rw [hre]
    by_cases h : p<P
    · simp only [w,h,if_true]
      have hBern := one_add_mul_le_pow (show -2 ≤ t by linarith) e
      have hle : (1+t)^e ≤ ((p:ℝ)^ε)^e := by
        dsimp [t]
        rw [add_sub_cancel]
        gcongr
      calc
        (e:ℝ)+1 ≤ C*(1+(e:ℝ)*t) := by
          nlinarith [mul_nonneg (show 0≤(e:ℝ) by positivity) (sub_nonneg.mpr hct)]
        _ ≤ C*((p:ℝ)^ε)^e := mul_le_mul_of_nonneg_left (hBern.trans hle) (by linarith)
    · simp only [w,h,if_false,one_mul]
      have hbig : (2:ℝ) ≤ (p:ℝ)^ε := by
        have hr : (P:ℝ) ≤ p := by exact_mod_cast Nat.le_of_not_gt h
        have hh := Real.rpow_le_rpow (show 0≤(2:ℝ)^ε⁻¹ by positivity) (hP.le.trans hr) hε.le
        simpa [←Real.rpow_mul (show 0≤(2:ℝ) by norm_num),hε.ne'] using hh
      calc
        (e:ℝ)+1 ≤ (2:ℝ)^e := by
          have hh := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1) e
          norm_num at hh
          linarith
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hbig _
  have pos (p : ℕ) : 0 ≤ w p := by dsimp [w]; split_ifs <;> linarith
  have hcard : (n.primeFactors.filter (fun p=>p<P)).card ≤ P := by
    simpa using Finset.card_le_card (show n.primeFactors.filter (fun p=>p<P) ⊆ range P
      from fun p hp=>mem_range.mpr (mem_filter.mp hp).2)
  have hw : (∏ p ∈ n.primeFactors,w p) ≤ C^P := by
    simp only [w,←Finset.prod_filter,Finset.prod_const]
    exact pow_le_pow_right₀ hc hcard
  have H : (∏ p ∈ n.primeFactors,((p:ℝ)^n.factorization p)^ε) = (n:ℝ)^ε := by
    rw [Real.finsetProd_rpow n.primeFactors (fun p=>(p:ℝ)^n.factorization p) (fun _ _=>by positivity) ε]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  rw [Nat.card_divisors hn,Nat.cast_prod]
  push_cast
  calc
    _ ≤ ∏ p ∈ n.primeFactors,w p*((p:ℝ)^n.factorization p)^ε :=
      Finset.prod_le_prod (fun p _=>by positivity)
        (fun p hp=>each _ _ (Nat.prime_of_mem_primeFactors hp).two_le)
    _ = _ := Finset.prod_mul_distrib
    _ ≤ _ := by rw [H]; exact mul_le_mul_of_nonneg_right hw (by positivity)

end
end LatticeSphere
end

/- CircleBase -/
section
open Finset
namespace LatticeSphere
noncomputable section

theorem reduce_circle {d : ℕ} (V : AffineSubspace ℝ (Space d)) (a : Space d) (R : ℝ)
    (hR : 1≤R) (hdim : Module.finrank ℝ V.direction ≤ 2) (S : Finset (ZPoint d))
    (hS : ∀z∈S,latticePoint z∈V ∧ ‖latticePoint z-a‖=R) (hsize : 2<S.card) :
    ∃ n:ℕ, 0<n ∧ (n:ℝ)≤(2*R)^8 ∧ S.card≤8*n.divisors.card^2 := by
  classical
  obtain ⟨o,z1,z2,ho,h1,h2,h01,h02,h12⟩ := Finset.two_lt_card_iff.mp hsize
  let u := z1-o
  let v := z2-o
  let p := a-latticePoint o
  have hpc : ‖p‖=R := by dsimp [p];rw [norm_sub_rev];exact (hS o ho).2
  have on (z) (hz:z∈S) : ‖latticePoint (z-o)-p‖=‖p‖ := by
    rw [point_sub,hpc]
    dsimp only [p]
    simpa only [sub_sub_sub_cancel_right] using (hS z hz).2
  have within (z) (hz:z∈S) : latticePoint (z-o)∈V.direction := by
    rw [point_sub]
    exact V.vsub_mem_direction (hS z hz).1 (hS o ho).1
  have hun : u≠0 := sub_ne_zero.mpr h01.symm
  have hvn : v≠0 := sub_ne_zero.mpr h02.symm
  have uv : u≠v := fun e=>h12 (sub_left_inj.mp e)
  have hnreal {x : ZPoint d} (hx:x≠0) : latticePoint x≠0 := fun e=>hx (point_injective (e.trans point_zero.symm))
  have hline := sphere_not_on_line (hnreal hun) (hnreal hvn) (fun h=>uv (point_injective h.symm)) (on z1 h1) (on z2 h2)
  have hpdir := span_two_eq hdim (within z1 h1) (within z2 h2) (hnreal hun) hline
  have inplane (z) (hz:z∈S) : latticePoint (z-o)∈Submodule.span ℝ {latticePoint u,latticePoint v} := by
    rw [hpdir]; exact within z hz
  let D := discriminant u v
  let N := circleNumber u v
  have hD : 0<D := by
    have h := gram_pos (hnreal hun) hline
    simp only [←dot_real] at h
    dsimp [D,discriminant]
    exact_mod_cast h
  have hN : 0<N := by
    dsimp [N,circleNumber]
    exact mul_pos (mul_pos (sq_pos_of_pos (dot_pos hun)) (dot_pos hvn)) (dot_pos (sub_ne_zero.mpr uv))
  have map_eq (z) (hz:z∈S) :
      (latticeCode u v (z-o)).1^2+D*(latticeCode u v (z-o)).2^2=N :=
    code_identity (inplane z hz) (on z1 h1) (on z2 h2) (on z hz)
  let f (z : ZPoint d) := latticeCode u v (z-o)
  have inj : Set.InjOn f S := by
    intro x hx y hy e
    exact sub_left_inj.mp (code_inj hun (inplane x hx) (inplane y hy) e)
  have bound := all_norm_card (n:=N.toNat) (d:=D.toNat) (by omega) (by omega) (S.image f) (by
    rintro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    dsimp only [normForm]
    rw [Int.toNat_of_nonneg hD.le,Int.toNat_of_nonneg hN.le]
    exact map_eq z hz)
  rw [Finset.card_image_iff.mpr inj] at bound
  have hdia (x) (hx:x∈S) (y) (hy:y∈S) : ‖latticePoint (x-y)‖≤2*R := by
    rw [point_sub]
    calc
      _ = ‖(latticePoint x-a)-(latticePoint y-a)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
      _ = _ := by rw [(hS x hx).2,(hS y hy).2]; ring
  have maxN := circleNumber_bound (R:=R) (by linarith) (hdia z1 h1 o ho) (hdia z2 h2 o ho)
    (show ‖latticePoint (u-v)‖≤2*R by simpa only [u,v,sub_sub_sub_cancel_right] using hdia z1 h1 z2 h2)
  refine ⟨N.toNat,by omega,?_,bound⟩
  have cast : (N.toNat:ℝ)=(N:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hN.le
  rw [cast]
  exact maxN

/-- The arbitrary-plane base case for the dimension-uniform lattice sphere bound. -/
theorem circle_base {ε : ℝ} (hε : 0<ε) :
    ∃ C:ℝ, 0<C ∧ ∀ (d:ℕ) (V:AffineSubspace ℝ (Space d)) (a:Space d) (R:ℝ),
    1≤R → Module.finrank ℝ V.direction≤2 → ∀ S:Finset (ZPoint d),
    (∀ z∈S,latticePoint z∈V ∧ ‖latticePoint z-a‖=R) → (S.card:ℝ)≤C*R^ε := by
  obtain ⟨K,hK,hτ⟩ := divisor_growth (ε:=ε/16) (by positivity)
  let C := 8*K^2*(2:ℝ)^ε+2
  have hC : 2 ≤ C := by dsimp [C]; linarith [show 0 ≤ 8*K^2*(2:ℝ)^ε by positivity]
  refine ⟨C,by linarith,?_⟩
  intro d V a R hR hdim S hS
  have hr : 0<R := by linarith
  have hRpow : 1≤R^ε := Real.one_le_rpow hR hε.le
  by_cases small : S.card≤2
  · calc
      (S.card:ℝ) ≤ 2 := by exact_mod_cast small
      _ ≤ C*R^ε := by nlinarith [mul_nonneg (show 0≤C by linarith) (sub_nonneg.mpr hRpow)]
  obtain ⟨n,hn,hm,hs⟩ := reduce_circle V a R hR hdim S hS (by omega)
  have hn' : 0 ≤ (n:ℝ) := by positivity
  have hmax := Real.rpow_le_rpow hn' hm (show 0≤ε/16 by positivity)
  have hb : (n.divisors.card:ℝ) ≤ K*(((2*R)^8)^((ε:ℝ)/16)) :=
    (hτ n hn.ne').trans (mul_le_mul_of_nonneg_left hmax hK.le)
  have hx : ((((2*R)^8)^((ε:ℝ)/16))^2)=(2*R)^ε := by
    rw [←Real.rpow_natCast _ 2,←Real.rpow_mul (by positivity),←Real.rpow_natCast _ 8,←Real.rpow_mul (by positivity)]
    congr 1;ring
  calc
    (S.card:ℝ) ≤ 8*(n.divisors.card:ℝ)^2 := by exact_mod_cast hs
    _ ≤ 8*(K*(((2*R)^8)^((ε:ℝ)/16)))^2 := by gcongr
    _ ≤ C*R^ε := by
      rw [mul_pow,hx,Real.mul_rpow (by norm_num) hr.le]
      dsimp [C]
      nlinarith

end
end LatticeSphere
end

/- EuclidSlicing -/
section
open Finset Set
namespace LatticeSphere
noncomputable section

abbrev Plane (d : ℕ) := AffineSubspace ℝ (Space d)

/-- The base estimate applies to ambient centers as well as centers in the plane. -/
def CircleBound (ε C : ℝ) : Prop :=
  ∀ (d : ℕ) (V : Plane d) (a : Space d) (R : ℝ), 1 ≤ R →
    Module.finrank ℝ V.direction ≤ 2 → ∀ S : Finset (Fin d → ℤ),
    (∀ z∈S, latticePoint z∈V ∧ ‖latticePoint z-a‖=R) →
    (S.card:ℝ) ≤ C * R^ε

private lemma coordinate_range {d:ℕ} {a:Space d} {z:Fin d→ℤ} {R:ℝ}
    (hz:‖latticePoint z-a‖=R) (i:Fin d) :
    z i∈Finset.Icc ⌈a i-R⌉ ⌊a i+R⌋ := by
  have h := PiLp.norm_apply_le (latticePoint z-a) i
  rw [hz] at h
  change ‖(z i:ℝ)-a i‖ ≤ R at h
  rw [Real.norm_eq_abs,abs_le] at h
  exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith),Int.le_floor.mpr (by linarith)⟩

private lemma window_card (x R:ℝ) (hR:1 ≤ R) :
    ((Finset.Icc ⌈x-R⌉ ⌊x+R⌋).card:ℝ) ≤ 3*R := by
  by_cases h : ⌈x-R⌉ ≤ ⌊x+R⌋+1
  · have hh := Int.card_Icc_of_le _ _ h
    have he : ((Finset.Icc ⌈x-R⌉ ⌊x+R⌋).card:ℝ) = ((⌊x+R⌋+1-⌈x-R⌉:ℤ):ℝ) := by exact_mod_cast hh
    rw [he]; push_cast
    linarith [Int.floor_le (x+R),Int.le_ceil (x-R)]
  · have e : Finset.Icc ⌈x-R⌉ ⌊x+R⌋=∅ := Finset.Icc_eq_empty_of_lt (by omega)
    rw [e];simp;linarith

private lemma cut_coordinate {d:ℕ} (V:Plane d) (hpos:0<Module.finrank ℝ V.direction) :
    ∃ i : Fin d, Module.finrank ℝ (V.direction ⊓ LinearMap.ker (EuclideanSpace.proj i).toLinearMap : Submodule ℝ (Space d)) <
      Module.finrank ℝ V.direction := by
  have hne : V.direction ≠ ⊥ := by intro he; rw [he,finrank_bot] at hpos;omega
  obtain ⟨v,hv,hv0⟩ := V.direction.ne_bot_iff.mp hne
  have hn : ∃ i:Fin d,v i≠0 := by
    by_contra! ho
    apply hv0; ext i; exact ho i
  obtain ⟨i,hi⟩ := hn
  refine ⟨i,Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left ?_)⟩
  intro he
  have hh : v∈V.direction ⊓ LinearMap.ker (EuclideanSpace.proj i).toLinearMap := he.symm ▸ hv
  exact hi hh.2

/-- Each ambient coordinate slice decreases the dimension while increasing
the cardinality bound by at most 3R, uniformly in ambient dimension. -/
theorem slice_bound {ε C:ℝ} (hC:0<C) (base:CircleBound ε C) (n:ℕ) :
    ∀ (d:ℕ) (V:Plane d) (a:Space d) (R:ℝ), 1 ≤ R →
      Module.finrank ℝ V.direction ≤ n+2 → ∀ S:Finset (Fin d→ℤ),
      (∀z∈S, latticePoint z∈V ∧ ‖latticePoint z-a‖=R) →
      (S.card:ℝ) ≤ (3*R)^n * (C*R^ε) := by
  classical
  induction n with
  | zero =>
    intro d V a R hR hr S hS
    simpa using base d V a R hR hr S hS
  | succ n ih =>
    intro d V a R hR hr S hS
    let K := (3*R)^n*(C*R^ε)
    have hK : 0 ≤ K := by dsimp [K]; positivity
    by_cases small : Module.finrank ℝ V.direction ≤ n+2
    · have b:=ih d V a R hR small S hS
      change (S.card:ℝ) ≤ K at b
      rw [pow_succ]
      calc
        (S.card:ℝ) ≤ K := b
        _ ≤ (3*R)*K := le_mul_of_one_le_left hK (by linarith)
        _ = _ := by dsimp [K];ring
    obtain ⟨i,hi⟩ := cut_coordinate V (by omega)
    let T := Finset.Icc ⌈a i-R⌉ ⌊a i+R⌋
    let fiber (t:ℤ) := S.filter (fun z=>z i=t)
    have fiber_bound (t:ℤ) : ((fiber t).card:ℝ) ≤ K := by
      by_cases hf : (fiber t).Nonempty
      · obtain ⟨b,hb⟩ := hf
        let D := V.direction ⊓ LinearMap.ker (EuclideanSpace.proj i).toLinearMap
        let W := AffineSubspace.mk' (latticePoint b) D
        apply ih d W a R hR
        · change Module.finrank ℝ (AffineSubspace.mk' (latticePoint b) D).direction ≤ n+2
          rw [AffineSubspace.direction_mk']
          dsimp [D];omega
        · intro z hz
          have bz := Finset.mem_filter.mp hb
          have zz := Finset.mem_filter.mp hz
          refine ⟨?_,(hS z zz.1).2⟩
          apply AffineSubspace.mem_mk'.mpr
          refine ⟨AffineSubspace.vsub_mem_direction (hS z zz.1).1 (hS b bz.1).1,?_⟩
          change (z i:ℝ)-(b i:ℝ)=0
          rw [zz.2,bz.2,sub_self]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hf]
        simpa using hK
    have hcard : S.card=∑ t∈T,(fiber t).card :=
      Finset.card_eq_sum_card_fiberwise (fun z hz=>coordinate_range (hS z hz).2 i)
    have hcast : (S.card:ℝ)=∑ t∈T,((fiber t).card:ℝ) := by exact_mod_cast hcard
    calc
      (S.card:ℝ)=∑ t∈T,((fiber t).card:ℝ) := hcast
      _ ≤ ∑ _t∈T,K := Finset.sum_le_sum (fun t _=>fiber_bound t)
      _ = (T.card:ℝ)*K := by simp
      _ ≤ (3*R)*K := mul_le_mul_of_nonneg_right (window_card _ _ hR) hK
      _ = _ := by dsimp [K];ring

theorem sphere_set_finite {d:ℕ} (V:Plane d) (a:Space d) (R:ℝ) :
    {z:Fin d→ℤ | latticePoint z∈V ∧ latticePoint z∈Metric.sphere a R}.Finite := by
  classical
  let box := Fintype.piFinset (fun i:Fin d=>Finset.Icc ⌈a i-R⌉ ⌊a i+R⌋)
  apply box.finite_toSet.subset
  intro z hz
  apply Fintype.mem_piFinset.mpr
  intro i
  apply coordinate_range _ i
  simpa [Metric.mem_sphere,dist_eq_norm] using hz.2

/-- The dimension-independent bound for spheres in arbitrary affine spaces. -/
theorem uniform_from_circle {ε C:ℝ} (hC:0<C) (base:CircleBound ε C) {k:ℕ} (hk:1 ≤ k) :
    ∃ B:ℝ, 0<B ∧ ∀ (d:ℕ) (V:Plane d) (a:Space d) (R:ℝ), 1 ≤ R →
      Module.finrank ℝ V.direction ≤ k+1 →
      (Set.ncard {z:Fin d→ℤ | latticePoint z∈V ∧ latticePoint z∈Metric.sphere a R}:ℝ) ≤
        B*R^((k:ℝ)-1+ε) := by
  classical
  refine ⟨(3:ℝ)^(k-1)*C,by positivity,?_⟩
  intro d V a R hR hdim
  let Z := {z:Fin d→ℤ | latticePoint z∈V ∧ latticePoint z∈Metric.sphere a R}
  have hZ : Z.Finite := sphere_set_finite V a R
  have hb := slice_bound hC base (k-1) d V a R hR (by omega) hZ.toFinset
    (fun z hz=>by
      obtain ⟨hv,hs⟩:=hZ.mem_toFinset.mp hz
      exact ⟨hv,by simpa [Metric.mem_sphere,dist_eq_norm] using hs⟩)
  rw [Set.ncard_eq_toFinset_card Z hZ]
  apply hb.trans_eq
  have hpos : 0<R := lt_of_lt_of_le zero_lt_one hR
  rw [mul_pow,show (k:ℝ)-1=((k-1:ℕ):ℝ) by rw [Nat.cast_sub hk];simp,
      Real.rpow_add hpos,Real.rpow_natCast]
  ring

end
end LatticeSphere
end

/- SphereUniform -/
section
namespace LatticeSphere
noncomputable section

/-- Uniformity in the ambient dimension, center, and affine plane. The
center may even lie outside the slicing plane and the plane may have lower rank. -/
theorem uniform_lattice_spheres (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ B:ℝ, 0<B ∧ ∀ (d:ℕ) (V:Plane d) (a:Space d) (R:ℝ), 1 ≤ R →
      Module.finrank ℝ V.direction ≤ k+1 →
      (Set.ncard {z:Fin d→ℤ | latticePoint z∈V ∧ latticePoint z∈Metric.sphere a R}:ℝ) ≤
        B*R^((k:ℝ)-1+ε) := by
  obtain ⟨C,hC,hb⟩ := circle_base hε
  exact uniform_from_circle hC hb hk

/-- The quantifier order of the first prior registered statement. -/
theorem existing_bound : ∀ (k d : ℕ), 1 ≤ k → k+1 ≤ d →
    ∀ (V:Plane d) (a:Space d), a∈V → Module.finrank ℝ V.direction=k+1 →
      ∀ ε:ℝ, 0<ε → ∃ B:ℝ, ∀ R:ℝ, 1 ≤ R →
        (Set.ncard {z:Fin d→ℤ | latticePoint z∈V ∧ latticePoint z∈Metric.sphere a R}:ℝ) ≤
          B*R^((k:ℝ)-1+ε) := by
  intro k d hk _ V a _ hdim ε hε
  obtain ⟨B,_,hb⟩ := uniform_lattice_spheres k hk ε hε
  exact ⟨B, fun R hR=>hb d V a R hR hdim.le⟩

end
end LatticeSphere
end

theorem OMA.solution : type_of% @OMA.S_mo_318747.main :=
  LatticeSphere.existing_bound
