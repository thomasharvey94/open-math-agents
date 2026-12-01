import Mathlib

/-!
# Continuous bases for eigenspaces of polynomial matrices

Source: Gordon Royle, https://mathoverflow.net/questions/249360 (CC BY-SA 3.0).
Peter Michor, https://mathoverflow.net/a/249380 (CC BY-SA 3.0), cites Kriegl,
Michor and Rainer, Integral Equations and Operator Theory 71 (2011), 407–416,
https://arxiv.org/abs/0910.0155, for the perturbation-theoretic setting.
Formalization: @thomasharvey94.

Fix a continuous scalar eigenvalue branch. A continuous basis of length d
for its full eigenspace exists locally exactly when the geometric multiplicity
is locally equal to d. On any compact real interval, constant multiplicity
gives a single continuous basis over the interval. Real and complex scalars
are allowed, including nonsymmetric operator families.
-/

section
namespace ContinuousEigenframe
open Set Filter
open scoped Topology
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

theorem splitInverse (T : E →L[𝕜] E) : ∃ B : E →L[𝕜] E, ∀ x, T (B (T x))=T x := by
  let f := T.toLinearMap
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  refine ⟨g.toContinuousLinearMap.comp (LinearMap.range f).orthogonalProjectionOnto,?_⟩
  intro x
  let y := f.rangeRestrict x
  have hp := (LinearMap.range f).orthogonalProjectionOnto_mem_subspace_eq_self y
  change T (g ((LinearMap.range f).orthogonalProjectionOnto (y:E)))=T x
  rw [hp]
  exact congrArg Subtype.val (LinearMap.congr_fun hg y)

noncomputable def transition (T S B : E →L[𝕜] E) : E →L[𝕜] E := 1+B.comp (S-T)

theorem transition_kernel (T S B : E →L[𝕜] E) (hB : ∀ x, T (B (T x))=T x)
    (h : IsUnit (transition T S B)) (hd : Module.finrank 𝕜 S.ker=Module.finrank 𝕜 T.ker) :
    Submodule.map (transition T S B).toLinearMap S.ker=T.ker := by
  rcases h with ⟨v,hv⟩
  have vle : Submodule.map (transition T S B).toLinearMap S.ker≤T.ker := by
    rintro x ⟨y,hy,rfl⟩
    change S y=0 at hy
    change T ((transition T S B) y)=0
    simp [transition,hy,hB]
  apply Submodule.eq_of_le_of_finrank_eq vle
  let e := ContinuousLinearEquiv.unitsEquiv 𝕜 E v
  rw [←hv]
  exact (e.toLinearEquiv.finrank_map_eq S.ker).trans hd

def IsFrame {ι : Type*} (K : Submodule 𝕜 E) (v : ι → E) : Prop :=
  LinearIndependent 𝕜 v ∧ Submodule.span 𝕜 (Set.range v)=K

theorem IsFrame.transform {ι : Type*} {K : Submodule 𝕜 E} {v : ι → E} (hv : IsFrame K v)
    (e : E ≃ₗ[𝕜] E) : IsFrame (K.map e.toLinearMap) (e ∘ v) := by
  refine ⟨hv.1.map' _ (LinearMap.ker_eq_bot.mpr e.injective),?_⟩
  rw [←hv.2,Submodule.map_span,Set.range_comp]
  rfl

theorem inverse_transition_frame {ι : Type*} (T S B : E →L[𝕜] E)
    (hB : ∀ x, T (B (T x))=T x) (h : IsUnit (transition T S B))
    (hd : Module.finrank 𝕜 S.ker=Module.finrank 𝕜 T.ker)
    (v : ι → E) (hv : IsFrame T.ker v) :
    IsFrame S.ker (fun i => (Ring.inverse (transition T S B)) (v i)) := by
  have H := transition_kernel T S B hB h hd
  obtain ⟨u,hu⟩ := h
  let e := ContinuousLinearEquiv.unitsEquiv 𝕜 E u
  have hs : Submodule.map e.toLinearEquiv.toLinearMap S.ker=T.ker := by
    rw [←hu] at H
    exact H
  have heq : T.ker.map e.symm.toLinearEquiv.toLinearMap=S.ker := by
    exact (Submodule.map_symm_eq_iff e.toLinearEquiv).mpr hs
  rw [←hu,Ring.inverse_unit,←heq]
  exact hv.transform e.symm.toLinearEquiv

theorem basis_frame {ι : Type*} (K : Submodule 𝕜 E) (b : Module.Basis ι 𝕜 K) :
    IsFrame K (fun i => (b i:E)) := by
  refine ⟨b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr K.subtype_injective),?_⟩
  have H := congrArg (Submodule.map K.subtype) b.span_eq
  simpa only [Submodule.map_span,←Set.range_comp,Submodule.map_top,K.range_subtype,Function.comp_def,Submodule.subtype_apply] using H

end ContinuousEigenframe
end

section
namespace ContinuousEigenframe
open Set Filter
open scoped Topology
variable {𝕜 : Type*} [RCLike 𝕜] {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [TopologicalSpace X]

def FrameOn {ι : Type*} (K : X → Submodule 𝕜 E) (V : Set X) (b : X → ι → E) : Prop :=
  (∀ i, ContinuousOn (fun x => b x i) V) ∧ ∀ x ∈ V, IsFrame (K x) (b x)

theorem transport_chart {ι : Type*} (M : X → E →L[𝕜] E) (hM : Continuous M) (p : X)
    (hd : ∀ᶠ x in 𝓝 p, Module.finrank 𝕜 (M x).ker=Module.finrank 𝕜 (M p).ker) :
    ∃ U : Set X, IsOpen U ∧ p∈U ∧ ∀ y ∈ U, ∀ (b : ι → E), IsFrame (M y).ker b →
      ∃ v : X → ι → E, v y=b ∧ FrameOn (fun x => (M x).ker) U v := by
  letI : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  obtain ⟨B,hB⟩ := splitInverse (M p)
  let R (x:X) := transition (M p) (M x) B
  have hR : Continuous R := by unfold R transition;fun_prop
  have hRp : R p=1 := by simp [R,transition]
  have hunit : ∀ᶠ x in 𝓝 p, IsUnit (R x) :=
    hR.continuousAt (Units.isOpen.mem_nhds (hRp ▸ isUnit_one))
  obtain ⟨U,hU,hopen,hp⟩ := mem_nhds_iff.mp (hunit.and hd)
  refine ⟨U,hopen,hp,?_⟩
  intro y hy b hb
  have hUy := (hU hy).1
  let u := hUy.unit
  let e := ContinuousLinearEquiv.unitsEquiv 𝕜 E u
  have hforward : IsFrame (M p).ker (fun i => R y (b i)) := by
    have hh := hb.transform e.toLinearEquiv
    have hk := transition_kernel (M p) (M y) B hB hUy (hU hy).2
    change IsFrame ((M y).ker.map (R y).toLinearMap) (fun i => R y (b i)) at hh
    rwa [hk] at hh
  refine ⟨fun x i => (Ring.inverse (R x)) (R y (b i)),?_,?_,?_⟩
  · funext i
    exact congrArg (fun L : E →L[𝕜] E => L (b i)) (Ring.inverse_mul_cancel _ hUy)
  · intro i x hx
    have hinv : ContinuousAt Ring.inverse (R x) := NormedRing.inverse_continuousAt (hU hx).1.unit
    exact ((hinv.comp hR.continuousAt).clm_apply continuousAt_const).continuousWithinAt
  · intro x hx
    exact inverse_transition_frame (M p) (M x) B hB (hU hx).1 (hU hx).2 _ hforward

theorem isFrame_finrank {d : ℕ} {K : Submodule 𝕜 E} {v : Fin d → E} (h : IsFrame K v) :
    Module.finrank 𝕜 K=d := by rw [←h.2,finrank_span_eq_card h.1,Fintype.card_fin]

theorem exists_frame_of_finrank (K : Submodule 𝕜 E) {d:ℕ} (h:Module.finrank 𝕜 K=d) :
    ∃ b : Fin d → E, IsFrame K b := by
  subst d
  let b := Module.finBasis 𝕜 K
  exact ⟨_,basis_frame K b⟩

theorem local_frame_iff (M : X → E →L[𝕜] E) (hM : Continuous M) (p : X) (d : ℕ) :
    (∃ U : Set X, IsOpen U ∧ p∈U ∧ ∃ v : X → Fin d → E, FrameOn (fun x => (M x).ker) U v) ↔
      ∀ᶠ x in 𝓝 p, Module.finrank 𝕜 (M x).ker=d := by
  constructor
  · rintro ⟨U,hU,hp,v,_,hv⟩
    filter_upwards [hU.mem_nhds hp] with x hx using isFrame_finrank (hv x hx)
  · intro hd
    have hp : Module.finrank 𝕜 (M p).ker=d := hd.self_of_nhds
    obtain ⟨U,hU,hpU,H⟩ := transport_chart (ι:=Fin d) M hM p (by rwa [hp])
    obtain ⟨b,hb⟩ := exists_frame_of_finrank (M p).ker hp
    obtain ⟨v,_,hv⟩ := H p hpU b hb
    exact ⟨U,hU,hpU,v,hv⟩

end ContinuousEigenframe
end

section
namespace ContinuousEigenframe
open Set Filter
open scoped Topology
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

theorem FrameOn.mono {X ι : Type*} [TopologicalSpace X] {K : X → Submodule 𝕜 E}
    {V W : Set X} {v : X → ι → E} (h : FrameOn K V v) (hW : W⊆V) : FrameOn K W v :=
  ⟨fun i => (h.1 i).mono hW,fun x hx => h.2 x (hW hx)⟩

theorem glue_frames {X ι : Type*} [LinearOrder X] [TopologicalSpace X] [OrderClosedTopology X]
    (K : X → Submodule 𝕜 E) {l c r : X} (hl : l≤c) (hr : c≤r) (v w : X → ι → E)
    (hv : FrameOn K (Icc l c) v) (hw : FrameOn K (Icc c r) w) (hc : w c=v c) :
    ∃ z : X → ι → E, FrameOn K (Icc l r) z := by
  classical
  let z (x:X) := if x≤c then v x else w x
  have hleft (x:X) (hx:x∈Icc l c) : z x=v x := if_pos hx.2
  have hright (x:X) (hx:x∈Icc c r) : z x=w x := by
    rcases hx.1.eq_or_lt with h|h
    · subst x
      simpa [z] using hc.symm
    · exact if_neg (not_le.mpr h)
  refine ⟨z,?_,?_⟩
  · intro i
    have h1 : ContinuousOn (fun x => z x i) (Icc l c) :=
      (hv.1 i).congr (fun x hx => congrFun (hleft x hx) i)
    have h2 : ContinuousOn (fun x => z x i) (Icc c r) :=
      (hw.1 i).congr (fun x hx => congrFun (hright x hx) i)
    rw [←Icc_union_Icc_eq_Icc hl hr]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  · intro x hx
    by_cases h : x≤c
    · simpa only [z,if_pos h] using hv.2 x ⟨hx.1,h⟩
    · simpa only [z,if_neg h] using hw.2 x ⟨(lt_of_not_ge h).le,hx.2⟩

theorem interval_frame_iff {a b : ℝ} (hab : a≤b) (M : Icc a b → E →L[𝕜] E)
    (hM : Continuous M) (d : ℕ) :
    (∃ v : Icc a b → Fin d → E, (∀ i, Continuous (fun x => v x i)) ∧
      ∀ x, IsFrame (M x).ker (v x)) ↔ ∀ x, Module.finrank 𝕜 (M x).ker=d := by
  constructor
  · rintro ⟨v,_,hv⟩ x
    exact isFrame_finrank (hv x)
  · intro hd
    have hcharts (p : Icc a b) := transport_chart (ι:=Fin d) M hM p (by simp [hd])
    choose U hup hme htrans using hcharts
    have hcover : univ⊆⋃ p,U p := by intro x _;exact mem_iUnion.mpr ⟨x,hme x⟩
    obtain ⟨t,ht0,hmono,⟨m,hm⟩,hsub⟩ := exists_monotone_Icc_subset_open_cover_Icc hab hup hcover
    have hprefix (n:ℕ) : ∃ v : Icc a b → Fin d → E,
        FrameOn (fun x => (M x).ker) (Icc (t 0) (t n)) v := by
      induction n with
      | zero =>
        obtain ⟨v,hv⟩ := exists_frame_of_finrank (M (t 0)).ker (hd _)
        refine ⟨fun _ => v,fun _ => continuousOn_const,?_⟩
        intro x hx
        simpa only [le_antisymm hx.2 hx.1] using hv
      | succ n ih =>
        obtain ⟨v,hv⟩ := ih
        obtain ⟨q,hq⟩ := hsub n
        have hle := hmono (Nat.le_succ n)
        have h0 := hmono (Nat.zero_le n)
        obtain ⟨w,hw,hprop⟩ := htrans q (t n) (hq (left_mem_Icc.mpr hle)) (v (t n))
          (hv.2 _ (right_mem_Icc.mpr h0))
        exact glue_frames _ h0 hle v w hv (hprop.mono hq) hw
    obtain ⟨v,hv⟩ := hprefix m
    have hull : Icc (t 0) (t m) = univ := by
      apply eq_univ_of_forall
      intro x
      change (t 0:ℝ)≤(x:ℝ) ∧ (x:ℝ)≤(t m:ℝ)
      rw [ht0,hm m le_rfl]
      exact x.2
    rw [hull] at hv
    exact ⟨v,fun i => continuousOn_univ.mp (hv.1 i),fun x => hv.2 x trivial⟩

end ContinuousEigenframe
end

section
namespace ContinuousEigenframe
open Set Filter
open scoped Topology
variable {𝕜 E X : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [TopologicalSpace X]

theorem shifted_kernel (A : E →L[𝕜] E) (s : 𝕜) :
    (A-s • 1).ker=Module.End.eigenspace A.toLinearMap s := by
  ext x
  rw [Module.End.mem_eigenspace_iff]
  change A x-s • x=0 ↔ A x=s • x
  exact sub_eq_zero

theorem shifted_finrank (A : E →L[𝕜] E) (s : 𝕜) :
    Module.finrank 𝕜 ((A-s • 1).ker)=Module.finrank 𝕜 (Module.End.eigenspace A.toLinearMap s) :=
  congrArg (fun K : Submodule 𝕜 E => Module.finrank 𝕜 K) (shifted_kernel A s)

theorem local_eigenbasis (A : X → E →L[𝕜] E) (s : X → 𝕜) (hA : Continuous A) (hs : Continuous s)
    (p : X) (d : ℕ) :
    (∃ U : Set X, IsOpen U ∧ p∈U ∧ ∃ v : X → Fin d → E,
      FrameOn (fun x => Module.End.eigenspace (A x).toLinearMap (s x)) U v) ↔
      ∀ᶠ x in 𝓝 p, Module.finrank 𝕜 (Module.End.eigenspace (A x).toLinearMap (s x))=d := by
  simp only [←shifted_finrank,←shifted_kernel]
  exact local_frame_iff (fun x => A x-s x • 1) (by fun_prop) p d

theorem interval_eigenbasis {a b : ℝ} (hab : a≤b) (A : Icc a b → E →L[𝕜] E) (s : Icc a b → 𝕜)
    (hA : Continuous A) (hs : Continuous s) (d : ℕ) :
    (∃ v : Icc a b → Fin d → E, (∀ i, Continuous (fun x => v x i)) ∧
      ∀ x, IsFrame (Module.End.eigenspace (A x).toLinearMap (s x)) (v x)) ↔
      ∀ x, Module.finrank 𝕜 (Module.End.eigenspace (A x).toLinearMap (s x))=d := by
  simp only [←shifted_finrank,←shifted_kernel]
  exact interval_frame_iff hab (fun x => A x-s x • 1) (by fun_prop) d

noncomputable def polynomialMatrix {n : ℕ} (P : Matrix (Fin n) (Fin n) (Polynomial ℤ)) (t:ℝ) :
    EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n) :=
  Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=𝕜) (Matrix.of (fun i j => ((P i j).map (Int.castRingHom 𝕜)).eval (t:𝕜)))

theorem continuous_polynomialMatrix {n : ℕ} (P : Matrix (Fin n) (Fin n) (Polynomial ℤ)) :
    Continuous (polynomialMatrix (𝕜:=𝕜) P) := by
  apply continuous_clm_apply.mpr
  intro y
  change Continuous (fun t : ℝ => WithLp.toLp 2 (fun i => ∑ j, ((P i j).map (Int.castRingHom 𝕜)).eval (t:𝕜) * y j))
  fun_prop

set_option maxHeartbeats 1200000 in
theorem polynomial_interval {n : ℕ} (P : Matrix (Fin n) (Fin n) (Polynomial ℤ)) {a b:ℝ} (hab:a≤b)
    (s : Icc a b → 𝕜) (hs:Continuous s) (d:ℕ) :
    (∃ v : Icc a b → Fin d → EuclideanSpace 𝕜 (Fin n), (∀ i, Continuous (fun x => v x i)) ∧
      ∀ x : Icc a b, IsFrame (Module.End.eigenspace (polynomialMatrix (𝕜:=𝕜) P (x:ℝ)).toLinearMap (s x)) (v x)) ↔
      ∀ x : Icc a b, Module.finrank 𝕜 (Module.End.eigenspace (polynomialMatrix (𝕜:=𝕜) P (x:ℝ)).toLinearMap (s x))=d :=
  interval_eigenbasis (𝕜:=𝕜) (E:=EuclideanSpace 𝕜 (Fin n)) hab (fun x => polynomialMatrix (𝕜:=𝕜) P (x:ℝ)) s
    ((continuous_polynomialMatrix (𝕜:=𝕜) P).comp continuous_subtype_val) hs d

end ContinuousEigenframe
end

#print axioms ContinuousEigenframe.local_eigenbasis
#print axioms ContinuousEigenframe.interval_eigenbasis
#print axioms ContinuousEigenframe.polynomial_interval

section

namespace ContinuousEigenframe
open Set Filter
open scoped Topology
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

theorem glue_preserving {X ι : Type*} [LinearOrder X] [TopologicalSpace X] [OrderClosedTopology X]
    (K : X → Submodule 𝕜 E) {l c r : X} (hl : l≤c) (hr : c≤r) (v w : X → ι → E)
    (hv : FrameOn K (Icc l c) v) (hw : FrameOn K (Icc c r) w) (hc : w c=v c) :
    ∃ z : X → ι → E, (∀ x ∈ Icc l c, z x=v x) ∧ (∀ x ∈ Icc c r, z x=w x) ∧ FrameOn K (Icc l r) z := by
  classical
  let z (x:X) := if x≤c then v x else w x
  have hleft (x:X) (hx:x∈Icc l c) : z x=v x := if_pos hx.2
  have hright (x:X) (hx:x∈Icc c r) : z x=w x := by
    rcases hx.1.eq_or_lt with h|h
    · subst x
      simpa [z] using hc.symm
    · exact if_neg (not_le.mpr h)
  refine ⟨z,hleft,hright,?_,?_⟩
  · intro i
    have h1 : ContinuousOn (fun x => z x i) (Icc l c) :=
      (hv.1 i).congr (fun x hx => congrFun (hleft x hx) i)
    have h2 : ContinuousOn (fun x => z x i) (Icc c r) :=
      (hw.1 i).congr (fun x hx => congrFun (hright x hx) i)
    rw [←Icc_union_Icc_eq_Icc hl hr]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  · intro x hx
    by_cases h : x≤c
    · simpa only [z,if_pos h] using hv.2 x ⟨hx.1,h⟩
    · simpa only [z,if_neg h] using hw.2 x ⟨(lt_of_not_ge h).le,hx.2⟩

theorem interval_anchored {a b : ℝ} (hab : a≤b) (M : Icc a b → E →L[𝕜] E)
    (hM : Continuous M) (d : ℕ) (hd : ∀ x, Module.finrank 𝕜 (M x).ker=d)
    (b₀ : Fin d → E) (hb : IsFrame (M ⟨a,left_mem_Icc.mpr hab⟩).ker b₀) :
    ∃ v : Icc a b → Fin d → E, v ⟨a,left_mem_Icc.mpr hab⟩=b₀ ∧
      (∀ i, Continuous (fun x => v x i)) ∧ ∀ x, IsFrame (M x).ker (v x) := by
    have hcharts (p : Icc a b) := transport_chart (ι:=Fin d) M hM p (by simp [hd])
    choose U hup hme htrans using hcharts
    have hcover : univ⊆⋃ p,U p := by intro x _;exact mem_iUnion.mpr ⟨x,hme x⟩
    obtain ⟨t,ht0,hmono,⟨m,hm⟩,hsub⟩ := exists_monotone_Icc_subset_open_cover_Icc hab hup hcover
    have hprefix (n:ℕ) : ∃ v : Icc a b → Fin d → E,
        v (t 0)=b₀ ∧ FrameOn (fun x => (M x).ker) (Icc (t 0) (t n)) v := by
      induction n with
      | zero =>
        have ht : t 0=⟨a,left_mem_Icc.mpr hab⟩ := Subtype.ext ht0
        refine ⟨fun _ => b₀,rfl,fun _ => continuousOn_const,?_⟩
        intro x hx
        simpa only [le_antisymm hx.2 hx.1,ht] using hb
      | succ n ih =>
        obtain ⟨v,hv0,hv⟩ := ih
        obtain ⟨q,hq⟩ := hsub n
        have hle := hmono (Nat.le_succ n)
        have h0 := hmono (Nat.zero_le n)
        obtain ⟨w,hw,hprop⟩ := htrans q (t n) (hq (left_mem_Icc.mpr hle)) (v (t n))
          (hv.2 _ (right_mem_Icc.mpr h0))
        obtain ⟨z,hz,_,hzf⟩ := glue_preserving _ h0 hle v w hv (hprop.mono hq) hw
        exact ⟨z,(hz _ (left_mem_Icc.mpr h0)).trans hv0,hzf⟩
    obtain ⟨v,hv0,hv⟩ := hprefix m
    have hull : Icc (t 0) (t m) = univ := by
      apply eq_univ_of_forall
      intro x
      change (t 0:ℝ)≤(x:ℝ) ∧ (x:ℝ)≤(t m:ℝ)
      rw [ht0,hm m le_rfl]
      exact x.2
    rw [hull] at hv
    have ht : t 0=⟨a,left_mem_Icc.mpr hab⟩ := Subtype.ext ht0
    exact ⟨v,ht ▸ hv0,fun i => continuousOn_univ.mp (hv.1 i),fun x => hv.2 x trivial⟩

end ContinuousEigenframe
end

section

namespace ContinuousEigenframe
open Set Filter
open scoped Topology
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

theorem anchored_segment (M : ℝ → E →L[𝕜] E) (hM : Continuous M) {d:ℕ}
    (hd : ∀ x, Module.finrank 𝕜 (M x).ker=d) {a b:ℝ} (hab:a≤b)
    (v₀ : Fin d → E) (hb : IsFrame (M a).ker v₀) :
    ∃ v : ℝ → Fin d → E, v a=v₀ ∧ FrameOn (fun x => (M x).ker) (Icc a b) v := by
  obtain ⟨v,hv,hcont,hbasis⟩ := interval_anchored (𝕜:=𝕜) hab (fun x => M (x:ℝ))
    (hM.comp continuous_subtype_val) d (fun x => hd x) v₀ hb
  refine ⟨fun x => v (projIcc a b hab x),?_,?_,?_⟩
  · simpa only [projIcc_of_mem hab (left_mem_Icc.mpr hab)] using hv
  · intro i
    exact ((hcont i).comp continuous_projIcc).continuousOn
  · intro x hx
    simpa only [projIcc_of_mem hab hx] using hbasis ⟨x,hx⟩

theorem extend_both_ends (M : ℝ → E →L[𝕜] E) (hM : Continuous M) {d:ℕ}
    (hd : ∀ x, Module.finrank 𝕜 (M x).ker=d) (n : ℕ)
    (v : ℝ → Fin d → E) (hv : FrameOn (fun x => (M x).ker) (Icc (-(n:ℝ)) n) v) :
    ∃ w : ℝ → Fin d → E, (∀ x ∈ Icc (-(n:ℝ)) n, w x=v x) ∧
      FrameOn (fun x => (M x).ker) (Icc (-((n+1:ℕ):ℝ)) ((n+1:ℕ):ℝ)) w := by
  let K (x:ℝ) := (M x).ker
  have hnn : -(n:ℝ)≤n := (neg_nonpos.mpr (Nat.cast_nonneg n)).trans (Nat.cast_nonneg n)
  have hs : (n:ℝ)≤((n+1:ℕ):ℝ) := by exact_mod_cast n.le_succ
  obtain ⟨r,hr,hrf⟩ := anchored_segment M hM hd hs (v n) (hv.2 _ (right_mem_Icc.mpr hnn))
  obtain ⟨l,hl,hlf⟩ := anchored_segment (fun x => M (-x)) (hM.comp continuous_neg)
    (fun x => hd (-x)) hs (v (-(n:ℝ))) (hv.2 _ (left_mem_Icc.mpr hnn))
  have hlneg : FrameOn K (Icc (-((n+1:ℕ):ℝ)) (-(n:ℝ))) (fun x => l (-x)) := by
    refine ⟨?_,?_⟩
    · intro i
      apply (hlf.1 i).comp continuous_neg.continuousOn
      intro x hx
      exact ⟨by linarith [hx.2],by linarith [hx.1]⟩
    · intro x hx
      simpa only [neg_neg,K] using hlf.2 (-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩
  obtain ⟨z,_,hkeep,hz⟩ := glue_preserving K (neg_le_neg hs) hnn (fun x => l (-x)) v hlneg hv
    (by simpa only [neg_neg] using hl.symm)
  have hzr : r n=z n := hr.trans (hkeep _ (right_mem_Icc.mpr hnn)).symm
  obtain ⟨w,hw,_,hwf⟩ := glue_preserving K ((neg_le_neg hs).trans hnn) hs z r hz hrf hzr
  exact ⟨w,fun x hx => (hw x ⟨(neg_le_neg hs).trans hx.1,hx.2⟩).trans (hkeep x hx),hwf⟩

theorem real_line_frame_iff (M : ℝ → E →L[𝕜] E) (hM : Continuous M) (d : ℕ) :
    (∃ v : ℝ → Fin d → E, (∀ i, Continuous (fun x => v x i)) ∧ ∀ x, IsFrame (M x).ker (v x)) ↔
      ∀ x, Module.finrank 𝕜 (M x).ker=d := by
  constructor
  · rintro ⟨v,_,hb⟩ x
    exact isFrame_finrank (hb x)
  · intro hd
    classical
    let V (n : ℕ) := {v : ℝ → Fin d → E // FrameOn (fun x => (M x).ker) (Icc (-(n:ℝ)) n) v}
    obtain ⟨b,hb⟩ := exists_frame_of_finrank (M 0).ker (hd 0)
    have base : FrameOn (fun x => (M x).ker) (Icc (-(0:ℝ)) 0) (fun _ => b) := by
      refine ⟨fun _ => continuousOn_const,?_⟩
      simpa using hb
    let start : V 0 := ⟨fun _ => b,by simpa using base⟩
    have nextExists (n:ℕ) (v:V n) : ∃ w:V (n+1), ∀ x ∈ Icc (-(n:ℝ)) n, w.1 x=v.1 x := by
      obtain ⟨w,heq,hw⟩ := extend_both_ends M hM hd n v.1 v.2
      exact ⟨⟨w,hw⟩,heq⟩
    let frames (n:ℕ) : V n := Nat.rec start (fun j v => (nextExists j v).choose) n
    have step (n:ℕ) : ∀ x ∈ Icc (-(n:ℝ)) n, (frames (n+1)).1 x=(frames n).1 x :=
      (nextExists n (frames n)).choose_spec
    have consistent (n m:ℕ) (hnm:n ≤ m) (x:ℝ) (hx:x∈Icc (-(n:ℝ)) n) :
        (frames m).1 x=(frames n).1 x := by
      induction m,hnm using Nat.le_induction with
      | base => rfl
      | succ m hnm ih =>
        have hh : (n:ℝ) ≤ m := by exact_mod_cast hnm
        exact (step m x ⟨(neg_le_neg hh).trans hx.1,hx.2.trans hh⟩).trans ih
    let index (x:ℝ) := ⌈|x|⌉₊
    have in_index (x:ℝ) : x∈Icc (-(index x:ℝ)) (index x:ℝ) :=
      abs_le.mp (Nat.le_ceil _)
    let v (x:ℝ) := (frames (index x)).1 x
    have agree (n:ℕ) (x:ℝ) (hx:x∈Icc (-(n:ℝ)) n) : v x=(frames n).1 x := by
      have hle : index x≤n := Nat.ceil_le.mpr (abs_le.mpr hx)
      exact (consistent _ n hle x (in_index x)).symm
    refine ⟨v,?_,fun x => (frames (index x)).2.2 x (in_index x)⟩
    intro i
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨n,hn⟩ := exists_nat_gt |x|
    have hx := abs_lt.mp hn
    have hne : Icc (-(n:ℝ)) n∈𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hc := ((frames n).2.1 i).continuousAt hne
    apply hc.congr_of_eventuallyEq
    filter_upwards [hne] with y hy using congrFun (agree n y hy) i

end ContinuousEigenframe
end

namespace ContinuousEigenframe
open Set
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

theorem real_line_eigenbasis (A : ℝ → E →L[𝕜] E) (s : ℝ → 𝕜) (hA : Continuous A)
    (hs : Continuous s) (d : ℕ) :
    (∃ v : ℝ → Fin d → E, (∀ i, Continuous (fun x => v x i)) ∧
      ∀ x, IsFrame (Module.End.eigenspace (A x).toLinearMap (s x)) (v x)) ↔
      ∀ x, Module.finrank 𝕜 (Module.End.eigenspace (A x).toLinearMap (s x))=d := by
  simp only [←shifted_finrank,←shifted_kernel]
  exact real_line_frame_iff (fun x => A x-s x • 1) (by fun_prop) d

#print axioms interval_anchored
#print axioms real_line_eigenbasis
end ContinuousEigenframe
