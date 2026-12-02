import Mathlib

namespace Bacher.PlanarCrofton
open Set MeasureTheory Real
open scoped Pointwise ENNReal
noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 2)

def project (θ : ℝ) (x : E) := x 0*cos θ+x 1*sin θ

theorem abs_cos_integral (φ : ℝ) : (∫θ in (0:ℝ)..π,|cos (θ-φ)|)=2 := by
  let f := fun t : ℝ => |cos t|
  have periodic : Function.Periodic f π := fun x => by simp [f,cos_add_pi]
  have h := periodic.intervalIntegral_add_eq (-φ) (-(π/2))
  have s := intervalIntegral.integral_comp_sub_right (a:=(0:ℝ)) (b:=π) f φ
  rw [show -φ+π=π-φ by ring,show -(π/2)+π=π/2 by ring] at h
  rw [zero_sub,h] at s
  change (∫θ in (0:ℝ)..π,f (θ-φ))=2
  rw [s]
  have eq : (∫x in -(π/2)..(π/2),f x)=∫x in -(π/2)..(π/2), cos x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith [pi_pos] : -(π/2)≤π/2)] at hx
    exact abs_of_nonneg (cos_nonneg_of_mem_Icc hx)
  rw [eq,integral_cos]
  norm_num

theorem angular (x y : ℝ) : (∫θ in (0:ℝ)..π,|x*cos θ+y*sin θ|)=2*sqrt (x^2+y^2) := by
  let z : ℂ := ⟨x,y⟩
  have cx : ‖z‖*cos z.arg=x := Complex.norm_mul_cos_arg z
  have sy : ‖z‖*sin z.arg=y := Complex.norm_mul_sin_arg z
  have intro' (θ : ℝ) : |x*cos θ+y*sin θ|=‖z‖*|cos (θ-z.arg)| := by
    rw [←abs_of_nonneg (norm_nonneg z),←abs_mul]
    congr 1
    rw [cos_sub,mul_add,←cx,←sy]
    ring
  simp_rw [intro']
  rw [intervalIntegral.integral_const_mul,abs_cos_integral]
  have eq : ‖z‖=sqrt (x^2+y^2) := by simp [Complex.norm_def,Complex.normSq_apply,z,pow_two]
  rw [eq,mul_comm]

theorem project_lineMap (a b : E) (θ s : ℝ) :
    project θ (AffineMap.lineMap a b s)=project θ a+(project θ b-project θ a)*s := by
  rw [AffineMap.lineMap_apply_module]
  simp [project,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

theorem projected_line_set (a b : E) (θ : ℝ) (S : Set ℝ) :
    project θ '' ((AffineMap.lineMap a b : ℝ → E) '' S)=
    project θ a +ᵥ ((project θ b-project θ a) • S) := by
  ext y
  let k := project θ b-project θ a
  constructor
  · rintro ⟨z,⟨s,hs,rfl⟩,rfl⟩
    exact ⟨k*s,⟨s,hs,rfl⟩,(project_lineMap a b θ s).symm⟩
  · rintro ⟨u,⟨s,hs,rfl⟩,rfl⟩
    exact ⟨_,⟨s,hs,rfl⟩,project_lineMap a b θ s⟩

theorem projected_line (a b : E) (θ : ℝ) (S : Set ℝ) :
    volume.real (project θ '' ((AffineMap.lineMap a b : ℝ → E) '' S)) =
      |project θ b-project θ a| * volume.real S := by
  rw [projected_line_set,measureReal_def,measure_vadd,Measure.addHaar_smul,ENNReal.toReal_mul]
  simp [measureReal_def]

/-- The planar Crofton formula on every subset of every Euclidean segment.
The parameter set may be an arbitrary Borel subset or even nonmeasurable. -/
theorem line_crofton (a b : E) (S : Set ℝ) :
    (∫θ in (0:ℝ)..π, volume.real (project θ '' ((AffineMap.lineMap a b : ℝ → E) '' S))) =
      2*(μH[1] ((AffineMap.lineMap a b : ℝ → E) '' S)).toReal := by
  simp_rw [projected_line]
  rw [intervalIntegral.integral_mul_const,hausdorffMeasure_lineMap_image,hausdorffMeasure_real]
  change _=2*(((nndist a b : ℝ≥0∞)*volume S).toReal)
  rw [ENNReal.toReal_mul]
  have e (θ : ℝ) : project θ b-project θ a=(b 0-a 0)*cos θ+(b 1-a 1)*sin θ := by
    unfold project
    ring
  simp_rw [e]
  rw [angular]
  have d : dist a b=sqrt ((b 0-a 0)^2+(b 1-a 1)^2) := by
    simp [EuclideanSpace.dist_eq,Fin.sum_univ_two,Real.dist_eq]
    congr 1
    ring
  change 2*_ * (volume S).toReal=2*((dist a b)*(volume S).toReal)
  rw [d]
  ring

end
end Bacher.PlanarCrofton

namespace Bacher.PlanarArcLength
open Set MeasureTheory
open scoped ENNReal
noncomputable section

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

theorem chord_le_length {f : ℝ→E} {a b : ℝ} (ab : a≤b) (cont : ContinuousOn f (Icc a b)) :
    edist (f a) (f b) ≤ μH[1] (f '' Icc a b) := by
  let d := fun x : E => dist (f a) x
  have lip : LipschitzWith 1 d := LipschitzWith.mk_one (fun x y => by
    simpa [d,Real.dist_eq,dist_comm (f a)] using abs_dist_sub_le x y (f a))
  have iv : Icc 0 (dist (f a) (f b))⊆d '' (f '' Icc a b) := by
    rw [image_image]
    have h := intermediate_value_Icc ab (lip.continuous.continuousOn.comp cont (mapsTo_univ _ _))
    simpa [d,Function.comp_def] using h
  have img := lip.hausdorffMeasure_image_le (by norm_num : (0:ℝ)≤1) (f '' Icc a b)
  have le := measure_mono (μ:=μH[1]) iv
  rw [hausdorffMeasure_real,Real.volume_Icc] at le
  simpa [edist_dist] using le.trans (by simpa using img : volume (d '' f '' Icc a b)≤μH[1] (f '' Icc a b))

theorem variation_le_length {f : ℝ→E} {a b : ℝ} (cont : ContinuousOn f (Icc a b))
    (inj : InjOn f (Icc a b)) : eVariationOn f (Icc a b)≤μH[1] (f '' Icc a b) := by
  letI : NullSingletonClass (μH[1] : Measure E) := Measure.nullSingletonClass_hausdorff E zero_lt_one
  unfold eVariationOn
  apply iSup_le
  rintro ⟨n,⟨u,mono,inside⟩⟩
  have aux (m : ℕ) : ∑i∈Finset.range m,edist (f (u (i+1))) (f (u i)) ≤ μH[1] (f '' Icc a (u m)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have ordered := mono m.le_succ
      have leftSub : Icc a (u m)⊆Icc a b := Icc_subset_Icc le_rfl (inside m).2
      have rightSub : Icc (u m) (u (m+1))⊆Icc a b := Icc_subset_Icc (inside m).1 (inside (m+1)).2
      let L := f '' Icc a (u m)
      let R := f '' Icc (u m) (u (m+1))
      have small : L∩R⊆{f (u m)} := by
        rintro _ ⟨⟨x,hx,rfl⟩,⟨y,hy,eq⟩⟩
        have same := inj (rightSub hy) (leftSub hx) eq
        subst y
        have mx : x=u m := le_antisymm hx.2 hy.1
        simp [mx]
      have null : AEDisjoint μH[1] L R :=
        measure_mono_null small (measure_singleton _)
      have meas : MeasurableSet R := (isCompact_Icc.image_of_continuousOn (cont.mono rightSub)).measurableSet
      have union : L∪R⊆f '' Icc a (u (m+1)) := by
        rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
        · exact ⟨x,⟨hx.1,hx.2.trans ordered⟩,rfl⟩
        · exact ⟨x,⟨(inside m).1.trans hx.1,hx.2⟩,rfl⟩
      rw [Finset.sum_range_succ,edist_comm (f (u (m+1)))]
      apply (add_le_add ih (chord_le_length ordered (cont.mono rightSub))).trans
      change μH[1] L+μH[1] R≤_
      rw [←measure_union₀ meas.nullMeasurableSet null]
      exact measure_mono union
  exact (aux n).trans (measure_mono (image_mono (Icc_subset_Icc le_rfl (inside n).2)))

theorem length_le_variation {f : ℝ→E} {a b : ℝ} (ab : a≤b) (bv : BoundedVariationOn f (Icc a b)) :
    μH[1] (f '' Icc a b)≤eVariationOn f (Icc a b) := by
  let D := Icc a b
  let l := variationOnFromTo f D a
  let g := naturalParameterization f D a
  let A := l '' D
  have ma : a∈D := ⟨le_rfl,ab⟩
  have mb : b∈D := ⟨ab,le_rfl⟩
  have localBV := bv.locallyBoundedVariationOn
  have eq (x : ℝ) (hx : x∈D) : g (l x)=f x := edist_eq_zero.mp
    (edist_naturalParameterization_eq_zero localBV ma hx)
  have inc : f '' D⊆g '' A := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨l x,⟨x,hx,rfl⟩,eq x hx⟩
  have unit : HasUnitSpeedOn g A := has_unit_speed_naturalParameterization f localBV ma
  have bound {x y : ℝ} (hx : x∈A) (hy : y∈A) (ord : x≤y) : edist (g x) (g y)≤edist x y := by
    have h := eVariationOn.edist_le g (s:=A∩Icc x y) (x:=x) (y:=y) ⟨hx,le_rfl,ord⟩ ⟨hy,ord,le_rfl⟩
    rw [unit hx hy] at h
    rw [edist_dist x y,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ord)]
    simpa [neg_sub] using h
  have lip : LipschitzOnWith 1 g A := by
    intro x hx y hy
    rw [ENNReal.coe_one,one_mul]
    rcases le_total x y with h|h
    · exact bound hx hy h
    · simpa [edist_comm] using bound hy hx h
  have m := variationOnFromTo.monotoneOn localBV ma
  have la : l a=0 := variationOnFromTo.self f D a
  have lb : l b=(eVariationOn f D).toReal := by simp [l,variationOnFromTo.eq_of_le _ _ ab,D]
  have ai : A⊆Icc 0 (eVariationOn f D).toReal := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨la ▸ m ma hx hx.1,lb ▸ m hx mb hx.2⟩
  have img := lip.hausdorffMeasure_image_le (by norm_num : (0:ℝ)≤1)
  have real := measure_mono (μ:=volume) ai
  rw [Real.volume_Icc,sub_zero,ENNReal.ofReal_toReal bv] at real
  have small : μH[1] A≤eVariationOn f D := by rwa [hausdorffMeasure_real]
  exact (measure_mono inc).trans ((by simpa using img : μH[1] (g '' A)≤μH[1] A).trans small)

theorem length_eq_variation {f : ℝ→E} {a b : ℝ} (ab : a≤b) (cont : ContinuousOn f (Icc a b))
    (inj : InjOn f (Icc a b)) (bv : BoundedVariationOn f (Icc a b)) :
    μH[1] (f '' Icc a b)=eVariationOn f (Icc a b) :=
  le_antisymm (length_le_variation ab bv) (variation_le_length cont inj)

end
end Bacher.PlanarArcLength

namespace Bacher.PlanarCrofton
open Set MeasureTheory Real Filter
open scoped ENNReal
noncomputable section

theorem finite_sup_variation {Y : Type*} [PseudoEMetricSpace Y] (f : ℝ→Y) (S : Set ℝ) :
    eVariationOn f S=⨆t : {t : Finset ℝ // (t : Set ℝ)⊆S}, eVariationOn f (t.val : Set ℝ) := by
  classical
  apply le_antisymm
  · conv_lhs => unfold eVariationOn
    apply iSup_le
    rintro ⟨n,⟨u,mono,inside⟩⟩
    let t := (Finset.range (n+1)).image u
    have incl : (t : Set ℝ)⊆S := by
      rintro _ hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact inside i
    apply le_iSup_of_le ⟨t,incl⟩
    apply eVariationOn.sum_le_of_monotoneOn_Iic (mono.monotoneOn _)
    exact fun i hi => Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩
  · exact iSup_le fun t => eVariationOn.mono f t.prop

theorem variation_insert_greatest {Y : Type*} [PseudoEMetricSpace Y] (f : ℝ→Y)
    {s : Finset ℝ} (ne : s.Nonempty) {x : ℝ} (greater : ∀i∈s,i<x) :
    eVariationOn f ((insert x s : Finset ℝ) : Set ℝ)=eVariationOn f (s : Set ℝ)+edist (f (s.max' ne)) (f x) := by
  classical
  let m := s.max' ne
  have ms : m∈s := s.max'_mem ne
  have maxi : IsGreatest (s : Set ℝ) m := ⟨ms,fun i h => s.le_max' i h⟩
  have mini : IsLeast ({m,x} : Set ℝ) m := ⟨by simp,by
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl|rfl
    · exact le_rfl
    · exact (greater _ ms).le⟩
  have eq : ((insert x s : Finset ℝ) : Set ℝ)=(s : Set ℝ)∪{m,x} := by
    ext y
    simp only [Finset.coe_insert,Set.mem_insert_iff,Set.mem_union,Set.mem_singleton_iff,Finset.mem_coe]
    grind
  rw [eq,eVariationOn.union f maxi mini,eVariationOn.pair]

theorem angular_chord (a b : E) :
    ∫⁻θ in Icc (0:ℝ) π,edist (project θ a) (project θ b)=2*edist a b := by
  let h := fun θ => |project θ a-project θ b|
  have c : Continuous h := by unfold h project; fun_prop
  have calc' : (∫θ in (0:ℝ)..π,h θ)=2*dist a b := by
    have eq (θ : ℝ) : h θ=|(a 0-b 0)*cos θ+(a 1-b 1)*sin θ| := by
      unfold h project
      congr 1
      ring
    simp_rw [eq]
    rw [angular]
    simp [EuclideanSpace.dist_eq,Fin.sum_univ_two,Real.dist_eq]
  have nonneg : ∀x,0≤h x := fun _ => abs_nonneg _
  have iv : IntegrableOn h (Icc 0 π) := c.continuousOn.integrableOn_compact isCompact_Icc
  have changeMeasure := ofReal_integral_eq_lintegral_ofReal iv (Filter.Eventually.of_forall nonneg)
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le pi_pos.le,calc'] at changeMeasure
  simp only [edist_dist,Real.dist_eq]
  change (∫⁻θ in Icc (0:ℝ) π,ENNReal.ofReal (h θ))=_
  rw [←changeMeasure,ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem finite_angular (f : ℝ→E) (s : Finset ℝ) :
    Continuous (fun θ => eVariationOn (fun x => project θ (f x)) (s : Set ℝ)) ∧
    (∫⁻θ in Icc (0:ℝ) π,eVariationOn (fun x => project θ (f x)) (s : Set ℝ))=2*eVariationOn f (s : Set ℝ) := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp [continuous_const]
  | insert x s hi ih =>
    rcases s.eq_empty_or_nonempty with rfl|ne
    · simp [eVariationOn.subsingleton,continuous_const]
    · have strict : ∀i∈s,i<x := hi
      simp_rw [variation_insert_greatest _ ne strict]
      have c : Continuous (fun θ : ℝ => edist (project θ (f (s.max' ne))) (project θ (f x))) := by
        unfold project
        fun_prop
      refine ⟨ih.1.add c,?_⟩
      rw [lintegral_add_left ih.1.measurable,ih.2,angular_chord,mul_add]

end
end Bacher.PlanarCrofton

namespace Bacher.PlanarCrofton
open Set MeasureTheory Real Filter
open scoped ENNReal
noncomputable section

/-- Countable cofinal extraction for continuous finite-partition variations
uses the open strict subgraphs in angle-times-height space. -/
theorem limit_angular (f : ℝ→E) (S : Set ℝ) :
    Measurable (fun θ => eVariationOn (fun x => project θ (f x)) S) ∧
    (∫⁻θ in Icc (0:ℝ) π,eVariationOn (fun x => project θ (f x)) S)=2*eVariationOn f S := by
  classical
  let P := {t : Finset ℝ // (t : Set ℝ)⊆S}
  let F (p : P) (θ : ℝ) := eVariationOn (fun x => project θ (f x)) (p.val : Set ℝ)
  let total (θ : ℝ) := eVariationOn (fun x => project θ (f x)) S
  have all (θ : ℝ) : total θ=⨆p : P,F p θ := finite_sup_variation _ S
  let hyp (p : P) := {x : ℝ×ℝ≥0∞ | x.2<F p x.1}
  have open' (p : P) : IsOpen (hyp p) :=
    isOpen_lt continuous_snd ((finite_angular f p.val).1.comp continuous_fst)
  obtain ⟨T,count,cover⟩ := TopologicalSpace.isOpen_iUnion_countable hyp open'
  letI : Countable T := count.to_subtype
  let U (s : Finset T) := s.biUnion (fun t => t.val.val)
  have uS (s : Finset T) : (U s : Set ℝ)⊆S := by
    intro x hx
    obtain ⟨t,_,ht⟩ := Finset.mem_biUnion.mp hx
    exact t.val.prop ht
  let J (s : Finset T) (θ : ℝ) := eVariationOn (fun x => project θ (f x)) (U s : Set ℝ)
  have mono {s t : Finset T} (sub : s⊆t) (θ : ℝ) : J s θ≤J t θ := by
    apply eVariationOn.mono
    intro x hx
    obtain ⟨p,hp,z⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨p,sub hp,z⟩
  have direction : Directed (·≤·) J := fun s t =>
    ⟨s∪t,mono Finset.subset_union_left,mono Finset.subset_union_right⟩
  have repr (θ : ℝ) : total θ=⨆s,J s θ := by
    apply le_antisymm
    · apply le_of_forall_lt
      intro z hz
      rw [all,lt_iSup_iff] at hz
      obtain ⟨p,hp⟩ := hz
      have xc : (θ,z)∈⋃i,hyp i := mem_iUnion.mpr ⟨p,hp⟩
      rw [←cover] at xc
      obtain ⟨q,hq,value⟩ := mem_iUnion₂.mp xc
      let v : T := ⟨q,hq⟩
      have one : U {v}=q.val := by simp [U,v]
      apply lt_iSup_iff.mpr
      exact ⟨{v},by simpa only [J,one,hyp,F,mem_setOf_eq] using value⟩
    · exact iSup_le fun s => eVariationOn.mono _ (uS s)
  have rep : total=fun θ => ⨆s,J s θ := funext repr
  have meas (s : Finset T) : Measurable (J s) := (finite_angular f (U s)).1.measurable
  refine ⟨by change Measurable total; rw [rep]; exact Measurable.iSup meas,?_⟩
  change (∫⁻θ in Icc (0:ℝ) π,total θ)=_
  apply le_antisymm
  · rw [rep,lintegral_iSup_directed_of_measurable meas direction]
    apply iSup_le
    intro s
    rw [(finite_angular f (U s)).2]
    gcongr
    exact eVariationOn.mono f (uS s)
  · rw [finite_sup_variation f S,ENNReal.mul_iSup]
    apply iSup_le
    intro p
    rw [←(finite_angular f p.val).2]
    exact lintegral_mono fun θ => eVariationOn.mono _ p.prop

/-- The one-dimensional Hausdorff length of every simple rectifiable planar
arc is one half of the angular integral of its projected total variations. -/
theorem arc_crofton {f : ℝ→E} {a b : ℝ} (ab : a≤b) (cont : ContinuousOn f (Icc a b))
    (inj : InjOn f (Icc a b)) (bv : BoundedVariationOn f (Icc a b)) :
    (∫⁻θ in Icc (0:ℝ) π,eVariationOn (fun x => project θ (f x)) (Icc a b))=2*μH[1] (f '' Icc a b) := by
  rw [PlanarArcLength.length_eq_variation ab cont inj bv]
  exact (limit_angular f _).2

end
end Bacher.PlanarCrofton

#print axioms Bacher.PlanarCrofton.arc_crofton
