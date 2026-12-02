import OMAStatements.S_mo_494950
namespace CubeAreaProof
open OMA.S_mo_494950
open MeasureTheory Set Finset
open scoped ENNReal MeasureTheory
noncomputable section

private theorem isoSubset (g : Plane → Space) (A : Set Plane)
    (hg : ∀ x ∈ A, ∀ y ∈ A, dist (g x) (g y)=dist x y) :
    μHE[2] (g '' A)=volume A := by
  have iso : Isometry (fun x : A => g x.val) :=
    Isometry.of_dist_eq (fun x y => hg x x.property y y.property)
  have h1 := iso.euclideanHausdorffMeasure_image (d:=2) (univ : Set A)
  have h2 := (isometry_subtype_coe : Isometry ((↑) : A → Plane)).euclideanHausdorffMeasure_image
    (d:=2) (univ : Set A)
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at h2
  have im : (fun x : A => g x.val) '' univ = g '' A := by ext y; simp
  rw [im] at h1
  simpa using h1.trans h2.symm

private theorem panels_bound (g : Plane → Space) (P : Finset (Set Plane))
    (hp : ∀ C ∈ P, IsClosed C ∧ ∀ x ∈ C, ∀ y ∈ C, dist (g x) (g y)=dist x y)
    (A : Set Plane) (hA : A ⊆ ⋃ C ∈ P,C) : μHE[2] (g '' A) ≤ volume A := by
  classical
  induction P using Finset.induction_on generalizing A with
  | empty =>
    have he : A=∅ := by simpa using hA
    simp [he]
  | @insert C P hC ih =>
    have hc := hp C (Finset.mem_insert_self _ _)
    have hrest : A \ C ⊆ ⋃ D ∈ P,D := by
      intro x hx
      have := hA hx.1
      simpa [Finset.mem_insert,hx.2] using this
    have hr := ih (fun D hD => hp D (Finset.mem_insert_of_mem hD)) _ hrest
    have hi := isoSubset g (A ∩ C) (fun x hx y hy => hc.2 x hx.2 y hy.2)
    have he : A = A ∩ C ∪ (A \ C) := by ext; tauto_set
    calc
      _ = μHE[2] (g '' (A ∩ C) ∪ g '' (A \ C)) := by conv_lhs => rw [he,Set.image_union]
      _ ≤ _ := measure_union_le _ _
      _ ≤ volume (A ∩ C)+volume (A \ C) := add_le_add hi.le hr
      _ = _ := measure_inter_add_sdiff A hc.1.measurableSet

private theorem folded_area (S : Set Plane) (g : Plane → Space) (hg : Fold S g) :
    μHE[2] (g '' S) ≤ volume S := by
  obtain ⟨_,P,hp,hg⟩ := hg
  exact panels_bound g P (fun C hC => ⟨(hg C hC).1,(hg C hC).2.2⟩) _ hp.subset

private def openSquare : Set Plane := WithLp.ofLp ⁻¹' Set.univ.pi (fun _ : Fin 2 => Ioo (0:ℝ) 1)

private theorem sqMem (x : Plane) : x ∈ openSquare ↔ ∀ i, 0 < x i ∧ x i < 1 := by
  simp [openSquare,Set.mem_pi]

private theorem square_meas : MeasurableSet openSquare :=
  (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)).preimage
    (PiLp.volume_preserving_ofLp (Fin 2)).measurable

private theorem square_area : volume openSquare=1 := by
  unfold openSquare
  rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    ((MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)).nullMeasurableSet)]
  simp [MeasureTheory.volume_pi_pi,Real.volume_Ioo]

private def faceMap (i : Fin 3) (t : ℝ) (p : Plane) : Space :=
  WithLp.toLp 2 (i.insertNth t (WithLp.ofLp p))

private theorem faceIso (i : Fin 3) (t : ℝ) : Isometry (faceMap i t) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [EuclideanSpace.dist_eq,EuclideanSpace.dist_eq]
  congr 1
  rw [Fin.sum_univ_succAbove _ i]
  simp [faceMap,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]

private def face (a : Fin 3 × Bool) : Set Space :=
  faceMap a.1 (if a.2 then 1 else 0) '' openSquare

private theorem face_area (a : Fin 3 × Bool) : μHE[2] (face a)=1 := by
  unfold face
  rw [(faceIso a.1 (if a.2 then 1 else 0)).euclideanHausdorffMeasure_image,EuclideanSpace.euclideanHausdorffMeasure_eq_volume,square_area]

private theorem face_meas (a : Fin 3 × Bool) : MeasurableSet (face a) :=
  (faceIso a.1 _).isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr square_meas

private theorem face_coord (a : Fin 3 × Bool) {y : Space} (hy : y ∈ face a) :
    y a.1=(if a.2 then 1 else 0) ∧ ∀ j, j ≠ a.1 → 0 < y j ∧ y j < 1 := by
  obtain ⟨x,hx,rfl⟩ := hy
  constructor
  · simp [faceMap]
  · intro j hj
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
    simpa [faceMap] using (sqMem x).mp hx l

private theorem disj_faces : Pairwise (fun a b => Disjoint (face a) (face b)) := by
  intro a b hab
  refine Set.disjoint_left.mpr (fun y ha hb => ?_)
  obtain ⟨a,u⟩ := a
  obtain ⟨b,v⟩ := b
  obtain ⟨ha,hA⟩ := face_coord _ ha
  obtain ⟨hb,hB⟩ := face_coord _ hb
  dsimp only at *
  by_cases h : a=b
  · subst b;cases u <;> cases v <;> simp_all
  · have hY := hB a h
    cases u <;> simp_all

private theorem surface_area_lower : 6 ≤ μHE[2] surface := by
  have sub : (⋃ a, face a) ⊆ surface := by
    intro y hy
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hy
    obtain ⟨ht,ho⟩ := face_coord _ ha
    constructor
    · intro j
      by_cases eq : j=a.1
      · rw [eq,ht];split <;> norm_num
      · exact ⟨(ho j eq).1.le,(ho j eq).2.le⟩
    · exact ⟨a.1,by rw [ht];split <;> simp⟩
  have h := measure_mono (μ:=μHE[2]) sub
  rw [measure_iUnion disj_faces face_meas] at h
  simpa [face_area] using h

theorem lower_bound (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : a ∈ feasible n) :
    6/(n:ℝ) ≤ a := by
  obtain ⟨S,hS,_,_,rfl,g,hg,hcover⟩ := ha
  have sub : surface ⊆ ⋃ j, g j '' S := by
    intro y hy
    obtain ⟨j,x,hx,rfl⟩ := hcover y hy
    exact Set.mem_iUnion.mpr ⟨j,x,hx,rfl⟩
  have bound : (6:ℝ≥0∞) ≤ (n:ℝ≥0∞)*volume S := calc
    _ ≤ μHE[2] surface := surface_area_lower
    _ ≤ _ := measure_mono sub
    _ ≤ _ := measure_iUnion_le _
    _ ≤ ∑' _ : Fin n, volume S := ENNReal.tsum_le_tsum (fun j => folded_area S (g j) (hg j))
    _ = _ := by simp
  have hfinite : (n:ℝ≥0∞)*volume S ≠ ⊤ := ENNReal.mul_ne_top (by simp) hS.measure_ne_top
  have hr := ENNReal.toReal_mono hfinite bound
  apply (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mpr
  simpa [ENNReal.toReal_mul,mul_comm] using hr



/-- At an exact covering, different sheets overlap only on null sets, and the
    area of folded material outside the six cube faces is zero. -/
theorem equality_rigidity {n : ℕ} (S : Set Plane) (hS : IsCompact S)
    (g : Fin n → Plane → Space) (folds : ∀ i, Fold S (g i))
    (cover : surface ⊆ ⋃ i, g i '' S) (area : (n : ℝ≥0∞)*volume S=6) :
    μHE[2] ((⋃ i, g i '' S) \ surface)=0 ∧
      Pairwise (fun i j => AEDisjoint (μHE[2]) (g i '' S) (g j '' S)) := by
  classical
  let μ : Measure Space := μHE[2]
  let D (i : Fin n) := g i '' S
  let U := ⋃ i, D i
  have meas (i) : MeasurableSet (D i) :=
    (hS.image_of_continuousOn (folds i).1).isClosed.measurableSet
  have total : ∑ i, μ (D i) ≤ 6 := calc
    _ ≤ ∑ _ : Fin n, volume S := Finset.sum_le_sum fun i _ => folded_area _ _ (folds i)
    _ = _ := by simpa using area
  have upper : μ U ≤ 6 := (measure_iUnion_le D).trans (by simpa using total)
  have surf : μ surface = 6 := le_antisymm ((measure_mono cover).trans upper) surface_area_lower
  have exactU : μ U = 6 := le_antisymm upper (surf ▸ measure_mono cover)
  constructor
  · have ms : MeasurableSet surface := by
      simp only [surface,Set.ofPred_and,Set.ofPred_forall,Set.ofPred_exists,Set.ofPred_or]
      measurability
    change μ (U \ surface)=0
    rw [measure_sdiff cover ms.nullMeasurableSet (by rw [surf]; norm_num),exactU,surf,tsub_self]
  · intro i j hij
    let R := (Finset.univ : Finset (Fin n)).erase i
    let V := ⋃ k ∈ R, D k
    have union : V ∪ D i = U := by
      ext x
      simp only [V,U,Set.mem_union,Set.mem_iUnion]
      constructor
      · rintro (⟨k,_,hk⟩|hx)
        · exact ⟨k,hk⟩
        · exact ⟨i,hx⟩
      · rintro ⟨k,hk⟩
        by_cases h : k=i
        · exact Or.inr (h ▸ hk)
        · exact Or.inl ⟨k,Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩,hk⟩
    have sub : D i ∩ D j ⊆ V ∩ D i := by
      intro x hx
      exact ⟨Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr
        ⟨Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ _⟩,hx.2⟩⟩,hx.1⟩
    have budget : 6+μ (D i ∩ D j) ≤ 6 := calc
      _ ≤ μ (V ∪ D i)+μ (V ∩ D i) := by rw [union,exactU];exact add_le_add le_rfl (measure_mono (μ:=μ) sub)
      _ = μ V + μ (D i) := measure_union_add_inter V (meas i)
      _ ≤ (∑ k ∈ R, μ (D k)) + μ (D i) := add_le_add (measure_biUnion_finset_le (μ:=μ) R D) le_rfl
      _ = ∑ k, μ (D k) := Finset.sum_erase_add _ _ (Finset.mem_univ i)
      _ ≤ 6 := total
    apply le_antisymm _ bot_le
    apply (ENNReal.add_le_add_iff_left (by norm_num : (6 : ℝ≥0∞) ≠ ⊤)).mp
    simpa using budget


/-- A full-dimensional compact convex folded sheet cannot send even an edge or
    isolated point away from a closed target if the escaping image has zero area. -/
theorem mapsTo_of_null_escape {S : Set Plane} {K : Set Space} {g : Plane → Space}
    (compact : IsCompact S) (convex : Convex ℝ S) (full : (interior S).Nonempty)
    (fold : Fold S g) (closed : IsClosed K) (null : μHE[2] ((g '' S) \ K)=0) :
    MapsTo g S K := by
  classical
  let U := interior S ∩ g ⁻¹' Kᶜ
  have op : IsOpen U := (fold.1.mono interior_subset).isOpen_inter_preimage isOpen_interior closed.isOpen_compl
  obtain ⟨P,cover,panels⟩ := fold.2
  have per (C : Set Plane) (hC : C ∈ P) : volume (U ∩ C)=0 := by
    rw [← isoSubset g (U ∩ C) (fun x hx y hy => (panels C hC).2.2 x hx.2 y hy.2)]
    apply measure_mono_null _ null
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨x,interior_subset hx.1.1,rfl⟩,hx.1.2⟩
  have small : volume (⋃ C ∈ P,U ∩ C)=0 := (measure_biUnion_null_iff P.countable_toSet).mpr per
  have sub : U ⊆ ⋃ C ∈ P,U ∩ C := by
    intro x hx
    have h : x ∈ S := interior_subset hx.1
    rw [cover] at h
    obtain ⟨C,hm⟩ := Set.mem_iUnion.mp h
    obtain ⟨hC,hxC⟩ := Set.mem_iUnion.mp hm
    exact Set.mem_iUnion.mpr ⟨C,Set.mem_iUnion.mpr ⟨hC,hx,hxC⟩⟩
  have emp : U=∅ := op.eq_empty_of_measure_zero (measure_mono_null sub small)
  have inside : MapsTo g (interior S) K := by
    intro x hx
    by_contra hn
    have hu : x ∈ U := ⟨hx,hn⟩
    simpa [emp] using hu
  have closure_eq := (convex.closure_interior_eq_closure_of_nonempty_interior full).trans compact.isClosed.closure_eq
  have hc : ContinuousOn g (closure (interior S)) := by rw [closure_eq]; exact fold.1
  simpa only [closure_eq,closed.closure_eq] using inside.closure_of_continuousOn hc

private theorem cube_surface_closed : IsClosed surface := by
  simp only [surface,Set.ofPred_and,Set.ofPred_forall,Set.ofPred_exists,Set.ofPred_or]
  apply IsClosed.inter
  · apply isClosed_iInter
    intro j
    exact (isClosed_le continuous_const (by fun_prop)).inter (isClosed_le (by fun_prop) continuous_const)
  · apply isClosed_iUnion_of_finite
    intro j
    exact (isClosed_eq (by fun_prop) continuous_const).union (isClosed_eq (by fun_prop) continuous_const)

/-- An exact cover has no off-surface material at all, and distinct sheet
    images have pairwise area-zero overlaps. -/
theorem exact_tiling {n : ℕ} (S : Set Plane) (hS : IsCompact S) (convex : Convex ℝ S)
    (full : (interior S).Nonempty) (g : Fin n → Plane → Space) (folds : ∀ i,Fold S (g i))
    (cover : surface ⊆ ⋃ i, g i '' S) (area : (n : ℝ≥0∞)*volume S=6) :
    (⋃ i, g i '' S)=surface ∧ Pairwise (fun i j => AEDisjoint (μHE[2]) (g i '' S) (g j '' S)) := by
  obtain ⟨outside,pairs⟩ := equality_rigidity S hS g folds cover area
  refine ⟨Set.Subset.antisymm ?_ cover,pairs⟩
  apply Set.iUnion_subset
  intro i
  apply Set.image_subset_iff.mpr
  apply mapsTo_of_null_escape hS convex full (folds i) cube_surface_closed
  exact measure_mono_null (Set.sdiff_subset_sdiff_left (Set.subset_iUnion (fun j => g j '' S) i)) outside

/-- Every measurable part of each individual sheet preserves its full area
    under a minimum-area fold, even when it crosses several crease lines. -/
theorem exact_subregion {n : ℕ} (S : Set Plane) (compact : IsCompact S)
    (g : Fin n → Plane → Space) (folds : ∀ i,Fold S (g i))
    (cover : surface ⊆ ⋃ i, g i '' S) (area : (n : ℝ≥0∞)*volume S=6)
    (i : Fin n) (A : Set Plane) (hA : A ⊆ S) (meas : MeasurableSet A) :
    μHE[2] (g i '' A)=volume A := by
  classical
  let μ : Measure Space := μHE[2]
  let R := (Finset.univ : Finset (Fin n)).erase i
  have cap (k : Fin n) := folded_area S (g k) (folds k)
  have low : (6:ℝ≥0∞) ≤ ∑ k, μ (g k '' S) :=
    surface_area_lower.trans ((measure_mono cover).trans (measure_iUnion_fintype_le μ _))
  have full : μ (g i '' S)=volume S := by
    apply le_antisymm (cap i)
    apply ENNReal.le_of_add_le_add_right (a:=∑ _k ∈ R,volume S) (ENNReal.sum_ne_top.mpr (fun _ _ => compact.measure_ne_top))
    calc
      volume S + (∑ _k ∈ R,volume S) = ∑ _k : Fin n,volume S := by
        rw [add_comm];exact Finset.sum_erase_add _ _ (Finset.mem_univ i)
      _ = 6 := by simpa using area
      _ ≤ ∑ k, μ (g k '' S) := low
      _ = μ (g i '' S) + ∑ k ∈ R, μ (g k '' S) := by
        rw [add_comm];exact (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
      _ ≤ _ := add_le_add le_rfl (Finset.sum_le_sum fun k _ => cap k)
  obtain ⟨_,P,covered,panels⟩ := folds i
  have contract (B : Set Plane) (hB : B ⊆ S) : μ (g i '' B) ≤ volume B :=
    panels_bound _ P (fun C h => ⟨(panels C h).1,(panels C h).2.2⟩) B (hB.trans covered.subset)
  apply le_antisymm (contract A hA)
  apply ENNReal.le_of_add_le_add_right (a:=volume (S \ A))
    (ne_top_of_le_ne_top compact.measure_ne_top (measure_mono Set.sdiff_subset))
  calc
    volume A + volume (S \ A) = volume S := by
      simpa [Set.inter_eq_right.mpr hA] using (measure_inter_add_sdiff (μ:=volume) S meas)
    _ = μ (g i '' S) := full.symm
    _ = μ ((g i '' A) ∪ (g i '' (S \ A))) := by
      have split : A ∪ (S \ A) = S := by ext x; specialize @hA x; tauto_set
      rw [← Set.image_union,split]
    _ ≤ μ (g i '' A)+μ (g i '' (S \ A)) := measure_union_le _ _
    _ ≤ _ := add_le_add le_rfl (contract _ Set.sdiff_subset)


end
end CubeAreaProof

