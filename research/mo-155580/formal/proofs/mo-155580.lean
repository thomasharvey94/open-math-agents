import OMAStatements.S_mo_155580

open Filter Set
open scoped BigOperators Topology

namespace OMA.S_mo_155580

variable {ι : Type*} [Fintype ι]

theorem comparison (D A : Faces ι) (g b : Field ι) (H : ℝ → ℝ) (q : Field ι)
    (V : Valid D A g b) (hH : Monotone H) (X Y : Field ι)
    (hR : residual D A g b H q X ≤ residual D A g b H q Y) : X ≤ Y := by
  classical
  let S := Finset.univ.filter (fun i => Y i < X i)
  let C := Finset.univ.filter (fun i => i ∉ S)
  let dx : Field ι := fun i => X i-Y i
  let dh : Field ι := fun i => H (X i)-H (Y i)
  let flux : Faces ι := fun i j => D i j*(dx i-dx j) + A i j*dh i - A j i*dh j
  let wall : Field ι := fun i => g i*dx i + b i*dh i
  have hS (i : ι) : i ∈ S ↔ Y i < X i := by simp [S]
  have hC (j : ι) : j ∈ C ↔ j ∉ S := by simp [C]
  have hpos (i : ι) (hi : i ∈ S) : 0 < dx i := sub_pos.mpr ((hS i).mp hi)
  have hposH (i : ι) (hi : i ∈ S) : 0 ≤ dh i :=
    sub_nonneg.mpr (hH ((hS i).mp hi).le)
  have hneg (j : ι) (hj : j ∈ C) : dx j ≤ 0 :=
    sub_nonpos.mpr (not_lt.mp fun h => (hC j).mp hj ((hS j).mpr h))
  have hnegH (j : ι) (hj : j ∈ C) : dh j ≤ 0 :=
    sub_nonpos.mpr (hH (not_lt.mp fun h => (hC j).mp hj ((hS j).mpr h)))
  have hCross (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ C) : 0 ≤ flux i j := by
    have hh := mul_nonneg (V.diffusion_nonneg i j) (sub_nonneg.mpr ((hneg j hj).trans (hpos i hi).le))
    have h1 := mul_nonneg (V.transport_nonneg i j) (hposH i hi)
    have h2 := mul_nonpos_of_nonneg_of_nonpos (V.transport_nonneg j i) (hnegH j hj)
    dsimp [flux]
    linarith only [hh,h1,h2]
  have hWall (i : ι) (hi : i ∈ S) : 0 ≤ wall i :=
    add_nonneg (mul_nonneg (V.dirichlet_nonneg i) (hpos i hi).le)
      (mul_nonneg (V.outflow_nonneg i) (hposH i hi))
  have hAnti (i j : ι) : flux i j = -flux j i := by
    dsimp [flux]
    rw [V.diffusion_symm j i]
    ring
  have hInner : (∑ i ∈ S, ∑ j ∈ S, flux i j) = 0 := by
    have h := calc
      (∑ i ∈ S, ∑ j ∈ S, flux i j) = ∑ j ∈ S, ∑ i ∈ S, flux i j := Finset.sum_comm
      _ = ∑ j ∈ S, ∑ i ∈ S, -flux j i := by
        apply Finset.sum_congr rfl
        intro j _
        exact Finset.sum_congr rfl (fun i _ => hAnti i j)
      _ = -(∑ i ∈ S, ∑ j ∈ S, flux i j) := by simp
    linarith only [h]
  have hsplit (i : ι) : (∑ j, flux i j) = (∑ j ∈ S, flux i j) + ∑ j ∈ C, flux i j := by
    symm
    simpa [C] using Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset ι) (fun j => j ∈ S) (flux i)
  have hflux (i : ι) : residual D A g b H q X i - residual D A g b H q Y i =
      (∑ j, flux i j) + wall i := by
    simp only [residual, diagonal, incoming, flux, wall, dx, dh, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    -- Distribute each temperature or enthalpy difference over the face coefficients.
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  have hcut : (∑ i ∈ S, ∑ j ∈ C, flux i j) + (∑ i ∈ S, wall i) ≤ 0 := by
    have h := Finset.sum_nonpos (s := S) (fun i _ => sub_nonpos.mpr (hR i))
    simpa only [hflux, hsplit, Finset.sum_add_distrib, hInner, zero_add] using h
  intro i
  by_contra hh
  have hnonempty : S.Nonempty := ⟨i,(hS i).mpr (lt_of_not_ge hh)⟩
  have hcrossNonneg : 0 ≤ ∑ i ∈ S, ∑ j ∈ C, flux i j :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg (hCross i hi)
  have hwallNonneg : 0 ≤ ∑ i ∈ S, wall i := Finset.sum_nonneg hWall
  rcases V.anchored S hnonempty with ⟨j,hj,hg⟩ | ⟨j,hj,k,hk,hD⟩
  · have hstrict : 0 < wall j :=
      add_pos_of_pos_of_nonneg (mul_pos hg (hpos j hj))
        (mul_nonneg (V.outflow_nonneg j) (hposH j hj))
    have h := hstrict.trans_le (Finset.single_le_sum hWall hj)
    linarith only [h,hcrossNonneg,hcut]
  · have hk' := (hC k).mpr hk
    have hstrict : 0 < flux j k := by
      have hh := mul_pos hD (sub_pos.mpr ((hneg k hk').trans_lt (hpos j hj)))
      have h1 := mul_nonneg (V.transport_nonneg j k) (hposH j hj)
      have h2 := mul_nonpos_of_nonneg_of_nonpos (V.transport_nonneg k j) (hnegH k hk')
      dsimp [flux]
      linarith only [hh,h1,h2]
    have h := hstrict.trans_le (Finset.single_le_sum (hCross j hj) hk')
    have h' := h.trans_le (Finset.single_le_sum
      (fun i hi => Finset.sum_nonneg (hCross i hi)) hj)
    linarith only [h',hwallNonneg,hcut]

private theorem scalar_bijection {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (H : ℝ → ℝ) (hc : Continuous H) (hm : Monotone H) :
    StrictMono (fun x => a*x+b*H x) ∧ Function.Surjective (fun x => a*x+b*H x) := by
  let f : ℝ → ℝ := fun x => a*x+b*H x
  have hmono : StrictMono f := fun x y hxy =>
    add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxy ha)
      (mul_le_mul_of_nonneg_left (hm hxy.le) hb)
  refine ⟨hmono,?_⟩
  intro y
  let r := (y-b*H 0)/a
  have hr : a*r+b*H 0 = y := by
    dsimp [r]
    field_simp
    ring
  have hlo : f (min 0 r) ≤ y := by
    rw [← hr]
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_right ..) ha.le)
      (mul_le_mul_of_nonneg_left (hm (min_le_left ..)) hb)
  have hhi : y ≤ f (max 0 r) := by
    rw [← hr]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right ..) ha.le)
      (mul_le_mul_of_nonneg_left (hm (le_max_left ..)) hb)
  have hcont : Continuous f := (continuous_const.mul continuous_id).add (continuous_const.mul hc)
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc
    ((min_le_left 0 r).trans (le_max_left 0 r)) hcont.continuousOn ⟨hlo,hhi⟩
  exact ⟨x,hx⟩

private theorem diag_bijection (D A : Faces ι) (g b : Field ι) (V : Valid D A g b)
    (H : ℝ → ℝ) (hc : Continuous H) (hm : Monotone H) (i : ι) :
    StrictMono (diagonal D A g b H i) ∧ Function.Surjective (diagonal D A g b H i) := by
  classical
  have hD : 0 < g i + ∑ j, D i j := by
    rcases V.anchored {i} (Finset.singleton_nonempty _) with ⟨j,hj,hg⟩ | ⟨j,hj,k,_,hd⟩
    · have hj' : j = i := Finset.mem_singleton.mp hj
      subst j
      exact add_pos_of_pos_of_nonneg hg (Finset.sum_nonneg fun j _ => V.diffusion_nonneg i j)
    · have hj' : j = i := Finset.mem_singleton.mp hj
      subst j
      exact add_pos_of_nonneg_of_pos (V.dirichlet_nonneg i)
        (hd.trans_le (Finset.single_le_sum (fun j _ => V.diffusion_nonneg i j) (Finset.mem_univ k)))
  have hA : 0 ≤ b i + ∑ j, A i j :=
    add_nonneg (V.outflow_nonneg i) (Finset.sum_nonneg fun j _ => V.transport_nonneg i j)
  exact scalar_bijection hD hA H hc hm

private theorem iterate_limit_is_solution (D A : Faces ι) (g b : Field ι)
    (H : ℝ → ℝ) (q : Field ι) (hc : Continuous H) (update : Field ι → Field ι)
    (hs : IsStep D A g b H q update) (X T : Field ι)
    (ht : Tendsto (fun k : ℕ => (update^[k]) X) atTop (𝓝 T)) :
    residual D A g b H q T = 0 := by
  funext i
  change diagonal D A g b H i (T i) - incoming D A H q T i = 0
  rw [sub_eq_zero]
  have hd : Continuous (diagonal D A g b H i) := by
    unfold diagonal
    fun_prop
  have hin : Continuous (fun X => incoming D A H q X i) := by
    unfold incoming
    fun_prop
  have hnext : Tendsto (fun k : ℕ => k+1) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_succ k) tendsto_id
  have h1 : Tendsto (fun k : ℕ => diagonal D A g b H i ((update^[k+1]) X i))
      atTop (𝓝 (diagonal D A g b H i (T i))) :=
    hd.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp ht i).comp hnext)
  have h2 : Tendsto (fun k : ℕ => incoming D A H q ((update^[k]) X) i)
      atTop (𝓝 (incoming D A H q T i)) := hin.continuousAt.tendsto.comp ht
  have hEq : (fun k : ℕ => diagonal D A g b H i ((update^[k+1]) X i)) =
      (fun k : ℕ => incoming D A H q ((update^[k]) X) i) := by
    funext k
    rw [Function.iterate_succ_apply']
    exact hs ((update^[k]) X) i
  rw [hEq] at h1
  exact tendsto_nhds_unique h1 h2

end OMA.S_mo_155580

open OMA.S_mo_155580

theorem OMA.solution : type_of% @OMA.S_mo_155580.main := by
  classical
  intro ι _ D A g b H q V hc hm
  refine ⟨comparison D A g b H q V hm,?_⟩
  have hi i := diag_bijection D A g b V H hc hm i
  let Ustep (X : ι → ℝ) (i : ι) := ((hi i).2 (incoming D A H q X i)).choose
  have hspec : IsStep D A g b H q Ustep := fun X i =>
    ((hi i).2 (incoming D A H q X i)).choose_spec
  have hmono : Monotone Ustep := by
    intro X Y hXY i
    apply (hi i).1.le_iff_le.mp
    rw [hspec X i, hspec Y i]
    apply add_le_add_right
    exact Finset.sum_le_sum fun j _ =>
      add_le_add (mul_le_mul_of_nonneg_left (hXY j) (V.diffusion_nonneg i j))
        (mul_le_mul_of_nonneg_left (hm (hXY j)) (V.transport_nonneg j i))
  refine ⟨Ustep,hspec,hmono,?_⟩
  intro L U hL hU
  have hLU := comparison D A g b H q V hm L U (le_trans hL hU)
  have hLstep : L ≤ Ustep L := by
    intro i
    apply (hi i).1.le_iff_le.mp
    rw [hspec L i]
    exact sub_nonpos.mp (hL i)
  have hUstep : Ustep U ≤ U := by
    intro i
    apply (hi i).1.le_iff_le.mp
    rw [hspec U i]
    exact sub_nonneg.mp (hU i)
  let lo : ℕ → ι → ℝ := fun k => (Ustep^[k]) L
  let up : ℕ → ι → ℝ := fun k => (Ustep^[k]) U
  have hLo : Monotone lo := monotone_nat_of_le_succ fun k => by
    change (Ustep^[k]) L ≤ (Ustep^[k+1]) L
    rw [Function.iterate_succ_apply]
    exact (hmono.iterate k) hLstep
  have hUp : Antitone up := antitone_nat_of_succ_le fun k => by
    change (Ustep^[k+1]) U ≤ (Ustep^[k]) U
    rw [Function.iterate_succ_apply]
    exact (hmono.iterate k) hUstep
  have hbounds (k : ℕ) : L ≤ lo k ∧ lo k ≤ up k ∧ up k ≤ U :=
    ⟨hLo (Nat.zero_le _),(hmono.iterate k) hLU,hUp (Nat.zero_le _)⟩
  let T : ι → ℝ := fun i => ⨆ k, lo k i
  let T' : ι → ℝ := fun i => ⨅ k, up k i
  have hT : Tendsto lo atTop (𝓝 T) := tendsto_pi_nhds.mpr fun i =>
    tendsto_atTop_ciSup (fun k l h => hLo h i)
      ⟨U i, by rintro _ ⟨k,rfl⟩; exact ((hbounds k).2.1.trans (hbounds k).2.2) i⟩
  have hT' : Tendsto up atTop (𝓝 T') := tendsto_pi_nhds.mpr fun i =>
    tendsto_atTop_ciInf (fun k l h => hUp h i)
      ⟨L i, by rintro _ ⟨k,rfl⟩; exact ((hbounds k).1.trans (hbounds k).2.1) i⟩
  have hsol := iterate_limit_is_solution D A g b H q hc Ustep hspec L T hT
  have hsol' := iterate_limit_is_solution D A g b H q hc Ustep hspec U T' hT'
  have hunique (X : ι → ℝ) (hX : residual D A g b H q X = 0) : X = T :=
    le_antisymm (comparison D A g b H q V hm X T (by rw [hX,hsol]))
      (comparison D A g b H q V hm T X (by rw [hX,hsol]))
  have hsame := hunique T' hsol'
  have hTup : Tendsto up atTop (𝓝 T) := by simpa only [hsame] using hT'
  refine ⟨T,hsol,hunique,?_,hT,hTup⟩
  intro k
  constructor <;> intro i
  · exact ge_of_tendsto (tendsto_pi_nhds.mp hT i)
      (eventually_atTop.mpr ⟨k,fun j hj => hLo hj i⟩)
  · exact le_of_tendsto (tendsto_pi_nhds.mp hTup i)
      (eventually_atTop.mpr ⟨k,fun j hj => hUp hj i⟩)
