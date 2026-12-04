import OMAStatements.S_mo_37266
-- Source: Ben, https://mathoverflow.net/questions/37266 (CC BY-SA). Credit @thomasharvey94.
noncomputable section
namespace SurfaceProof
open OMA.S_mo_37266

theorem mix_val (p : Plane) (x y : Pt) (t : ℝ) :
    val p (mix x y t) = (1-t)*val p x + t*val p y := by
  simp [val,mix]; ring

private theorem first_cross (s : Finset Plane) (p : Plane) (x y : Pt)
    (hmax : ∀ q ∈ s, val q x ≤ val p x)
    (hh : ∃ q ∈ s, val p y < val q y) :
    ∃ (q : Plane) (t : ℝ), q ∈ s ∧ p ≠ q ∧ 0 ≤ t ∧ t ≤ 1 ∧
      val p (mix x y t) = val q (mix x y t) ∧
      ∀ r ∈ s, val r (mix x y t) ≤ val p (mix x y t) := by
  classical
  let S := s.filter fun r => val p y < val r y
  let a := fun r => val p x-val r x
  let b := fun r => val r y-val p y
  let time := fun r => a r/(a r+b r)
  obtain ⟨w,hw,hw'⟩ := hh
  have hS : S.Nonempty := ⟨w,Finset.mem_filter.mpr ⟨hw,hw'⟩⟩
  obtain ⟨q,hq,hm⟩ := S.exists_min_image time hS
  have H (r) (hr : r ∈ S) : 0 ≤ a r ∧ 0 < b r := by
    obtain ⟨hr1,hr2⟩ := Finset.mem_filter.mp hr
    exact ⟨sub_nonneg.mpr (hmax r hr1), sub_pos.mpr hr2⟩
  have aq := (H q hq).1
  have bq := (H q hq).2
  have dq : 0 < a q+b q := by linarith
  have h0 : 0 ≤ time q := div_nonneg aq dq.le
  have h1 : time q ≤ 1 := (div_le_iff₀ dq).2 (by linarith)
  have eq : time q*(a q+b q)=a q := div_mul_cancel₀ _ dq.ne'
  have hne : p ≠ q := by
    intro e; subst q
    exact (lt_irrefl _ (Finset.mem_filter.mp hq).2)
  refine ⟨q,time q,(Finset.mem_filter.mp hq).1,hne,h0,h1,?_,?_⟩
  · rw [mix_val,mix_val]
    dsimp [a,b] at eq
    linarith only [eq]
  · intro r hr
    rw [mix_val,mix_val]
    by_cases hh' : val p y < val r y
    · have hrS : r ∈ S := Finset.mem_filter.mpr ⟨hr,hh'⟩
      have D : 0 < a r+b r := by have := H r hrS; linarith [this.1,this.2]
      have h := (le_div_iff₀ D).1 (hm r hrS)
      dsimp [a,b] at h
      linarith only [h]
    · exact add_le_add (mul_le_mul_of_nonneg_left (hmax r hr) (sub_nonneg.mpr h1))
        (mul_le_mul_of_nonneg_left (le_of_not_gt hh') h0)

theorem skeleton_complete (f : Pt → ℝ) (s : Finset Plane) (hs : s.Nonempty)
    (hf : hasSupport f) (lower : ∀ p ∈ s, ∀ x, val p x ≤ f x)
    (test : ∀ x, skeleton s x → represented f s x) :
    ∀ x, represented f s x := by
  classical
  intro x
  obtain ⟨p,hp,hmax⟩ := s.exists_max_image (fun p => val p x) hs
  by_contra bad
  have gap : val p x < f x := lt_of_le_of_ne (lower p hp x)
    (fun e => bad ⟨p,hp,e.symm⟩)
  obtain ⟨u,hux,hu⟩ := hf x
  let l : Pt := (2*x.1,0)
  let r : Pt := (0,2*x.2)
  have halves (z : Plane) : val z l+val z r=2*val z x := by
    simp [l,r,val]; ring
  have dest : ∃ y : Pt, skeleton s y ∧ val u x-val p x ≤ val u y-val p y := by
    by_cases a : val u x-val p x ≤ val u l-val p l
    · exact ⟨l,Or.inr (Or.inl rfl),a⟩
    · exact ⟨r,Or.inl rfl,by linarith [halves u,halves p]⟩
  obtain ⟨y,hy,hgap⟩ := dest
  obtain ⟨v,hv,hyv⟩ := test y hy
  have big : val p y < val v y := by linarith [hu y]
  obtain ⟨q,t,hq,hne,h0,h1,ht,hm⟩ := first_cross s p x y hmax ⟨v,hv,big⟩
  obtain ⟨j,hj,hjv⟩ := test (mix x y t) (Or.inr (Or.inr ⟨p,hp,q,hq,hne,ht⟩))
  have e := hm j hj
  have e' := hu (mix x y t)
  have witness := mul_nonneg h0 (sub_nonneg.mpr hgap)
  rw [← hjv] at e
  rw [mix_val] at e e'
  linarith only [e,e',witness,gap,hux]

theorem facet_extraction (f : Pt → ℝ) (x : Pt) (h k : ℝ) (hh : 0<h) (hk : 0<k)
    (fx : flatX f x h) (fy : flatY f (sx x h) k)
    (p : Plane) (hp : touches f p (sy (sx x h) k)) :
    touches f p x ∧ ∀ q, touches f q (sy (sx x h) k) → p=q := by
  let z := sx x h
  let y := sy z k
  change 2*f z=f x+f (sx x (2*h)) at fx
  change 2*f y=f z+f (sy z (2*k)) at fy
  have contact (r : Plane) (hr : touches f r y) : val r z=f z ∧ val r x=f x := by
    have vy : 2*val r y=val r z+val r (sy z (2*k)) := by dsimp [y,sy,val]; ring
    have vx : 2*val r z=val r x+val r (sx x (2*h)) := by dsimp [z,sx,val]; ring
    have hz : val r z=f z := by linarith only [vy,hr.1,hr.2 z,hr.2 (sy z (2*k)),fy]
    exact ⟨hz,by linarith only [vx,hz,hr.2 x,hr.2 (sx x (2*h)),fx]⟩
  obtain ⟨hpz,hpx⟩ := contact p hp
  refine ⟨⟨hpx,hp.2⟩,?_⟩
  intro q hq
  obtain ⟨hqz,hqx⟩ := contact q hq
  have X := hpx.trans hqx.symm
  have Z := hpz.trans hqz.symm
  have Y := hp.1.trans hq.1.symm
  change val p y=val q y at Y
  have a : (p.a-q.a)*h=0 := by
    dsimp [val,z,sx] at Z X
    linear_combination Z-X
  have b : (p.b-q.b)*k=0 := by
    dsimp [val,y,sy] at Y
    dsimp [val] at Z
    linear_combination Y-Z
  have ab := sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_right hh.ne')
  have bb := sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_right hk.ne')
  obtain ⟨pa,pb,pc⟩ := p
  obtain ⟨qa,qb,qc⟩ := q
  dsimp at ab bb
  subst qa; subst qb
  simp only [val] at X
  have : pc=qc := by linarith
  subst qc; rfl


end SurfaceProof

theorem OMA.solution : type_of% @OMA.S_mo_37266.main := by
  exact ⟨SurfaceProof.skeleton_complete,SurfaceProof.facet_extraction⟩
