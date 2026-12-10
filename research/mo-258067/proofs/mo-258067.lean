import OMAStatements.S_mo_258067
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set OMA.S_mo_258067
open scoped BigOperators

namespace StereoProof

variable {n : ℕ} {ι : Type} [Fintype ι]

private theorem ip_sym (u v : V n) : ip u v = ip v u := by simp [ip,mul_comm]
private theorem ip_scale (u v : V n) (a : ℝ) : ip u (a • v) = a*ip u v := by
  simp [ip,Finset.mul_sum,mul_left_comm]
private theorem ip_sub (s x y : V n) : ip s (x-y) = ip s x-ip s y := by
  simp [ip,mul_sub,Finset.sum_sub_distrib]
private theorem ip_add (s x y : V n) : ip s (x+y) = ip s x+ip s y := by
  simp [ip,mul_add,Finset.sum_add_distrib]
private theorem form (s x : V n) : ray s x = (2/depth s x) • (x-s) := rfl

private theorem divide_sum (w : ι → ℝ) (t : ℝ) : (∑ i,w i/t) = (∑ i,w i)/t := by
  simp only [div_eq_mul_inv,Finset.sum_mul]

private theorem ip_left (u v : V n) (a : ℝ) : ip (a • u) v = a*ip u v := by
  rw [ip_sym,ip_scale,ip_sym v u]
private theorem ip_diff (u v w : V n) : ip (u-v) w = ip u w-ip v w := by
  rw [ip_sym,ip_sub,ip_sym w u,ip_sym w v]

private theorem sum_pos_weights {w d : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i,w i = 1)
    (hd : ∀ i, 0 < d i) : 0 < ∑ i,w i*d i := by
  have he : ∃ i, 0 < w i := by
    by_contra! h
    have z := Finset.sum_nonpos (s := Finset.univ) fun i _ => h i
    linarith
  obtain ⟨i,hi⟩ := he
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hw k) (hd k).le)
    ⟨i,Finset.mem_univ _,mul_pos hi (hd i)⟩

private theorem mass_depth (s : V n) (p : ι → V n) (w : ι → ℝ) (hw : ∑ i,w i = 1) :
    depth s (∑ i,w i • p i) = ∑ i,w i*depth s (p i) := by
  simp only [depth,ip,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sub,mul_one,
    Finset.sum_sub_distrib,hw,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

private theorem combine (s : V n) (p : ι → V n) (w : ι → ℝ) (hw : ∑ i,w i = 1)
    (hd : ∀ i, 0 < depth s (p i)) (hz : 0 < ∑ i,w i*depth s (p i)) :
    (∑ i,(w i*depth s (p i)/(∑ j,w j*depth s (p j))) • ray s (p i)) =
      ray s (∑ i,w i • p i) := by
  ext k
  simp only [ray,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mass_depth s p w hw]
  calc
    _ = ∑ i,(2/(∑ j,w j*depth s (p j)))*(w i*(p i k-s k)) := by
      apply Finset.sum_congr rfl; intro i _
      field_simp [hz.ne',(hd i).ne']
    _ = _ := by
      rw [← Finset.mul_sum]
      simp [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hw]

private theorem hull : hullClaim := by
  intro n s P hd
  classical
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨ι,_,w,p,hn,hw,hp,rfl⟩ := mem_convexHull_iff_exists_fintype.mp hx
    have hdep i := hd _ (hp i)
    have hz := sum_pos_weights hn hw hdep
    apply mem_convexHull_of_exists_fintype _ _ _ _ _ (combine s p w hw hdep hz)
    · intro i; exact div_nonneg (mul_nonneg (hn i) (hdep i).le) hz.le
    · rw [divide_sum,div_self hz.ne']
    · intro i; exact ⟨p i,hp i,rfl⟩
  · intro x hx
    obtain ⟨ι,_,w,q,hn,hw,hq,rfl⟩ := mem_convexHull_iff_exists_fintype.mp hx
    choose p hp he using hq
    have hdep i := hd _ (hp i)
    let t := ∑ i,w i/depth s (p i)
    have ht : 0 < t := by
      simpa [t,div_eq_mul_inv] using sum_pos_weights hn hw (fun i => inv_pos.mpr (hdep i))
    let a i := w i/depth s (p i)/t
    have ha : ∑ i,a i = 1 := by
      change (∑ i,(w i/depth s (p i))/t) = 1
      rw [divide_sum,div_self ht.ne']
    have hn' i : 0 ≤ a i := div_nonneg (div_nonneg (hn i) (hdep i).le) ht.le
    refine ⟨∑ i,a i • p i,mem_convexHull_of_exists_fintype a p hn' ha hp rfl,?_⟩
    rw [← combine s p a ha hdep (sum_pos_weights hn' ha hdep)]
    have hsum : (∑ i,a i*depth s (p i)) = 1/t := by
      calc
        _ = ∑ i,w i/t := by
          apply Finset.sum_congr rfl; intro i _
          dsimp [a]; field_simp [ht.ne',(hdep i).ne']
        _ = _ := by rw [divide_sum,hw]
    apply Finset.sum_congr rfl; intro i _
    rw [hsum,he i]
    congr 1
    dsimp [a]; field_simp [ht.ne',(hdep i).ne']

private theorem detclaim : determinantClaim := by
  intro n s p
  exact Matrix.det_mul_column (fun i => 2/depth s (p i)) (Matrix.of fun i j => p i j-s j)

private theorem ray_height (s p : V n) (hs : ip s s=1) (hd : 0 < depth s p) :
    ip s (ray s p) = -2 := by
  rw [form,ip_scale,ip_sub,hs]
  unfold depth at *
  field_simp [hd.ne']
  ring

private theorem plane (s a b c : V 3) (hs : ip s s=1)
    (ha : ip s a = -2) (hb : ip s b = -2) (hc : ip s c = -2) :
    ip a (cross b c) = -2*ip s (cross (b-a) (c-a)) := by
  calc
    _ = (ip s s)*ip a (cross b c) := by rw [hs,one_mul]
    _ = ip s a*ip s (cross b c)+ip s b*ip s (cross c a)+ip s c*ip s (cross a b) := by
      simp [ip,cross,Fin.sum_univ_three]; ring
    _ = _ := by rw [ha,hb,hc]; simp [ip,cross,Fin.sum_univ_three]; ring

private theorem area : areaClaim := by
  intro s a b c hs ha hb hc
  have eq := plane s _ _ _ hs (ray_height s a hs ha) (ray_height s b hs hb) (ray_height s c hs hc)
  have tr (u v w : V 3) (x y z : ℝ) :
      ip (x • u) (cross (y • v) (z • w)) = x*y*z*ip u (cross v w) := by
    simp [ip,cross,Fin.sum_univ_three]; ring
  rw [form s a, form s b, form s c, tr] at eq
  have hab := congrArg abs eq
  simp only [abs_mul,abs_div,abs_of_pos ha,abs_of_pos hb,abs_of_pos hc] at hab
  norm_num at hab
  unfold triangleArea
  rw [form s a,form s b,form s c]
  field_simp [ha.ne',hb.ne',hc.ne'] at hab ⊢
  linarith

private theorem cap : capClaim := by
  refine ⟨?_,?_,?_⟩
  · intro n s c v h
    have eq : depth s (c+v) = depth s c := by simp [depth,ip_add,h]
    ext i
    simp [ray,eq]; ring
  · intro n s p hs hp hd
    have shape : tangent s p = (2/depth s p) • (p-(ip s p) • s) := by
      ext i
      simp only [tangent,ray,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
      unfold depth at *
      field_simp [hd.ne']
      ring
    simp only [shape,ip_left,ip_scale,ip_sub,ip_diff,hs,hp,ip_sym p s]
    unfold depth at *
    field_simp [hd.ne']
    ring
  · intro d r u c dist hd hr hdist hpos heq hbound
    have h : dist ≤ u/r+c := by
      have : dist-c ≤ u/r := (le_div_iff₀ hr).mpr (by linarith [mul_comm r (dist-c)])
      linarith
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg hd.le (sq_le_sq' (by linarith) h |> sub_nonneg.mpr)]

end StereoProof

theorem OMA.solution : type_of% @OMA.S_mo_258067.main :=
  ⟨StereoProof.hull,StereoProof.detclaim,StereoProof.area,StereoProof.cap⟩
