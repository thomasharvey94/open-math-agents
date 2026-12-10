import OMAStatements.S_mo_314057

namespace OpticalFlow
open OMA.S_mo_314057

private lemma move_sample (xs : List Sample) (a : Sums) (s : Sample) :
    xs.foldl addSample (addSample a s) = addSample (xs.foldl addSample a) s := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rw [show addSample (addSample a s) b = addSample (addSample a b) s by
      cases a; simp only [addSample,Sums.mk.injEq]; exact ⟨by ring,by ring,by ring,by ring,by ring⟩]
    exact ih _

private lemma moments_cons (s : Sample) (xs : List Sample) :
    moments (s::xs) = addSample (moments xs) s := move_sample xs _ _

private noncomputable def quad (a : Sums) (h k : ℝ) : ℝ :=
  a.xx*h^2+2*a.xy*h*k+a.yy*k^2

private lemma quad_step (a : Sums) (s : Sample) (h k : ℝ) :
    quad (addSample a s) h k = quad a h k + (s.gx*h+s.gy*k)^2 := by
  unfold quad addSample
  ring

private lemma quad_pos (xs : List Sample) (h k : ℝ) : 0 ≤ quad (moments xs) h k := by
  induction xs with
  | nil => simp [quad,moments,zeroSums]
  | cons s xs ih => rw [moments_cons,quad_step]; positivity

private lemma null_rows (xs : List Sample) (h k : ℝ) (hz : quad (moments xs) h k = 0) :
    let a := moments xs
    a.xx*h+a.xy*k = 0 ∧ a.xy*h+a.yy*k = 0 ∧ a.xt*h+a.yt*k = 0 := by
  induction xs with
  | nil => simp [moments,zeroSums]
  | cons s xs ih =>
    rw [moments_cons,quad_step] at hz
    have hn := quad_pos xs h k
    have hrow : s.gx*h+s.gy*k = 0 := by nlinarith [sq_nonneg (s.gx*h+s.gy*k)]
    have htail : quad (moments xs) h k = 0 := by simpa [hrow] using hz
    obtain ⟨h1,h2,h3⟩ := ih htail
    simp only [moments_cons,addSample]
    exact ⟨by linear_combination h1 + s.gx*hrow, by linear_combination h2 + s.gy*hrow,
      by linear_combination h3 + s.rhs*hrow⟩

private lemma normal (xs : List Sample) :
    let a := moments xs
    let v := motion a
    a.xx*v.1 + a.xy*v.2 = a.xt ∧ a.xy*v.1 + a.yy*v.2 = a.yt := by
  let a := moments xs
  change a.xx*(motion a).1 + a.xy*(motion a).2 = a.xt ∧
    a.xy*(motion a).1 + a.yy*(motion a).2 = a.yt
  by_cases hd : det a ≠ 0
  · simp only [motion,if_pos hd]
    constructor <;> field_simp [hd] <;> unfold det <;> ring
  simp only [motion,if_neg hd]
  by_cases ha : a.xx ≠ 0
  · have hnull : quad a (-a.xy) a.xx = 0 := by
      have he : quad a (-a.xy) a.xx = a.xx * det a := by unfold quad det; ring
      simp [he,not_ne_iff.mp hd]
    have hz := (null_rows xs (-a.xy) a.xx hnull).2.2
    change a.xt*(-a.xy)+a.yt*a.xx = 0 at hz
    simp only [if_pos ha,mul_zero,add_zero]
    constructor <;> field_simp [ha] <;> linarith
  have hxx := not_ne_iff.mp ha
  obtain ⟨_,hb,hdx⟩ := null_rows xs 1 0 (by change quad a 1 0 = 0; simp [quad,hxx])
  change a.xy * 1 + a.yy * 0 = 0 at hb
  change a.xt * 1 + a.yt * 0 = 0 at hdx
  simp only [mul_one,mul_zero,add_zero] at hb hdx
  simp only [hxx,hb,hdx,zero_mul,zero_add,add_zero,true_and]
  by_cases hc : a.yy ≠ 0
  · simp [hc]
    field_simp
  · have hyy := not_ne_iff.mp hc
    have hz := (null_rows xs 0 1 (by change quad a 0 1 = 0; simp [quad,hyy])).2.2
    change a.xt * 0 + a.yt * 1 = 0 at hz
    simpa [hc,hyy] using hz.symm

private lemma loss_delta (rows : List Sample) (u v : ℝ × ℝ) :
    let a := moments rows
    let h := u.1-v.1
    let k := u.2-v.2
    loss rows u - loss rows v = quad a h k +
      2*((a.xx*v.1+a.xy*v.2-a.xt)*h + (a.xy*v.1+a.yy*v.2-a.yt)*k) := by
  induction rows with
  | nil => simp [loss,quad,moments,zeroSums]
  | cons s xs ih =>
    simp only [moments_cons,quad,addSample,loss,List.map_cons,List.sum_cons] at *
    linear_combination ih

private lemma determinant_nonneg (rows : List Sample) : 0 ≤ det (moments rows) := by
  let a := moments rows
  have hxx : 0 ≤ a.xx := by simpa [quad,a] using quad_pos rows 1 0
  by_cases hh : a.xx = 0
  · have hb := (null_rows rows 1 0 (by change quad a 1 0 = 0; simp [quad,hh])).2.1
    change a.xy*1+a.yy*0 = 0 at hb
    simp only [mul_zero,mul_one,add_zero] at hb
    change 0 ≤ det a
    simp [det,hh,hb]
  · have h := quad_pos rows (-a.xy) a.xx
    change 0 ≤ quad a (-a.xy) a.xx at h
    rw [show quad a (-a.xy) a.xx = a.xx * det a by unfold quad det; ring] at h
    exact nonneg_of_mul_nonneg_right h (lt_of_le_of_ne hxx (Ne.symm hh))

theorem solve (rows : List Sample) :
    let a := moments rows
    let v := motion a
    (∀ u, loss rows v ≤ loss rows u) ∧
    ((∀ u, loss rows u = loss rows v → u = v) ↔ 0 < det a) ∧
    ∀ u : ℝ × ℝ, det a * ((u.1-v.1)^2 + (u.2-v.2)^2) ≤
      (a.xx+a.yy) * (loss rows u - loss rows v) := by
  let a := moments rows
  let v := motion a
  obtain ⟨h1,h2⟩ := normal rows
  change a.xx*v.1+a.xy*v.2 = a.xt at h1
  change a.xy*v.1+a.yy*v.2 = a.yt at h2
  have delta (u : ℝ × ℝ) : loss rows u - loss rows v = quad a (u.1-v.1) (u.2-v.2) := by
    have h := loss_delta rows u v
    change _ = quad a _ _ + 2*((a.xx*v.1+a.xy*v.2-a.xt)*_ + (a.xy*v.1+a.yy*v.2-a.yt)*_) at h
    simpa [h1,h2] using h
  have stable (u : ℝ × ℝ) : det a * ((u.1-v.1)^2+(u.2-v.2)^2) ≤
      (a.xx+a.yy)*(loss rows u-loss rows v) := by
    rw [delta]
    unfold det quad
    nlinarith only [sq_nonneg (a.xx*(u.1-v.1)+a.xy*(u.2-v.2)),
      sq_nonneg (a.xy*(u.1-v.1)+a.yy*(u.2-v.2))]
  refine ⟨fun u => sub_nonneg.mp ((delta u).symm ▸ quad_pos rows _ _), ⟨?_,?_⟩,stable⟩
  · intro unique
    by_contra! hd
    have hd0 : det a = 0 := le_antisymm hd (determinant_nonneg rows)
    by_cases ha : a.xx = 0
    · let u : ℝ × ℝ := (v.1+1,v.2)
      have he := delta u
      have eq : loss rows u = loss rows v := by simpa [u,quad,ha,sub_eq_zero] using he
      have h := congrArg Prod.fst (unique u eq)
      change v.1 + 1 = v.1 at h
      linarith
    · let u : ℝ × ℝ := (v.1-a.xy,v.2+a.xx)
      have he := delta u
      have eq : loss rows u = loss rows v := by
        have hn : quad a (-a.xy) a.xx = a.xx * det a := by unfold quad det; ring
        simpa [u,hn,hd0,sub_eq_zero] using he
      have h := congrArg Prod.snd (unique u eq)
      change v.2 + a.xx = v.2 at h
      exact ha (by linarith)
  · intro hd u hu
    have h := stable u
    rw [hu,sub_self,mul_zero] at h
    have hn := nonpos_of_mul_nonpos_right h hd
    apply Prod.ext <;> nlinarith [sq_nonneg (u.1-v.1),sq_nonneg (u.2-v.2)]

end OpticalFlow

theorem OMA.solution : type_of% @OMA.S_mo_314057.main := OpticalFlow.solve
