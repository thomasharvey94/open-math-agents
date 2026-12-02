import Mathlib

/-!
# An elementary contraction comparison for Rademacher multipliers
For a finite class, conditioning on Gaussian magnitudes reduces the usual
Gaussian width comparison to the deterministic cube theorem below.
-/
namespace EmpiricalMultiplier
open Finset Set
noncomputable section
abbrev V (n : ℕ) := Fin n → ℝ
def sg (b : Bool) : ℝ := if b then 1 else -1
def gauge {n} {ι : Type*} (T : Finset ι) (h : T.Nonempty) (x : ι → V n) (z : V n) :=
  T.sup' h fun i => |∑ k, z k*x i k|
def rad {n} {ι : Type*} (T : Finset ι) (h : T.Nonempty) (x : ι → V n) (v : V n) :=
  (∑ e : Fin n → Bool, gauge T h x (fun k => sg (e k)*v k))/(2^n)

private theorem convex_rad {n} {ι : Type*} (T : Finset ι) (h : T.Nonempty) (x : ι → V n) :
    ConvexOn ℝ Set.univ (rad T h x) := by
  refine ⟨convex_univ,?_⟩
  intro u _ v _ a b ha hb _
  change rad T h x (a • u + b • v) ≤ a*rad T h x u + b*rad T h x v
  unfold rad
  have e (s : Fin n → Bool) :
      gauge T h x (fun k => sg (s k)*(a • u+b • v) k) ≤
        a*gauge T h x (fun k => sg (s k)*u k)+b*gauge T h x (fun k => sg (s k)*v k) := by
    apply Finset.sup'_le
    intro i hi
    have eq : (∑ k, sg (s k)*(a • u+b • v) k*x i k) =
        a*(∑ k,sg (s k)*u k*x i k)+b*(∑ k,sg (s k)*v k*x i k) := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _; simp; ring
    rw [eq]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
      gcongr <;> apply Finset.le_sup' _ hi)
  have z := Finset.sum_le_sum (s:=univ) (fun s _ => e s)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at z
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right z (by positivity)

private theorem sign_vertex {n} {ι : Type*} (T : Finset ι) (h : T.Nonempty)
    (x : ι → V n) (v : V n) (hv : ∀ i, v i=(-1) ∨ v i=1) :
    rad T h x v = rad T h x (fun _ => 1) := by
  classical
  let fl (e : Fin n → Bool) (i : Fin n) := if v i=1 then e i else !(e i)
  have inv : Function.Involutive fl := by
    intro e; funext i; by_cases h : v i=1 <;> simp [fl,h]
  let p := inv.toPerm fl
  have sge (e : Fin n → Bool) (i : Fin n) : sg (e i)*v i = sg ((p e) i) := by
    change sg (e i)*v i=sg (fl e i)
    rcases hv i with q|q <;> cases z : e i <;> norm_num [fl,sg,q,z]
  simp only [rad,sge,mul_one]
  rw [Equiv.sum_comp p (fun e : Fin n → Bool => gauge T h x (fun k => sg (e k)))]

private theorem scalar {n} {ι : Type*} (T : Finset ι) (h : T.Nonempty) (x : ι → V n)
    (a : ℝ) (ha : 0≤a) (v : V n) : rad T h x (a • v)=a*rad T h x v := by
  have e (s : Fin n → Bool) : gauge T h x (fun k => sg (s k)*(a • v) k) =
      a*gauge T h x (fun k => sg (s k)*v k) := by
    have eq (i : ι) : |∑ k, sg (s k)*(a • v) k*x i k| = a*|∑ k,sg (s k)*v k*x i k| := by
      rw [← abs_of_nonneg ha,← abs_mul,Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl
      intro k _; simp [abs_of_nonneg ha]; ring
    unfold gauge
    simp_rw [eq]
    obtain ⟨i,hi,top⟩ := Finset.exists_mem_eq_sup' h (fun i => |∑ k,sg (s k)*v k*x i k|)
    apply le_antisymm
    · apply Finset.sup'_le; intro j hj
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun i => |∑ k,sg (s k)*v k*x i k|) hj) ha
    · rw [top]
      exact Finset.le_sup' (fun i => a*|∑ k,sg (s k)*v k*x i k|) hi
  simp only [rad,e,← Finset.mul_sum,mul_div_assoc]

theorem contraction {n} {ι : Type*} (T : Finset ι) (h : T.Nonempty) (x : ι → V n)
    (a : ℝ) (ha : 0≤a) (v : V n) (hv : ∀ i, |v i|≤a) :
    rad T h x v ≤ a*rad T h x (fun _ => 1) := by
  by_cases az : a=0
  · subst a
    have vz : v=0 := by funext i; exact abs_nonpos_iff.mp (hv i)
    rw [vz,← zero_smul ℝ (fun _ : Fin n => (1:ℝ)),scalar _ _ _ _ le_rfl]
  have ap := lt_of_le_of_ne ha (Ne.symm az)
  let w : V n := fun i => v i/a
  let verts : Set (V n) := Set.univ.pi (fun _ => {(-1:ℝ),1})
  have mem : w∈convexHull ℝ verts := by
    rw [show verts=Set.univ.pi (fun _ : Fin n => {(-1:ℝ),1}) from rfl,convexHull_pi]
    intro i _
    rw [convexHull_pair,segment_eq_Icc (by norm_num : (-1:ℝ)≤1)]
    obtain ⟨lo,hi⟩ := abs_le.mp (hv i)
    exact ⟨(le_div_iff₀ ap).mpr (by linarith),(div_le_iff₀ ap).mpr (by linarith)⟩
  have sub : verts ⊆ {u | rad T h x u ≤ rad T h x (fun _ => 1)} := by
    intro u hu
    exact (sign_vertex T h x u (fun i => by simpa using hu i (Set.mem_univ i))).le
  have cv : Convex ℝ {u | rad T h x u ≤ rad T h x (fun _ => 1)} := by
    simpa using (convex_rad T h x).convex_le (r:=rad T h x (fun _ => 1))
  have wle := convexHull_min sub cv mem
  have hreconstruct : v=a • w := by funext i; change v i=a*(v i/a); field_simp
  rw [hreconstruct,scalar _ _ _ _ ha]
  exact mul_le_mul_of_nonneg_left wle ha
end
end EmpiricalMultiplier

#print axioms EmpiricalMultiplier.contraction
