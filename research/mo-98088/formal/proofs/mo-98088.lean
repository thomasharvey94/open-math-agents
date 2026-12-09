import OMAStatements.S_mo_98088
import Mathlib.Tactic.Linarith

namespace RoadCertificate

open OMA.S_mo_98088
open scoped InnerProductSpace

variable {n s d : ℕ} (W : ℝ) (w : Fin n → ℝ) (p : Fin n → Point d)

private theorem edge_lower (a b z : Point d) (c : ℝ) (h : ‖z‖ ≤ c) :
    ⟪b, z⟫_ℝ - ⟪a, z⟫_ℝ ≤ c * dist a b := by
  rw [← inner_sub_left]
  calc
    ⟪b - a, z⟫_ℝ ≤ ‖b - a‖ * ‖z‖ := real_inner_le_norm _ _
    _ ≤ ‖b - a‖ * c := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = c * dist a b := by rw [mul_comm, ← dist_eq_norm, dist_comm]

theorem dual (z : Fin n → Point d) (y : Fin s → Point d)
    (T : Tree n s) (h : feasible W w z T) (a : Point d) :
    total (fun i => ⟪p i, z i⟫_ℝ) T - ⟪a, total z T⟫_ℝ ≤ cost W w p y T a := by
  induction T generalizing a with
  | tip i => exact edge_lower a (p i) (z i) _ h
  | fork j l r hl hr =>
    obtain ⟨he, h₁, h₂⟩ := h
    have hedge := edge_lower a (y j) (total z (.fork j l r)) _ he
    simp only [total, inner_add_right] at hedge ⊢
    simp only [cost]
    linarith [hl h₁ (y j), hr h₂ (y j)]

private noncomputable def project {a b : ℝ} (hab : a ≤ b) (v : Point d) : Point d :=
  WithLp.toLp 2 (fun i => (Set.projIcc a b hab (v i) : ℝ))

private theorem project_mem {a b : ℝ} (hab : a ≤ b) (v : Point d) :
    inBox a b (project hab v) := fun i => (Set.projIcc a b hab (v i)).property

private theorem project_fixed {a b : ℝ} (hab : a ≤ b) {v : Point d} (hv : inBox a b v) :
    project hab v = v := by
  ext i
  change max a (min b (v i)) = v i
  rw [min_eq_right (hv i).2, max_eq_right (hv i).1]

private theorem project_dist {a b : ℝ} (hab : a ≤ b) (u v : Point d) :
    dist (project hab u) (project hab v) ≤ dist u v := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq u v]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  have hi := (LipschitzWith.projIcc hab).dist_le_mul (u i) (v i)
  simp only [NNReal.coe_one, one_mul, Subtype.dist_eq] at hi
  exact pow_le_pow_left₀ dist_nonneg hi 2

private theorem moved_edge {a b : ℝ} (hab : a ≤ b) {δ : ℝ} (u v u' v' : Point d)
    (hu : dist u' (project hab u) ≤ δ) (hv : dist v' (project hab v) ≤ δ) :
    dist u' v' ≤ dist u v + 2 * δ := by
  have h := dist_triangle4 u' (project hab u) (project hab v) v'
  rw [dist_comm (project hab v) v'] at h
  linarith [project_dist hab u v]

private theorem rounded (u y : Fin s → Point d) (T : Tree n s)
    {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 ≤ δ) (hp : ∀ i, inBox a b (p i))
    (hy : ∀ j, dist (y j) (project hab (u j)) ≤ δ)
    (v v' : Point d) (hv : dist v' (project hab v) ≤ δ) :
    cost W w p y T v' ≤ cost W w p u T v + 2 * δ * priceSum W w T := by
  induction T generalizing v v' with
  | tip i =>
    have hpi : dist (p i) (project hab (p i)) ≤ δ := by
      rw [project_fixed hab (hp i), dist_self]; exact hδ
    have he := moved_edge hab v (p i) v' (p i) hv hpi
    have hm := mul_le_mul_of_nonneg_left he
      (Real.sqrt_nonneg (total w (.tip i : Tree n s) * (W - total w (.tip i : Tree n s))))
    change price W w (.tip i : Tree n s) * _ ≤ price W w (.tip i : Tree n s) * _ at hm
    simp only [cost, priceSum]; linarith
  | fork j l r hl hr =>
    have he := moved_edge hab v (u j) v' (y j) hv (hy j)
    have hn : 0 ≤ price W w (.fork j l r) := Real.sqrt_nonneg _
    have hm := mul_le_mul_of_nonneg_left he hn
    simp only [cost, priceSum]
    linarith [hl (u j) (y j) (hy j), hr (u j) (y j) (hy j)]

theorem finite_family (root : Point d) (family : Finset (Tree n s)) (hf : family.Nonempty)
    (a b δ : ℝ) (hab : a ≤ b) (hδ : 0 ≤ δ) (hroot : inBox a b root)
    (hp : ∀ i, inBox a b (p i)) (grid : Finset (Point d))
    (hnet : ∀ v, inBox a b v → ∃ g ∈ grid, dist g v ≤ δ) :
    ∃ T ∈ family, ∃ y : Fin s → Point d, (∀ j, y j ∈ grid) ∧
      ∀ U ∈ family, ∀ u : Fin s → Point d,
        cost W w p y T root ≤ cost W w p u U root + 2 * δ * priceSum W w U := by
  classical
  obtain ⟨g₀, hg₀, _⟩ := hnet root hroot
  let : Nonempty (↥grid) := ⟨⟨g₀, hg₀⟩⟩
  let options := family ×ˢ (Finset.univ : Finset (Fin s → ↥grid))
  have ho : options.Nonempty := hf.product Finset.univ_nonempty
  let score (q : Tree n s × (Fin s → ↥grid)) := cost W w p (fun j => (q.2 j).val) q.1 root
  obtain ⟨⟨T, y⟩, hq, hmin⟩ := options.exists_min_image score ho
  refine ⟨T, (Finset.mem_product.mp hq).1, (fun j => (y j).val), fun j => (y j).property, ?_⟩
  intro U hU u
  choose g hg hd using fun j => hnet (RoadCertificate.project hab (u j))
    (RoadCertificate.project_mem hab (u j))
  let v (j : Fin s) : ↥grid := ⟨g j, hg j⟩
  have hopt : (U, v) ∈ options := Finset.mem_product.mpr ⟨hU, Finset.mem_univ _⟩
  have hdist : dist root (RoadCertificate.project hab root) ≤ δ := by
    rw [RoadCertificate.project_fixed hab hroot, dist_self]; exact hδ
  exact (hmin (U, v) hopt).trans
    (RoadCertificate.rounded W w p u g U hab hδ hp hd root root hdist)

private def height : Tree n s → ℕ
  | .tip _ => 0
  | .fork _ l r => max (height l) (height r) + 1

private theorem height_lt_length (T : Tree n s) : height T < (labels T).length := by
  induction T with
  | tip i => simp [height, labels]
  | fork j l r hl hr =>
    simp [height, labels]
    omega

private theorem enumerated (T : Tree n s) (h : ℕ) (hh : height T ≤ h) : T ∈ trees n s h := by
  induction T generalizing h with
  | tip i => cases h <;> simp [trees]
  | fork j l r hl hr =>
    cases h with
    | zero => simp [height] at hh
    | succ h =>
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨(j, l, r), Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      simp only [height] at hh
      exact Finset.mem_product.mpr ⟨hl h (by omega), hr h (by omega)⟩

theorem full_iff (T : Tree n s) : T ∈ fullTrees n s ↔ full T := by
  classical
  simp only [fullTrees, Finset.mem_filter, and_iff_right_iff_imp]
  intro ht
  have hlen : (labels T).length = n := by simpa using ht.length_eq
  exact enumerated T n (by have := height_lt_length T; omega)

theorem finite_net (a b δ : ℝ) (hδ : 0 < δ) :
    ∃ grid : Finset (Point d), ∀ v, inBox a b v → ∃ g ∈ grid, dist g v ≤ δ := by
  classical
  let B : Set (Fin d → ℝ) := {x | ∀ i, x i ∈ Set.Icc a b}
  have hcompact : IsCompact B := isCompact_pi_infinite (fun _ : Fin d => isCompact_Icc)
  let f : (Fin d → ℝ) → Point d := WithLp.toLp 2
  have hc : IsCompact (f '' B) := hcompact.image (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ))
  obtain ⟨g, _, hg, hcover⟩ := Metric.finite_approx_of_totallyBounded hc.totallyBounded δ hδ
  refine ⟨hg.toFinset, ?_⟩
  intro v hv
  have hv' : v ∈ f '' B := ⟨WithLp.ofLp v, hv, rfl⟩
  have h := hcover hv'
  simp only [Set.mem_iUnion, Metric.mem_ball] at h
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨y, hg.mem_toFinset.mpr hy, (dist_comm y v) ▸ hd.le⟩

private theorem price_le (hW : 0 ≤ W) (T : Tree n s) : price W w T ≤ W / 2 := by
  apply (Real.sqrt_le_left (by linarith : 0 ≤ W / 2)).mpr
  nlinarith [sq_nonneg (total w T - W / 2)]

theorem budget_bound (hW : 0 ≤ W) (T : Tree n s) :
    priceSum W w T ≤ (2 * ((labels T).length : ℝ) - 1) * W / 2 := by
  induction T with
  | tip i =>
    simp only [priceSum, labels, List.length_singleton, Nat.cast_one]
    linarith [price_le W w hW (.tip i : Tree n s)]
  | fork j l r hl hr =>
    simp only [priceSum, labels, List.length_append, Nat.cast_add]
    linarith [price_le W w hW (.fork j l r)]

theorem bounded_layout (T : Tree n s) (root : Point d) (u : Fin s → Point d)
    {a b : ℝ} (hab : a ≤ b) (hroot : inBox a b root) (hp : ∀ i, inBox a b (p i)) :
    ∃ y : Fin s → Point d, (∀ j, inBox a b (y j)) ∧
      cost W w p y T root ≤ cost W w p u T root := by
  refine ⟨fun j => project hab (u j), fun j => project_mem hab (u j), ?_⟩
  have hr : dist root (project hab root) ≤ 0 := by rw [project_fixed hab hroot, dist_self]
  simpa using rounded W w p u (fun j => project hab (u j)) T hab (le_refl 0) hp
    (fun j => (dist_self _).le) root root hr

end RoadCertificate

open OMA.S_mo_98088

theorem OMA.solution : type_of% @OMA.S_mo_98088.main := by
  classical
  intro n s d rootWeight w p root
  dsimp only
  let W := rootWeight + ∑ i, w i
  refine ⟨fun T z hz y => RoadCertificate.dual W w p z y T hz root,
    RoadCertificate.finite_family W w p root, RoadCertificate.full_iff, ?_⟩
  intro hW ⟨U₀, hU₀⟩ a b δ hab hδ hroot hp
  obtain ⟨grid, hnet⟩ := RoadCertificate.finite_net (d := d) a b δ hδ
  have hne : (fullTrees n s).Nonempty := ⟨U₀, (RoadCertificate.full_iff _).mpr hU₀⟩
  obtain ⟨T, hT, y, hy, hbest⟩ := RoadCertificate.finite_family W w p root
    (fullTrees n s) hne a b δ hab hδ.le hroot hp grid hnet
  refine ⟨grid, T, hT, hnet, y, hy, ?_⟩
  intro U hU u
  have hn : (labels U).length = n := by simpa using hU.length_eq
  have bound := RoadCertificate.budget_bound W w hW U
  rw [hn] at bound
  have scaled := mul_le_mul_of_nonneg_left bound (by linarith : 0 ≤ 2 * δ)
  linarith [hbest U ((RoadCertificate.full_iff _).mpr hU) u]
