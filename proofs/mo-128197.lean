import OMAStatements.S_mo_128197

/-! Proof for A.T., https://mathoverflow.net/questions/128197 (CC BY-SA 3.0). Credit: @thomasharvey94. -/
open Set Finset OMA.S_mo_128197
noncomputable section
namespace DiskProof


theorem coordinate_bounds {l u x z : ℝ} (hx : l ≤ x) (hy : x ≤ u) :
    near l u z ≤ |x-z| ∧ |x-z| ≤ far l u z := by
  constructor
  · exact max_le (abs_nonneg _) (max_le (by linarith [le_abs_self (x-z)]) (by linarith [neg_le_abs (x-z)]))
  · apply abs_le.mpr
    have hL := le_max_left |l-z| |u-z|
    have hR := le_max_right |l-z| |u-z|
    unfold far
    constructor <;> linarith [neg_le_abs (l-z),le_abs_self (u-z)]

theorem box_bounds (b : Box) {p : Point} (hp : p ∈ b.area) (q : Point) :
    nearSq b q ≤ sqDist p q ∧ sqDist p q ≤ farSq b q := by
  obtain ⟨x₁, x₂⟩ := coordinate_bounds (z:=q.1) hp.1.1 hp.2.1
  obtain ⟨y₁, y₂⟩ := coordinate_bounds (z:=q.2) hp.1.2 hp.2.2
  have n₁ : 0 ≤ near b.lo.1 b.hi.1 q.1 := le_max_left _ _
  have n₂ : 0 ≤ near b.lo.2 b.hi.2 q.2 := le_max_left _ _
  have h := add_le_add (pow_le_pow_left₀ n₁ x₁ 2) (pow_le_pow_left₀ n₂ y₁ 2)
  have k := add_le_add (pow_le_pow_left₀ (abs_nonneg _) x₂ 2) (pow_le_pow_left₀ (abs_nonneg _) y₂ 2)
  simpa only [sqDist,nearSq,farSq,sq_abs] using And.intro h k

private theorem region_mem {n} (B : Fin n → Box) (ok : Fin n → Prop) (q : Point) :
    q ∈ region B ok ↔ ∃ i, ok i ∧ q ∈ (B i).area := by simp [region]

private theorem inner_reachable {n} (B : Fin n → Box) (r : ℝ) (locked : Finset Point) (p : Point)
    (hp : p ∈ free r locked) (hdom : ∀ i, (B i).area ⊆ room r) :
    innerRegion B r locked p ⊆ pathComponentIn (free r locked) p := by
  have safe (i) (hi : inside r locked (B i)) : (B i).area ⊆ free r locked := by
    intro q hq
    exact ⟨hdom i hq,fun z hz => (hi z hz).trans (box_bounds _ hq z).1⟩
  have conn (i) : IsPathConnected (B i).area := (convex_Icc _ _).isPathConnected ⟨_,left_mem_Icc.mpr (B i).ordered⟩
  intro q hq
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact mem_pathComponentIn_self hp
  obtain ⟨i,hi,hqi⟩ := (region_mem _ _ _).mp hq
  clear hq
  induction hi generalizing q with
  | start i ok pm => exact ((conn i).joinedIn _ pm _ hqi).mono (safe i ok)
  | @step i j prev ok meet ih =>
    obtain ⟨w,wi,wj⟩ := meet
    exact (ih (Set.mem_insert_of_mem _ ((region_mem _ _ _).mpr ⟨i,prev,wi⟩)) wi).trans (((conn j).joinedIn _ wj _ hqi).mono (safe j ok))

private theorem outer_reachable {n} (B : Fin n → Box) (r : ℝ) (locked : Finset Point) (p : Point)
    (hp : p ∈ free r locked) (hc : ∀ q ∈ room r, ∃ i, q ∈ (B i).area) :
    pathComponentIn (free r locked) p ⊆ outerRegion B r locked p := by
  classical
  let ok := fun i => possible r locked (B i)
  let seen := Visits B ok p
  let A := region B seen
  let D := region B (fun i => ok i ∧ ¬ seen i)
  let K := pathComponentIn (free r locked) p
  have closed (t : Fin n → Prop) : IsClosed (region B t) := (Set.toFinite _).isClosed_biUnion (fun i _ => isClosed_Icc)
  have which {q} (hq : q ∈ free r locked) : ∃ i, ok i ∧ q ∈ (B i).area := by
    obtain ⟨i,hi⟩ := hc q hq.1
    exact ⟨i,fun z hz => (hq.2 z hz).trans (box_bounds _ hi z).2,hi⟩
  obtain ⟨i,okp,pi⟩ := which hp
  have ps : p ∈ A := (region_mem _ _ _).mpr ⟨i,Visits.start i okp pi,pi⟩
  have cov : K ⊆ A ∪ D := by
    intro q hq
    obtain ⟨j,hj,mj⟩ := which (pathComponentIn_subset hq)
    by_cases hv : seen j
    · exact Or.inl ((region_mem _ _ _).mpr ⟨j,hv,mj⟩)
    · exact Or.inr ((region_mem _ _ _).mpr ⟨j,⟨hj,hv⟩,mj⟩)
  intro q hq
  change q ∈ A
  by_contra hnot
  have hD := (cov hq).resolve_left hnot
  have hk := (isPathConnected_pathComponentIn hp).isConnected.isPreconnected
  obtain ⟨w,_,wA,wD⟩ := isPreconnected_closed_iff.mp hk A D (closed _) (closed _) cov
    ⟨p,mem_pathComponentIn_self hp,ps⟩ ⟨q,hq,hD⟩
  obtain ⟨i,hi,wi⟩ := (region_mem _ _ _).mp wA
  obtain ⟨j,⟨oj,hj⟩,wj⟩ := (region_mem _ _ _).mp wD
  exact hj (Visits.step hi oj ⟨w,wi,wj⟩)

theorem enclose {n} (B : Fin n → Box) (r : ℝ) (locked : Finset Point) (p : Point)
    (hp : p ∈ free r locked) (hdom : ∀ i, (B i).area ⊆ room r)
    (hc : ∀ q ∈ room r, ∃ i, q ∈ (B i).area) (l u : ℝ)
    (hlo : ∃ q ∈ innerRegion B r locked p, l ≤ Real.sqrt (sqDist p q))
    (hhi : ∀ q ∈ outerRegion B r locked p, Real.sqrt (sqDist p q) ≤ u) :
    l ≤ travel r locked p ∧ travel r locked p ≤ u := by
  obtain ⟨w,hw,hl⟩ := hlo
  have bound : ∀ q ∈ pathComponentIn (free r locked) p, Real.sqrt (sqDist p q) ≤ u :=
    fun q hq => hhi q (outer_reachable B r locked p hp hc hq)
  have bdd : BddAbove ((fun q => Real.sqrt (sqDist p q)) '' pathComponentIn (free r locked) p) :=
    ⟨u,fun _ ⟨q,hq,he⟩ => he ▸ bound q hq⟩
  exact ⟨hl.trans (le_csSup bdd ⟨w,inner_reachable B r locked p hp hdom hw,rfl⟩),
    csSup_le ⟨_,p,mem_pathComponentIn_self hp,rfl⟩ (fun _ ⟨q,hq,he⟩ => he ▸ bound q hq)⟩

theorem mean_enclose {N} (r : ℝ) (c : Fin N → Point) (lo hi : Fin N → ℝ)
    (h : ∀ i, lo i ≤ travel r (others c i) (c i) ∧ travel r (others c i) (c i) ≤ hi i) :
    (N:ℝ)⁻¹ * ∑ i, lo i ≤ meanTravel r c ∧ meanTravel r c ≤ (N:ℝ)⁻¹ * ∑ i, hi i := by
  have hn : 0 ≤ (N:ℝ)⁻¹ := by positivity
  exact ⟨mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => (h i).1)) hn,
    mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => (h i).2)) hn⟩

private def endpoint (l u z : ℝ) := if |l-z| ≤ |u-z| then u else l
private theorem endpoint_spec {l u z : ℝ} (h : l ≤ u) :
    endpoint l u z ∈ Set.Icc l u ∧ (z-endpoint l u z)^2 = (far l u z)^2 := by
  by_cases e : |l-z| ≤ |u-z|
  · simp [endpoint,e,far,h,sq_abs]
    ring
  · simp [endpoint,e,far,max_eq_left (le_of_not_ge e),h,sq_abs]
    ring

theorem finite_bounds {n} (B : Fin n → Box) (r : ℝ) (locked : Finset Point) (p : Point)
    (hp : p ∈ free r locked) (hdom : ∀ i, (B i).area ⊆ room r)
    (hc : ∀ q ∈ room r, ∃ i, q ∈ (B i).area) (l u : ℝ)
    (hlo : l ≤ 0 ∨ ∃ i, Visits B (fun j => inside r locked (B j)) p i ∧ l ≤ Real.sqrt (farSq (B i) p))
    (hhi : ∀ i, Visits B (fun j => possible r locked (B j)) p i → Real.sqrt (farSq (B i) p) ≤ u) :
    l ≤ travel r locked p ∧ travel r locked p ≤ u := by
  apply enclose B r locked p hp hdom hc l u
  · rcases hlo with h | ⟨i,hi,hn⟩
    · exact ⟨p, Set.mem_insert _ _, h.trans (Real.sqrt_nonneg _)⟩
    · let b := B i
      have hx := endpoint_spec (z:=p.1) b.ordered.1
      have hy := endpoint_spec (z:=p.2) b.ordered.2
      let q : Point := (endpoint b.lo.1 b.hi.1 p.1, endpoint b.lo.2 b.hi.2 p.2)
      have mem : q ∈ b.area := ⟨⟨hx.1.1,hy.1.1⟩,hx.1.2,hy.1.2⟩
      have val : sqDist p q = farSq (B i) p := by exact congrArg₂ (·+·) hx.2 hy.2
      exact ⟨q,Set.mem_insert_of_mem _ ((region_mem _ _ _).mpr ⟨i,hi,mem⟩),val ▸ hn⟩
  · intro q hq
    obtain ⟨i,hi,mq⟩ := (region_mem _ _ _).mp hq
    have h := (box_bounds _ mq p).2
    have s : sqDist p q = sqDist q p := by unfold sqDist; ring
    exact (Real.sqrt_le_sqrt (s ▸ h)).trans (hhi i hi)


end DiskProof

open DiskProof in
theorem OMA.solution : type_of% @OMA.S_mo_128197.main := by
  exact ⟨@finite_bounds, @mean_enclose⟩
