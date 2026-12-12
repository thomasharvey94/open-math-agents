import SixMultiWord
import SixSimpleRelabel

namespace OMA.S_arxiv_2407_20217.SixMulti
open SixSimple Finset

def support (G : Network) : Finset (Fin 15) := univ.image (kind ∘ G)

def Loopless (G : Network) : Prop := ∀ i, (G i).1 ≠ (G i).2

theorem mem_support (G : Network) (k : Fin 15) : k ∈ support G ↔ ∃ i, kind (G i) = k := by
  simp [support]

theorem support_le (G : Network) : (support G).card ≤ 11 := by
  simpa [support] using (card_image_le (s:=univ) (f:=kind ∘ G))

theorem simple_of_full {G : Network} (loopless : Loopless G) (full : (support G).card = 11) :
    Simple G := by
  have eq : (univ.image (kind ∘ G)).card = (univ : State).card := by simpa [support] using full
  exact ⟨loopless,fun i j h => (card_image_iff.mp eq) (mem_univ i) (mem_univ j) h⟩

private theorem decode : ∀ p q : Fin 6 × Fin 6,
    p.1 ≠ p.2 → q.1 ≠ q.2 → kind p = kind q → Endpoints p q.1 q.2 := by
  unfold Endpoints
  decide +kernel

private theorem pair : ∀ k : Fin 15, ∃ p : Fin 6 × Fin 6, p.1 ≠ p.2 ∧ kind p = k := by
  decide +kernel

/-- Split off one extra copy of a repeated endpoint pair and wire it to a
previously absent pair. The result has exactly one extra distinct connection. -/
theorem expand {G : Network} (loopless : Loopless G) (few : (support G).card < 11) :
    ∃ (H : Network) (e f : Link), Loopless H ∧ (support H).card = (support G).card + 1 ∧
      e ≠ f ∧ Endpoints (G e) (H f).1 (H f).2 ∧ ∀ i, i ≠ e → G i = H i := by
  have h : ¬ Function.Injective (kind ∘ G) := by
    intro inj
    rw [support,card_image_of_injective _ inj,card_univ,Fintype.card_fin] at few
    omega
  unfold Function.Injective at h
  push Not at h
  obtain ⟨e,f,same,ne⟩ := h
  change kind (G e) = kind (G f) at same
  have gap : ∃ k, k ∉ support G := by
    by_contra! bad
    rw [eq_univ_of_forall bad,card_univ,Fintype.card_fin] at few
    omega
  obtain ⟨k,absent⟩ := gap
  obtain ⟨p,proper,code⟩ := pair k
  let H : Network := fun i => if i=e then p else G i
  have he : H e = p := by simp [H]
  have unchanged (i : Link) (hi : i ≠ e) : G i = H i := (if_neg hi).symm
  have eq : support H = insert k (support G) := by
    ext t
    rw [mem_insert,mem_support,mem_support]
    constructor
    · rintro ⟨i,rfl⟩
      by_cases hi : i=e
      · subst i; exact Or.inl (by rw [he,code])
      · exact Or.inr ⟨i,congrArg kind (unchanged i hi)⟩
    · rintro (rfl|⟨i,rfl⟩)
      · exact ⟨e,by rw [he,code]⟩
      · by_cases hi : i=e
        · subst i; exact ⟨f,by rw [← unchanged f ne.symm,same]⟩
        · exact ⟨i,congrArg kind (unchanged i hi).symm⟩
  refine ⟨H,e,f,?_,by rw [eq,card_insert_of_notMem absent],ne,?_,unchanged⟩
  · intro i
    by_cases hi : i=e
    · subst i; rw [he]; exact proper
    · rw [← unchanged i hi]; exact loopless i
  · rw [← unchanged f ne.symm]
    exact decode _ _ (loopless e) (loopless f) same

theorem step {G H R : Network} {e f : Link}
    (same : Endpoints (G e) (H f).1 (H f).2) (unchanged : ∀ i, i ≠ e → G i = H i)
    (r : MultiGraphRelabel R H) :
    Nonempty (MultiGraphRelabel (duplicate R (r.edge.symm e) (r.edge.symm f)) G) := by
  have ends (i) : Endpoints (H (r.edge i)) (r.vertex (R i).1) (r.vertex (R i).2) :=
    (r.ends i _ _).mp (Or.inl (Prod.eta _).symm)
  refine ⟨MultiGraphRelabel.ofEndpoints r.vertex r.edge ?_⟩
  intro i
  by_cases hi : i = r.edge.symm e
  · subst i
    rw [duplicate,if_pos rfl,Equiv.apply_symm_apply]
    have t := ends (r.edge.symm f)
    rw [Equiv.apply_symm_apply] at t
    rcases same with h|h <;> rcases t with eq|eq <;> simp [h,eq,Endpoints]
  · rw [duplicate,if_neg hi,unchanged (r.edge i) (fun h => hi (r.edge.eq_symm_apply.mpr h))]
    exact ends i

/-- Every loopless eleven-link diagram on ten distinct pairs is a duplicate
operation on one of the nine simple representatives, up to physical labels. -/
theorem classify_ten {G : Network} (loopless : Loopless G) (ten : (support G).card = 10) :
    ∃ (s : Shape) (e f : Link), e ≠ f ∧ Nonempty (MultiGraphRelabel (duplicate (rep s) e f) G) := by
  obtain ⟨H,e,f,hH,size,ne,same,unchanged⟩ := expand loopless (by omega)
  obtain ⟨s,⟨r⟩⟩ := classify H (simple_of_full hH (by omega))
  exact ⟨s,r.edge.symm e,r.edge.symm f,fun h => ne (r.edge.symm.injective h),step same unchanged r⟩

end OMA.S_arxiv_2407_20217.SixMulti
#print axioms OMA.S_arxiv_2407_20217.SixMulti.classify_ten

