import SixMultiFamily
import SixMultiRelabel

namespace OMA.S_arxiv_2407_20217.SixMulti
open SixSimple Finset

structure Cover (q : ℕ) (G R : Network) where
  v : Equiv.Perm (Fin 6)
  f : Link → Link
  small : ∀ i, (f i).val < q
  ends : ∀ i, Endpoints (R (f i)) (v (G i).1) (v (G i).2)

theorem Cover.reached {q : ℕ} {G R : Network} (c : Cover q G R) (sz : (support G).card = q)
    (j : Link) (hj : j.val < q) : ∃ i, c.f i = j := by
  let pull := fun k : Link => kind (c.v.symm (R k).1,c.v.symm (R k).2)
  have flip : ∀ p : Fin 6 × Fin 6, kind (p.2,p.1) = kind p := by decide
  have eq (i : Link) : pull (c.f i) = kind (G i) := by
    rcases c.ends i with h|h
    · simp [pull,h]
    · simpa [pull,h] using flip (G i)
  have sizes : q ≤ (univ.image c.f).card := by
    have incl : support G ⊆ (univ.image c.f).image pull := by
      intro k hk
      obtain ⟨i,rfl⟩ := (mem_support _ _).mp hk
      exact mem_image.mpr ⟨c.f i,mem_image_of_mem _ (mem_univ i),eq i⟩
    exact sz.ge.trans ((card_le_card incl).trans card_image_le)
  have full : (univ.image c.f).image Fin.val = range q := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp hk
      exact mem_range.mpr (c.small i)
    · rw [card_range,card_image_of_injective _ Fin.val_injective]
      exact sizes
  have hit : j.val ∈ (univ.image c.f).image Fin.val := by rw [full]; exact mem_range.mpr hj
  obtain ⟨k,hk,ek⟩ := mem_image.mp hit
  obtain ⟨i,_,rfl⟩ := mem_image.mp hk
  exact ⟨i,Fin.ext ek⟩

theorem Cover.same {q : ℕ} {G R : Network} (c : Cover q G R) {i j : Link} (h : c.f i = c.f j) :
    kind (G i) = kind (G j) := by
  have flip : ∀ p : Fin 6 × Fin 6, kind (p.2,p.1) = kind p := by decide
  have eq (i : Link) : kind (c.v.symm (R (c.f i)).1,c.v.symm (R (c.f i)).2) = kind (G i) := by
    rcases c.ends i with a|a
    · simp [a]
    · simpa [a] using flip (G i)
  rw [← eq i,h,eq]

def row (q s e : ℕ) := certificate q s e % 32
def forward (q s e : ℕ) (i : Fin 6) : Fin 6 :=
  Fin.ofNat 6 (certificate q s e / 32 / 8^i.val % 8)
def reverseMap (q s e : ℕ) (i : Fin 6) : Fin 6 :=
  Fin.ofNat 6 (certificate q s e / 32 / 8^(i.val+6) % 8)
def transport (q s e : ℕ) (i : Link) : Link :=
  Fin.ofNat 11 (certificate q s e / 32 / 8^12 / 16^i.val % 16)

/-- A support transition removes slot e and maps every retained pair to a
representative with one fewer pair. -/
def Correct (q s e : ℕ) : Prop :=
  row q s e < size q ∧
  (∀ x, reverseMap q s e (forward q s e x) = x) ∧
  ∀ i : Link, i.val < q+1 → i.val ≠ e →
    (transport q s e i).val < q ∧
    Endpoints (base q (row q s e) (transport q s e i))
      (forward q s e (base (q+1) s i).1) (forward q s e (base (q+1) s i).2)

instance (q s e : ℕ) : Decidable (Correct q s e) := by unfold Correct Endpoints; infer_instance

def Complete (q : ℕ) : Prop := ∀ G : Network, Loopless G → (support G).card = q →
  ∃ s : Fin (size q), Nonempty (Cover q G (base q s.val))

theorem top : Complete 11 := by
  intro G loopless sz
  obtain ⟨s,⟨r⟩⟩ := classify G (simple_of_full loopless sz)
  have eq : base 11 s.val = rep s := by fin_cases s <;> rfl
  refine ⟨⟨s.val,s.isLt⟩,?_⟩
  change Nonempty (Cover 11 G (base 11 s.val))
  rw [eq]
  exact ⟨r.symm.vertex,r.symm.edge,fun i => (r.symm.edge i).isLt,
    fun i => (r.symm.ends i _ _).mp (Or.inl (Prod.eta _).symm)⟩

theorem descend {q : ℕ} (small : q < 11) (prev : Complete (q+1))
    (cert : ∀ s : Fin (size (q+1)), ∀ e : Fin (q+1), Correct q s.val e.val) : Complete q := by
  intro G loopless sz
  obtain ⟨H,e,f,hH,sizeH,ne,same,unchanged⟩ := expand loopless (by omega)
  obtain ⟨s,⟨c⟩⟩ := prev H hH (by omega)
  let d := (c.f e).val
  let t := s.val
  obtain ⟨hrow,inv,valid⟩ := cert s ⟨d,c.small e⟩
  let v := Equiv.ofBijective (forward q t d) (Finite.injective_iff_bijective.mp
    (show Function.LeftInverse (reverseMap q t d) (forward q t d) from inv).injective)
  let p : Link → Link := fun i => if i=e then f else i
  have pe (i : Link) : p i ≠ e := by unfold p; split; exact ne.symm; assumption
  have retained (i : Link) : (c.f (p i)).val ≠ d := by
    intro hit
    have dup := c.same (show c.f (p i) = c.f e from Fin.ext hit)
    have sub : support H ⊆ support G := by
      intro a ha
      obtain ⟨j,rfl⟩ := (mem_support _ _).mp ha
      apply (mem_support _ _).mpr
      by_cases hj : j=e
      · subst j; exact ⟨p i,by rw [unchanged _ (pe i),dup]⟩
      · exact ⟨j,by rw [unchanged _ hj]⟩
    have := card_le_card sub
    omega
  have old (i : Link) : Endpoints (base (q+1) t (c.f (p i))) (c.v (G i).1) (c.v (G i).2) := by
    have h := c.ends (p i)
    by_cases hi : i=e
    · subst i
      simp only [p,if_pos rfl] at h ⊢
      rcases same with a|a <;> rcases h with b|b <;> simp [a,b,Endpoints,t]
    · simpa [p,hi,unchanged i hi,t] using h
  refine ⟨⟨row q t d,hrow⟩,⟨c.v.trans v,fun i => transport q t d (c.f (p i)),?_,?_⟩⟩
  · intro i
    exact (valid _ (c.small _) (retained i)).1
  · intro i
    have h := (valid _ (c.small _) (retained i)).2
    change Endpoints (base q (row q t d) (transport q t d (c.f (p i))))
        (v (base (q+1) t (c.f (p i))).1) (v (base (q+1) t (c.f (p i))).2) at h
    rcases old i with a|a <;> rcases h with b|b <;> simp [a,b,Endpoints]

end OMA.S_arxiv_2407_20217.SixMulti
#print axioms OMA.S_arxiv_2407_20217.SixMulti.descend

