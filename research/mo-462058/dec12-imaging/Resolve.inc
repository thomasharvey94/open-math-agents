/-- If f has a positive and a negative orbit then g must place its two
unpaired ones on the same side. Otherwise H4 applies directly or after
reflecting g. -/
private theorem same_side (mixed : H4) (f g : Vertex → Bool)
    (same : ∀ v, (f v).toNat + (f v.swap).toNat = (g v).toNat + (g v.swap).toNat)
    (obs : ∀ n, walkSums f (2*n) (0,0) = walkSums g (2*n) (0,0))
    (ne : f ≠ g) (nf : f ≠ fun v => g v.swap)
    {u v : Vertex} (tu : u.2 < u.1) (au : f u = true) (bu : f u.swap = false)
    (tv : v.2 < v.1) (av : f v = false) (bv : f v.swap = true) :
    g u = g v := by
  cases a : g u <;> cases b : g v
  · rfl
  · have x : g u.swap = true := by
      have h := same u
      cases e : g u.swap <;> simp [au,bu,a,e] at h ⊢
    have y : g v.swap = false := by
      have h := same v
      cases e : g v.swap <;> simp [av,bv,b,e] at h ⊢
    obtain ⟨n,bad⟩ := mixed f (fun w => g w.swap)
      (fun w => (same w).trans (Nat.add_comm _ _))
      ⟨u,tu,au,bu,x⟩ ⟨v,tv,av,bv,y⟩ (Function.ne_iff.mp nf)
    exact (bad ((obs n).trans (reflect g _ (0,0)).symm)).elim
  · obtain ⟨n,bad⟩ := mixed f g same ⟨u,tu,au,bu,a⟩ ⟨v,tv,av,bv,b⟩ (Function.ne_iff.mp ne)
    exact (bad (obs n)).elim
  · rfl

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_462058_R1.H2 := by
  intro ordered sorted cross mixed
  apply uniform_prefix
  intro f g obs
  have same := profiles ordered cross f g obs
  by_contra! no
  have ne := no.1
  have nf := no.2
  obtain ⟨u,tu,au,bu⟩ := positive_site sorted f g same obs ne nf
  obtain ⟨v,tv,av,bv⟩ := negative_site sorted f g same obs ne nf
  have back : g ≠ fun w => f w.swap :=
    fun eq => nf (funext fun w => (congrFun eq w.swap).symm)
  have agree := same_side mixed f g same obs ne nf tu au bu tv av bv
  have split : ∃ z : Vertex, z.2 < z.1 ∧ g z ≠ g z.swap ∧ g z ≠ g u := by
    cases e : g u
    · obtain ⟨w,tw,aw,bw⟩ := positive_site sorted g f (fun z => (same z).symm)
        (fun n => (obs n).symm) ne.symm back
      exact ⟨w,tw,by simp [aw,bw],by simp [aw]⟩
    · obtain ⟨w,tw,aw,bw⟩ := negative_site sorted g f (fun z => (same z).symm)
        (fun n => (obs n).symm) ne.symm back
      exact ⟨w,tw,by simp [aw,bw],by simp [aw]⟩
  obtain ⟨z,tz,diff,other⟩ := split
  have opp : f z ≠ f z.swap := by
    have eq := same z
    revert eq diff
    cases f z <;> cases f z.swap <;> cases g z <;> cases g z.swap <;> decide
  apply other
  cases a : f z
  · have b : f z.swap = true := by cases e : f z.swap <;> simp [a,e] at opp ⊢
    exact (same_side mixed f g same obs ne nf tu au bu tz a b).symm
  · have b : f z.swap = false := by cases e : f z.swap <;> simp [a,e] at opp ⊢
    exact (same_side mixed f g same obs ne nf tz a b tv av bv).trans agree.symm
