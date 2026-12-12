import ForecastGuard

/-!
# Why a full start minimizes the guaranteed peak under a zero lower bound

If zero demand might occur for every remaining slot, a no-export battery
cannot rely on any future consumption to reduce its stored energy.
-/
namespace Storage.Efficient
noncomputable section

def NoExports (ss : List Period) := ∀ s ∈ ss, 0 ≤ s.floor

variable {e : Efficiency} {B C D target x : ℝ} {ss : List Period}

theorem Viable.bounds (v : Viable e B C D target ss x) : 0 ≤ x ∧ x ≤ B := by
  cases ss <;> simp only [Viable] at v <;> exact ⟨v.1,v.2.1⟩

theorem Viable.charge_bound (v : Viable e B C D target ss x)
    (zero : ZeroLows ss) (floor : NoExports ss) : x ≤ target := by
  induction ss generalizing x with
  | nil => exact (show x = target from v.2.2).le
  | cons s ss ih =>
    have lo := zero s (by simp)
    have fl := floor s (by simp)
    rw [Viable] at v
    obtain ⟨y,⟨p,_,_,f,_,eq⟩,next⟩ := v.2.2 s.lo le_rfl s.ordered
    have nu := ih next (fun t ht => zero t (by simp [ht])) (fun t ht => floor t (by simp [ht]))
    have p0 : p ≤ 0 := by linarith only [lo,fl,f]
    have d0 : draw e s 0 = 0 := by simp [draw]
    linarith only [nu,eq,d0,(draw_strict e s).monotone p0]

/-- Any viable policy can be translated upwards by a constant without
altering grid imports or battery power. -/
theorem Viable.rebase (v : Viable e B C D target ss x)
    (zero : ZeroLows ss) (floor : NoExports ss)
    {B' δ : ℝ} (pos : 0 ≤ δ) (fit : target + δ ≤ B') :
    Viable e B' C D (target+δ) ss (x+δ) := by
  induction ss generalizing x with
  | nil =>
    rw [Viable] at v ⊢
    exact ⟨add_nonneg v.1 pos,by linarith only [v.2.2,fit],by rw [v.2.2]⟩
  | cons s ss ih =>
    have bound := v.charge_bound zero floor
    rw [Viable] at v ⊢
    refine ⟨add_nonneg v.1 pos,by linarith only [bound,fit],fun d l h => ?_⟩
    obtain ⟨y,⟨p,a,b,c,f,eq⟩,next⟩ := v.2.2 d l h
    exact ⟨y+δ,⟨p,a,b,c,f,by linarith only [eq]⟩,
      ih next (fun t ht => zero t (by simp [ht])) (fun t ht => floor t (by simp [ht]))⟩

theorem full_iff (zero : ZeroLows ss) (floor : NoExports ss) :
    (∃ x, Viable e B C D x ss x) ↔ Viable e B C D B ss B := by
  constructor
  · rintro ⟨x,v⟩
    have fit : x + (B-x) = B := by ring
    have h := v.rebase zero floor (sub_nonneg.mpr v.bounds.2) fit.le
    rwa [fit] at h
  · intro h
    exact ⟨B,h⟩

theorem guarded_full_iff (zero : ZeroLows ss) (floor : NoExports ss) :
    (∃ x, Guarded e B C D x ss x) ↔ Guarded e B C D B ss B := by
  simp only [guarded_iff zero,full_iff zero floor]

end
end Storage.Efficient

#print axioms Storage.Efficient.Viable.charge_bound
#print axioms Storage.Efficient.full_iff
#print axioms Storage.Efficient.guarded_full_iff
