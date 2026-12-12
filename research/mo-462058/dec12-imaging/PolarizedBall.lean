import Horizon
import Sharp

/-! End-to-end finite recovery with a local orientation constraint on just
one candidate. No shared-profile assumption is required. -/
namespace OMA.S_mo_462058.Fold

variable {f g : Image} {N r : ℕ}

/-- If the last shell itself has a first-total ambiguity (14 or 33), use
one more first total to disambiguate. No extra reading is needed elsewhere. -/
def through (N : ℕ) := if N = 14 ∨ N = 33 then N+1 else N

theorem folded_prefix (size : N ≤ 34)
    (obs : ∀ k ≤ through N, first f (2*k) (0,0) = first g (2*k) (0,0)) :
    ∀ v, depth v ≤ N → profile f v = profile g v := by
  have le : N ≤ through N := by unfold through; split <;> omega
  have extra (n : ℕ) (small : n ≤ N) (need : n=14 ∨ n=33) : n+1 ≤ through N := by
    unfold through
    split <;> omega
  suffices ∀ n ≤ N, ∀ v, depth v = n → profile f v = profile g v from
    fun v hv => this (depth v) hv v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have prior : ∀ v, depth v < n → profile f v = profile g v :=
      fun v hv => ih _ hv (by omega) v rfl
    by_cases special : n=14 ∨ n=33
    · apply shell_by_pair _ prior (obs n (hn.trans le)) (obs (n+1) (extra n hn special))
      rcases special with rfl|rfl
      · exact fourteen_pair
      · exact thirty_three
    apply shell_by_check n _ prior (obs n (hn.trans le))
    by_cases small : n ≤ 13
    · exact small_shells n (List.mem_range.mpr (by omega))
    by_cases left : n ≤ 24
    · have eq := next_cases (n-15) (List.mem_range.mpr (by omega))
      rwa [show 15+(n-15)=n by omega] at eq
    by_cases right : n ≤ 32
    · have eq := more_cases (n-25) (List.mem_range.mpr (by omega))
      rwa [show 25+(n-25)=n by omega] at eq
    rw [show n=34 by omega]
    exact thirty_four

def clipped (f : Image) (N : ℕ) (v : Vertex) := if depth v ≤ N then f v else false

theorem clip_second (f : Image) (n : ℕ) (le : n ≤ N) :
    second (clipped f N) (2*n) (0,0) = second f (2*n) (0,0) := by
  unfold second
  rw [local_walk (f:=clipped f N) (g:=f) (r:=N) (fun v hv => if_pos hv) (by
    simp only [depth]; omega)]

/-- Use only the first two raw moments. The second image may have any
orientation pattern. Exterior values in both images are unrestricted. -/
theorem oriented_prefix (size : r ≤ 23)
    (sorted : ∀ v, Upper v → depth v ≤ horizon r → weight f v.swap ≤ weight f v)
    (totals : ∀ k ≤ through (horizon r), first f (2*k) (0,0) = first g (2*k) (0,0))
    (squares : ∀ k ≤ horizon r, second f (2*k) (0,0) = second g (2*k) (0,0)) :
    OnBall r f g ∨ OnBall r f (mirror g) := by
  let L := horizon r
  have large : r ≤ L := by unfold L horizon; omega
  have bound : L ≤ 34 := by unfold L horizon; omega
  have same := folded_prefix bound totals
  have pol : Polar (clipped f L) (clipped g L) := by
    constructor
    · intro v
      have ds : depth v.swap = depth v := by simp [depth,add_comm]
      by_cases yes : depth v ≤ L
      · have h := same v yes
        simpa [profile,weight,clipped,ds,yes] using h
      · simp [weight,clipped,ds,yes]
    · intro v top
      have ds : depth v.swap = depth v := by simp [depth,add_comm]
      by_cases yes : depth v ≤ L
      · simpa [weight,clipped,ds,yes] using sorted v top yes
      · simp [weight,clipped,ds,yes]
  have recov : OnBall r (clipped f L) (clipped g L) ∨
      OnBall r (clipped f L) (mirror (clipped g L)) := by
    by_contra! no
    obtain ⟨k,hk,gt⟩ := pol.separate no.1 no.2
    rw [clip_second g k hk,clip_second f k hk,squares k hk] at gt
    exact (lt_irrefl _ gt)
  rcases recov with plain|swapped
  · left
    intro v hv
    simpa only [clipped,if_pos (hv.trans large)] using plain v hv
  · right
    intro v hv
    have ds : depth v.swap = depth v := by simp [depth,add_comm]
    simpa only [mirror,clipped,ds,if_pos (hv.trans large)] using swapped v hv

/-- At radius 23, length 68 suffices and all shorter histograms can fail. -/
theorem exact23 :
    (∀ a b : Image,
      (∀ v, Upper v → depth v ≤ 34 → weight a v.swap ≤ weight a v) →
      (∀ k ≤ 34, first a (2*k) (0,0) = first b (2*k) (0,0)) →
      (∀ k ≤ 34, second a (2*k) (0,0) = second b (2*k) (0,0)) →
      OnBall 23 a b ∨ OnBall 23 a (mirror b)) ∧
    (∃ a b : Image, (∀ v, Upper v → depth v ≤ 34 → weight a v.swap ≤ weight a v) ∧
      (∀ k < 34, walkSums a (2*k) (0,0) = walkSums b (2*k) (0,0)) ∧
      ¬ OnBall 23 a b ∧ ¬ OnBall 23 a (mirror b)) := by
  constructor
  · exact fun _ _ => oriented_prefix le_rfl
  · obtain ⟨a,b,pol,⟨u,du,lt⟩,_,⟨v,dv,ne⟩,earlier,_⟩ := sharp 23 (by decide)
    refine ⟨a,b,fun w hw _ => pol.sorted w hw,earlier,?_,?_⟩
    · intro eq
      rw [eq u du] at lt
      exact lt_irrefl _ lt
    · exact fun eq => ne (eq v dv)

end OMA.S_mo_462058.Fold
#print axioms OMA.S_mo_462058.Fold.exact23
