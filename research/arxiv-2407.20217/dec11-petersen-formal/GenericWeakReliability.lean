import WeakConnectivity
import RankSix

/-! A physical weak subdivision of any ten-vertex, fifteen-edge kernel has the
seven-term reliability polynomial of its actual endpoints and integral lengths.
The structural graph reduction supplies the quotient witness. -/

namespace OMA.S_arxiv_2407_20217.GeneralChains
open scoped BigOperators
open PositiveChains.Operating (Intact SingleBreak AllReach upAfter singleBreak_iff_injOn intact_iff)

abbrev Kernel := PetersenEdge → PetersenVertex × PetersenVertex
variable (K : Kernel)


def zeroReach (length : PetersenEdge → ℕ) (skip : Option PetersenEdge)
    (a b : PetersenVertex) : Prop :=
  Relation.ReflTransGen
    (fun x y => ∃ e, length e = 0 ∧ some e ≠ skip ∧ Endpoints (K e) x y)
    a b

def position (length : PetersenEdge → ℕ) (e : PetersenEdge) (k : ℕ) :
    RawVertex length :=
  if k = 0 then .inl (K e).1
  else if h : k - 1 < length e - 1 then .inr ⟨e, ⟨k - 1, h⟩⟩
  else .inl (K e).2

section Positive
variable {length : PetersenEdge → ℕ} (up : PetersenEdge → ℕ → Prop)

/-- Operating physical links join consecutive positions in the same corridor. -/
def Step (length : PetersenEdge → ℕ) (up : PetersenEdge → ℕ → Prop)
    (x y : RawVertex length) : Prop :=
  ∃ e j, j < length e ∧ up e j ∧
    Endpoints (position K length e j, position K length e (j+1)) x y

def KernelStep (length : PetersenEdge → ℕ) (up : PetersenEdge → ℕ → Prop)
    (x y : PetersenVertex) : Prop :=
  ∃ e, Intact length up e ∧ Endpoints (K e) x y

private theorem reversePath {α : Type} {r : α → α → Prop}
    (flip : ∀ {x y}, r x y → r y x) {x y} (h : Relation.ReflTransGen r x y) :
    Relation.ReflTransGen r y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact (Relation.ReflTransGen.single (flip h)).trans ih

private theorem step_flip {x y} (s : Step K length up x y) : Step K length up y x := by
  obtain ⟨e, j, hj, live, h⟩ := s
  exact ⟨e, j, hj, live, h.symm⟩

private theorem walk (e : PetersenEdge) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ length e)
    (live : ∀ j, a ≤ j → j < b → up e j) :
    Relation.ReflTransGen (Step K length up) (position K length e a) (position K length e b) := by
  induction b with
  | zero => have : a = 0 := by omega
            subst a
            exact .refl
  | succ b ih =>
    by_cases same : a = b+1
    · subst a
      exact .refl
    · have ab : a ≤ b := by omega
      exact (ih ab (by omega) (fun j hj hj' => live j hj (by omega))).tail
        ⟨e,b,by omega,live b ab (by omega), Or.inl rfl⟩

theorem allReach_of_criterion (hpos : ∀ e, 0 < length e)
    (single : SingleBreak length up) (kernel : AllReach (KernelStep K length up)) :
    AllReach (Step K length up) := by
  classical
  let R := Relation.ReflTransGen (Step K length up)
  have corridor (e) (h : Intact length up e) :
      R (.inl (K e).1) (.inl (K e).2) := by
    simpa [position, Nat.ne_of_gt (hpos e)] using
      walk K up e 0 (length e) (by omega) le_rfl (fun j _ hj => h j hj)
  have back {x y} : R x y → R y x := reversePath (step_flip K up)
  have orig (x y : PetersenVertex) : R (.inl x) (.inl y) := by
    have h := kernel x y
    induction h with
    | refl => exact .refl
    | tail _ s ih =>
      obtain ⟨e, he, ab | ba⟩ := s
      · simpa [ab] using ih.trans (show R (.inl _) (.inl _) from by simpa [ab] using corridor e he)
      · exact ih.trans (back (by simpa [ba] using corridor e he))
  let root : PetersenVertex := (false,0)
  have all (x : RawVertex length) : R (.inl root) x := by
    rcases x with x | ⟨e,j⟩
    · exact orig root x
    · have hj := j.isLt
      by_cases pre : ∀ k < j.val+1, up e k
      · have p := walk K (length := length) up e 0 (j.val+1) (by omega) (by omega) (fun k _ hk => pre k hk)
        apply (orig root (K e).1).trans
        simpa [position,hj] using p
      · push Not at pre
        obtain ⟨k, hk, missing⟩ := pre
        have p := walk K up e (j.val+1) (length e) (by omega) le_rfl (fun i low hi => by
          by_contra h
          have := single e k i (by omega) hi missing h
          omega)
        apply (orig root (K e).2).trans
        apply back
        simpa [position,hj,Nat.ne_of_gt (hpos e)] using p
  exact fun a b => (back (all a)).trans (all b)

/-- Extend kernel values to internal relay positions using a prescribed value on each chain. -/
private def extend {α : Type} (base : PetersenVertex → α)
    (fibre : PetersenEdge → ℕ → α) : RawVertex length → α
  | .inl v => base v
  | .inr ⟨e,j⟩ => fibre e (j.val+1)

private theorem extend_at {α : Type} {base : PetersenVertex → α} {fibre : PetersenEdge → ℕ → α}
    (left : ∀ e, base (K e).1 = fibre e 0)
    (right : ∀ e, base (K e).2 = fibre e (length e))
    (e : PetersenEdge) (j : ℕ) (hj : j ≤ length e) :
    extend base fibre (position K length e j) = fibre e j := by
  unfold position
  split
  · rename_i h
    subst j
    exact left e
  · split
    · change fibre e (j-1+1) = fibre e j
      congr 1
      omega
    · have : j = length e := by omega
      subst j
      exact right e

private theorem colour_constant {α : Type} {base : PetersenVertex → α}
    {fibre : PetersenEdge → ℕ → α}
    (left : ∀ e, base (K e).1 = fibre e 0)
    (right : ∀ e, base (K e).2 = fibre e (length e))
    (same : ∀ e j, j < length e → up e j → fibre e j = fibre e (j+1))
    (connected : AllReach (Step K length up)) (a b : RawVertex length) :
    extend base fibre a = extend base fibre b := by
  have h := connected a b
  induction h with
  | refl => rfl
  | tail _ s ih =>
    obtain ⟨e,j,hj,live,ab|ba⟩ := s
    · cases ab
      exact ih.trans ((extend_at K left right e j (by omega)).trans
        ((same e j hj live).trans (extend_at K left right e (j+1) (by omega)).symm))
    · cases ba
      exact ih.trans ((extend_at K left right e (j+1) (by omega)).trans
        ((same e j hj live).symm.trans (extend_at K left right e j (by omega)).symm))

theorem singleBreak_of_allReach (connected : AllReach (Step K length up)) :
    SingleBreak length up := by
  intro e i j hi hj failI failJ
  have impossible (a b : ℕ) (hab : a < b) (bound : b < length e)
      (fa : ¬ up e a) (fb : ¬ up e b) : False := by
    let base : PetersenVertex → Prop := fun _ => False
    let fibre : PetersenEdge → ℕ → Prop := fun d k => d = e ∧ a < k ∧ k ≤ b
    have left (d) : base (K d).1 = fibre d 0 := by simp [base,fibre]
    have right (d) : base (K d).2 = fibre d (length d) := by
      by_cases hd : d = e
      · subst d
        simp [base,fibre, Nat.not_le.mpr bound]
      · simp [base,fibre,hd]
    have same (d k) (_hk : k < length d) (live : up d k) : fibre d k = fibre d (k+1) := by
      by_cases hd : d = e
      · subst d
        have hka : k ≠ a := fun h => fa (h ▸ live)
        have hkb : k ≠ b := fun h => fb (h ▸ live)
        apply propext
        simp only [fibre, true_and]
        omega
      · simp [fibre,hd]
    have eq := colour_constant K up left right same connected
      (.inl (K e).1) (position K length e (a+1))
    rw [extend_at K left right e (a+1) (by omega)] at eq
    have yes : fibre e (a+1) := ⟨rfl,by omega,by omega⟩
    exact Eq.mpr eq yes
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact impossible i j lt hj failI failJ
  · exact impossible j i gt hi failJ failI

theorem kernel_of_allReach (connected : AllReach (Step K length up)) :
    AllReach (KernelStep K length up) := by
  classical
  intro a b
  let base := Relation.ReflTransGen (KernelStep K length up) a
  let fibre : PetersenEdge → ℕ → Prop := fun e j =>
    if ∀ k < j, up e k then base (K e).1 else base (K e).2
  have left (e) : base (K e).1 = fibre e 0 := by simp [fibre]
  have right (e) : base (K e).2 = fibre e (length e) := by
    by_cases h : ∀ k < length e, up e k
    · simp only [fibre, if_pos h]
      apply propext
      constructor
      · intro reach
        exact reach.tail ⟨e,h,Or.inr rfl⟩
      · intro reach
        exact reach.tail ⟨e,h,Or.inl rfl⟩
    · simp [fibre,h]
  have same (e j) (_hj : j < length e) (live : up e j) : fibre e j = fibre e (j+1) := by
    have iff : (∀ k < j+1, up e k) ↔ ∀ k < j, up e k := by
      constructor
      · exact fun h k hk => h k (by omega)
      · intro h k hk
        by_cases eq : k = j
        · simpa [eq] using live
        · exact h k (by omega)
    simp only [fibre, iff]
  have eq := colour_constant K up left right same connected (.inl a) (.inl b)
  exact Eq.mp eq (show base a from .refl)

theorem connectivity_iff (hpos : ∀ e, 0 < length e) :
    AllReach (Step K length up) ↔ SingleBreak length up ∧ AllReach (KernelStep K length up) :=
  ⟨fun h => ⟨singleBreak_of_allReach K up h, kernel_of_allReach K up h⟩,
    fun h => allReach_of_criterion K up hpos h.1 h.2⟩

end Positive

def segment {l : PetersenEdge → ℕ} (j : NewEdge l) : RawVertex l × RawVertex l :=
  (position K l j.1 j.2.val,position K l j.1 (j.2.val+1))

def RawStep (l : PetersenEdge → ℕ) (A : Finset (NewEdge l)) (x y : RawVertex l) : Prop :=
  (∃ j ∈ A, Endpoints (segment K j) x y) ∨
  ∃ e, l e = 0 ∧ Endpoints (Sum.inl (K e).1, Sum.inl (K e).2) x y

private theorem zero_path {l} (A : Finset (NewEdge l)) {u v}
    (h : zeroReach K l none u v) :
    Relation.ReflTransGen (RawStep K l A) (.inl u) (.inl v) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨e,he,_,hdir | hrev⟩ := step
    · exact ih.tail (Or.inr ⟨e,he,Or.inl (by rw [hdir])⟩)
    · exact ih.tail (Or.inr ⟨e,he,Or.inr (by rw [hrev])⟩)

/-- Connectivity of the actual labeled quotient equals connectivity among all
raw vertices when edges of length zero are always allowed as steps. No
positivity, balance or forest hypothesis is needed beyond the quotient witness. -/
theorem connectedWith_iff_raw {n m : ℕ} (G : MultiGraph n m) (l : PetersenEdge → ℕ)
    (v : RawVertex l → Fin n) (edge : NewEdge l ≃ Fin m) (onto : Function.Surjective v)
    (kernel : ∀ x y, v x = v y ↔ x = y ∨ ∃ a b, x = .inl a ∧ y = .inl b ∧
      zeroReach K l none a b)
    (ends : ∀ j, Endpoints (G (edge j)) (v (segment K j).1) (v (segment K j).2))
    (A : Finset (NewEdge l)) :
    ConnectedWith G (A.map edge.toEmbedding) ↔
      ∀ x y, Relation.ReflTransGen (RawStep K l A) x y := by
  let actual := fun a b => ∃ i ∈ A.map edge.toEmbedding, Endpoints (G i) a b
  have project {x y} (r : RawStep K l A x y) : v x = v y ∨ actual (v x) (v y) := by
    rcases r with ⟨j,hj,h⟩ | ⟨e,he,h | h⟩
    · right
      refine ⟨edge j,Finset.mem_map.mpr ⟨j,hj,rfl⟩,?_⟩
      have hpair := ends j
      rcases h with h | h
      · simpa only [h] using hpair
      · rw [h] at hpair
        exact hpair.elim Or.inr Or.inl
    · left
      have a := congrArg Prod.fst h
      have b := congrArg Prod.snd h
      change Sum.inl (K e).1 = x at a
      change Sum.inl (K e).2 = y at b
      exact (kernel x y).mpr (Or.inr ⟨_,_,a.symm,b.symm,
        .single ⟨e,he,by simp,Or.inl (Prod.eta _).symm⟩⟩)
    · left
      have a := congrArg Prod.fst h
      have b := congrArg Prod.snd h
      change Sum.inl (K e).1 = y at a
      change Sum.inl (K e).2 = x at b
      exact (kernel x y).mpr (Or.inr ⟨_,_,b.symm,a.symm,
        .single ⟨e,he,by simp,Or.inr (Prod.eta _).symm⟩⟩)
  have liftStep {a b} (h : actual a b) : ∃ x y, v x = a ∧ v y = b ∧ RawStep K l A x y := by
    obtain ⟨i,hi,hdir⟩ := h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    have hpair := ends j
    rcases hpair with he | he <;> rcases hdir with ha | ha
    · have h := he.symm.trans ha
      exact ⟨_,_,congrArg Prod.fst h,congrArg Prod.snd h,Or.inl ⟨j,hj,Or.inl (Prod.eta _).symm⟩⟩
    · have h := he.symm.trans ha
      exact ⟨_,_,congrArg Prod.snd h,congrArg Prod.fst h,Or.inl ⟨j,hj,Or.inr (Prod.eta _).symm⟩⟩
    · have h := he.symm.trans ha
      exact ⟨_,_,congrArg Prod.fst h,congrArg Prod.snd h,Or.inl ⟨j,hj,Or.inr (Prod.eta _).symm⟩⟩
    · have h := he.symm.trans ha
      exact ⟨_,_,congrArg Prod.snd h,congrArg Prod.fst h,Or.inl ⟨j,hj,Or.inl (Prod.eta _).symm⟩⟩
  have fibres {x y} (eq : v x = v y) : Relation.ReflTransGen (RawStep K l A) x y := by
    rcases (kernel x y).mp eq with rfl | ⟨a,b,rfl,rfl,h⟩
    · exact .refl
    · exact zero_path K A h
  have path (x y) := WeakChains.quotient_reach v project liftStep fibres x y
  constructor
  · exact fun hg x y => (path x y).mpr (hg _ _)
  · intro hg a b
    obtain ⟨x,rfl⟩ := onto a
    obtain ⟨y,rfl⟩ := onto b
    exact (path x y).mp (hg _ _)

def KernelSurvives (broken : Finset PetersenEdge) : Prop :=
  AllReach (fun x y => ∃ e ∉ broken, Endpoints (K e) x y)

noncomputable def deletionCoefficient (length : PetersenEdge → ℕ) (k : ℕ) : ℕ := by
  classical
  exact ∑ S ∈ ((Finset.univ : Finset PetersenEdge).powersetCard k).filter (KernelSurvives K),
    ∏ e ∈ S, length e

private def pad (l : PetersenEdge → ℕ) (e : PetersenEdge) : ℕ := max (l e) 1

private theorem sameInterior (l : PetersenEdge → ℕ) (e) :
    l e-1 = pad l e-1 := by unfold pad; omega

private def liftV (l : PetersenEdge → ℕ) : RawVertex l ≃ RawVertex (pad l) :=
  Equiv.sumCongr (Equiv.refl PetersenVertex)
    (Equiv.sigmaCongrRight fun e => finCongr (sameInterior l e))

private theorem samePosition (l : PetersenEdge → ℕ) (e j) (he : 0 < l e) :
    liftV l (position K l e j) = position K (pad l) e j := by
  have h : pad l e = l e := by unfold pad; omega
  by_cases h0 : j = 0
  · subst j
    rfl
  · by_cases hi : j-1 < l e-1
    · simp [position,h0,hi,h,liftV]
    · simp [position,h0,hi,h,liftV]

private theorem endpoint_lift {l} (u v x y : RawVertex l) :
    Endpoints (u,v) x y ↔ Endpoints (liftV l u,liftV l v) (liftV l x) (liftV l y) := by
  simp [Endpoints,Prod.mk.injEq]

private theorem toPaddedStep {l} (T : Finset (NewEdge l)) (x y : RawVertex l) :
    RawStep K l Tᶜ x y ↔ Step K (pad l) (upAfter T) (liftV l x) (liftV l y) := by
  constructor
  · rintro (⟨j,hj,ends⟩ | ⟨e,hz,ends⟩)
    · have he := j.2.isLt
      have pos : 0 < l j.1 := by omega
      refine ⟨j.1,j.2.val,by unfold pad; omega,fun _ => Finset.mem_compl.mp hj,?_⟩
      rw [← samePosition K l _ _ pos,← samePosition K l _ _ pos]
      exact (endpoint_lift _ _ x y).mp ends
    · refine ⟨e,0,by simp [pad,hz],fun h => by omega,?_⟩
      have hs : pad l e = 1 := by simp [pad,hz]
      simpa [position,hs,liftV] using (endpoint_lift _ _ x y).mp ends
  · rintro ⟨e,j,hj,up,ends⟩
    by_cases hz : l e = 0
    · right
      have hs : pad l e = 1 := by simp [pad,hz]
      have hj0 : j = 0 := by omega
      subst j
      refine ⟨e,hz,(endpoint_lift _ _ x y).mpr ?_⟩
      simpa [position,hs,liftV] using ends
    · left
      have hs : pad l e = l e := by unfold pad; omega
      have hlen : j < l e := by omega
      refine ⟨⟨e,⟨j,hlen⟩⟩,Finset.mem_compl.mpr (up hlen),(endpoint_lift _ _ x y).mpr ?_⟩
      simpa only [segment,samePosition K l _ _ (Nat.pos_of_ne_zero hz)] using ends

private theorem padded_all {l} (T : Finset (NewEdge l)) :
    AllReach (RawStep K l Tᶜ) ↔ AllReach (Step K (pad l) (upAfter T)) := by
  let e := liftV l
  have path (a b : RawVertex l) : Relation.ReflTransGen (RawStep K l Tᶜ) a b ↔
      Relation.ReflTransGen (Step K (pad l) (upAfter T)) (e a) (e b) := by
    apply WeakChains.quotient_reach e
    · exact fun h => Or.inr ((toPaddedStep K T _ _).mp h)
    · intro u v h
      obtain ⟨a,rfl⟩ := e.surjective u
      obtain ⟨b,rfl⟩ := e.surjective v
      exact ⟨a,b,rfl,rfl,(toPaddedStep K T a b).mpr h⟩
    · intro a b h
      obtain rfl := e.injective h
      exact .refl
  constructor
  · intro h u v
    obtain ⟨a,rfl⟩ := e.surjective u
    obtain ⟨b,rfl⟩ := e.surjective v
    exact (path a b).mp (h _ _)
  · exact fun h a b => (path a b).mpr (h _ _)

private theorem padded_single {l} (T : Finset (NewEdge l)) :
    SingleBreak (pad l) (upAfter T) ↔ SingleBreak l (upAfter T) := by
  constructor
  · intro h e i j hi hj fi fj
    exact h e i j (by unfold pad; omega) (by unfold pad; omega) fi fj
  · intro h e i j hi hj fi fj
    unfold pad at hi hj
    by_cases z : l e = 0
    · omega
    · exact h e i j (by omega) (by omega) fi fj

private theorem padded_intact {l} (T : Finset (NewEdge l)) (e) :
    Intact (pad l) (upAfter T) e ↔ Intact l (upAfter T) e := by
  constructor
  · exact fun h j bound => h j (by unfold pad; omega)
  · intro h j hj
    by_cases valid : j < l e
    · exact h j valid
    · exact fun hv => False.elim (valid hv)

theorem weak_failure_criterion {l} (T : Finset (NewEdge l)) :
    AllReach (RawStep K l Tᶜ) ↔ ChainCount.singleBreaks l T ∧ KernelSurvives K (T.image Sigma.fst) := by
  rw [padded_all K,connectivity_iff K (upAfter T) (fun e => by unfold pad; omega),padded_single,
      singleBreak_iff_injOn]
  change _ ∧ AllReach (fun x y => ∃ e, Intact (pad l) (upAfter T) e ∧ Endpoints _ x y) ↔ _
  simp_rw [padded_intact,intact_iff]
  rfl

theorem deletionCoefficient_eq_zero {k : ℕ} (hk : 6 < k) (l : PetersenEdge → ℕ) :
    deletionCoefficient K l k = 0 := by
  classical
  unfold deletionCoefficient
  apply Finset.sum_eq_zero
  intro S hS
  obtain ⟨mem,connected⟩ := Finset.mem_filter.mp hS
  have hconn : AllReach (fun u v => ∃ e ∈ Sᶜ, Endpoints (K e) u v) := by
    simpa [KernelSurvives,Finset.mem_compl] using connected
  have bound := PositiveChains.card_vertices_le_operating_edges Sᶜ K hconn
  have cs := (Finset.mem_powersetCard.mp mem).2
  have v : Fintype.card PetersenVertex = 10 := by decide
  have e : Fintype.card PetersenEdge = 15 := by decide
  rw [v,Finset.card_compl,e] at bound
  omega

variable {n m : ℕ} (G : MultiGraph n m) (l : PetersenEdge → ℕ)
    (v : RawVertex l → Fin n) (edge : NewEdge l ≃ Fin m) (onto : Function.Surjective v)
    (kernel : ∀ x y, v x = v y ↔ x = y ∨ ∃ a b, x = .inl a ∧ y = .inl b ∧
      zeroReach K l none a b)
    (ends : ∀ j, Endpoints (G (edge j)) (v (segment K j).1) (v (segment K j).2))

include onto kernel ends in
open Classical in
theorem count_weak_failures (k : ℕ) :
    (((Finset.univ : Finset (NewEdge l)).powersetCard k).filter (fun T =>
      ConnectedWith G (Finset.univ \ T.map edge.toEmbedding))).card = deletionCoefficient K l k := by
  apply ChainCount.count_of_connectivity_iff l k _ (KernelSurvives K)
  intro T
  have active : Tᶜ.map edge.toEmbedding = Finset.univ \ T.map edge.toEmbedding := by
    ext i
    obtain ⟨j,rfl⟩ := edge.surjective i
    simp
  rw [← active, connectedWith_iff_raw K G l v edge onto kernel ends]
  exact weak_failure_criterion K T

include onto kernel ends in
/-- Reliability of an actual network with any mixture of retained and contracted
kernel corridors, summed over the only seven possible deletion degrees. -/
theorem weak_reliability_seven (p : ℝ) :
    reliability G p = ∑ k ∈ Finset.range 7, (deletionCoefficient K l k : ℝ) * p^(m-k) * (1-p)^k := by
  rw [reliability_of_failure_counts G edge _ (count_weak_failures K G l v edge onto kernel ends) p]
  by_cases hm : 6 ≤ m
  · symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k _ h
    have hk : 6 < k := by simp only [Finset.mem_range] at h; omega
    simp [deletionCoefficient_eq_zero K hk]
  · apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k _ h
    have size : Fintype.card (NewEdge l) = m := by simpa using Fintype.card_congr edge
    have empty : (Finset.univ : Finset (NewEdge l)).powersetCard k = ∅ := by
      apply Finset.powersetCard_eq_empty.mpr
      rw [Finset.card_univ,size]
      simp only [Finset.mem_range] at h
      omega
    have hz := (count_weak_failures K G l v edge onto kernel ends k).symm
    simp only [empty,Finset.filter_empty,Finset.card_empty] at hz
    simp [hz]

end OMA.S_arxiv_2407_20217.GeneralChains

#print axioms OMA.S_arxiv_2407_20217.GeneralChains.weak_reliability_seven
