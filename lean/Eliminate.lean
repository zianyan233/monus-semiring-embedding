import Checker

namespace MonusTest
open scoped Classical
universe u
variable {S : Type u} [Semiring S] {F : Finset (W S)} {c : Prop}

/-- The finite data of a single row. -/
structure Sensor (F : Finset (W S)) where
  cap : Lim F
  col : ↥(footprint F) → Lim F

noncomputable instance : Fintype (Sensor F) :=
  Fintype.ofEquiv (Lim F × (↥(footprint F) → Lim F))
    ⟨fun p => ⟨p.1,p.2⟩,fun t => (t.cap,t.col),fun _ => rfl,fun _ => rfl⟩

noncomputable def Sensor.w (s : Sensor F) (x : W S) : ℕ :=
  if h : x ∈ footprint F then min (s.col ⟨x,h⟩).val s.cap.val else 0

def Sensor.hit (s : Sensor F) (x : W S) := s.w x = s.cap.val
def Sensor.imp (s : Sensor F) (x y : W S) := s.hit x → s.hit y
def Sensor.eqv (s : Sensor F) (x y : W S) := s.hit x ↔ s.hit y

/-- A scalar row is admissible relative to previously forced inclusions R.
This test does not involve any other row. -/
structure Legal (c : Prop) (R : Rel S) (s : Sensor F) : Prop where
  base : s.w (O S) = 0
  gate : ∀ x y : ↥F, s.hit (plus x y) ↔ s.cap.val ≤ s.w x + s.w y
  reflect : ∀ x y : ↥F, R x y → s.w x ≤ s.w y
  assoc : ∀ x y z : ↥F, s.eqv (plus (plus x y) z) (plus x (plus y z))
  left : ∀ x y z : ↥F, s.eqv (x.val ++ plus y z) (plus (x.val ++ y.val) (x.val ++ z.val))
  right : ∀ x y z : ↥F, s.eqv (plus x y ++ z.val) (plus (x.val ++ z.val) (y.val ++ z.val))
  zeroL : ∀ x : ↥F, s.eqv (O S ++ x.val) (O S)
  zeroR : ∀ x : ↥F, s.eqv (x.val ++ O S) (O S)
  perm : c → ∀ x y : ↥F, s.eqv (x.val ++ y.val) (y.val ++ x.val)
  context : ∀ x y z : ↥F, R x y →
    s.imp (x.val ++ z.val) (y.val ++ z.val) ∧
    s.imp (z.val ++ x.val) (z.val ++ y.val)
  fill : ∀ x y : ↥F, R x y → s.imp (plus x (owe y x)) y
  lower : ∀ x y z : ↥F, owe x y ∈ F → plus y z ∈ F →
    (R (owe x y) z → s.imp x (plus y z)) ∧ (R x (plus y z) → s.imp (owe x y) z)
  unit : s.eqv (input 1) []
  named_pairs : ∀ x y : ↥F, input (named x.val) ∈ F → input (named y.val) ∈ F →
    s.eqv (input (named x.val + named y.val))
      (plus (input (named x.val)) (input (named y.val))) ∧
    s.eqv (input (named x.val * named y.val))
      (input (named x.val) ++ input (named y.val))

def Forced (c : Prop) (F : Finset (W S)) (R : Rel S) (x y : W S) :=
  ∀ s : Sensor F, Legal c R s → s.imp x y

def rounds (c : Prop) (F : Finset (W S)) : ℕ → Rel S
  | 0 => fun _ _ => False
  | k+1 => fun x y => rounds c F k x y ∨ Forced c F (rounds c F k) x y

def faithful (F : Finset (W S)) (R : Rel S) :=
  ∀ x y : ↥F, input (named x.val) ∈ F → input (named y.val) ∈ F →
    Seen R (input (named x.val)) (input (named y.val)) → named x.val = named y.val

def rowAt (t : Ticket F) (i : Index F) : Sensor F := ⟨t.cap i,t.column i⟩

def Inside (F : Finset (W S)) (R Q : Rel S) := ∀ x ∈ F, ∀ y ∈ F, R x y → Q x y

theorem row_legal {t : Ticket F} (h : Accept c t) (i : Index F) {R : Rel S}
    (sub : Inside F R t.board.le) : Legal c R (rowAt t i) := by
  have eq {a b : W S} (e : Seen t.board.le a b) : (rowAt t i).eqv a b :=
    ⟨e.1 i,e.2 i⟩
  refine ⟨h.base i, fun x y => h.gate x y i,
    fun x y e => h.reflect x y (sub _ x.property _ y.property e) i,
    fun x y z => eq (h.assoc x y z), fun x y z => eq (h.left x y z),
    fun x y z => eq (h.right x y z),fun x => eq (h.zeroL x),fun x => eq (h.zeroR x),
    fun hc x y => eq (h.perm hc x y),?_,?_,?_,eq h.unit,?_⟩
  · intro x y z e
    obtain ⟨a,b⟩ := h.context x y z (sub _ x.property _ y.property e)
    exact ⟨a i,b i⟩
  · exact fun x y e => h.fill x y (sub _ x.property _ y.property e) i
  · intro x y z hd hp
    exact ⟨fun e => (h.lower x y z hd hp).mp (sub _ hd _ z.property e) i,
      fun e => (h.lower x y z hd hp).mpr (sub _ x.property _ hp e) i⟩
  · intro x y hx hy
    exact ⟨eq (h.named_pairs x y hx hy).1,eq (h.named_pairs x y hx hy).2.1⟩

theorem forced_sound {t : Ticket F} (h : Accept c t) (k : ℕ) :
    Inside F (rounds c F k) t.board.le := by
  induction k with
  | zero => exact fun _ _ _ _ e => False.elim e
  | succ k ih =>
    intro x hx y hy e
    exact Or.elim e (ih x hx y hy) (fun u i => u _ (row_legal h i ih))

lemma rounds_mono {i j : ℕ} (h : i ≤ j) {x y : W S} (e : rounds c F i x y) :
    rounds c F j x y := by
  induction h with
  | refl => exact e
  | step _ ih => exact Or.inl ih

theorem stabilize (c : Prop) (F : Finset (W S)) :
    ∃ k ≤ F.card * F.card, Inside F (Forced c F (rounds c F k)) (rounds c F k) := by
  let rows (k : ℕ) := (F ×ˢ F).filter fun p => rounds c F k p.1 p.2
  let N := F.card * F.card
  by_contra h
  have grow (i : ℕ) (hi : i ≤ N) : (rows i).card < (rows (i+1)).card := by
    apply Finset.card_lt_card
    constructor
    · intro p hp
      obtain ⟨e,b⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨e,Or.inl b⟩
    · intro sub
      apply h
      refine ⟨i,hi,?_⟩
      intro x hx y hy f
      have m : (x,y) ∈ rows (i+1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,Or.inr f⟩
      exact (Finset.mem_filter.mp (sub m)).2
  have many (j : ℕ) (hj : j ≤ N+1) : j ≤ (rows j).card := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => exact (Nat.succ_le_succ (ih (by omega))).trans (grow _ (by omega))
  have b : (rows (N+1)).card ≤ N := by
    simpa only [Finset.card_product] using Finset.card_le_card
      (Finset.filter_subset (fun p => rounds c F (N+1) p.1 p.2) (F ×ˢ F))
  exact Nat.not_succ_le_self _ ((many _ le_rfl).trans b)

def silent (F : Finset (W S)) : Sensor F := ⟨0,fun _ => 0⟩

lemma silent_zero (x : W S) : (silent F).w x = 0 := by
  simp [Sensor.w,silent]

lemma silent_legal (R : Rel S) : Legal c R (silent F) := by
  constructor <;> intros <;> simp [Sensor.imp,Sensor.eqv,Sensor.hit,silent_zero]
  simp [silent]

def combine (r : Index F → Sensor F) : Ticket F where
  cap i := (r i).cap
  column i := (r i).col

theorem combine_legal {R : Rel S} {r : Index F → Sensor F}
    (ok : ∀ i, Legal c R (r i)) (sub : Inside F (combine r).board.le R)
    (sep : faithful F R) : Accept c (combine r) := by
  have eq {a b : W S} (e : ∀ i, (r i).eqv a b) : Seen (combine r).board.le a b :=
    ⟨fun i => (e i).mp,fun i => (e i).mpr⟩
  refine ⟨fun i => (ok i).base,fun x y h i => (ok i).reflect x y (sub _ x.2 _ y.2 h),
    fun x y i => (ok i).gate x y,
    fun x y z => eq (fun i => (ok i).assoc x y z),
    fun x y z => eq (fun i => (ok i).left x y z),
    fun x y z => eq (fun i => (ok i).right x y z),
    fun x => eq (fun i => (ok i).zeroL x),
    fun x => eq (fun i => (ok i).zeroR x),
    fun hc x y => eq (fun i => (ok i).perm hc x y),?_,?_,?_,
    eq (fun i => (ok i).unit),?_⟩
  · intro x y z h
    have k := sub _ x.2 _ y.2 h
    exact ⟨fun i => ((ok i).context x y z k).1, fun i => ((ok i).context x y z k).2⟩
  · exact fun x y h i => (ok i).fill x y (sub _ x.2 _ y.2 h)
  · intro x y z hd hp
    exact ⟨fun h i => ((ok i).lower x y z hd hp).1 (sub _ hd _ z.2 h),
      fun h i => ((ok i).lower x y z hd hp).2 (sub _ x.2 _ hp h)⟩
  · intro x y hx hy
    exact ⟨eq (fun i => ((ok i).named_pairs x y hx hy).1),
      eq (fun i => ((ok i).named_pairs x y hx hy).2),
      fun h => sep x y hx hy ⟨sub _ hx _ hy h.1,sub _ hy _ hx h.2⟩⟩

theorem assemble_rows {R : Rel S} (stable : Inside F (Forced c F R) R) (sep : faithful F R) :
    ∃ t : Ticket F, Accept c t := by
  have one (i : Index F) : ∃ s : Sensor F, Legal c R s ∧ (s.imp i.1 i.2 → R i.1 i.2) := by
    by_cases e : R i.1 i.2
    · exact ⟨silent F,silent_legal R,fun _ => e⟩
    have k : ¬Forced c F R i.1 i.2 := mt (stable _ i.1.2 _ i.2.2) e
    unfold Forced at k
    push Not at k
    obtain ⟨s,hs,h⟩ := k
    exact ⟨s,hs,fun p => False.elim (h p)⟩
  choose r ok good using one
  refine ⟨combine r,combine_legal ok ?_ sep⟩
  intro x hx y hy h
  exact good (⟨x,hx⟩,⟨y,hy⟩) (h _)

/-- Deterministic single-row pruning: n² rounds suffice, never guessing a
jointly consistent matrix. -/
theorem prune_iff : (∃ t : Ticket F, Accept c t) ↔
    faithful F (rounds c F (F.card * F.card)) := by
  constructor
  · rintro ⟨t,h⟩ x y hx hy e
    have k := forced_sound h (F.card * F.card)
    exact (h.named_pairs x y hx hy).2.2 ⟨k _ hx _ hy e.1,k _ hy _ hx e.2⟩
  · intro sep
    obtain ⟨k,hk,st⟩ := stabilize c F
    exact assemble_rows st (fun x y hx hy e =>
      sep x y hx hy ⟨rounds_mono hk e.1,rounds_mono hk e.2⟩)

theorem pruning_criterion :
    Embeds S c ↔ ∀ F : Finset (W S), faithful F (rounds c F (F.card * F.card)) := by
  rw [threshold_criterion]
  exact forall_congr' fun _ => prune_iff

#print axioms MonusTest.forced_sound
#print axioms MonusTest.stabilize
#print axioms MonusTest.assemble_rows
#print axioms MonusTest.prune_iff
#print axioms MonusTest.pruning_criterion
end MonusTest
