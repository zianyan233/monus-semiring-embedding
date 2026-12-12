import Classification

namespace MonusTest
open scoped Classical
universe u
variable {S : Type u} [Semiring S] {c : Prop}

def named : W S → S
  | [.given a] => a
  | _ => 0

/-- Two rounds of this operation list every label ever read in a trial.
The extra labels cost nothing: duplicate words are identified. -/
noncomputable def grow (F : Finset (W S)) : Finset (W S) :=
  F ∪ {O S, [], input 1} ∪ (F ×ˢ F).biUnion (fun p =>
    {plus p.1 p.2, owe p.1 p.2, p.1 ++ p.2, input (named p.1 + named p.2),
      input (named p.1 * named p.2)})

noncomputable def footprint (F : Finset (W S)) := grow (grow F)
variable {F : Finset (W S)} {x y : W S}

lemma grow_in (h : x ∈ F) : x ∈ grow F :=
  Finset.mem_union_left _ (Finset.mem_union_left _ h)

lemma grow_base : O S ∈ grow F := by simp [grow]
lemma grow_one : input 1 ∈ grow F := by simp [grow]
lemma grow_nil : [] ∈ grow F := by simp [grow]

lemma grow_ops (hx : x ∈ F) (hy : y ∈ F) :
    plus x y ∈ grow F ∧ owe x y ∈ grow F ∧ x++y ∈ grow F ∧
      input (named x + named y) ∈ grow F ∧ input (named x * named y) ∈ grow F := by
  have h : ∀ a ∈ ({plus x y,owe x y,x++y,input (named x + named y),
       input (named x * named y)} : Finset _), a ∈ grow F := by
    intro a ha
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,ha⟩)
  exact ⟨h _ (by simp),h _ (by simp),h _ (by simp),h _ (by simp),h _ (by simp)⟩

lemma plus_in (hx : x ∈ F) (hy : y ∈ F) : plus x y ∈ grow F := (grow_ops hx hy).1
lemma times_in (hx : x ∈ F) (hy : y ∈ F) : x++y ∈ grow F := (grow_ops hx hy).2.2.1

abbrev Lim (F : Finset (W S)) := Fin (2 * (F.card + 1) + 1)

/-- A certificate has exactly n² rows. Each row stores its integer capacity
and an integer column for each word of the finite footprint. -/
structure Ticket (F : Finset (W S)) where
  cap : Index F → Lim F
  column : Index F → ↥(footprint F) → Lim F

noncomputable def Ticket.board (a : Ticket F) : Board F where
  cap i := (a.cap i).val
  w i x := if h : x ∈ footprint F then min (a.column i ⟨x,h⟩).val (a.cap i).val else 0

lemma Ticket.bounded (a : Ticket F) (i : Index F) (x : W S) : a.board.w i x ≤ a.board.cap i := by
  simp only [Ticket.board]
  split
  · exact min_le_right _ _
  · exact Nat.zero_le _

def pack {r : Board F} (h : Fits c r) : Ticket F where
  cap i := ⟨_,Nat.lt_succ_of_le (h.size i)⟩
  column i p := ⟨_,Nat.lt_succ_of_le ((h.bound i p.val).trans (h.size i))⟩

lemma pack_entry {r : Board F} (h : Fits c r) (i : Index F) (hx : x ∈ footprint F) :
    (pack h).board.w i x = r.w i x := by
  simp only [Ticket.board,dif_pos hx,pack,min_eq_left (h.bound i x)]

theorem pack_pass {r : Board F} (h : Fits c r) : Fits c (pack h).board := by
  let d := (pack h).board
  have eq {x y : W S} (hx : x ∈ grow (grow F)) (hy : y ∈ grow (grow F)) :
      d.le x y ↔ r.le x y := by
    unfold Board.le
    apply forall_congr'
    intro i
    dsimp only [d]
    rw [pack_entry h i hx,pack_entry h i hy]
    rfl
  have same {x y : W S} (hx : x ∈ grow (grow F)) (hy : y ∈ grow (grow F)) :
      Seen d.le x y ↔ Seen r.le x y := and_congr (eq hx hy) (eq hy hx)
  have inc {x : W S} (hx : x ∈ F) : x ∈ grow (grow F) := grow_in (grow_in hx)
  refine ⟨h.size,(pack h).bounded,?_,?_,?_,?_⟩
  · intro i
    exact (pack_entry h i grow_base).trans (h.base i)
  · intro x hx y hy he i
    rw [pack_entry h i (inc hx),pack_entry h i (inc hy)]
    exact h.reflects x hx y hy ((eq (inc hx) (inc hy)).mp he) i
  · intro x hx y hy i
    rw [pack_entry h i (grow_in (plus_in hx hy)),pack_entry h i (inc hx),pack_entry h i (inc hy)]
    exact h.gate x hx y hy i
  constructor
  · intro x y z hx hy hz
    exact (same (plus_in (plus_in hx hy) (grow_in hz))
      (plus_in (grow_in hx) (plus_in hy hz))).mpr (h.checks.assoc x y z hx hy hz)
  · intro x y z hx hy hz
    exact (same (times_in (grow_in hx) (plus_in hy hz))
      (plus_in (times_in hx hy) (times_in hx hz))).mpr (h.checks.left x y z hx hy hz)
  · intro x y z hx hy hz
    exact (same (times_in (plus_in hx hy) (grow_in hz))
      (plus_in (times_in hx hz) (times_in hy hz))).mpr (h.checks.right x y z hx hy hz)
  · intro x hx
    exact (same (times_in grow_base (grow_in hx)) grow_base).mpr (h.checks.zeroL x hx)
  · intro x hx
    exact (same (times_in (grow_in hx) grow_base) grow_base).mpr (h.checks.zeroR x hx)
  · intro hc x y hx hy
    exact (same (grow_in (times_in hx hy)) (grow_in (times_in hy hx))).mpr
      (h.checks.perm hc _ _ hx hy)
  · intro x y z hx hy hz hxy
    obtain ⟨a,b⟩ := h.checks.context _ _ _ hx hy hz ((eq (inc hx) (inc hy)).mp hxy)
    exact ⟨(eq (grow_in (times_in hx hz)) (grow_in (times_in hy hz))).mpr a,
      (eq (grow_in (times_in hz hx)) (grow_in (times_in hz hy))).mpr b⟩
  · intro x y hx hy hxy
    exact (eq (plus_in (grow_in hx) (grow_ops hy hx).2.1) (inc hy)).mpr
      (h.checks.fill _ _ hx hy ((eq (inc hx) (inc hy)).mp hxy))
  · intro x y z hx hy hz ho hp
    exact (eq (inc ho) (inc hz)).trans
      ((h.checks.lower _ _ _ hx hy hz ho hp).trans (eq (inc hx) (inc hp)).symm)
  · exact (same grow_one grow_nil).mpr h.checks.unit
  · intro a b ha hb
    exact (same (grow_in (grow_ops ha hb).2.2.2.1) (grow_in (plus_in ha hb))).mpr
      (h.checks.sum _ _ ha hb)
  · intro a b ha hb
    exact (same (grow_in (grow_ops ha hb).2.2.2.2) (grow_in (times_in ha hb))).mpr
      (h.checks.times _ _ ha hb)
  · intro a b ha hb he
    exact h.checks.distinct _ _ ha hb ((same (inc ha) (inc hb)).mp he)

/-- The only quantified witnesses here are finite integer arrays. -/
theorem finite_classification :
    Embeds S c ↔ ∀ F : Finset (W S), ∃ a : Ticket F, Fits c a.board := by
  constructor
  · intro e F
    obtain ⟨r,hr⟩ := necessary e F
    exact ⟨_,pack_pass hr⟩
  · intro h
    apply sufficient
    intro F
    obtain ⟨a,ha⟩ := h F
    exact ⟨_,ha⟩

#print axioms MonusTest.pack_pass
#print axioms MonusTest.finite_classification
end MonusTest
