import Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

namespace MonusTest
open scoped Classical
universe u
variable {S : Type u} [Semiring S] {F : Finset (W S)} {c : Prop}

noncomputable instance : Fintype (Ticket F) :=
  Fintype.ofEquiv ((Index F → Lim F) × (Index F → ↥(footprint F) → Lim F))
    ⟨fun p => ⟨p.1,p.2⟩,fun t => (t.cap,t.column),fun _ => rfl,fun _ => rfl⟩

/-- All obligations on a certificate. The only quantifiers in a trial are
over a finite sample or its square. No assumption on an ambient order,
subtraction or a solution to another embedding problem is queried. -/
structure Accept (c : Prop) (t : Ticket F) : Prop where
  base : ∀ i : Index F, t.board.w i (O S) = 0
  reflect : ∀ x y : ↥F, t.board.le x y → ∀ i, t.board.w i x ≤ t.board.w i y
  gate : ∀ x y : ↥F, ∀ i, t.board.w i (plus x y) = t.board.cap i ↔
    t.board.cap i ≤ t.board.w i x + t.board.w i y
  assoc : ∀ x y z : ↥F,
    Seen t.board.le (plus (plus x y) z) (plus x (plus y z))
  left : ∀ x y z : ↥F,
    Seen t.board.le (x.val ++ plus y z) (plus (x.val ++ y.val) (x.val ++ z.val))
  right : ∀ x y z : ↥F,
    Seen t.board.le (plus x y ++ z.val) (plus (x.val ++ z.val) (y.val ++ z.val))
  zeroL : ∀ x : ↥F, Seen t.board.le (O S ++ x.val) (O S)
  zeroR : ∀ x : ↥F, Seen t.board.le (x.val ++ O S) (O S)
  perm : c → ∀ x y : ↥F, Seen t.board.le (x.val ++ y.val) (y.val ++ x.val)
  context : ∀ x y z : ↥F, t.board.le x y →
    t.board.le (x.val ++ z.val) (y.val ++ z.val) ∧
    t.board.le (z.val ++ x.val) (z.val ++ y.val)
  fill : ∀ x y : ↥F, t.board.le x y → t.board.le (plus x (owe y x)) y
  lower : ∀ x y z : ↥F, owe x y ∈ F → plus y z ∈ F →
    (t.board.le (owe x y) z ↔ t.board.le x (plus y z))
  unit : Seen t.board.le (input 1) []
  named_pairs : ∀ x y : ↥F, input (named x.val) ∈ F → input (named y.val) ∈ F →
    Seen t.board.le (input (named x.val + named y.val))
      (plus (input (named x.val)) (input (named y.val))) ∧
    Seen t.board.le (input (named x.val * named y.val))
      (input (named x.val) ++ input (named y.val)) ∧
    (Seen t.board.le (input (named x.val)) (input (named y.val)) → named x.val = named y.val)

theorem accept_iff (t : Ticket F) : Accept c t ↔ Fits c t.board := by
  constructor
  · intro h
    refine ⟨fun i => Nat.le_of_lt_succ (t.cap i).isLt,t.bounded,h.base,
      fun x hx y hy => h.reflect ⟨x,hx⟩ ⟨y,hy⟩,
      fun x hx y hy => h.gate ⟨x,hx⟩ ⟨y,hy⟩,?_⟩
    exact ⟨fun x y z hx hy hz => h.assoc ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩,
      fun x y z hx hy hz => h.left ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩,
      fun x y z hx hy hz => h.right ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩,
      fun x hx => h.zeroL ⟨x,hx⟩,fun x hx => h.zeroR ⟨x,hx⟩,
      fun hc x y hx hy => h.perm hc ⟨x,hx⟩ ⟨y,hy⟩,
      fun x y z hx hy hz => h.context ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩,
      fun x y hx hy => h.fill ⟨x,hx⟩ ⟨y,hy⟩,
      fun x y z hx hy hz => h.lower ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩,h.unit,
      fun a b ha hb => (h.named_pairs ⟨input a,ha⟩ ⟨input b,hb⟩ ha hb).1,
      fun a b ha hb => (h.named_pairs ⟨input a,ha⟩ ⟨input b,hb⟩ ha hb).2.1,
      fun a b ha hb => (h.named_pairs ⟨input a,ha⟩ ⟨input b,hb⟩ ha hb).2.2⟩
  · intro h
    exact ⟨h.base,fun x y => h.reflects _ x.property _ y.property,
      fun x y => h.gate _ x.property _ y.property,
      fun x y z => h.checks.assoc _ _ _ x.property y.property z.property,
      fun x y z => h.checks.left _ _ _ x.property y.property z.property,
      fun x y z => h.checks.right _ _ _ x.property y.property z.property,
      fun x => h.checks.zeroL _ x.property,fun x => h.checks.zeroR _ x.property,
      fun hc x y => h.checks.perm hc _ _ x.property y.property,
      fun x y z => h.checks.context _ _ _ x.property y.property z.property,
      fun x y => h.checks.fill _ _ x.property y.property,
      fun x y z => h.checks.lower _ _ _ x.property y.property z.property,
      h.checks.unit,fun _ _ a b => ⟨h.checks.sum _ _ a b,
        h.checks.times _ _ a b,h.checks.distinct _ _ a b⟩⟩

theorem threshold_criterion :
    Embeds S c ↔ ∀ F : Finset (W S), ∃ t : Ticket F, Accept c t := by
  rw [finite_classification]
  exact forall_congr' fun _ => exists_congr fun t => (accept_iff t).symm

theorem bounded_obstruction :
    ¬Embeds S c ↔ ∃ F : Finset (W S), ∀ t : Ticket F, ¬Accept c t := by
  rw [threshold_criterion]
  simp only [not_forall,not_exists]

#print axioms MonusTest.threshold_criterion
#print axioms MonusTest.bounded_obstruction
end MonusTest
