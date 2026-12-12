import Words
import Mathlib.Data.Fintype.Card

/-! A four-element proper subreduct. The larger semiring is the product of
the Boolean semiring and the nonnegative integers capped at two. The
inclusion reflects the natural order as well as preserving both operations. -/

namespace MonusTest.Proper

inductive Six | z | gap | a | flag | e | t deriving DecidableEq
namespace Six

def bit : Six → ℕ
  | z | gap | a => 0
  | flag | e | t => 1

def level : Six → ℕ
  | z | flag => 0
  | gap | e => 1
  | a | t => 2

def cap : ℕ → ℕ → Six
  | 0, 0 => z
  | 0, 1 => gap
  | 0, _ => a
  | _, 0 => flag
  | _, 1 => e
  | _, _ => t

instance : Fintype Six where
  elems := {z,gap,a,flag,e,t}
  complete x := by cases x <;> simp

instance : Zero Six := ⟨z⟩
instance : One Six := ⟨e⟩
instance : Add Six := ⟨fun x y => cap (bit x + bit y) (level x + level y)⟩
instance : Mul Six := ⟨fun x y => cap (bit x * bit y) (level x * level y)⟩
instance : Sub Six := ⟨fun x y => cap (bit x - bit y) (level x - level y)⟩
instance : LE Six := ⟨fun x y => bit x ≤ bit y ∧ level x ≤ level y⟩
instance : DecidableLE Six := fun x y =>
  inferInstanceAs (Decidable (bit x ≤ bit y ∧ level x ≤ level y))

instance : AddCommMonoid Six where
  nsmul := nsmulRec
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_zero := by decide

instance : Monoid Six where
  npow := npowRec
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide

instance : CommSemiring Six where
  natCast := Nat.unaryCast
  zero_mul := by decide
  mul_zero := by decide
  mul_comm := by decide
  left_distrib := by decide
  right_distrib := by decide

instance : PartialOrder Six where
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : CanonicallyOrderedAdd Six where
  le_self_add := by decide
  le_add_self := by decide
  exists_add_of_le := by
    have h : ∀ x y : Six, x ≤ y → ∃ d, y=x+d := by decide
    exact fun {x y} => h x y

instance : OrderedSub Six where
  tsub_le_iff_right := by decide

end Six

inductive Small | z | e | a | t deriving DecidableEq
namespace Small

instance : Fintype Small where
  elems := {z,e,a,t}
  complete x := by cases x <;> simp

instance : Zero Small := ⟨z⟩
instance : One Small := ⟨e⟩
instance : Add Small := ⟨fun x y =>
  if x=z then y else if y=z then x else if x=a ∧ y=a then a else t⟩
instance : Mul Small := ⟨fun x y =>
  if x=z ∨ y=z then z else if x=e then y else if y=e then x else
  if x=a ∨ y=a then a else t⟩

instance : AddCommMonoid Small where
  nsmul := nsmulRec
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_zero := by decide

instance : Monoid Small where
  npow := npowRec
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide

instance : CommSemiring Small where
  natCast := Nat.unaryCast
  zero_mul := by decide
  mul_zero := by decide
  mul_comm := by decide
  left_distrib := by decide
  right_distrib := by decide

def send : Small → Six
  | z => .z
  | e => .e
  | a => .a
  | t => .t

def inclusion : Small →+* Six where
  toFun := send
  map_zero' := rfl
  map_one' := rfl
  map_add' := by decide
  map_mul' := by decide

theorem faithful : Function.Injective inclusion := by
  have h : ∀ x y : Small, send x = send y → x=y := by decide
  exact fun {x y} => h x y

theorem not_closed : inclusion a - inclusion e = Six.gap ∧
    ∀ x, inclusion x ≠ Six.gap := by decide

/-- The internal dual residual a minus e does not exist: e and a are
both candidates, while their only common lower bound is zero. -/
theorem no_least : ¬∃ r : Small, ∀ x : Small,
    (∃ u, x=r+u) ↔ (∃ v, x+e=a+v) := by decide

def Internal (X : Type) [Semiring X] : Prop :=
  ∃ (_ : PartialOrder X) (_ : CanonicallyOrderedAdd X) (_ : Sub X), OrderedSub X

theorem missing : ¬Internal Small := by
  rintro ⟨o,k,d,s⟩
  apply no_least
  refine ⟨a-e,fun x => ?_⟩
  rw [←le_iff_exists_add, ←le_iff_exists_add]
  exact tsub_le_iff_right

instance : LE Small := ⟨fun x y => x=z ∨ y=t ∨ x=y⟩
instance : DecidableLE Small := fun x y =>
  inferInstanceAs (Decidable (x=z ∨ y=t ∨ x=y))

instance : PartialOrder Small where
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : CanonicallyOrderedAdd Small where
  le_self_add := by decide
  le_add_self := by decide
  exists_add_of_le := by
    have h : ∀ x y : Small, x ≤ y → ∃ d, y=x+d := by decide
    exact fun {x y} => h x y

theorem reflects : ∀ x y : Small, inclusion x ≤ inclusion y ↔ x ≤ y := by decide

theorem size : Fintype.card Small = 4 ∧ Fintype.card Six = 6 := by decide

theorem proper : Embeds Small True ∧ ¬Internal Small :=
  ⟨⟨Six,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inclusion,faithful,fun _ => mul_comm⟩,missing⟩

end Small
#print axioms Small.not_closed
#print axioms Small.no_least
#print axioms Small.reflects
#print axioms Small.size
#print axioms Small.proper
end MonusTest.Proper
