import Sharp

/-! Keep the full addition table, zero and unit of Four. A change to
one single entry of multiplication reverses the embedding verdict. -/
namespace MonusTest.Twin

inductive Digit | lo | mid | hi deriving DecidableEq
namespace Digit

def val : Digit → ℕ
  | lo => 0
  | mid => 1
  | hi => 2

def cap : ℕ → Digit
  | 0 => lo
  | 1 => mid
  | _ => hi

instance : Fintype Digit where
  elems := {lo,mid,hi}
  complete x := by cases x <;> simp

instance : Zero Digit := ⟨lo⟩
instance : One Digit := ⟨mid⟩
instance : Add Digit := ⟨fun i j => cap (val i + val j)⟩
instance : Mul Digit := ⟨fun i j => cap (val i * val j)⟩
instance : Sub Digit := ⟨fun i j => cap (val i - val j)⟩
instance : LE Digit := ⟨fun i j => val i ≤ val j⟩
instance : DecidableLE Digit := fun i j => inferInstanceAs (Decidable (val i ≤ val j))

instance : AddCommMonoid Digit where
  nsmul := nsmulRec
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_zero := by decide

instance : Monoid Digit where
  npow := npowRec
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide

instance : CommSemiring Digit where
  natCast := Nat.unaryCast
  zero_mul := by decide
  mul_zero := by decide
  mul_comm := by decide
  left_distrib := by decide
  right_distrib := by decide

instance : PartialOrder Digit where
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : CanonicallyOrderedAdd Digit where
  le_self_add := by decide
  le_add_self := by decide
  exists_add_of_le := by
    have h : ∀ i j : Digit, i ≤ j → ∃ d, j=i+d := by decide
    exact fun {i j} => h i j

instance : OrderedSub Digit where
  tsub_le_iff_right := by decide

end Digit

structure Grid where
  left : Digit
  right : Digit
  deriving DecidableEq

namespace Grid

instance : Zero Grid := ⟨⟨0,0⟩⟩
instance : One Grid := ⟨⟨1,1⟩⟩
instance : Add Grid := ⟨fun x y => ⟨x.left+y.left,x.right+y.right⟩⟩
instance : Mul Grid := ⟨fun x y => ⟨x.left*y.left,x.right*y.right⟩⟩
instance : Sub Grid := ⟨fun x y => ⟨x.left-y.left,x.right-y.right⟩⟩
instance : LE Grid := ⟨fun x y => x.left ≤ y.left ∧ x.right ≤ y.right⟩
instance : DecidableLE Grid := fun x y =>
  inferInstanceAs (Decidable (x.left ≤ y.left ∧ x.right ≤ y.right))

theorem eq {x y : Grid} (a : x.left=y.left) (b : x.right=y.right) : x=y := by
  cases x
  cases y
  simp_all

instance : AddCommMonoid Grid where
  nsmul := nsmulRec
  add_assoc x y z := eq (add_assoc x.left y.left z.left) (add_assoc x.right y.right z.right)
  add_comm x y := eq (add_comm x.left y.left) (add_comm x.right y.right)
  zero_add x := eq (zero_add x.left) (zero_add x.right)
  add_zero x := eq (add_zero x.left) (add_zero x.right)

instance : Monoid Grid where
  npow := npowRec
  mul_assoc x y z := eq (mul_assoc x.left y.left z.left) (mul_assoc x.right y.right z.right)
  one_mul x := eq (one_mul x.left) (one_mul x.right)
  mul_one x := eq (mul_one x.left) (mul_one x.right)

instance : CommSemiring Grid where
  natCast := Nat.unaryCast
  zero_mul x := eq (zero_mul x.left) (zero_mul x.right)
  mul_zero x := eq (mul_zero x.left) (mul_zero x.right)
  mul_comm x y := eq (mul_comm x.left y.left) (mul_comm x.right y.right)
  left_distrib x y z := eq (mul_add x.left y.left z.left) (mul_add x.right y.right z.right)
  right_distrib x y z := eq (add_mul x.left y.left z.left) (add_mul x.right y.right z.right)

instance : PartialOrder Grid where
  le_refl _ := ⟨le_rfl,le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1,h.2.trans k.2⟩
  le_antisymm _ _ h k := eq (le_antisymm h.1 k.1) (le_antisymm h.2 k.2)

instance : CanonicallyOrderedAdd Grid where
  le_self_add _ _ := ⟨le_self_add,le_self_add⟩
  le_add_self _ _ := ⟨le_add_self,le_add_self⟩
  exists_add_of_le := by
    intro x y h
    obtain ⟨a,ha⟩ := exists_add_of_le h.1
    obtain ⟨b,hb⟩ := exists_add_of_le h.2
    exact ⟨⟨a,b⟩,eq ha hb⟩

instance : OrderedSub Grid where
  tsub_le_iff_right _ _ _ :=
    ⟨fun h => ⟨tsub_le_iff_right.mp h.1,tsub_le_iff_right.mp h.2⟩,
     fun h => ⟨tsub_le_iff_right.mpr h.1,tsub_le_iff_right.mpr h.2⟩⟩

end Grid

inductive Variant | z | e | a | t deriving DecidableEq
open Variant

instance : Fintype Variant where
  elems := {z,e,a,t}
  complete x := by cases x <;> simp

instance : Zero Variant := ⟨z⟩
instance : One Variant := ⟨e⟩
instance : Add Variant := ⟨fun x y => if x=z then y else if y=z then x else t⟩
instance : Mul Variant := ⟨fun x y =>
  if x=z ∨ y=z then z else if x=e then y else
  if y=e then x else if x=a ∧ y=a then a else t⟩

instance : AddCommMonoid Variant where
  nsmul := nsmulRec
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_zero := by decide

instance : Monoid Variant where
  npow := npowRec
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide

instance : CommSemiring Variant where
  natCast := Nat.unaryCast
  zero_mul := by decide
  mul_zero := by decide
  mul_comm := by decide
  left_distrib := by decide
  right_distrib := by decide

def rename : Variant → Four
  | z => .z
  | e => .e
  | a => .a
  | t => .t

theorem same_data :
    Function.Bijective rename ∧ rename 0=0 ∧ rename 1=1 ∧
    (∀ x y, rename (x+y) = rename x + rename y) ∧
    (∀ x y, rename (x*y) ≠ rename x * rename y ↔ x = a ∧ y = a) := by
  have inj : ∀ x y : Variant, rename x = rename y → x = y := by decide
  exact ⟨⟨fun {x y} => inj x y,by unfold Function.Surjective; decide⟩,
    rfl,rfl,by decide,by decide⟩

open Digit

def send : Variant → Grid
  | z => ⟨lo,lo⟩
  | e => ⟨mid,mid⟩
  | a => ⟨mid,hi⟩
  | t => ⟨hi,hi⟩

def inclusion : Variant →+* Grid where
  toFun := send
  map_zero' := rfl
  map_one' := rfl
  map_add' := by decide
  map_mul' := by decide

theorem separation : Embeds Variant True ∧ ¬Embeds Four False := by
  have inj : ∀ x y, send x = send y → x = y := by decide
  exact ⟨⟨Grid,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inclusion,fun {x y} => inj x y,fun _ => mul_comm⟩, Four.impossible False⟩

/-- The required embedding is algebraic. In this example the natural order
on the image inside the target has an extra comparison. -/
theorem extra : inclusion 1 ≤ inclusion a ∧ ¬∃ x, a=1+x := by decide

#print axioms same_data
#print axioms separation
#print axioms extra
end MonusTest.Twin
