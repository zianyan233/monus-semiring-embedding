import Ranks
import Mathlib.Algebra.Ring.Hom.Defs

namespace MonusTest
universe u v

/-- A column label is a word in named elements and two kinds of fresh letters.
Juxtaposition (not an unknown table) represents multiplication. -/
inductive Letter (S : Type u)
  | given (a : S)
  | merge (x y : List (Letter S))
  | shadow (x y : List (Letter S))

abbrev W (S : Type u) := List (Letter S)
variable {S : Type u} {B : Type v}

def input (a : S) : W S := [.given a]
def plus (x y : W S) : W S := [.merge x y]
def owe (x y : W S) : W S := [.shadow x y]
def O (S : Type u) [Zero S] := input (0:S)

section
variable [Semiring S] [Semiring B] [Sub B] (f : S →+* B)
mutual
def score : W S → B
  | [] => 1
  | a::l => letterScore a * score l
def letterScore : Letter S → B
  | .given a => f a
  | .merge a b => score a + score b
  | .shadow a b => score a - score b
end

@[simp] theorem score_empty : score f [] = 1 := by rw [score]

@[simp] theorem score_input (a : S) : score f (input a) = f a := by
  simp [input,score,letterScore]

@[simp] theorem score_O : score f (O S) = 0 := by simp [O]

@[simp] theorem score_plus (x y : W S) :
    score f (plus x y) = score f x + score f y := by simp [plus,score,letterScore]

@[simp] theorem score_owe (x y : W S) :
    score f (owe x y) = score f x - score f y := by simp [owe,score,letterScore]

@[simp] theorem score_mul (x y : W S) :
    score f (x ++ y) = score f x * score f y := by
  induction x with
  | nil => simp
  | cons a x ih => simp [score,ih,mul_assoc]
end

/-- c = True requests a commutative target. c = False makes no extra
assumption. The target is no larger in universe level than the input. -/
def Embeds (S : Type u) [Semiring S] (c : Prop := False) : Prop :=
  ∃ (B : Type u) (_ : Semiring B) (_ : PartialOrder B) (_ : CanonicallyOrderedAdd B)
    (_ : Sub B) (_ : OrderedSub B) (f : S →+* B), Function.Injective f ∧
    (c → ∀ x y : B, x * y = y * x)

abbrev Rel (S : Type u) := W S → W S → Prop

def Seen {S : Type u} (R : Rel S) (x y : W S) := R x y ∧ R y x

variable [Semiring S]

/-- Boolean tests on the inclusion of row supports. The guarded arguments
come from a finite sample; the displayed output words are also observed.
Shadow letters have no a priori mathematical meaning. -/
structure Checks (c : Prop) (P : W S → Prop) (R : Rel S) : Prop where
  assoc : ∀ x y z, P x → P y → P z →
    Seen R (plus (plus x y) z) (plus x (plus y z))
  left : ∀ x y z, P x → P y → P z →
    Seen R (x ++ plus y z) (plus (x ++ y) (x ++ z))
  right : ∀ x y z, P x → P y → P z →
    Seen R (plus x y ++ z) (plus (x ++ z) (y ++ z))
  zeroL : ∀ x, P x → Seen R (O S ++ x) (O S)
  zeroR : ∀ x, P x → Seen R (x ++ O S) (O S)
  perm : c → ∀ x y, P x → P y → Seen R (x ++ y) (y ++ x)
  context : ∀ x y z, P x → P y → P z → R x y →
    R (x ++ z) (y ++ z) ∧ R (z ++ x) (z ++ y)
  fill : ∀ x y, P x → P y → R x y → R (plus x (owe y x)) y
  lower : ∀ x y z, P x → P y → P z → P (owe x y) → P (plus y z) →
    (R (owe x y) z ↔ R x (plus y z))
  unit : Seen R (input 1) []
  sum : ∀ a b : S, P (input a) → P (input b) →
    Seen R (input (a+b)) (plus (input a) (input b))
  times : ∀ a b : S, P (input a) → P (input b) →
    Seen R (input (a*b)) (input a ++ input b)
  distinct : ∀ a b : S, P (input a) → P (input b) →
    Seen R (input a) (input b) → a = b

abbrev Index (F : Finset (W S)) := (↥F) × (↥F)

structure Board (F : Finset (W S)) where
  cap : Index F → ℕ
  w : Index F → W S → ℕ

variable {F : Finset (W S)}

def Board.le (r : Board F) (a b : W S) := ∀ i, r.w i a = r.cap i → r.w i b = r.cap i

/-- Heights are bounded explicitly. Only a finite set of entries is tested:
the sample and the finitely many words displayed here and in Checks.
Unused entries can always be set to zero. -/
structure Fits (c : Prop) (r : Board F) : Prop where
  size : ∀ i, r.cap i ≤ 2 * (F.card+1)
  bound : ∀ i x, r.w i x ≤ r.cap i
  base : ∀ i, r.w i (O S) = 0
  reflects : ∀ x ∈ F, ∀ y ∈ F, r.le x y → ∀ i, r.w i x ≤ r.w i y
  gate : ∀ x ∈ F, ∀ y ∈ F, ∀ i,
    r.w i (plus x y) = r.cap i ↔ r.cap i ≤ r.w i x + r.w i y
  checks : Checks c (fun x => x ∈ F) r.le

def Passes (S : Type u) [Semiring S] (c : Prop := False) : Prop :=
  ∀ F : Finset (W S), ∃ r : Board F, Fits c r

end MonusTest
