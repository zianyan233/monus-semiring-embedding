import Necessity
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max


namespace MonusTest
universe u
open scoped Classical

/-- An order consequence of the two-summand gates in every monus reduct. -/
theorem midpoint {A : Type u} [AddCommMonoid A] [PartialOrder A] [CanonicallyOrderedAdd A]
    [Sub A] [OrderedSub A] {z x y : A} (hx : z ≤ x+x) (hy : z ≤ y+y) : z ≤ x+y := by
  by_contra h
  let s : Finset A := {0,x,y}
  have h0 : (0:A) ∈ s := by simp [s]
  have h1 : x ∈ s := by simp [s]
  have h2 : y ∈ s := by simp [s]
  obtain ⟨c,w,_,_,b,m,hz,hxy,g⟩ := row s h0 h
  have xx := (g x h1 x h1).mp (le_antisymm (b _) (hz.ge.trans (m hx)))
  have yy := (g y h2 y h2).mp (le_antisymm (b _) (hz.ge.trans (m hy)))
  exact hxy.ne ((g x h1 y h2).mpr (by omega))

/-- Coincidence of the doubled values, together with saturation at two,
forces the original element above the unit. -/
theorem unit_le {B : Type u} [Semiring B] [PartialOrder B] [CanonicallyOrderedAdd B]
    [Sub B] [OrderedSub B] {a : B}
    (h2 : a + a = 1 + 1) (h3 : (1:B) + 1 + 1 = 1 + 1) : 1 ≤ a := by
  let r := 1 - a
  let v := 1 - r
  have hr : r ≤ a := tsub_le_iff_left.mpr (h2.ge.trans' le_self_add)
  have hv : v ≤ a := tsub_tsub_le
  have hsum : r + v = 1 := add_tsub_cancel_of_le tsub_le_self
  have hrv : r ≤ v := tsub_le_iff_left.mpr (hsum.ge.trans (add_le_add hr le_rfl))
  have d (w : B) : a*w + a*w = w+w := by
    rw [← add_mul,h2,add_mul,one_mul]
  have small : r+r ≤ a := by
    have k : r+r ≤ a*r + a*v :=
      midpoint (d r).ge ((add_le_add hrv hrv).trans_eq (d v).symm)
    rwa [← mul_add,hsum,mul_one] at k
  have sat : r+r+r = r+r := by
    simpa only [add_mul,one_mul] using congrArg (fun u : B => u * r) h3
  have absorb : a+r=a := by
    obtain ⟨b,hb⟩ := exists_add_of_le small
    calc
      a+r = (r+r+b)+r := by rw [← hb]
      _ = r+r+r+b := by rw [add_right_comm]
      _ = a := by rw [sat,← hb]
  exact (show 1 ≤ a+r from le_add_tsub).trans_eq absorb

/-- The unit cannot have a nontrivial involutive partner with these
saturated additive equations, even when the target is noncommutative. -/
theorem involution {B : Type u} [Semiring B] [PartialOrder B] [CanonicallyOrderedAdd B]
    [Sub B] [OrderedSub B] {a : B}
    (h2 : a + a = 1 + 1) (h3 : (1:B) + 1 + 1 = 1 + 1) (hs : a * a = 1) : a = 1 := by
  have lo := unit_le h2 h3
  have hi := (mul_compare lo a).1
  rw [one_mul,hs] at hi
  exact le_antisymm hi lo

inductive Four | z | e | a | t deriving DecidableEq
namespace Four

instance : Fintype Four where
  elems := {z,e,a,t}
  complete x := by cases x <;> simp

instance : Zero Four := ⟨z⟩
instance : One Four := ⟨e⟩
instance : Add Four := ⟨fun x y => if x = z then y else if y = z then x else t⟩
instance : Mul Four := ⟨fun x y =>
  if x = z ∨ y = z then z else if x = e then y else
  if y = e then x else if x = a ∧ y = a then e else t⟩

instance : AddCommMonoid Four where
  nsmul := nsmulRec
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_zero := by decide

instance : Monoid Four where
  npow := npowRec
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide

instance : CommSemiring Four where
  natCast := Nat.unaryCast
  zero_mul := by decide
  mul_zero := by decide
  mul_comm := by decide
  left_distrib := by decide
  right_distrib := by decide

instance : LE Four := ⟨fun x y => x=z ∨ y=t ∨ x=y⟩
instance : DecidableLE Four := fun x y => inferInstanceAs (Decidable (x=z ∨ y=t ∨ x=y))

instance : PartialOrder Four where
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : CanonicallyOrderedAdd Four where
  le_add_self := by decide
  le_self_add := by decide
  exists_add_of_le := by
    have h : ∀ x y : Four, x ≤ y → ∃ w, y=x+w := by decide
    exact fun {x y} => h x y

theorem cardinal : Fintype.card Four = 4 := by decide

theorem impossible (c : Prop) : ¬Embeds Four c := by
  rintro ⟨B,s,o,k,d,j,f,hf,_⟩
  have h2 : f a + f a = 1 + 1 := by
    simpa only [map_add,map_one] using congrArg f (show a+a=(1:Four)+1 by rfl)
  have h3 : (1:B) + 1 + 1 = 1 + 1 := by
    simpa only [map_add,map_one] using congrArg f (show (1:Four)+1+1=1+1 by rfl)
  have hs : f a * f a = 1 := by
    simpa only [map_mul,map_one] using congrArg f (show a*a=(1:Four) by rfl)
  exact (show a ≠ (1:Four) by decide) (hf ((involution h2 h3 hs).trans (map_one f).symm))
end Four

section Small
variable {A : Type u} [AddCommMonoid A] [PartialOrder A] [CanonicallyOrderedAdd A] [Fintype A]

lemma total_of_small (n : Fintype.card A ≤ 3) (x y : A) : x ≤ y ∨ y ≤ x := by
  by_contra! h
  have hx : x ≠ 0 := fun e => h.1 (e.le.trans zero_le)
  have hy : y ≠ 0 := fun e => h.2 (e.le.trans zero_le)
  have hxy : x ≠ y := fun e => h.1 e.le
  have hq : x+y ≠ 0 := fun e => hx (le_antisymm (le_self_add.trans_eq e) zero_le)
  have h1 : x+y ≠ x := fun e => h.2 (le_add_self.trans_eq e)
  have h2 : x+y ≠ y := fun e => h.1 (le_self_add.trans_eq e)
  have hm := (Finset.card_le_univ ({x+y,x,y,0} : Finset A)).trans n
  simp [h1,h2,hq,hx,hy,hxy] at hm

theorem small_monus (n : Fintype.card A ≤ 3) :
    ∃ _ : Sub A, OrderedSub A := by
  let d (x : A) := (Finset.univ.filter (fun y => y ≤ x)).card
  have strict {x y : A} (h : x ≤ y) (k : ¬y ≤ x) : d x < d y := by
    apply Finset.card_lt_card
    constructor
    · intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2.trans h⟩
    · intro t
      exact k (Finset.mem_filter.mp (t (Finset.mem_filter.mpr ⟨Finset.mem_univ y,le_rfl⟩))).2
  have sub (x y : A) : ∃ w, ∀ z, w ≤ z ↔ x ≤ z + y := by
    let f := Finset.univ.filter (fun z => x ≤ z+y)
    have h : f.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_self_add⟩⟩
    obtain ⟨w,hw,hw'⟩ := Finset.exists_min_image f d h
    refine ⟨w,fun z => ⟨fun k => (Finset.mem_filter.mp hw).2.trans (add_le_add k le_rfl),?_⟩⟩
    intro k
    by_contra t
    exact (strict ((total_of_small n w z).resolve_left t) t).not_ge
      (hw' z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k⟩))
  choose op hop using sub
  let s : Sub A := ⟨op⟩
  exact ⟨s,⟨hop⟩⟩

end Small

#print axioms MonusTest.midpoint
#print axioms MonusTest.unit_le
#print axioms MonusTest.involution
#print axioms MonusTest.Four.impossible
#print axioms MonusTest.small_monus
end MonusTest
