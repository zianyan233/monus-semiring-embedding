import Sharp

/-! Two multiplicative obstructions at the four-element boundary. These
arguments hold inside an arbitrary target, with either multiplication law. -/
namespace MonusTest.Boundary
universe u
variable {B : Type u} [Semiring B] [PartialOrder B]
  [CanonicallyOrderedAdd B] [Sub B] [OrderedSub B]

/-- Cancellation against the smaller of two regular complements. -/
theorem cancel {t p x : B} (hp : Fixed t p) (small : p ≤ t - p)
    (same : p+p = p+x) : p ≤ x := by
  have fp := hp.below (show Fixed t (t-p) from triple t p) small
  have e : t-p-p = t-p-x := by rw [tsub_tsub,tsub_tsub,same]
  calc
    p = t-p-(t-p-p) := fp.symm
    _ = t-p-(t-p-x) := by rw [e]
    _ ≤ x := tsub_tsub_le

def gap (B : Type u) [Semiring B] [Sub B] := (1:B)+1-1

omit [CanonicallyOrderedAdd B] in
theorem gap_le : gap B ≤ 1 := by
  exact tsub_le_iff_left.mpr le_rfl

theorem gap_sum : (1:B)+gap B=1+1 := add_tsub_cancel_of_le le_self_add

theorem gap_small : gap B ≤ (1:B)+1-gap B := by
  change (1:B)+1-1 ≤ _
  apply tsub_le_iff_left.mpr
  calc
    (1:B)+1 = gap B + (1+1-gap B) :=
      (add_tsub_cancel_of_le (gap_le.trans le_self_add)).symm
    _ ≤ 1 + (1+1-gap B) := add_le_add gap_le le_rfl

/-- The gap between the unit and its double is multiplicatively idempotent. -/
theorem gap_sq : gap B * gap B = gap B := by
  refine le_antisymm (((mul_compare gap_le (gap B)).1).trans_eq (one_mul _)) ?_
  apply cancel (t := (1:B)+1) (show Fixed ((1:B)+1) (gap B) from triple (1+1) 1)
    gap_small
  simpa only [add_mul,one_mul] using congrArg (fun x : B => x * gap B) gap_sum.symm

theorem nilpotent {a : B} (plus : (1:B)+a = 1+1) (sq : a*a=0) :
    (1:B)+1=1 := by
  have h : gap B ≤ a := tsub_le_iff_left.mpr plus.ge
  have h0 : gap B ≤ 0 := by
    calc
      gap B = gap B * gap B := gap_sq.symm
      _ ≤ a * gap B := (mul_compare h _).1
      _ ≤ a * a := (mul_compare h _).2
      _ = 0 := sq
  have hz : gap B = 0 := le_antisymm h0 zero_le
  rw [←gap_sum,hz,add_zero]

/-- At a saturated double, a square root between one and two must be two. -/
theorem square_top {a : B} (lo : 1 ≤ a) (hi : a ≤ 1+1)
    (stable : (1:B)+1+1=1+1) (sq : a*a=1+1) : a = 1+1 := by
  let x := a - 1
  have e : 1+x = a := add_tsub_cancel_of_le lo
  have xp : x ≤ gap B := tsub_le_tsub_right hi _
  have x1 : x ≤ 1 := xp.trans gap_le
  have x2 : x*x ≤ x := ((mul_compare x1 x).1).trans_eq (one_mul x)
  have s : x+x+x=x+x := by
    simpa only [add_mul,one_mul] using congrArg (fun z : B => z*x) stable
  have hp : gap B ≤ x+x := by
    apply tsub_le_iff_left.mpr
    calc
      (1:B)+1 = a*a := sq.symm
      _ = (1+x)*(1+x) := by rw [e]
      _ = (1+x)+(x+x*x) := by rw [add_mul,one_mul,mul_add,mul_one]
      _ ≤ (1+x)+(x+x) := add_le_add le_rfl (add_le_add le_rfl x2)
      _ = 1+(x+x) := by rw [←add_assoc,add_assoc (1:B),add_assoc (1:B),s]
  have px : gap B ≤ x := by
    apply cancel (t := (1:B)+1) (show Fixed ((1:B)+1) (gap B) from triple (1+1) 1)
      gap_small
    refine le_antisymm ?_ (add_le_add le_rfl xp)
    calc
      gap B + gap B ≤ x+x+(x+x) := add_le_add hp hp
      _ = x+x := by rw [←add_assoc,s,s]
      _ ≤ gap B+x := add_le_add xp le_rfl
  rw [←e,le_antisymm xp px,gap_sum]

/-- In a four-element diamond with a non-idempotent additive unit,
only the idempotent square of the other atom can survive embedding. -/
theorem atom_square {A : Type u} [Semiring A] {c : Prop} (h : Embeds A c)
    {a : A} (ae : a ≠ 1) (atop : a ≠ 1+1) (te : (1:A)+1 ≠ 1)
    (plus : 1+a=1+1) (stable : (1:A)+1+1=1+1) (absorb : 1+1+a=1+1)
    (cases : a*a=0 ∨ a*a=1 ∨ a*a=a ∨ a*a=1+1) : a*a=a := by
  obtain ⟨B,s,o,k,d,j,f,hf,_⟩ := h
  have p : 1+f a = 1+1 := by
    simpa only [map_add,map_one] using congrArg f plus
  have s3 : (1:B)+1+1=1+1 := by
    simpa only [map_add,map_one] using congrArg f stable
  have t : 1+1+f a=1+1 := by
    simpa only [map_add,map_one] using congrArg f absorb
  have eq : f a + f a = f a + f a * f a := by
    simpa only [add_mul,one_mul] using congrArg (fun b : B => b * f a) p.symm
  rcases cases with nil | inv | idem | high
  · have sq : f a * f a = 0 := by rw [←map_mul,nil,map_zero]
    exact False.elim (te (hf (by rw [map_add,map_one,nilpotent p sq])))
  · have sq : f a * f a = 1 := by rw [←map_mul,inv,map_one]
    have dd : f a + f a = 1+1 := by rw [eq,sq,add_comm,p]
    exact False.elim (ae (hf (by rw [map_one,involution dd s3 sq])))
  · exact idem
  · have sq : f a * f a = 1+1 := by rw [←map_mul,high,map_add,map_one]
    have dd : f a + f a = 1+1 := by rw [eq,sq,add_comm,t]
    have ub : f a ≤ 1+1 := le_add_self.trans_eq p
    have top := square_top (unit_le dd s3) ub s3 sq
    exact False.elim (atop (hf (by rw [map_add,map_one,top])))

#print axioms atom_square
#print axioms cancel
#print axioms gap_sq
#print axioms nilpotent
#print axioms square_top
end MonusTest.Boundary
