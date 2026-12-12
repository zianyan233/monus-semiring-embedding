import Words
import Mathlib.Order.Filter.AtTopBot.Finset

namespace MonusTest
open Filter
open scoped Classical
universe u

variable {S : Type u} [Semiring S] {c : Prop}

/-- The additive laws below are consequences of the numerical gate,
not additional operation tables to guess. -/
structure Closed (S : Type u) [Semiring S] (c : Prop) where
  R : Rel S
  refl : ∀ x, R x x
  trans : ∀ {x y z}, R x y → R y z → R x z
  zero : ∀ x, Seen R (plus x (O S)) x
  comm : ∀ x y, Seen R (plus x y) (plus y x)
  more : ∀ x y, R x (plus x y)
  move : ∀ {x y}, R x y → ∀ z, R (plus x z) (plus y z)
  ck : Checks c (fun _ => True) R

/-- Ordinary eventual truth over finite samples suffices. No coherent choice
of the matrices and no ultraproduct of target semirings is required. -/
def eventualRel (r : ∀ F : Finset (W S), Board F) (x y : W S) : Prop :=
  ∀ᶠ F in atTop, (r F).le x y

omit [Semiring S] in
lemma covers (x : W S) : ∀ᶠ F : Finset (W S) in atTop, x ∈ F :=
  (eventually_ge_atTop ({x} : Finset (W S))).mono (fun _ h => Finset.singleton_subset_iff.mp h)

omit [Semiring S] in
lemma eventual_eq {r : ∀ F : Finset (W S), Board F} {x y : W S}
    (h : ∀ᶠ F in atTop, Seen (r F).le x y) : Seen (eventualRel r) x y :=
  ⟨h.mono (fun _ h => h.1), h.mono (fun _ h => h.2)⟩

theorem assemble (h : Passes S c) : Nonempty (Closed S c) := by
  choose r hr using h
  refine ⟨eventualRel r,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    exact Eventually.of_forall (fun _ _ h => h)
  · intro x y z hx hy
    unfold eventualRel at *
    filter_upwards [hx,hy] with F a b i hi
    exact b i (a i hi)
  · intro x
    apply eventual_eq
    filter_upwards [covers x,covers (O S)] with F hx hz
    have e (i : Index F) :
        (r F).w i (plus x (O S)) = (r F).cap i ↔ (r F).w i x = (r F).cap i := by
      rw [(hr F).gate _ hx _ hz i,(hr F).base,Nat.add_zero]
      exact ⟨le_antisymm ((hr F).bound i x),fun h => h.ge⟩
    exact ⟨fun i => (e i).mp,fun i => (e i).mpr⟩
  · intro x y
    apply eventual_eq
    filter_upwards [covers x,covers y] with F hx hy
    have e (i : Index F) :
        (r F).w i (plus x y) = (r F).cap i ↔ (r F).w i (plus y x) = (r F).cap i := by
      rw [(hr F).gate _ hx _ hy i,(hr F).gate _ hy _ hx i,Nat.add_comm]
    exact ⟨fun i => (e i).mp,fun i => (e i).mpr⟩
  · intro x y
    unfold eventualRel
    filter_upwards [covers x,covers y] with F hx hy i he
    exact ((hr F).gate _ hx _ hy i).mpr (he.ge.trans (Nat.le_add_right _ _))
  · intro x y he z
    unfold eventualRel at *
    filter_upwards [covers x,covers y,covers z,he] with F hx hy hz hxy i hi
    exact ((hr F).gate _ hy _ hz i).mpr
      ((((hr F).gate _ hx _ hz i).mp hi).trans
        (Nat.add_le_add_right ((hr F).reflects _ hx _ hy hxy i) _))
  constructor
  · intro x y z _ _ _
    apply eventual_eq
    filter_upwards [covers x,covers y,covers z] with F a b d
    exact (hr F).checks.assoc _ _ _ a b d
  · intro x y z _ _ _
    apply eventual_eq
    filter_upwards [covers x,covers y,covers z] with F a b d
    exact (hr F).checks.left _ _ _ a b d
  · intro x y z _ _ _
    apply eventual_eq
    filter_upwards [covers x,covers y,covers z] with F a b d
    exact (hr F).checks.right _ _ _ a b d
  · intro x _
    apply eventual_eq
    filter_upwards [covers x] with F a
    exact (hr F).checks.zeroL _ a
  · intro x _
    apply eventual_eq
    filter_upwards [covers x] with F a
    exact (hr F).checks.zeroR _ a
  · intro hc x y _ _
    apply eventual_eq
    filter_upwards [covers x,covers y] with F a b
    exact (hr F).checks.perm hc _ _ a b
  · intro x y z _ _ _ he
    unfold eventualRel at *
    have k : ∀ᶠ F in atTop, (r F).le (x++z) (y++z) ∧ (r F).le (z++x) (z++y) := by
      filter_upwards [covers x,covers y,covers z,he] with F a b d hxy
      exact (hr F).checks.context _ _ _ a b d hxy
    exact ⟨k.mono (fun _ e => e.1),k.mono (fun _ e => e.2)⟩
  · intro x y _ _ he
    unfold eventualRel at *
    filter_upwards [covers x,covers y,he] with F a b hxy
    exact (hr F).checks.fill _ _ a b hxy
  · intro x y z _ _ _ _ _
    unfold eventualRel
    have k : ∀ᶠ F in atTop, (r F).le (owe x y) z ↔ (r F).le x (plus y z) := by
      filter_upwards [covers x,covers y,covers z,covers (owe x y),covers (plus y z)]
        with F a b d e j
      exact (hr F).checks.lower _ _ _ a b d e j
    exact ⟨fun h => (k.and h).mono (fun _ e => e.1.mp e.2),
       fun h => (k.and h).mono (fun _ e => e.1.mpr e.2)⟩
  · exact eventual_eq (Eventually.of_forall fun F => (hr F).checks.unit)
  · intro x y _ _
    apply eventual_eq
    filter_upwards [covers (input x),covers (input y)] with F a b
    exact (hr F).checks.sum x y a b
  · intro x y _ _
    apply eventual_eq
    filter_upwards [covers (input x),covers (input y)] with F a b
    exact (hr F).checks.times x y a b
  · intro x y _ _ he
    have he' : ∀ᶠ F in atTop, Seen (r F).le (input x) (input y) := he.1.and he.2
    obtain ⟨F,⟨a,b⟩,d⟩ := (((covers (input x)).and (covers (input y))).and he').exists
    exact (hr F).checks.distinct x y a b d

#print axioms MonusTest.assemble
end MonusTest
