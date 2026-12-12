import Assembly
import Necessity

namespace MonusTest
universe u
variable {S : Type u} [Semiring S] {c : Prop}

namespace Closed
variable (H : Closed S c) {x y z d : W S}

theorem add_mono (h : H.R x y) (k : H.R z d) :
    H.R (plus x z) (plus y d) :=
  H.trans (H.move h z) (H.trans (H.comm y z).1 (H.trans (H.move k y) (H.comm d y).1))

theorem mul_mono (h : H.R x y) (k : H.R z d) :
    H.R (x ++ z) (y ++ d) :=
  H.trans (H.ck.context x y z trivial trivial trivial h).1
    (H.ck.context z d y trivial trivial trivial k).2

theorem adj (x y z : W S) : H.R (owe x y) z ↔ H.R x (plus y z) :=
  H.ck.lower x y z trivial trivial trivial trivial trivial

theorem sub_mono (h : H.R x y) (k : H.R d z) :
    H.R (owe x z) (owe y d) :=
  (H.adj ..).mpr (H.trans h (H.trans ((H.adj ..).mp (H.refl (owe y d)))
    (H.add_mono k (H.refl _))))

def rel : Setoid (W S) where
  r := Seen H.R
  iseqv := ⟨fun x => ⟨H.refl x,H.refl x⟩, fun h => ⟨h.2,h.1⟩,
    fun h k => ⟨H.trans h.1 k.1,H.trans k.2 h.2⟩⟩

def Q := Quotient H.rel

def project (x : W S) : H.Q := Quotient.mk H.rel x

theorem sound {H : Closed S c} {x y : W S} (h : Seen H.R x y) :
    H.project x = H.project y := Quotient.sound (s := H.rel) h

protected def lift (op : W S → W S → W S)
    (h : ∀ x y z d, Seen H.R x z → Seen H.R y d → Seen H.R (op x y) (op z d)) :
    H.Q → H.Q → H.Q :=
  Quotient.lift₂ (s₁ := H.rel) (s₂ := H.rel)
    (fun a b => H.project (op a b)) (fun a b a' b' h1 h2 => sound (h a b a' b' h1 h2))

instance : Add H.Q := ⟨H.lift plus (fun _ _ _ _ a b =>
  ⟨H.add_mono a.1 b.1,H.add_mono a.2 b.2⟩)⟩
instance : Mul H.Q := ⟨H.lift List.append (fun _ _ _ _ a b =>
  ⟨H.mul_mono a.1 b.1,H.mul_mono a.2 b.2⟩)⟩
instance : Sub H.Q := ⟨H.lift owe (fun _ _ _ _ a b =>
  ⟨H.sub_mono a.1 b.2,H.sub_mono a.2 b.1⟩)⟩
instance : Zero H.Q := ⟨H.project (O S)⟩
instance : One H.Q := ⟨H.project []⟩

instance : LE H.Q where
  le := Quotient.lift₂ (s₁ := H.rel) (s₂ := H.rel) H.R (by
    intro a b x y h k
    change Seen H.R a x at h
    change Seen H.R b y at k
    exact propext ⟨fun r => H.trans h.2 (H.trans r k.1),
      fun r => H.trans h.1 (H.trans r k.2)⟩)

theorem surj : Function.Surjective H.project :=
  fun q => Quotient.inductionOn (s := H.rel) q (fun x => ⟨x,rfl⟩)

instance : PartialOrder H.Q where
  le_refl a := by
    obtain ⟨x,rfl⟩ := H.surj a
    exact H.refl x
  le_trans a b d := by
    obtain ⟨x,rfl⟩ := H.surj a
    obtain ⟨y,rfl⟩ := H.surj b
    obtain ⟨z,rfl⟩ := H.surj d
    exact fun h k => H.trans (x := x) (y := y) (z := z) h k
  le_antisymm a b := by
    obtain ⟨x,rfl⟩ := H.surj a
    obtain ⟨y,rfl⟩ := H.surj b
    exact fun h k => sound (H := H) (x := x) (y := y) ⟨h,k⟩

instance : AddCommMonoid H.Q where
  nsmul := nsmulRec
  add_assoc a b d := by
    obtain ⟨x,rfl⟩ := H.surj a
    obtain ⟨y,rfl⟩ := H.surj b
    obtain ⟨z,rfl⟩ := H.surj d
    exact sound (H.ck.assoc x y z trivial trivial trivial)
  zero_add a := by
    obtain ⟨x,rfl⟩ := H.surj a
    exact (sound (H.comm (O S) x)).trans (sound (H.zero x))
  add_zero a := by
    obtain ⟨x,rfl⟩ := H.surj a
    exact sound (H.zero x)
  add_comm a b := by
    obtain ⟨x,rfl⟩ := H.surj a
    obtain ⟨y,rfl⟩ := H.surj b
    exact sound (H.comm x y)

instance : Monoid H.Q where
  npow := npowRec
  mul_assoc a b d := by
    obtain ⟨x,rfl⟩ := H.surj a
    obtain ⟨y,rfl⟩ := H.surj b
    obtain ⟨z,rfl⟩ := H.surj d
    exact congrArg H.project (List.append_assoc x y z)
  mul_one a := by
    obtain ⟨x,rfl⟩ := H.surj a
    exact congrArg H.project (List.append_nil x)
  one_mul a := by
    obtain ⟨x,rfl⟩ := H.surj a
    rfl

instance : Semiring H.Q where
  natCast := Nat.unaryCast
  zero_mul a := by
    obtain ⟨x,rfl⟩ := H.surj a
    exact sound (H.ck.zeroL x trivial)
  mul_zero a := by
    obtain ⟨x,rfl⟩ := H.surj a
    exact sound (H.ck.zeroR x trivial)
  left_distrib a b d := by
    obtain ⟨x,rfl⟩ := H.surj a
    obtain ⟨y,rfl⟩ := H.surj b
    obtain ⟨z,rfl⟩ := H.surj d
    exact sound (H.ck.left x y z trivial trivial trivial)
  right_distrib a b d := by
    obtain ⟨x,rfl⟩ := H.surj a
    obtain ⟨y,rfl⟩ := H.surj b
    obtain ⟨z,rfl⟩ := H.surj d
    exact sound (H.ck.right x y z trivial trivial trivial)

instance : CanonicallyOrderedAdd H.Q where
  le_self_add a b := by
    obtain ⟨x,rfl⟩ := H.surj a
    obtain ⟨y,rfl⟩ := H.surj b
    exact H.more x y
  le_add_self a b := by
    obtain ⟨x,rfl⟩ := H.surj a
    obtain ⟨y,rfl⟩ := H.surj b
    exact H.trans (H.more x y) (H.comm x y).1
  exists_add_of_le {a b} := by
    obtain ⟨x,rfl⟩ := H.surj a
    obtain ⟨y,rfl⟩ := H.surj b
    intro h
    exact ⟨H.project (owe y x), sound (H := H) (x := y) (y := plus x (owe y x))
      ⟨(H.adj y x _).mp (H.refl _),H.ck.fill x y trivial trivial h⟩⟩

instance : OrderedSub H.Q where
  tsub_le_iff_right a b d := by
    obtain ⟨x,rfl⟩ := H.surj a
    obtain ⟨y,rfl⟩ := H.surj b
    obtain ⟨z,rfl⟩ := H.surj d
    rw [add_comm]
    exact H.adj x y z

def embed : S →+* H.Q where
  toFun a := H.project (input a)
  map_zero' := rfl
  map_one' := sound H.ck.unit
  map_add' a b := sound (H.ck.sum a b trivial trivial)
  map_mul' a b := sound (H.ck.times a b trivial trivial)

theorem inj : Function.Injective H.embed :=
  fun a b h => H.ck.distinct a b trivial trivial
    (Quotient.exact (s := H.rel) (a := input a) (b := input b) h)

theorem exchange : c → ∀ a b : H.Q, a * b = b * a := by
  intro h a b
  obtain ⟨x,rfl⟩ := H.surj a
  obtain ⟨y,rfl⟩ := H.surj b
  exact sound (H.ck.perm h x y trivial trivial)

end Closed

theorem sufficient (h : Passes S c) : Embeds S c := by
  obtain ⟨H⟩ := assemble h
  exact ⟨H.Q, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    H.embed, H.inj, H.exchange⟩

/-- The threshold-matrix characterization, with optional commutativity. -/
theorem classification : Embeds S c ↔ Passes S c := ⟨necessary,sufficient⟩

#print axioms MonusTest.Closed.inj
#print axioms MonusTest.sufficient
#print axioms MonusTest.classification
end MonusTest
