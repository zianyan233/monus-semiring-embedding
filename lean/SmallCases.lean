import Proper
import Twin
import Boundary
import Classification

/-! An exact criterion for all naturally ordered unital semirings
on at most four elements, without presupposing commutativity. -/

namespace MonusTest.SmallCases
universe u
open scoped Classical

section Witness
variable {A : Type u} [AddCommMonoid A] [PartialOrder A]
  [CanonicallyOrderedAdd A] [Fintype A]

/-- A failed residual has two incomparable candidates. Its minuend is
not below the subtrahend, and the subtrahend cannot be zero. -/
theorem obstruction (no : ¬∃ _ : Sub A, OrderedSub A) :
    ∃ p q x y : A, ¬p ≤ q ∧ q ≠ 0 ∧ p ≤ x+q ∧ p ≤ y+q ∧ ¬x ≤ y ∧ ¬y ≤ x := by
  have bad : ∃ p q : A, ¬∃ w : A, ∀ z, w ≤ z ↔ p ≤ z+q := by
    by_contra! h
    choose op hop using h
    let s : Sub A := ⟨op⟩
    exact no ⟨s,⟨hop⟩⟩
  obtain ⟨p,q,h⟩ := bad
  have hq : q ≠ 0 := by
    rintro rfl
    exact h ⟨p,fun z => by rw [add_zero]⟩
  have hp : ¬p ≤ q := by
    intro e
    exact h ⟨0,fun z => ⟨fun _ => e.trans le_add_self,fun _ => zero_le⟩⟩
  let d (x : A) := (Finset.univ.filter (fun y => y ≤ x)).card
  have strict {x y : A} (e : x ≤ y) (k : ¬y ≤ x) : d x < d y := by
    apply Finset.card_lt_card
    constructor
    · intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hz).2.trans e⟩
    · intro t
      exact k (Finset.mem_filter.mp (t (Finset.mem_filter.mpr ⟨Finset.mem_univ y,le_rfl⟩))).2
  let f := Finset.univ.filter (fun z => p ≤ z+q)
  have ne : f.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_self_add⟩⟩
  obtain ⟨x,hx,m⟩ := Finset.exists_min_image f d ne
  have px : p ≤ x + q := (Finset.mem_filter.mp hx).2
  have miss : ∃ y, p ≤ y+q ∧ ¬x ≤ y := by
    by_contra! yes
    exact h ⟨x,fun z => ⟨fun k => px.trans (add_le_add k le_rfl),yes z⟩⟩
  obtain ⟨y,py,xy⟩ := miss
  refine ⟨p,q,x,y,hp,hq,px,py,xy,fun e => (strict e xy).not_ge ?_⟩
  exact m y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,py⟩)

theorem cover (n : Fintype.card A ≤ 4) {x y : A} (nx : ¬x ≤ y) (ny : ¬y ≤ x) :
    ∀ b : A, b=0 ∨ b=x ∨ b=y ∨ b=x+y := by
  have hx : x ≠ 0 := fun e => nx (e.le.trans zero_le)
  have hy : y ≠ 0 := fun e => ny (e.le.trans zero_le)
  have hxy : x ≠ y := fun e => nx e.le
  have hq : x+y ≠ 0 := fun e => hx (le_antisymm (le_self_add.trans_eq e) zero_le)
  have h1 : x+y ≠ x := fun e => ny (le_add_self.trans_eq e)
  have h2 : x+y ≠ y := fun e => nx (le_self_add.trans_eq e)
  intro b
  by_contra! h
  have hm := (Finset.card_le_univ ({b,x+y,x,y,0} : Finset A)).trans n
  simp [h.1,h.2.1,h.2.2.1,h.2.2.2,h1,h2,hq,hx,hy,hxy] at hm

end Witness

variable {A : Type u} [Semiring A] [PartialOrder A] [CanonicallyOrderedAdd A]

structure Shape (a : A) : Prop where
  lo : ¬1 ≤ a
  hi : ¬a ≤ 1
  pair : 1+a=1+1
  top : ∀ b : A, b ≤ 1+1
  all : ∀ b : A, b=0 ∨ b=1 ∨ b=a ∨ b=1+1

theorem diamond [Fintype A] (n : Fintype.card A ≤ 4)
    (no : ¬∃ _ : Sub A, OrderedSub A) : ∃ a : A, Shape a := by
  obtain ⟨p,q,x,y,hp,hq,px,py,nx,ny⟩ := obstruction no
  have all := cover n nx ny
  have top (b : A) : b ≤ x+y := by
    rcases all b with rfl | rfl | rfl | rfl
    · exact zero_le
    · exact le_self_add
    · exact le_add_self
    · exact le_rfl
  have unit : (1:A)+1 ≠ 1 := by
    intro e
    have idm (b : A) : b+b=b := by
      simpa only [add_mul,one_mul] using congrArg (fun z : A => z*b) e
    apply hp
    rcases all q with zero | X | Y | z
    · exact (hq zero).elim
    · rw [X] at px ⊢
      exact px.trans_eq (idm x)
    · rw [Y] at py ⊢
      exact py.trans_eq (idm y)
    · exact (top p).trans_eq z.symm
  have nz : (1:A) ≠ 0 := by intro e; apply unit; rw [e,add_zero]
  have dt : (1:A)+1=x+y := by
    rcases all 1 with e | X | Y | z
    · exact (nz e).elim
    · rcases all (1+1) with d | d | d | d
      · exact (nz (le_antisymm (le_self_add.trans_eq d) zero_le)).elim
      · exact (unit (d.trans X.symm)).elim
      · exact (nx (X.ge.trans (le_self_add.trans_eq d))).elim
      · exact d
    · rcases all (1+1) with d | d | d | d
      · exact (nz (le_antisymm (le_self_add.trans_eq d) zero_le)).elim
      · exact (ny (Y.ge.trans (le_self_add.trans_eq d))).elim
      · exact (unit (d.trans Y.symm)).elim
      · exact d
    · exact (unit (le_antisymm ((top _).trans_eq z.symm) le_self_add)).elim
  have cap (b : A) : b ≤ 1+1 := (top b).trans_eq dt.symm
  rcases all 1 with e | X | Y | z
  · exact (nz e).elim
  · subst x
    exact ⟨y,nx,ny,dt.symm,cap,fun b => by rw [dt]; exact all b⟩
  · subst y
    refine ⟨x,ny,nx,(add_comm _ _).trans dt.symm,cap,fun b => ?_⟩
    rw [dt]
    rcases all b with e | e | e | e
    · exact .inl e
    · exact .inr (.inr (.inl e))
    · exact .inr (.inl e)
    · exact .inr (.inr (.inr e))
  · exact (unit (dt.trans z.symm)).elim

namespace Shape
variable {a : A} (h : Shape a)
include h

theorem nz : a ≠ 0 := fun e => h.hi (e.le.trans zero_le)
omit [CanonicallyOrderedAdd A] in
theorem ne : a ≠ 1 := fun e => h.hi e.le
theorem nt : a ≠ 1+1 := fun e => h.lo (le_self_add.trans_eq e.symm)
theorem ez : (1:A) ≠ 0 := fun e => h.lo (e.le.trans zero_le)
omit [CanonicallyOrderedAdd A] in
theorem te : (1:A)+1 ≠ 1 := fun e => h.hi ((h.top a).trans_eq e)
theorem tz : (1:A)+1 ≠ 0 := fun e => h.lo (le_self_add.trans (e.le.trans zero_le))

theorem absorb (b : A) : 1+1+b=1+1 := le_antisymm (h.top _) le_self_add

theorem double : a+a=a ∨ a+a=1+1 := by
  rcases h.all (a+a) with e | e | e | e
  · exact (h.nz (le_antisymm (le_self_add.trans_eq e) zero_le)).elim
  · exact (h.hi (le_self_add.trans_eq e)).elim
  · exact .inl e
  · exact .inr e

theorem idempotent {c : Prop} (emb : Embeds A c) : ∀ x : A, x*x=x := by
  intro x
  rcases h.all x with rfl | rfl | rfl | rfl
  · exact zero_mul _
  · exact one_mul _
  · exact Boundary.atom_square emb h.ne h.nt h.te h.pair (h.absorb 1)
      (h.absorb _) (h.all _)
  · rw [add_mul,one_mul,h.absorb]

/-- Transport to one of the two positive multiplication tables. -/
theorem transfer {D : Type} [Semiring D] {d : D} (emb : Embeds D True)
    (nzD : d ≠ 0) (neD : d ≠ 1) (ntD : d ≠ 1+1)
    (ezD : (1:D) ≠ 0) (teD : (1:D)+1 ≠ 1) (tzD : (1:D)+1 ≠ 0)
    (pairD : 1+d=1+1) (absD : ∀ b : D, 1+1+b=1+1)
    (doubleD : (a+a=a ∧ d+d=d) ∨ (a+a=1+1 ∧ d+d=1+1))
    (sq : a*a=a) (sqD : d*d=d) (c : Prop) : Embeds A c := by
  let f (x : A) : D := if x=0 then 0 else if x=1 then 1 else if x=a then d else 1+1
  have e0 : f 0=0 := by simp [f]
  have e1 : f 1=1 := by simp [f,h.ez]
  have ea : f a=d := by simp [f,h.nz,h.ne]
  have et : f (1+1)=1+1 := by simp [f,h.tz,h.te,h.nt.symm]
  have inj : Function.Injective f := by
    intro x y e
    rcases h.all x with rfl | rfl | rfl | rfl <;>
      rcases h.all y with rfl | rfl | rfl | rfl <;>
      simp only [e0,e1,ea,et] at e <;>
      first | rfl | exact (nzD e).elim | exact (neD e).elim | exact (ntD e).elim
            | exact (ezD e).elim | exact (teD e).elim | exact (tzD e).elim
            | exact (nzD e.symm).elim | exact (neD e.symm).elim | exact (ntD e.symm).elim
            | exact (ezD e.symm).elim | exact (teD e.symm).elim | exact (tzD e.symm).elim
  have plus : ∀ x y, f (x+y)=f x+f y := by
    have oneA : a+1=1+1 := (add_comm a 1).trans h.pair
    have oneD : d+1=1+1 := (add_comm d 1).trans pairD
    have aTop (b : A) : b+(1+1)=1+1 := (add_comm b _).trans (h.absorb _)
    have dTop (b : D) : b+(1+1)=1+1 := (add_comm b _).trans (absD _)
    intro x y
    rcases h.all x with rfl | rfl | rfl | rfl <;>
      rcases h.all y with rfl | rfl | rfl | rfl <;>
      simp only [zero_add,add_zero,h.pair,oneA,h.absorb,aTop,e0,e1,ea,et,
        pairD,oneD,absD,dTop]
    rcases doubleD with ⟨x,y⟩ | ⟨x,y⟩
    · rw [x,y,ea]
    · rw [x,y,et]
  have times : ∀ x y, f (x*y)=f x*f y := by
    intro x y
    rcases h.all x with rfl | rfl | rfl | rfl <;>
      rcases h.all y with rfl | rfl | rfl | rfl <;>
      simp only [zero_mul,mul_zero,one_mul,mul_one,add_mul,mul_add,plus,e0,e1,ea,sq,sqD]
  let g : A →+* D := ⟨⟨⟨f,e1⟩,times⟩,e0,plus⟩
  obtain ⟨B,s,o,k,u,v,j,hj,hc⟩ := emb
  exact sufficient (rows_of_map (j.comp g) (hj.comp inj) (fun _ => hc trivial))

theorem possible (sq : a*a=a) (c : Prop) : Embeds A c := by
  rcases h.double with low | high
  · exact h.transfer (d := Proper.Small.a) Proper.Small.proper.1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl (by decide) (.inl ⟨low,rfl⟩) sq rfl c
  · exact h.transfer (d := Twin.Variant.a) Twin.separation.1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl (by decide) (.inr ⟨high,rfl⟩) sq rfl c

end Shape

/-- At cardinality at most four, after checking any requested commutativity,
a natural semiring embeds precisely when it has internal monus or its
multiplication is idempotent. No order reflection is required. -/
theorem four [Fintype A] (n : Fintype.card A ≤ 4) (c : Prop) :
    Embeds A c ↔ (c → ∀ x y : A, x*y=y*x) ∧
      ((∃ _ : Sub A, OrderedSub A) ∨ ∀ x : A, x*x=x) := by
  constructor
  · intro h
    constructor
    · obtain ⟨B,s,o,k,d,j,f,hf,hc⟩ := h
      exact fun e x y => hf (by rw [map_mul,map_mul,hc e])
    · by_cases yes : ∃ _ : Sub A, OrderedSub A
      · exact .inl yes
      obtain ⟨a,ha⟩ := diamond n yes
      exact .inr (ha.idempotent h)
  · rintro ⟨hc,h⟩
    by_cases yes : ∃ _ : Sub A, OrderedSub A
    · obtain ⟨d,j⟩ := yes
      exact ⟨A,inferInstance,inferInstance,inferInstance,d,j,RingHom.id A,
        Function.injective_id,hc⟩
    obtain ⟨a,ha⟩ := diamond n yes
    exact ha.possible (h.resolve_left yes a) c

#print axioms Shape.idempotent
#print axioms Shape.possible
#print axioms four

#print axioms obstruction
#print axioms diamond
end MonusTest.SmallCases
