import SensorBounds
import Mathlib.Logic.Relation

/-! A fixed row cap and its n sample weights determine every prescribed
hit bit. The rest are filled by directed reachability, not guessed. -/
namespace MonusTest.Net
open scoped Classical
universe u
variable {S : Type u} [Semiring S] {F : Finset (W S)} {c : Prop} {R : Rel S}

inductive Tie (c : Prop) (F : Finset (W S)) : W S → W S → Prop
  | assoc (x y z : ↥F) : Tie c F (plus (plus x y) z) (plus x (plus y z))
  | left (x y z : ↥F) : Tie c F (x.val ++ plus y z) (plus (x.val ++ y.val) (x.val ++ z.val))
  | right (x y z : ↥F) : Tie c F (plus x y ++ z.val) (plus (x.val ++ z.val) (y.val ++ z.val))
  | zeroL (x : ↥F) : Tie c F (O S ++ x.val) (O S)
  | zeroR (x : ↥F) : Tie c F (x.val ++ O S) (O S)
  | perm (hc : c) (x y : ↥F) : Tie c F (x.val ++ y.val) (y.val ++ x.val)
  | unit : Tie c F (input 1) []
  | sum (x y : ↥F) (a : input (named x.val) ∈ F) (b : input (named y.val) ∈ F) :
      Tie c F (input (named x.val + named y.val)) (plus (input (named x.val)) (input (named y.val)))
  | times (x y : ↥F) (a : input (named x.val) ∈ F) (b : input (named y.val) ∈ F) :
      Tie c F (input (named x.val * named y.val)) (input (named x.val) ++ input (named y.val))

inductive Arc (c : Prop) (F : Finset (W S)) (R : Rel S) : W S → W S → Prop
  | fwd {x y : W S} (e : Tie c F x y) : Arc c F R x y
  | rev {x y : W S} (e : Tie c F x y) : Arc c F R y x
  | right (x y z : ↥F) (h : R x y) : Arc c F R (x.val ++ z.val) (y.val ++ z.val)
  | left (x y z : ↥F) (h : R x y) : Arc c F R (z.val ++ x.val) (z.val ++ y.val)
  | fill (x y : ↥F) (h : R x y) : Arc c F R (plus x (owe y x)) y
  | down (x y z : ↥F) (a : owe x y ∈ F) (b : plus y z ∈ F)
      (h : R (owe x y) z) : Arc c F R x (plus y z)
  | up (x y z : ↥F) (a : owe x y ∈ F) (b : plus y z ∈ F)
      (h : R x (plus y z)) : Arc c F R (owe x y) z

lemma inside {x : W S} (h : x ∈ F) : x ∈ footprint F := grow_in (grow_in h)

lemma tie_inside {x y : W S} (h : Tie c F x y) : x ∈ footprint F ∧ y ∈ footprint F := by
  cases h with
  | assoc x y z =>
    exact ⟨plus_in (plus_in x.2 y.2) (grow_in z.2),plus_in (grow_in x.2) (plus_in y.2 z.2)⟩
  | left x y z =>
    exact ⟨times_in (grow_in x.2) (plus_in y.2 z.2),plus_in (times_in x.2 y.2) (times_in x.2 z.2)⟩
  | right x y z =>
    exact ⟨times_in (plus_in x.2 y.2) (grow_in z.2),plus_in (times_in x.2 z.2) (times_in y.2 z.2)⟩
  | zeroL x => exact ⟨times_in grow_base (grow_in x.2),grow_base⟩
  | zeroR x => exact ⟨times_in (grow_in x.2) grow_base,grow_base⟩
  | perm _ x y => exact ⟨grow_in (times_in x.2 y.2),grow_in (times_in y.2 x.2)⟩
  | unit => exact ⟨grow_one,grow_nil⟩
  | sum x y a b => exact ⟨grow_in (grow_ops x.2 y.2).2.2.2.1,grow_in (plus_in a b)⟩
  | times x y a b => exact ⟨grow_in (grow_ops x.2 y.2).2.2.2.2,grow_in (times_in a b)⟩

lemma arc_inside {x y : W S} (h : Arc c F R x y) : x ∈ footprint F ∧ y ∈ footprint F := by
  cases h with
  | fwd e => exact tie_inside e
  | rev e => exact (tie_inside e).symm
  | right x y z _ => exact ⟨grow_in (times_in x.2 z.2),grow_in (times_in y.2 z.2)⟩
  | left x y z _ => exact ⟨grow_in (times_in z.2 x.2),grow_in (times_in z.2 y.2)⟩
  | fill x y _ => exact ⟨plus_in (grow_in x.2) (grow_ops y.2 x.2).2.1,inside y.2⟩
  | down x _ _ _ b _ => exact ⟨inside x.2,inside b⟩
  | up _ _ z a _ _ => exact ⟨inside a,inside z.2⟩

lemma legal_tie {s : Sensor F} (g : Legal c R s) {x y : W S} (h : Tie c F x y) : s.eqv x y := by
  cases h with
  | assoc x y z => exact g.assoc x y z
  | left x y z => exact g.left x y z
  | right x y z => exact g.right x y z
  | zeroL x => exact g.zeroL x
  | zeroR x => exact g.zeroR x
  | perm e x y => exact g.perm e x y
  | unit => exact g.unit
  | sum x y a b => exact (g.named_pairs x y a b).1
  | times x y a b => exact (g.named_pairs x y a b).2

lemma legal_arc {s : Sensor F} (g : Legal c R s) {x y : W S} (h : Arc c F R x y) : s.imp x y := by
  cases h with
  | fwd e => exact (legal_tie g e).mp
  | rev e => exact (legal_tie g e).mpr
  | right x y z h => exact (g.context x y z h).1
  | left x y z h => exact (g.context x y z h).2
  | fill x y h => exact g.fill x y h
  | down x y z a b h => exact (g.lower x y z a b).1 h
  | up x y z a b h => exact (g.lower x y z a b).2 h

lemma legal_path {s : Sensor F} (g : Legal c R s) {x y : W S}
    (p : Relation.ReflTransGen (Arc c F R) x y) : s.imp x y := by
  induction p with
  | refl => exact fun a => a
  | tail _ e ih => exact fun a => legal_arc g e (ih a)

lemma from_arc {s : Sensor F}
    (base : s.w (O S) = 0)
    (gate : ∀ x y : ↥F, s.hit (plus x y) ↔ s.cap.val ≤ s.w x + s.w y)
    (mono : ∀ x y : ↥F, R x y → s.w x ≤ s.w y)
    (e : ∀ {x y}, Arc c F R x y → s.imp x y) : Legal c R s := by
  have t {x y} (u : Tie c F x y) : s.eqv x y := ⟨e (.fwd u),e (.rev u)⟩
  exact ⟨base,gate,mono,fun x y z => t (.assoc x y z),
    fun x y z => t (.left x y z),fun x y z => t (.right x y z),
    fun x => t (.zeroL x),fun x => t (.zeroR x),fun a x y => t (.perm a x y),
    fun x y z h => ⟨e (.right x y z h),e (.left x y z h)⟩,
    fun x y h => e (.fill x y h),
    fun x y z a b => ⟨fun h => e (.down x y z a b h),fun h => e (.up x y z a b h)⟩,
    t .unit,fun x y a b => ⟨t (.sum x y a b),t (.times x y a b)⟩⟩

/-- One cap and n weights, with no guess on the other footprint vertices. -/
structure Seed (F : Finset (W S)) where
  cap : Lim F
  val : ↥F → Lim F

noncomputable instance : Fintype (Seed F) :=
  Fintype.ofEquiv (Lim F × (↥F → Lim F))
    ⟨fun a => ⟨a.1,a.2⟩,fun p => (p.cap,p.val),fun _ => rfl,fun _ => rfl⟩

omit [Semiring S] in
theorem seed_card : Fintype.card (Seed F) = (2*F.card+3)^(1+F.card) := by
  let e : Seed F ≃ Lim F × (↥F → Lim F) :=
    ⟨fun p => (p.cap,p.val),fun a => ⟨a.1,a.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr e]
  simp only [Lim,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
    pow_add,pow_one,show 2*(F.card+1)+1=2*F.card+3 by omega]

def Seed.w (p : Seed F) (x : ↥F) := min (p.val x).val p.cap.val
def Seed.hit (p : Seed F) (x : ↥F) := p.w x = p.cap.val

/-- A vertex can get several prescriptions; the path of length zero
already detects conflicts there. -/
inductive Bit (p : Seed F) : W S → Prop → Prop
  | fix (x : ↥F) : Bit p x (p.hit x)
  | base : Bit p (O S) (p.cap.val = 0)
  | sum (x y : ↥F) : Bit p (plus x y) (p.cap.val ≤ p.w x + p.w y)

def Feasible (c : Prop) (R : Rel S) (p : Seed F) :=
  (∀ x y : ↥F, R x y → p.w x ≤ p.w y) ∧
  (∀ x : ↥F, x.val = O S → p.w x = 0) ∧
  ∀ {x y a b}, Bit p x a → Bit p y b → Relation.ReflTransGen (Arc c F R) x y → a → b

def Matches (p : Seed F) (s : Sensor F) :=
  s.cap = p.cap ∧ ∀ x : ↥F, s.w x = p.w x

lemma preset {s : Sensor F} {p : Seed F} (g : Legal c R s) (m : Matches p s)
    {x a} (h : Bit p x a) : s.hit x ↔ a := by
  cases h with
  | fix x => rw [Sensor.hit,m.2,Seed.hit,m.1]
  | base => rw [Sensor.hit,g.base,m.1,eq_comm]
  | sum x y => rw [g.gate,m.2,m.2,m.1]

theorem possible {s : Sensor F} {p : Seed F} (g : Legal c R s) (m : Matches p s) :
    Feasible c R p := by
  refine ⟨fun x y h => ?_,fun x h => ?_,?_⟩
  · rw [← m.2,← m.2]
    exact g.reflect x y h
  · rw [← m.2,h,g.base]
  · intro x y a b u v path h
    exact (preset g m v).mp (legal_path g path ((preset g m u).mpr h))

def lit (c : Prop) (R : Rel S) (p : Seed F) (y : W S) :=
  p.cap.val = 0 ∨ ∃ x a, Bit p x a ∧ a ∧ Relation.ReflTransGen (Arc c F R) x y

variable {p : Seed F} {x y : W S}

lemma bit_lit (g : Feasible c R p) {a} (h : Bit p x a) : lit c R p x ↔ a := by
  constructor
  · rintro (e | ⟨v,b,u,hb,z⟩)
    · cases h with
      | fix u => simp [Seed.hit,Seed.w,e]
      | base => exact e
      | sum u v => exact e.le.trans (Nat.zero_le _)
    · exact g.2.2 u h z hb
  · exact fun a => Or.inr ⟨x,_,h,a,.refl⟩

lemma lit_step (h : Arc c F R x y) : lit c R p x → lit c R p y := by
  rintro (e | ⟨v,b,u,hb,z⟩)
  · exact Or.inl e
  · exact Or.inr ⟨v,b,u,hb,z.tail h⟩

noncomputable def paint (c : Prop) (R : Rel S) (p : Seed F) : Sensor F where
  cap := p.cap
  col a := if h : a.val ∈ F then p.val ⟨a.val,h⟩ else if lit c R p a then p.cap else 0

lemma paint_match : Matches p (paint c R p) := by
  refine ⟨rfl,fun x => ?_⟩
  simp only [Sensor.w,dif_pos (inside x.2),paint,dif_pos x.2,Seed.w]

lemma painted (g : Feasible c R p) (f : x ∈ footprint F) :
    (paint c R p).hit x ↔ lit c R p x := by
  by_cases hx : x ∈ F
  · rw [bit_lit g (.fix ⟨x,hx⟩),Sensor.hit]
    exact iff_of_eq (congrArg (fun b => b = p.cap.val)
      ((paint_match (c := c) (R := R) (p := p)).2 ⟨x,hx⟩))
  · by_cases e : lit c R p x
    · exact iff_of_true (by simp [Sensor.hit,Sensor.w,dif_pos f,paint,hx,e]) e
    · have k : p.cap.val ≠ 0 := fun a => e (.inl a)
      exact iff_of_false (by simp only [Sensor.hit,Sensor.w,dif_pos f,paint,dif_neg hx,if_neg e,
        Fin.val_zero,Nat.zero_min]; exact Ne.symm k) e

theorem paint_legal (g : Feasible c R p) : Legal c R (paint c R p) := by
  have m := paint_match (p := p) (c := c) (R := R)
  apply from_arc
  · by_cases a : O S ∈ F
    · exact (m.2 ⟨_,a⟩).trans (g.2.1 ⟨_,a⟩ rfl)
    · have eq : lit c R p (O S) ↔ p.cap.val = 0 := bit_lit g .base
      simp only [Sensor.w,dif_pos (show O S ∈ footprint F from grow_base),paint,dif_neg a,eq]
      split
      · rename_i h; simp [h]
      · simp
  · intro x y
    rw [painted g (grow_in (plus_in x.2 y.2)),bit_lit g (.sum x y),m.1,m.2,m.2]
  · intro x y h
    rw [m.2,m.2]
    exact g.1 _ _ h
  · intro u v e
    exact fun b => (painted g (arc_inside e).2).mpr (lit_step e ((painted g (arc_inside e).1).mp b))

/-- The optimization is exact for each individual cap and sample assignment. -/
theorem reachable_iff : Feasible c R p ↔ ∃ s, Legal c R s ∧ Matches p s :=
  ⟨fun h => ⟨_,paint_legal h,paint_match⟩,fun ⟨_,h,k⟩ => possible h k⟩

noncomputable def sampleOf (s : Sensor F) : Seed F where
  cap := s.cap
  val x := s.col ⟨x,inside x.2⟩

lemma sample_match (s : Sensor F) : Matches (sampleOf s) s := by
  refine ⟨rfl,fun x => ?_⟩
  simp only [Sensor.w,dif_pos (inside x.2),sampleOf,Seed.w]

def Step (c : Prop) (F : Finset (W S)) (R : Rel S) (x y : ↥F) :=
  ∀ p : Seed F, Feasible c R p → p.hit x → p.hit y

/-- No legal-row enumeration beyond the sample is needed. -/
theorem step_iff (x y : ↥F) : Step c F R x y ↔ Forced c F R x y := by
  constructor
  · intro h s g a
    have m := sample_match s
    exact (preset g m (.fix y)).mpr (h _ (possible g m) ((preset g m (.fix x)).mp a))
  · intro h p g a
    obtain ⟨s,b,m⟩ := reachable_iff.mp g
    exact (preset b m (.fix y)).mp (h s b ((preset b m (.fix x)).mpr a))

lemma preset_inside {a} (e : Bit p x a) : x ∈ footprint F := by
  cases e with
  | fix x => exact inside x.2
  | base => exact grow_base
  | sum u v => exact grow_in (plus_in u.2 v.2)

noncomputable def graphRounds (c : Prop) (F : Finset (W S)) : ℕ → Rel S
  | 0 => fun _ _ => False
  | k+1 => fun x y =>
      if hx : x ∈ F then
        if hy : y ∈ F then graphRounds c F k x y ∨ Step c F (graphRounds c F k) ⟨x,hx⟩ ⟨y,hy⟩
        else False
      else False

theorem graph_agrees (k : ℕ) (hx : x ∈ F) (hy : y ∈ F) :
    graphRounds c F k x y ↔ rounds c F k x y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    simp only [graphRounds,rounds,dif_pos hx,dif_pos hy,step_iff,ih hx hy]
    refine or_congr_right ?_
    exact ⟨fun h s g => h s (Bounds.legal_anti (fun _ a _ b => (ih a b).mp) g),
      fun h s g => h s (Bounds.legal_anti (fun _ a _ b => (ih a b).mpr) g)⟩

theorem graph_criterion :
    Embeds S c ↔ ∀ F : Finset (W S), faithful F (graphRounds c F (F.card * F.card)) := by
  rw [pruning_criterion]
  refine forall_congr' fun F => ?_
  constructor
  · intro h u v hu hv e
    exact h u v hu hv ⟨(graph_agrees _ hu hv).mp e.1,(graph_agrees _ hv hu).mp e.2⟩
  · intro h u v hu hv e
    exact h u v hu hv ⟨(graph_agrees _ hu hv).mpr e.1,(graph_agrees _ hv hu).mpr e.2⟩

#print axioms seed_card
#print axioms preset_inside
#print axioms graph_criterion
#print axioms arc_inside
#print axioms reachable_iff
#print axioms step_iff
end MonusTest.Net
