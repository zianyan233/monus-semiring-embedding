import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Algebra.Order.Monoid.Canonical.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

namespace MonusTest

variable {A : Type*} [AddCommMonoid A] [PartialOrder A]
  [CanonicallyOrderedAdd A] [Sub A] [OrderedSub A]

/-- Relative double complementation fixes a complement. -/
theorem triple (t x : A) : t - (t - (t - x)) = t - x :=
  le_antisymm tsub_tsub_le (tsub_le_tsub_left tsub_tsub_le _)

def Fixed (t x : A) : Prop := t - (t - x) = x

lemma Fixed.le_cap {t x : A} (h : Fixed t x) : x ≤ t :=
  h.ge.trans tsub_le_self

lemma Fixed.below {t x m : A} (hp : Fixed t x) (hm : Fixed t m) (h : x ≤ m) :
    Fixed m x := by
  have h1 : m - x = t - x - (t - m) := by rw [tsub_right_comm, show t - (t - m) = m from hm]
  have h2 : (t - m) + (m - x) = t - x := by
    rw [h1,add_tsub_cancel_of_le (tsub_le_tsub_left h _)]
  show m - (m - x) = x
  calc
    _ = t - (t - m) - (m - x) := by rw [show t - (t - m) = m from hm]
    _ = _ := by rw [tsub_tsub,h2]; exact hp

/-- Any common lower bound of opposite differences between two regular
points is invisible to the threshold. A lower bound need not itself be zero. -/
theorem invisible {t p q r : A} (hp : Fixed t p) (hq : Fixed t q)
    (h : r ≤ p - q) (k : r ≤ q - p) : t - r = t := by
  let m := q + (p - q)
  have hpm : p ≤ m := le_add_tsub
  have hqm : q ≤ m := le_self_add
  have upper {z : A} (u : p ≤ z) (v : q ≤ z) : m ≤ z := by
    exact (add_le_add le_rfl (tsub_le_tsub_right u q)).trans_eq (add_tsub_cancel_of_le v)
  have hm : Fixed t m := by
    refine le_antisymm tsub_tsub_le (upper ?_ ?_)
    · exact le_trans (le_of_eq (show t - (t - p) = p from hp).symm)
        (tsub_le_tsub_left (tsub_le_tsub_left hpm t) t)
    · exact le_trans (le_of_eq (show t - (t - q) = q from hq).symm)
        (tsub_le_tsub_left (tsub_le_tsub_left hqm t) t)
  have hmr : m - r = m := by
    refine le_antisymm tsub_le_self (upper ?_ ?_)
    · exact le_trans (le_of_eq (hp.below hm hpm).symm)
        (tsub_le_tsub_left (k.trans (tsub_le_tsub_right hqm p)) m)
    · exact le_trans (le_of_eq (hq.below hm hqm).symm)
        (tsub_le_tsub_left (h.trans (tsub_le_tsub_right hpm q)) m)
  have hr : r ≤ m := h.trans (tsub_le_self.trans hpm)
  have z : t - r - (t - m) = m := by
    rw [tsub_right_comm,show t - (t - m) = m from hm,hmr]
  calc
    t - r = t - m + (t - r - (t - m)) :=
      (add_tsub_cancel_of_le (tsub_le_tsub_left hr t)).symm
    _ = t := by rw [z,tsub_add_cancel_of_le hm.le_cap]

/-- Riesz decomposition needs neither cancellation nor linearity. -/
lemma split_below {x y z : A} (h : x ≤ y + z) :
    ∃ a b, a ≤ y ∧ b ≤ z ∧ x = a+b := by
  exact ⟨x - (x - y), x - y, tsub_tsub_le, tsub_le_iff_left.mpr h,
    (tsub_add_cancel_of_le tsub_le_self).symm⟩


omit [CanonicallyOrderedAdd A] in
lemma invisible_sum {t x y : A} (h : t - x = t) (k : t - y = t) :
    t - (x+y) = t := by rw [tsub_add_eq_tsub_tsub,h,k]

lemma invisible_multiple {t d e : A} (h : ∀ r, r ≤ d → r ≤ e → t - r = t) (n : ℕ) :
    ∀ r, r ≤ n • d → r ≤ e → t - r = t := by
  induction n with
  | zero =>
    intro r hr _
    rw [zero_nsmul] at hr
    rw [le_antisymm hr zero_le,tsub_zero]
  | succ n ih =>
    intro r hd he
    rw [succ_nsmul] at hd
    obtain ⟨x,y,hx,hy,rfl⟩ := split_below hd
    exact invisible_sum (ih x hx (le_self_add.trans he)) (h y hy (le_add_self.trans he))

/-- Opposite differences generate ideals whose intersection is invisible. -/
theorem invisible_powers {t p q r : A} (hp : Fixed t p) (hq : Fixed t q)
    {m n : ℕ} (h : r ≤ m • (p - q)) (k : r ≤ n • (q - p)) : t - r = t :=
  invisible_multiple (t := t) (d := q - p) (e := m • (p - q))
    (fun r hr h' => invisible_multiple (fun _ h1 h2 => invisible hp hq h1 h2) m r h' hr)
    n r k h

def Hit (t b x : A) : Prop := ∃ n : ℕ, t ≤ x + n • b

omit [Sub A] [OrderedSub A] in
lemma scale_mono {a b : A} (h : a ≤ b) (n : ℕ) : n • a ≤ n • b := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul]; exact add_le_add ih h

omit [Sub A] [OrderedSub A] in
lemma Hit.lift {t b x c : A} (h : Hit t b x) (hc : b ≤ c) : Hit t c x := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k, hk.trans (add_le_add le_rfl (scale_mono hc k))⟩

omit [Sub A] [OrderedSub A] in
lemma Hit.left {t b x y : A} (h : Hit t b x) (hc : x ≤ y) : Hit t b y := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k, hk.trans (add_le_add hc le_rfl)⟩

omit [Sub A] [OrderedSub A] in
lemma Hit.of_le {t b x : A} (h : t ≤ x) : Hit t b x := ⟨0,h.trans le_self_add⟩

/-- Orient a single pair, without ever spending the protected inequality. -/
theorem choose_side {t p q b z : A} (hp : Fixed t p) (hq : Fixed t q) (hz : ¬Hit t b z) :
    ¬Hit t (b + (p - q)) z ∨ ¬Hit t (b + (q - p)) z := by
  by_contra! hf
  obtain ⟨⟨m,hm⟩,⟨n,hn⟩⟩ := hf
  rw [nsmul_add,← add_assoc] at hm hn
  let c := z + (m+n) • b
  have hp' : t - c ≤ m • (p - q) := by
    apply tsub_le_iff_left.mpr
    exact hm.trans (add_le_add (add_le_add le_rfl (by rw [add_nsmul]; exact le_self_add)) le_rfl)
  have hq' : t - c ≤ n • (q - p) := by
    apply tsub_le_iff_left.mpr
    exact hn.trans (add_le_add (add_le_add le_rfl (by rw [add_nsmul]; exact le_add_self)) le_rfl)
  have h := invisible_powers hp hq hp' hq'
  exact hz ⟨m+n, h.ge.trans tsub_tsub_le⟩

/-- Translation preorder derived from a principal ideal and one threshold. -/
def Test (t b x y : A) : Prop := Hit t b (y + (t - x))

theorem test_iff {t b x y : A} :
    Test t b x y ↔ ∀ z, Hit t b (x+z) → Hit t b (y+z) := by
  constructor
  · rintro ⟨m,hm⟩ z ⟨n,hn⟩
    refine ⟨n+m,?_⟩
    rw [add_assoc] at hn
    have h : t - x ≤ z + n • b := tsub_le_iff_left.mpr hn
    rw [add_nsmul,← add_assoc,add_assoc y z]
    exact hm.trans (add_le_add (add_le_add le_rfl h) le_rfl)
  · exact fun h => h (t - x) (Hit.of_le le_add_tsub)

omit [CanonicallyOrderedAdd A] in
lemma test_of_diff {t b x y : A} (h : (t - y) - (t - x) ≤ b) : Test t b x y := by
  refine ⟨1,?_⟩
  rw [one_nsmul,add_assoc]
  exact tsub_le_iff_left.mp (tsub_le_iff_left.mp h)

theorem orient {t z : A} (hz : ¬ t ≤ z) (pairs : Finset (A × A)) :
    ∃ b, ¬ Hit t b z ∧ ∀ a ∈ pairs, Test t b a.1 a.2 ∨ Test t b a.2 a.1 := by
  classical
  induction pairs using Finset.induction_on with
  | empty =>
    refine ⟨0,?_,by simp⟩
    rintro ⟨n,hn⟩
    exact hz (by simpa using hn)
  | @insert a s _ ih =>
    obtain ⟨b,hb,hs⟩ := ih
    have step {c : A} (h : b ≤ c) (hc : ¬Hit t c z)
        (ha : Test t c a.1 a.2 ∨ Test t c a.2 a.1) :
        ¬Hit t c z ∧ ∀ p ∈ insert a s, Test t c p.1 p.2 ∨ Test t c p.2 p.1 := by
      refine ⟨hc,?_⟩
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact ha
      · exact (hs p hp).imp (fun h0 => Hit.lift h0 h) (fun h0 => Hit.lift h0 h)
    rcases choose_side (p := t - a.2) (q := t - a.1)
         (triple t a.2) (triple t a.1) hb with h | h
    · exact ⟨_,step le_self_add h (.inl (test_of_diff le_add_self))⟩
    · exact ⟨_,step le_self_add h (.inr (test_of_diff le_add_self))⟩

#print axioms MonusTest.orient
end MonusTest
