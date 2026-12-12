import Caps

namespace MonusTest
variable {A : Type*} [AddCommMonoid A] [PartialOrder A]
  [CanonicallyOrderedAdd A] [Sub A] [OrderedSub A]
variable {t b x y z : A}

lemma by_le (h : x ≤ y) : Test t b x y :=
  test_iff.mpr (fun _ hk => hk.left (add_le_add h le_rfl))

lemma compose (h : Test t b x y) (k : Test t b y z) : Test t b x z :=
  test_iff.mpr (fun a ha => test_iff.mp k a (test_iff.mp h a ha))

omit [OrderedSub A] in
lemma below_top (x : A) : Test t b x t := Hit.of_le le_self_add

lemma at_top : Test t b t x ↔ Hit t b x := by simp [Test]

lemma dtest : Test t b (t - x) y ↔ Hit t b (x+y) := by
  constructor
  · intro h
    rw [add_comm]
    exact Hit.left h (add_le_add le_rfl tsub_tsub_le)
  · intro h
    have h1 : Test t b x (t - (t - x)) := Hit.of_le le_tsub_add
    rw [Test,add_comm]
    exact test_iff.mp h1 y h

lemma reverse_test (h : Test t b x y) : Test t b (t-y) (t-x) := by
  exact dtest.mpr h

open scoped Classical

/-- Number of columns not dominating x in the translation preorder. -/
noncomputable def count (s : Finset A) (t b x : A) : ℕ :=
  (s.filter (fun y => ¬Test t b x y)).card

lemma count_mono {s : Finset A} (h : Test t b x y) : count s t b x ≤ count s t b y := by
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter] at ha ⊢
  exact ⟨ha.1,fun k => ha.2 (compose h k)⟩

lemma count_strict {s : Finset A} (hx : x ∈ s) (h : Test t b x y)
    (k : ¬Test t b y x) : count s t b x < count s t b y := by
  apply Finset.card_lt_card
  constructor
  · intro a ha
    simp only [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1,fun k => ha.2 (compose h k)⟩
  · intro hsub
    exact (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hx,k⟩))).2 (by_le le_rfl)

/-- The second count fills the reflected half of the rank scale. -/
noncomputable def weight (s : Finset A) (t b x : A) : ℕ :=
  count s t b x + (count s t b t - count s t b (t - x))

noncomputable def capacity (s : Finset A) (t b : A) : ℕ := 2 * count s t b t

variable {s : Finset A}

lemma weight_mono (h : Test t b x y) : weight s t b x ≤ weight s t b y :=
  Nat.add_le_add (count_mono h) (Nat.sub_le_sub_left (count_mono (reverse_test h)) _)

lemma weight_strict (hx : x ∈ s) (h : Test t b x y) (k : ¬Test t b y x) :
    weight s t b x < weight s t b y :=
  Nat.add_lt_add_of_lt_of_le (count_strict hx h k)
    (Nat.sub_le_sub_left (count_mono (reverse_test h)) _)

lemma weight_zero (s : Finset A) (t b : A) : weight s t b 0 = 0 := by
  have hz : ∀ a, Test t b 0 a := fun a => by_le zero_le
  simp [weight,count,hz]

lemma complement (s : Finset A) (t b x : A) :
    weight s t b x + weight s t b (t-x) = capacity s t b := by
  have h : count s t b (t - (t - x)) = count s t b x := by
    exact le_antisymm (count_mono (by_le tsub_tsub_le))
      (count_mono (Hit.of_le le_tsub_add : Test t b x (t-(t-x))))
  have h1 := count_mono (s := s) (t := t) (b := b) (below_top x)
  have h2 := count_mono (s := s) (t := t) (b := b) (below_top (t-x))
  unfold weight capacity
  rw [h]
  omega

lemma top_weight (s : Finset A) (t b : A) : weight s t b t = capacity s t b := by
  simpa only [tsub_self,weight_zero,Nat.add_zero] using complement s t b t

lemma weight_bound (s : Finset A) (t b x : A) : weight s t b x ≤ capacity s t b :=
  (weight_mono (below_top x)).trans_eq (top_weight s t b)

lemma weight_hit (hz : (0:A) ∈ s) : weight s t b x = capacity s t b ↔ Hit t b x := by
  constructor
  · intro h
    by_contra k
    have hn : ¬ Test t b (t-x) 0 := by
      rw [dtest, add_zero]
      exact k
    have hs : weight s t b 0 < weight s t b (t-x) :=
      weight_strict hz (by_le zero_le) hn
    have he := complement s t b x
    rw [weight_zero] at hs
    omega
  · intro h
    exact le_antisymm (weight_bound s t b x) ((top_weight s t b).ge.trans
       (weight_mono (at_top.mpr h)))

/-- A row measures saturation, not necessarily the numeric sum below saturation. -/
theorem crossing (hy : y ∈ s) (cmp : Test t b (t-x) y ∨ Test t b y (t-x)) :
    Hit t b (x+y) ↔ capacity s t b ≤ weight s t b x + weight s t b y := by
  rw [← dtest, ← complement s t b x, Nat.add_le_add_iff_left]
  refine ⟨weight_mono,?_⟩
  intro hw
  by_contra k
  exact (weight_strict hy (cmp.resolve_left k) k).not_ge hw

/-- A threshold row of linear height that separates t from z, monotone
on all of A and exact at every pairwise sum in the sample. -/
theorem row (s : Finset A) (hz : (0:A) ∈ s) (h : ¬t ≤ z) :
    ∃ (c : ℕ) (w : A → ℕ), c ≤ 2*s.card ∧ w 0 = 0 ∧ (∀ x, w x ≤ c) ∧
      Monotone w ∧ w t = c ∧ w z < c ∧
      ∀ x ∈ s, ∀ y ∈ s, w (x+y) = c ↔ c ≤ w x + w y := by
  obtain ⟨b,hb,hh⟩ := orient h ((s.image (fun a => t-a)) ×ˢ s)
  refine ⟨capacity s t b, weight s t b, Nat.mul_le_mul_left 2 (Finset.card_filter_le _ _),
    weight_zero s t b, weight_bound s t b, fun _ _ he => weight_mono (by_le he),
    top_weight s t b, lt_of_le_of_ne (weight_bound _ _ _ _) (mt (weight_hit hz).mp hb),?_⟩
  intro x hx y hy
  rw [weight_hit hz]
  exact crossing hy (hh (t-x,y) (Finset.mem_product.mpr
    ⟨Finset.mem_image.mpr ⟨x,hx,rfl⟩,hy⟩))

#print axioms MonusTest.row
end MonusTest
