import Words
namespace MonusTest
open scoped Classical
universe u v

variable {S : Type u} [Semiring S] {B : Type v} [Semiring B] [PartialOrder B]
  [CanonicallyOrderedAdd B] [Sub B] [OrderedSub B]
variable {c : Prop}

omit [Sub B] [OrderedSub B] in
lemma mul_compare {x y : B} (h : x ≤ y) (z : B) :
    x*z ≤ y*z ∧ z*x ≤ z*y := by
  obtain ⟨d,rfl⟩ := exists_add_of_le h
  rw [add_mul,mul_add]
  exact ⟨le_self_add,le_self_add⟩

theorem rows_of_map (f : S →+* B) (hf : Function.Injective f)
    (hc : c → ∀ x y : B, x * y = y * x) : Passes S c := by
  intro F
  let s := insert (0:B) (F.image (score f))
  have elems : ∀ x ∈ F, score f x ∈ s := by
    intro x hx
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)
  have hcard : s.card ≤ F.card + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
  have R (i : Index F) :
      ∃ (C : ℕ) (w : B → ℕ), C ≤ 2 * (F.card + 1) ∧
       w 0 = 0 ∧ (∀ x, w x ≤ C) ∧ Monotone w ∧
       (∀ x ∈ s, ∀ y ∈ s, w (x+y) = C ↔ C ≤ w x + w y) ∧
       (¬score f i.1 ≤ score f i.2 → w (score f i.1) = C ∧ w (score f i.2) < C) := by
    by_cases h : score f i.1 ≤ score f i.2
    · exact ⟨0,fun _ => 0,Nat.zero_le _,rfl,fun _ => le_rfl,monotone_const,
        fun _ _ _ _ => by simp,fun e => False.elim (e h)⟩
    obtain ⟨C,w,h1,h2,h3,h4,h5,h6,h7⟩ := row s (Finset.mem_insert_self _ _) h
    exact ⟨C,w,h1.trans (Nat.mul_le_mul_left 2 hcard),h2,h3,h4,h7,fun _ => ⟨h5,h6⟩⟩
  choose cap w h1 h2 h3 hm hgate hsep using R
  let r : Board F := ⟨cap,fun i a => w i (score f a)⟩
  have fwd {x y : W S} (h : score f x ≤ score f y) : r.le x y := by
    intro i h0
    exact le_antisymm (h3 i _) (h0.ge.trans (hm i h))
  have back {x y : W S} (hx : x ∈ F) (hy : y ∈ F) (h : r.le x y) :
      score f x ≤ score f y := by
    by_contra hn
    let i : Index F := (⟨x,hx⟩,⟨y,hy⟩)
    have hs := hsep i hn
    exact hs.2.ne (h i hs.1)
  have eq {x y : W S} (h : score f x = score f y) : Seen r.le x y :=
    ⟨fwd h.le, fwd h.ge⟩
  refine ⟨r,h1,fun i x => h3 i _,?_,?_,?_,?_⟩
  · intro i
    exact (congrArg (w i) (score_O f)).trans (h2 i)
  · intro x hx y hy h i
    exact hm i (back hx hy h)
  · intro x hx y hy i
    change w i (score f (plus x y)) = cap i ↔ _
    rw [score_plus]
    exact hgate i _ (elems x hx) _ (elems y hy)
  constructor
  · intro x y z _ _ _
    exact eq (by simp [add_assoc])
  · intro x y z _ _ _
    exact eq (by simp [mul_add])
  · intro x y z _ _ _
    exact eq (by simp [add_mul])
  · intro x _
    exact eq (by simp)
  · intro x _
    exact eq (by simp)
  · intro h x y _ _
    exact eq (by rw [score_mul,score_mul,hc h])
  · intro x y z hx hy _ h
    obtain ⟨a,b⟩ := mul_compare (back hx hy h) (score f z)
    exact ⟨fwd (by rw [score_mul,score_mul]; exact a),
      fwd (by rw [score_mul,score_mul]; exact b)⟩
  · intro x y hx hy h
    apply fwd
    rw [score_plus,score_owe,add_tsub_cancel_of_le (back hx hy h)]
  · intro x y z hx _ hz hd hp
    constructor
    · intro ha
      apply fwd
      rw [score_plus]
      exact tsub_le_iff_left.mp (by rw [← score_owe]; exact back hd hz ha)
    · intro ha
      apply fwd
      rw [score_owe]
      exact tsub_le_iff_left.mpr (by rw [← score_plus]; exact back hx hp ha)
  · exact eq (by simp)
  · intro a b _ _
    exact eq (by simp)
  · intro a b _ _
    exact eq (by simp)
  · intro a b ha hb h
    apply hf
    simpa only [score_input] using le_antisymm (back ha hb h.1) (back hb ha h.2)

theorem necessary (h : Embeds S c) : Passes S c := by
  obtain ⟨B,s,o,k,d,j,f,hf,hc⟩ := h
  exact rows_of_map f hf hc

#print axioms MonusTest.rows_of_map
end MonusTest
