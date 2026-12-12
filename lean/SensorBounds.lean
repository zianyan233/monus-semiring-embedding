import Bounds
import Eliminate

/-! Exact size of the single-row search space, and its terminal relation
on the sample. Each no-longer-forced comparison has a scalar separator. -/

namespace MonusTest.Bounds
open scoped Classical
universe u
variable {S : Type u} [Semiring S] (F : Finset (W S))

theorem sensor_card :
    Fintype.card (Sensor F) = (2*(F.card+1)+1)^(1+(footprint F).card) := by
  let e : Sensor F ≃ Lim F × (↥(footprint F) → Lim F) :=
    ⟨fun t => (t.cap,t.col),fun p => ⟨p.1,p.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr e]
  simp only [Lim,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe,pow_add,pow_one]

theorem sensor_bound :
    Fintype.card (Sensor F) ≤ (2*(F.card+1)+1)^(1+f (f F.card)) := by
  rw [sensor_card]
  exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.add_le_add_left (footprint_bound F) _)

variable {F} {c : Prop} {R Q : Rel S}

lemma legal_anti {s : Sensor F} (sub : Inside F R Q) (good : Legal c Q s) : Legal c R s := by
  refine ⟨good.base,good.gate,fun x y r => good.reflect x y (sub _ x.2 _ y.2 r),
    good.assoc,good.left,good.right,good.zeroL,good.zeroR,good.perm,
    fun x y z r => good.context x y z (sub _ x.2 _ y.2 r),
    fun x y r => good.fill x y (sub _ x.2 _ y.2 r),?_,good.unit,good.named_pairs⟩
  intro x y z d p
  exact ⟨fun r => (good.lower x y z d p).1 (sub _ d _ z.2 r),
    fun r => (good.lower x y z d p).2 (sub _ x.2 _ p r)⟩

lemma next_stable {k : ℕ}
    (st : Inside F (Forced c F (rounds c F k)) (rounds c F k)) :
    Inside F (Forced c F (rounds c F (k+1))) (rounds c F (k+1)) := by
  have sub : Inside F (rounds c F (k+1)) (rounds c F k) := by
    intro x hx y hy r
    exact Or.elim r id (st x hx y hy)
  intro x hx y hy p
  exact Or.inl (st x hx y hy (fun s h => p s (legal_anti sub h)))

/-- By the terminal round the relation restricted to the sample coincides
with the intersection of the implications of all remaining scalar rows. -/
theorem terminal (c : Prop) (F : Finset (W S)) {m : ℕ} (n : F.card*F.card ≤ m)
    {x y : W S} (hx : x ∈ F) (hy : y ∈ F) :
    rounds c F m x y ↔ Forced c F (rounds c F m) x y := by
  constructor
  · intro h s ok hit
    have up : s.w y ≤ s.cap.val := by
      simp only [Sensor.w]
      split
      · exact min_le_right _ _
      · exact Nat.zero_le _
    exact le_antisymm up ((show s.w x = s.cap.val from hit).ge.trans
      (ok.reflect ⟨x,hx⟩ ⟨y,hy⟩ h))
  · obtain ⟨k,hk,st⟩ := stabilize c F
    have all (i : ℕ) (ki : k ≤ i) :
        Inside F (Forced c F (rounds c F i)) (rounds c F i) := by
      induction ki with
      | refl => exact st
      | step _ ih => exact next_stable ih
    exact all m (hk.trans n) x hx y hy

theorem unchanged (c : Prop) (F : Finset (W S)) {m : ℕ} (n : F.card*F.card ≤ m)
    {x y : W S} (hx : x ∈ F) (hy : y ∈ F) :
    rounds c F (m+1) x y ↔ rounds c F m x y :=
  ⟨fun h => Or.elim h id (terminal c F n hx hy).mpr,fun h => Or.inl h⟩

#print axioms sensor_card
#print axioms sensor_bound
#print axioms terminal
#print axioms unchanged
end MonusTest.Bounds
