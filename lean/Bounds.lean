import Checker
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Quantitative bounds for a single finite sample, independent of
the size of the underlying semiring. They do not bound sample size. -/

namespace MonusTest.Bounds
open scoped Classical
universe u
variable {S : Type u} [Semiring S] (F : Finset (W S))

def f (n : ℕ) : ℕ := n+3+5*(n*n)

theorem f_mono : Monotone f := by
  intro m n h
  exact Nat.add_le_add (Nat.add_le_add_right h 3) (Nat.mul_le_mul_left 5 (Nat.mul_le_mul h h))

theorem grow_card : (grow F).card ≤ f F.card := by
  unfold grow f
  refine Finset.card_union_le _ _ |>.trans (Nat.add_le_add ?_ ?_)
  · refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_singleton _).le)))
  · rw [Nat.mul_comm 5,← Finset.card_product]
    apply Finset.card_biUnion_le_card_mul
    intro p _
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    exact Nat.succ_le_succ (Finset.card_singleton _).le

theorem footprint_bound : (footprint F).card ≤ f (f F.card) :=
  (grow_card (grow F)).trans (f_mono (grow_card F))

/-- Raw integer tickets are counted before clipping each column to the cap. -/
theorem ticket_card :
    Fintype.card (Ticket F) =
      (2*(F.card+1)+1)^((F.card*F.card)*(1+(footprint F).card)) := by
  let e : Ticket F ≃ (Index F → Lim F) × (Index F → ↥(footprint F) → Lim F) :=
    ⟨fun t => (t.cap,t.column),fun p => ⟨p.1,p.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr e]
  simp only [Index,Lim,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe,← pow_mul,← pow_add]
  rw [Nat.mul_add (F.card*F.card),Nat.mul_one,Nat.mul_comm (footprint F).card]

theorem ticket_bound :
    Fintype.card (Ticket F) ≤
      (2*(F.card+1)+1)^((F.card*F.card)*(1+f (f F.card))) := by
  rw [ticket_card]
  exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (footprint_bound F) _))

#print axioms footprint_bound
#print axioms ticket_card
#print axioms ticket_bound
end MonusTest.Bounds
