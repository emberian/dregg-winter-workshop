-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ShieldedFlowDeferred

/-!
# A waiting receipt in a live or a frozen account

At the boundary of the authenticated list. The reader opens the old
root at an index, keeps the prefix subtrees, and packs the suffix one
position earlier. The hash computations implementing this list operation
are separate from these statements.
-/
namespace PanZk.Zkvm.ShieldedFlowDeferred

open PanZk.Pool
open PanZk.Pool.NoteLedger
open PanZk.Pool.FlowKeeperSettle (Market Order)
open PanZk.Pool.FlowSelfSettle (Pending)
open PanZk.Pool.FrozenEscape (legCircuit legPublics legNote)
open PanZk.Pool.PoolSpend (TraceCollision)
open PanZk.Zkvm.ShieldedFrozenExit
open PanZk.Zkvm.ShieldedFlowFrozenExit

set_option autoImplicit false

variable {m : Market} {d : Nat} {scope : List Word} {x : Receipt} {a b : List Receipt}

/-- Every remaining pair, including its clearing, stays in original order. -/
theorem packed_take (once : ((a ++ x :: b).map (name m)).Nodup) :
    Pending.take (name m x) (entries m (a ++ x :: b)) =
      some (x.item.clear, entries m (a ++ b)) := by
  induction a with
  | nil => simp [entries, table, Pending.take, name, Waits.entry]
  | cons y a ih =>
    rw [List.cons_append, List.map_cons, List.nodup_cons] at once
    have ne : name m y ≠ name m x := by
      intro e
      exact once.1 (e.symm ▸ List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self))
    change Pending.take (name m x) ((name m y, y.item.clear) :: entries m (a ++ x :: b)) =
      some (x.item.clear, (name m y, y.item.clear) :: entries m (a ++ b))
    rw [Pending.take, if_neg ne, ih once.2]
    rfl

theorem live_at {L : Notes} (v : Valid m ⟨L, a ++ x :: b⟩)
    (hm : m.Shaped) (ho : x.item.order.Shaped) {u w : List Word}
    (hu : u.length = 4) (hw : w.length = 4) {z : Nat → Word}
    (sat : FlowSelfSettle.selfCircuit.Sat
      (FlowSelfSettle.selfPublics m x.item.clear (name m x, u, w)) z) :
    Pending.take (name m x) (entries m (a ++ x :: b)) = some (x.item.clear, entries m (a ++ b)) ∧
    ((∃ p, Move m d scope (.live ⟨L, a ++ x :: b⟩) (some x)
        (.live ⟨deliver d m L p, a ++ b⟩) ∧ (p.notes m).map Note.cm = [u, w]) ∨
      name m x = SwapClear.none4 ∨
      ∃ j : Order, TraceCollision (x.item.order.queries m ++ j.queries m)) := by
  refine ⟨packed_take v.once, ?_⟩
  have perm : (a ++ x :: b).Perm (x :: (a ++ b)) := by
    clear v
    induction a with
    | nil => exact List.Perm.refl _
    | cons y a ih => exact (ih.cons y).trans (List.Perm.swap _ _ _)
  rcases claim_of_trace (S := ⟨L, a ++ x :: b⟩) perm hm ho hu hw sat with ⟨p, h, e⟩ | bad
  · exact .inl ⟨p, Move.collect h, e⟩
  · exact .inr bad

/-- Connect the frozen exit circuit to the same payout event as in
`paid_once`. The port pays the money component and still covers all
other outstanding claims. -/
theorem frozen_at {Q : Asked} {S : State} {L : Notes} {port : Nat} {G : Gone}
    (v : Valid m S) (waiting : Waiting m x (.frozen S port G))
    (stands : Stands Q d scope m S.notes (items S) port G L)
    (hm : m.Shaped) (ho : x.item.order.Shaped) {out : Word} {binding : List Word} {z : Nat → Word}
    (sat : legCircuit.Sat (legPublics m x.item.clear (name m x) false out binding) z) :
    (∃ H, Move m d scope (.frozen S port G) (some x) (.frozen S port H) ∧
      H.paid = G.paid + out.toNat ∧ out.toNat = x.item.money ∧
      Stands Q d scope m S.notes (items S) port H L) ∨
    name m x = SwapClear.none4 ∨ (∃ j : Order, TraceCollision (x.item.order.queries m ++ j.queries m)) ∨
      ∃ j : FlowKeeperSettle.Opened, TraceCollision [j.query, (legNote m x.item.clear x.item.order false).query] := by
  have once : ((items S).map fun y => y.order.note m).Nodup := by
    simpa [items, name, Function.comp_def] using! v.once
  rcases a_pending_order_leaves_with_its_fill hm stands once
    (List.mem_map_of_mem waiting.1) ho waiting.2 sat with ⟨H, pay, amt, after, _⟩ | bad
  · have e : out.toNat = x.item.money := by
      unfold leaves at pay
      split at pay
      · obtain rfl := Option.some.inj pay
        exact Nat.add_left_cancel amt
      · cases pay
    rw [e] at pay
    exact .inl ⟨H, Move.escape waiting.1 pay, e.symm ▸ amt, e, after⟩
  · exact .inr bad

#assert_std_axioms packed_take live_at frozen_at

end PanZk.Zkvm.ShieldedFlowDeferred
