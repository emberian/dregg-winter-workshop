import PanZk.Bushel.Examples
import PanZk.Bushel.Escrow

/-!
# The escrow's payment calls at a verified context

The escrow's step decides on the context words a call publishes. `Call.At`
says those words are the words of a call context `a` for the operation's
grant bit: the caller, the principal acted for under that bit, the slice of
the caller's grant, and the verified era. A receiver that verified `a` for
the call whose digest a turn's header carries checks `Call.At` by comparing
five words.

`settle_at`, `roll_at`, `expire_at`: an accepted payment call whose context
words are those of `a` is the tab escrow's `tabStep` at `a`, accepted, with
the state and the delta the turn published. So everything proved of
`TabEscrowBushel` at verified contexts holds of the payment turns of an
escrow cell: the class adds the lifecycle around the tab escrow and does not
change what a payment is.
-/

namespace PanZk.Bushel.Escrow

open PanZk.Bushel PanZk.Bushel.Examples
open PanZk.Bushel.Kit (W)

set_option autoImplicit false

/-- The context words of the call are those of the call context `a` for the
    grant bit `bit`. -/
def Call.At (c : Call) (a : AuthCtx) (bit : Nat) : Prop :=
  c.caller = a.caller ∧ c.actor = a.actsFor bit ∧ c.floor = a.grant.offset ∧
    c.ceil = a.sliceEnd ∧ c.era = a.verifiedEra

/-- The tab escrow inside an escrow cell. -/
def St.tab (s : St) : TabState :=
  ⟨s.asset, s.budget, s.grace, s.expiry, s.settled, s.closed, s.payer, s.payee⟩

/-- **An accepted settlement is `tabStep` at the verified context.** -/
theorem settle_at {c : Call} {s : St} {r : Result} (h : Accepted c s r) (tag : c.tag = 0)
    (a : AuthCtx) (ctx : c.At a 0) :
    tabStep a s.tab (.settle c.p0) = .accepted (r.st.tab, [⟨r.dAsset, r.dDelta⟩]) := by
  obtain ⟨all, rfl⟩ := h.at (a := settle) (by rw [tag]; exact List.mem_cons_self)
  arm_facts all
  obtain ⟨-, -, -, -, -, -, ⟨caller, actor⟩, closed, above, ⟨⟨fits, floor⟩, ceil⟩⟩ := all
  obtain ⟨c1, c2, c3, c4, -⟩ := ctx
  rw [c1] at caller
  rw [c2] at actor
  rw [c3] at floor
  rw [c4] at ceil
  show (if a.caller = s.payee ∧ a.actsFor 0 = s.payer then _ else _) = _
  rw [ite_eq_left ⟨caller, actor⟩]
  show (if s.closed = 0#64 then _ else _) = _
  rw [ite_eq_left (show s.closed = 0#64 from closed)]
  show (if s.settled.toNat < c.p0.toNat then _ else _) = _
  rw [ite_eq_left above]
  show (if c.p0.toNat ≤ s.budget.toNat ∧ a.grant.offset.toNat ≤ s.settled.toNat ∧
    c.p0.toNat ≤ a.sliceEnd.toNat then _ else _) = _
  rw [ite_eq_left ⟨fits, floor, ceil⟩]
  rfl

/-- **An accepted lease extension is `tabStep` at the verified context.** -/
theorem roll_at {c : Call} {s : St} {r : Result} (h : Accepted c s r) (tag : c.tag = 1)
    (a : AuthCtx) (ctx : c.At a 1) :
    tabStep a s.tab (.roll c.p0) = .accepted (r.st.tab, []) := by
  obtain ⟨all, rfl⟩ := h.at (a := roll)
    (by rw [tag]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  arm_facts all
  obtain ⟨-, -, -, -, -, -, actor, closed, later⟩ := all
  rw [ctx.2.1] at actor
  show (if a.actsFor 1 = s.payer then _ else _) = _
  rw [ite_eq_left actor]
  show (if s.closed = 0#64 then _ else _) = _
  rw [ite_eq_left (show s.closed = 0#64 from closed)]
  show (if s.expiry.toNat ≤ c.p0.toNat then _ else _) = _
  rw [ite_eq_left later]
  rfl

/-- **An accepted expiry is `tabStep` at the verified context.** -/
theorem expire_at {c : Call} {s : St} {r : Result} (h : Accepted c s r) (tag : c.tag = 2)
    (a : AuthCtx) (ctx : c.At a 2) :
    tabStep a s.tab .expire = .accepted (r.st.tab, [⟨r.dAsset, r.dDelta⟩]) := by
  obtain ⟨all, rfl⟩ := h.at (a := expire)
    (by rw [tag]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  arm_facts all
  obtain ⟨-, -, -, -, actor, closed, ⟨due, grace⟩⟩ := all
  obtain ⟨-, c2, -, -, c5⟩ := ctx
  rw [c2] at actor
  rw [c5] at due grace
  show (if a.actsFor 2 = s.payer then _ else _) = _
  rw [ite_eq_left actor]
  show (if s.closed = 0#64 then _ else _) = _
  rw [ite_eq_left (show s.closed = 0#64 from closed)]
  show (if s.expiry.toNat ≤ a.verifiedEra.toNat ∧
    s.grace.toNat ≤ (a.verifiedEra - s.expiry).toNat then _ else _) = _
  rw [ite_eq_left ⟨due, grace⟩]
  rfl

#assert_std_axioms settle_at roll_at expire_at

end PanZk.Bushel.Escrow
