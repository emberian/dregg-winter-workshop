-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.OrderEscrow

/-!
# Positive paths through the epoch escrow

`wp` allows rejection of a failed external call. Here we also require a
path with *successful* calls. `Finishes` interprets the commands used by
the escrow in continuation form, with actual `Ran` witnesses for the two
external effects. It interprets the command text. No theorem connects it to Frame.run.
OrderEscrowRun exercises the compiled bytes, with gas charged by Jaune.
-/
namespace Dreggference.Evm.OrderEscrow.Window

open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551.Gate
set_option autoImplicit false
set_option maxRecDepth 4000

def Finishes (ctx : CallContext) (final : World) : Cmd → (St → Prop) → St → Prop
  | .skip, k, st => k st
  | .stop, _, st => st.w = final
  | .seq a b, k, st => Finishes ctx final a (Finishes ctx final b k) st
  | .set i x, k, st => k (st.set i (x.ev ctx st))
  | .sstore a x, k, st => ctx.isStatic = false ∧ k {st with w := write ctx st.w (a.ev ctx st) (x.ev ctx st)}
  | .ite c a b, k, st => (c.ev ctx st ≠ 0 ∧ Finishes ctx final a k st) ∨
      (c.ev ctx st = 0 ∧ Finishes ctx final b k st)
  | .pay dst amt _, k, st => ∃ w', Ran ctx false st.w w' (dst.ev ctx st) (amt.ev ctx st) [] [] ∧ k {st with w := w'}
  | .call ro to sel args none out _ _, k, st =>
      ∃ w' vals, vals.length = out.length ∧
        Ran ctx ro st.w w' (to.ev ctx st) 0 (callInput sel (args.ev ctx st) []) vals ∧
        k ({st with w := w'}.sets out vals)
  | _, _, _ => False

variable {ctx : CallContext} {final : World} {k : St → Prop} {st : St}

private theorem guard_ok {c : Exp} {err : Nat} {d : Cmd} (ok : c.ev ctx st ≠ 0)
    (next : Finishes ctx final d k st) : Finishes ctx final (.seq (.require c err) d) k st :=
  Or.inl ⟨ok,next⟩

/-- The exact layout of a funded order and in-time positive record. -/
structure ValidFill (p : Params) (ctx : CallContext) (w : World) : Prop where
  writable : ctx.isStatic = false
  free : ctx.value.toNat = 0
  len : (Nat.toU256 ctx.calldata.length).toNat = 610
  tag : at_ ctx 4 / 2^144 = termsTag
  tagA : at_ ctx 394 / 2^104 = accountTag
  program : at_ ctx 413 = p.program
  genesis : at_ ctx 445 = p.genesis
  tagR : at_ ctx 509 / 2^192 = recordTag
  same : recordOf ctx = orderId ctx
  funded : slot ctx w (orderId ctx) = 1
  filled : kind ctx = 1
  time : OrderEscrow.time ctx ≤ expiry ctx
  dest : payee ctx ≠ 0

/-- There is no clock guard on a record settlement. The explicit route is
the one selected by the epoch dispatcher (`settlement_window`). Even a fill
at the last Solana second can settle in the entire grace period. -/
theorem known_fill_settles {p : Params} {mid : World}
    (h : ValidFill p ctx st.w)
    (known : Ran ctx true st.w mid p.gate 0 (callInput Sel.known [leaf ctx] []) [1])
    (paid : Ran ctx false (write ctx mid (orderId ctx) 2) final (payee ctx) (amount ctx) [] []) :
    Finishes ctx final (.seq (.require (.isz (.env .value)) 6) (settleC p)) k st := by
  refine guard_ok (bit_ne.mpr h.free) ?_
  simp only [settleC, Cmd.block]
  refine guard_ok (bit_ne.mpr h.len) ?_
  refine guard_ok (by rw [ev_eq, ev_shr _ _ (by decide), ev_at _ _ (by decide)]; exact bit_ne.mpr h.tag) ?_
  refine guard_ok (by rw [ev_eq, ev_shr _ _ (by decide), ev_at _ _ (by decide)]; exact bit_ne.mpr h.tagA) ?_
  refine guard_ok (bit_ne.mpr (h.program.trans (Nat.mod_eq_of_lt p.small.2.2.1).symm)) ?_
  refine guard_ok (bit_ne.mpr (h.genesis.trans (Nat.mod_eq_of_lt p.small.2.2.2.1).symm)) ?_
  refine guard_ok (by rw [ev_eq, ev_shr _ _ (by decide), ev_at _ _ (by decide)]; exact bit_ne.mpr h.tagR) ?_
  refine guard_ok (st := st.set 1 (orderId ctx)) (bit_ne.mpr h.same) ?_
  refine guard_ok (bit_ne.mpr h.funded) ?_
  refine ⟨mid,[1],rfl,?_,?_⟩
  · have he : (Exp.lit p.gate).ev ctx (st.set 1 (orderId ctx)) = p.gate :=
      Nat.mod_eq_of_lt (Nat.lt_trans p.small.2.2.2.2 (by decide))
    rw [he]
    exact known
  · refine guard_ok (by rw [ev_eq]; exact bit_ne.mpr (show (1 : Nat) = 1 from rfl)) ?_
    refine ⟨h.writable, Or.inl ⟨?_, ?_⟩⟩
    · rw [ev_eq, ev_shr _ _ (by decide), ev_at _ _ (by decide)]
      exact bit_ne.mpr h.filled
    · refine guard_ok ?_ (guard_ok ?_ ?_)
      · simp (disch := decide) only [ev_le, ev_shr, ev_at]
        exact bit_ne.mpr h.time
      · rw [ev_shr _ _ (by decide), ev_at _ _ (by decide)]
        exact h.dest
      · refine ⟨final, ?_, rfl⟩
        simp (disch := decide) only [ev_shr, ev_at]
        exact paid

/-- Every term needed for the independent clock path. In particular,
there is no witness or call involving the record gate. -/
theorem refund_available {win : Window} (writable : ctx.isStatic = false)
    (free : ctx.value.toNat = 0) (len : (Nat.toU256 ctx.calldata.length).toNat = 394)
    (tag : at_ ctx 4 / 2^144 = termsTag) (late : refundTime win ctx < ctx.block.timestamp.toNat)
    (funded : slot ctx st.w (orderId ctx) = 1)
    (paid : Ran ctx false (write ctx st.w (orderId ctx) 2) final (maker ctx) (amount ctx) [] []) :
    Finishes ctx final (refundC win) k st := by
  simp only [refundC, Cmd.block]
  refine guard_ok (bit_ne.mpr free) (guard_ok (bit_ne.mpr len) (guard_ok (by rw [ev_eq, ev_shr _ _ (by decide), ev_at _ _ (by decide)]; exact bit_ne.mpr tag) ?_))
  refine guard_ok ?_ ?_
  · rw [ev_lt, refundTime_ev, ev_now]
    exact bit_ne.mpr late
  · refine guard_ok (st := st.set 1 (orderId ctx)) (bit_ne.mpr funded) ?_
    refine ⟨writable, final, ?_, rfl⟩
    simp (disch := decide) only [ev_shr, ev_at]
    exact paid

#assert_std_axioms known_fill_settles refund_available

end Dreggference.Evm.OrderEscrow.Window
