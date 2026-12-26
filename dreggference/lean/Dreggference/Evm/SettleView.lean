-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.CallTreeSwap
import Dreggference.Evm.StateInvFrame

/-! # Settlement from one account read

The ordinary account word suffices whenever it differs from the empty
word. Only an empty word needs a membership bit, since a missing entry
and a present empty account have the same word. For runs preserving
EIP-161 the frame invariants supply this bit, even on a failed call. -/
namespace Dreggference.Evm.Sym
open Jaune Dreggference.Evm.BlockLog Dreggference.Evm.StateTrie
set_option autoImplicit false

def settlementRead (s : State) (a : Address) : Val × Bool :=
  (view s (.acct a), decide (AccountExists s a))

theorem emptyTouch_of_read {s t : State} {a : Address}
    (hc : CodesApart s t a) (hr : settlementRead s a = settlementRead t a) :
    accountExistsAndIsEmpty s a ↔ accountExistsAndIsEmpty t a := by
  obtain ⟨v, bit⟩ := Prod.mk.inj hr
  have eq := acctEq_of_view hc v
  have mem : AccountExists s a ↔ AccountExists t a := by
    change decide (AccountExists s a) = decide (AccountExists t a) at bit
    exact ⟨fun h => of_decide_eq_true (bit.symm.trans (decide_eq_true h)),
      fun h => of_decide_eq_true (bit.trans (decide_eq_true h))⟩
  exact and_congr mem (isEmpty_congr eq.nonce eq.bal eq.code)

/-- On an ordinary nonempty read, neither membership nor code injectivity is needed. -/
theorem emptyTouch_of_word {s t : State} {a : Address} {w : AcctW}
    (hs : view s (.acct a) = .acct w) (ht : view t (.acct a) = .acct w)
    (hne : w ≠ emptyW) :
    accountExistsAndIsEmpty s a ↔ accountExistsAndIsEmpty t a := by
  have no : ∀ u : State, view u (.acct a) = .acct w → ¬ accountExistsAndIsEmpty u a := by
    intro u h he
    exact hne ((Val.acct.inj h).symm.trans (acctW_of_isEmpty he.2))
  exact iff_of_false (no s hs) (no t ht)

/-- Successful calls read the recipient in the exit state. A revert or halt
uses the checkpoint, even if the child modified the recipient. -/
def settleStates (child : Frame) (Sc S : State) : Frame.Exit → State × State
  | .finished _ s => (S, s.world.state)
  | _ => (Sc, child.checkpoint.world.state)

variable {child : Frame} {Sc S : State} {x : Frame.Exit}

theorem settleAgree_of_read
    (hc : CodesApart (settleStates child Sc S x).1 (settleStates child Sc S x).2
      child.message.context.recipient)
    (hr : settlementRead (settleStates child Sc S x).1 child.message.context.recipient =
      settlementRead (settleStates child Sc S x).2 child.message.context.recipient) :
    SettleAgree child Sc S x := by
  have h := emptyTouch_of_read hc hr
  cases x <;> exact h

theorem settleAgree_of_word {w : AcctW} (hne : w ≠ emptyW)
    (hs : view (settleStates child Sc S x).1 (.acct child.message.context.recipient) = .acct w)
    (ht : view (settleStates child Sc S x).2 (.acct child.message.context.recipient) = .acct w) :
    SettleAgree child Sc S x := by
  have h := emptyTouch_of_word hs ht hne
  cases x <;> exact h

/-- An empty recipient is absent on a fork that preserves EIP-161.
This applies to the checkpoint on failure and to the exit on success. -/
theorem settleAgree_of_noEmpty
    (hl : StateInv.NoEmpty (settleStates child Sc S x).1)
    (hr : StateInv.NoEmpty (settleStates child Sc S x).2) :
    SettleAgree child Sc S x := by
  have absent : ∀ {w : State}, StateInv.NoEmpty w → ∀ a, ¬ accountExistsAndIsEmpty w a :=
    fun hw a h => (StateInv.NoEmpty.exists_iff hw a).mp h.1 h.2
  have h := iff_of_false (absent hl child.message.context.recipient)
    (absent hr child.message.context.recipient)
  cases x <;> exact h

/-- Entry and execution preserve absence of present empty accounts.
No relation between the two recipients' codes or account words is required. -/
theorem settleAgree_of_runs {X : Address → Prop} {other : Frame} {r r' : Frame.Running}
    {y : Frame.Exit} (hf : StateInv.FrameOk X child) (hf' : StateInv.FrameOk X other)
    (he : enter child = .run r) (he' : enter other = .run r')
    (hx : Frame.run r = .ok x) (hy : Frame.run r' = .ok y) :
    SettleAgree child other.checkpoint.world.state y.state.world.state x := by
  have exitOk : ∀ {f : Frame} {cr : Frame.Running} {z : Frame.Exit},
      StateInv.FrameOk X f → enter f = .run cr → Frame.run cr = .ok z →
      StateInv.NoEmpty z.state.world.state := by
    intro f cr z h ent run
    have hi : StateInv.EntryOk X f (enter f) := StateInv.enterWith_inv h f.startState
    rw [ent] at hi
    exact (StateInv.Frame.run_inv hi.1 run).1
  have h := exitOk hf he hx
  have h' := exitOk hf' he' hy
  apply settleAgree_of_noEmpty
  · cases x
    · exact h'
    · exact hf'.1
    · exact hf'.1
  · cases x
    · exact h
    · exact hf.1
    · exact hf.1

/-- The actual settlement equation, using the two executions instead of
a nonempty word or a separately published membership bit. -/
theorem settle_of_runs {X : Address → Prop} {other : Frame} {r r' : Frame.Running}
    {y : Frame.Exit} (hk : child.message.kind = .call) (O : State)
    (hf : StateInv.FrameOk X child) (hf' : StateInv.FrameOk X other)
    (he : enter child = .run r) (he' : enter other = .run r')
    (hx : Frame.run r = .ok x) (hy : Frame.run r' = .ok y) :
    Jaune.settle ⟨reMsg O child.message, reState other.checkpoint.world.state child.checkpoint⟩
        (reExit y.state.world.state x) =
      (Jaune.settle child x).map (reRes y.state.world.state) :=
  settle_re hk O _ _ x (settleAgree_of_runs hf hf' he he' hx hy)

#assert_std_axioms settleAgree_of_noEmpty settleAgree_of_runs settle_of_runs

/-- A matching nonempty read at the head of both replay suffixes
suffices for the whole settlement equation. -/
theorem settle_of_replay (hk : child.message.kind = .call) (O : State)
    {w : AcctW} {l l' : List Acc} {g g' : Key → Val} (hne : w ≠ emptyW)
    (hs : Acc.steps (view (settleStates child Sc S x).1)
      (.rd (.acct child.message.context.recipient) (.acct w) :: l) = some g)
    (ht : Acc.steps (view (settleStates child Sc S x).2)
      (.rd (.acct child.message.context.recipient) (.acct w) :: l') = some g') :
    Jaune.settle ⟨reMsg O child.message, reState Sc child.checkpoint⟩ (reExit S x) =
      (Jaune.settle child x).map (reRes S) :=
  settle_re hk O Sc S x (settleAgree_of_word hne (steps_rd hs).1 (steps_rd ht).1)

#assert_std_axioms settleAgree_of_read settleAgree_of_word settle_of_replay
end Dreggference.Evm.Sym
