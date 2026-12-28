-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileDeferredPrize

/-!
# One pending wallet upgrade, with a fee

Exercise the executable account comparison with the actual wallet verifier
terms and feed the same commitments and debit to the L2 kernel. The example
backend checks the payer statement directly. This test supplies no proof
bytes and does not simulate the kernel shards.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile.Dag.Receiver.Control

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.ZkLean.AgileVerifier

set_option autoImplicit false
set_option exponentiation.threshold 512

/-- One extra assertion in the verifier in force. The state is still
written for the direct verifier. -/
private def pending : Impl :=
  { treeImpl with code := .seq (.assert .tt) treeImpl.code }

private def arena (bounty : Word) (force written : Dg) : Heap := fun p =>
  match p.toNat with
  | 2 => (70#64, 5#64)
  | 4 => (bounty, 30#64)
  | 5 => (0#64, 6#64)
  | 6 => (42#64, 0#64)
  | 10 => (1#64, 1#64)
  | 11 => (100#64, 0#64)
  | 18 => (3#64, 0#64)
  | 22 => (4#64, 0#64)
  | 26 => (3#64, 0#64)
  | 46 => (force.a, force.b)
  | 47 => (force.c, force.d)
  | 48 => (written.a, written.b)
  | 49 => (written.c, written.d)
  | _ => (0#64, 0#64)

private def trial (pre post : Dg) (debit : Word) (reverse : Bool) (credit : Word) (fee : Nat) : Option L2State :=
  let source : VkAccount := ⟨Example.keyAny, none, (wide pre), [(native, 500)], 0⟩
  let start := { Example.start with accounts := put Example.pool (.vk source) Example.start.accounts }
  let checkLeg := fun (vk : Digest) (st : LegStatement) (witness : Unit) =>
    if vk = Example.keyAny then
      st.tx == 3#400 && st.key == Example.pool && st.nonce == 0 && st.slot == 9 &&
        st.before == (wide pre) && st.after == (wide post) && ofDeltas st.deltas == [(native, -300), (1#64, 0)]
    else Example.be.leg vk st witness
  let be := { Example.be with leg := checkLeg }
  let payer : Leg Unit := ⟨Example.pool, (wide post), deltasOf debit 1#64 0#64, (), 0⟩
  let finder : Leg Unit := ⟨Example.cell, 95#400, deltasOf credit 0#64 0#64, (), 0⟩
  exec Example.cfg be start ⟨3#400, [], .builtin (),
    if reverse then [finder, payer] else [payer, finder], [], fee⟩

private def balances (post : Dg) : Option L2State → Bool
  | none => false
  | some s =>
    match get Example.pool s.accounts, get Example.cell s.accounts with
    | some (.vk payer), some (.vk finder) =>
      payer.commitment == (wide post) && net payer.port native == 200 &&
      net finder.port native == 297 && s.fees == 3 && payer.nonce == 1 && finder.nonce == 1
    | _, _ => false

/-- The first improvement has already earned one step. The second
saves three more. Paying against the written verifier would pay four. -/
private def pendingPayment : Bool :=
  let force := verifierName block pending
  let written := verifierName block directImpl
  let m := arena 500#64 force written
  let prize := prizeFor m pending treeImpl
  let debit := -(w64 prize)
  let pre := heldName block m pending directImpl 500#64
  let post := heldName block m treeImpl directImpl 200#64
  prize == 300 && prizeFor m directImpl treeImpl == 400 &&
  prizeFor m directImpl pending + prize == prizeFor m directImpl treeImpl &&
  prizeFor (arena 250#64 force written) pending treeImpl == 250 &&
  wide (Contract.B m 12) == Example.cell && wide (Contract.B m 10) == Example.pool &&
  checkAccount m wallet pending directImpl treeImpl post debit 200#64 &&
  !(checkAccount m wallet directImpl pending treeImpl post debit 200#64) &&
  !(checkAccount m wallet pending directImpl treeImpl pre debit 200#64) &&
  !(checkAccount m wallet pending directImpl treeImpl post (-400#64) 200#64) &&
  balances post (trial pre post debit false 297#64 3) &&
  balances post (trial pre post debit true 297#64 3) &&
  (trial pre post debit false 300#64 3).isNone && (trial pre post debit true 297#64 0).isNone

#guard pendingPayment
#guard registersFit {treeImpl with code := .set (.reg (2^62 - 1))}
#guard !registersFit {treeImpl with code := .seq treeImpl.code (.set (.reg (2^62)))}

end PanZk.Zkvm.SolanaSquared.Agile.Dag.Receiver.Control
