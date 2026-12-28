-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.EscapeProgram
import SolanaLift.Shown.EscapeShare

/-!
# All three devices take a native port out of a frozen proof vault

The port's existing bound key names a single wallet-authority descriptor. The
policy opens to three distinct Step trees. Each has a last leaf reserved for
escape, even when no leaf remains for a live turn. The three completed runs
must all be for the exact account at this root and the policy's one payee.

What the devices sign names the recorded balance and not what is left of it. One
or two devices can still be paid within their limits by the program's own proofs
(`ProgramOut`), on the count that this share is on too. So the program finds what
is left when it issues the receipt, and no payment in between spends the signatures.
-/

namespace SolanaLift.Shown.EscapeItem.PortOut
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit
open SolanaLift.Shown.Notes
open SolanaLift.Vault.Crossing (xAt xLeft xAmount rec_)
open ProgramOut

set_option autoImplicit false

def op := 39

/-- The list of one name that the key of a native port is of (`escape_item::port::SHAPE` on the wire). -/
def portNames : Stm := .all [
  put pBlk (.lit 0xa7aa73df61c3efb0), put (pBlk + 8) (.lit 0x936085c7186f5330),
  put (pBlk + 16) (.lit 0x248468157e8081a4), put (pBlk + 24) (.lit 0x77c77debb3386a50),
  zero 32 (lit pDigest), compress fPermute (lit pDigest) (lit pDigest) (lit pBlk)]

/-- What the receipt pays: the balance without what the count has. Where this share was issued before, what it was issued for,
so that a receipt that was lost can be had again. That the two accounts are the share and the count of this port is checked
after this (`shareFor`, `countFor`), which refuse where they are not. -/
def rest : Stm :=
  let share := acct 5
  let count := acct 6
  let gone : E := w8 count (aData + 8)
  .all [
    Crossing.ifOwned share (put xAmount (w8 share (aData + 40))) <|
      Crossing.ifOwned count (.all [must 1331 (le gone (at_ Out.oLam)), put xAmount (at_ Out.oLam - gone)]) (put xAmount (at_ Out.oLam)),
    must 1761 (ne (at_ xAmount) 0)]

/-- The scope takes the place of the account argument of `consentFor`.
The outer consent binds the vault and the fixed payee. -/
def message : Stm :=
  let up (x : E) := compress fPermute (lit pTx) (lit pTx) x
  .all [
    zero 32 (lit pTx), zero 32 (lit pBlk), put pBlk (.lit 0x5741504558495431),
    up (lit pBlk), up (dat dRoot), up (lit Out.oKey), up (lit Out.oVk), up (lit Out.oCm),
    put pBlk (w8 rec_ 72), put (pBlk + 8) (at_ Out.oLam), put (pBlk + 16) (w8 (at_ Crossing.zOpening) 80),
    up (lit pBlk),
    copy 32 (lit Out.oName) (dat dVault), copy 32 (lit Out.oKey) (lit pTx),
    put Crossing.xKey (dat dTo - lit aKey), zero 32 (lit Out.oLast), put Out.oLast 10,
    Out.word_, copy 32 (lit Out.oKey) rec_]

/-- `publicShare` opened the account at `dItem`. The remaining bytes are the
seven blocks of Policy and the four blocks of State, in that order. -/
def check : Stm :=
  let v := acct 4
  let a := at_ xAt
  let device (i : Nat) := a + lit (32 + i * 32)
  .all [
    -- Passing the wind deadline alone still permits another settlement.
    checkFrozenPinnedVault v (dat dPins), must 1760 (eq (w1 v (aData + Clean.v3Frozen)) 1),
    same 1751 32 v (dat dVault) aKey, same 1751 32 v (dat dRoot) (aData + Clean.v3StateRoot),
    must 1751 (eq (w8 v (aData + Clean.v3ConsumedSeq)) (w8 (dat dInbox))),
    must 1752 (eq (w8 rec_ 64) 5), allZero 1752 48 rec_ 80,
    need 1752 [eq (w8 rec_ 160) 1, eq (w8 rec_ 160) 2],
    must 1753 (eq (at_ xLeft) 352),
    .all <| (List.range 3).map fun i => nonzero 1754 32 (device i),
    .all <| [(0, 1), (0, 2), (1, 2)].map fun (i, j) => must 1754 (ne (Out.unlike 32 (device i) (device j)) 0),
    same 1755 32 a (dat dTo) 128,
    must 1756 (ne (w8 a 160) 0), must 1756 (ne (w8 a 192) 0),
    .all <| (List.range 6).map fun i => must 1756 (lt (w8 a (160 + 8 * i)) limit),
    -- The words that the live program does not read (two of the policy, one of the state) may be anything: the
    -- key and the commitment are made of them, and an account that has them otherwise must not be left behind.
    chainBlocks pOwed a 7, portNames, computeBoundKey (lit pDigest) (lit pOwed) 0,
    same 1757 32 (lit pVk) (lit Out.oVk),
    chainBlocks pOwed (a + 224) 4, same 1758 32 (lit pOwed) (lit Out.oCm),
    same 1758 32 (dat dSelector) (lit Out.oCm),
    message,
    .all <| (List.range 3).map fun i =>
      let r := acct (7 + i)
      .all [Consent.agreed r v (lit Out.oMsg) (device i),
        must 1759 (eq (w8 r (aData + Consent.rWhich)) (lit Consent.lastKey))],
    rest, putName 1 "SSQEACCT",
    hash (lit bItem) [(lit (nameAt 1), 8), (lit Out.oKey, 32)]]

/-- Payer, receipt, System, source, vault, share, SOL count, and the three
consent runs. Retrying issues the same item without counting it again. The
transaction names the recorded balance, as the devices do. -/
def take : Stm := publicShare check 10 (named := at_ Out.oLam)

end SolanaLift.Shown.EscapeItem.PortOut
