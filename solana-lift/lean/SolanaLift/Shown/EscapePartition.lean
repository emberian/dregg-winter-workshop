-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.EscapeBasis

/-!
# A leg of a market leaves a frozen vault

The market has its own note tree and nullifier history. Authenticate the holding
record and open its key and state here, then continue with the usual state and
block instructions. Certification checks the proof, counts the share and writes
the receipt in one transaction.
-/

namespace SolanaLift.Shown.EscapeItem
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit
open SolanaLift.Shown.Notes SolanaLift.Shown.Notes.Leaving
open SolanaLift.Vault.Crossing (xAt xLeft xFrom xBytes xLen brought zState zInbox)

set_option autoImplicit false

def opPartition := 18
private def dUnits := dMore + 32
private def dSource := dUnits + 8
private def header := own + 16000
private def keyBytes := header + 8
private def valid := header + 16

/-- Public asset DRGLEG/1 || scope || leg, and the binding of the destination
and lamport value to this frozen snapshot. Units and lamports can differ. -/
private def claimStatement : Stm := .all [
  clearFrom 0, putText lanes "DRGLEG/1", copy 32 (lit lanes) (lit qScope) 8,
  put (lanes + 40) (w1 (dat dKind)), put sPos 48, finish fPermute, copy 32 (lit qDg) (lit lanes),
  framedTo (lit qBind) "solana-squared.frozen-claim/v1"
    [(lit qScope, 32), (dat dVault, 32), (dat dRoot, 32), (dat dTo, 32), (dat dAmount, 8)],
  Notes.pD 0 (dat dMore), Notes.pD 4 (lit qScope), Notes.pD 8 (dat dItem), Notes.pD 12 (lit qDg),
  Notes.pW 16 (w8 (dat dUnits)), Notes.pD 17 (lit qBind), Notes.pRoot 21]

/-- The account opening is followed by the view commitment, sets, outcome tag
and number, spend and four split digests, length of the key, key and hall.
All variable pieces are bound by their own length in the corresponding digest. -/
private def readMarket : Stm :=
  let r := Crossing.rec_
  let h := at_ header
  let k := at_ xAt
  let len := at_ keyBytes
  let which := w1 (dat dKind)
  let units := w8 (dat dUnits)
  let out := w8 (dat dAmount)
  .all [
    copy 32 (lit zState) (dat dRoot), put zInbox (w8 (dat dInbox)), .call Crossing.fAccount,
    need 1361 [eq (w8 r 64) 5, eq (w8 r 64) 6],
    must 1362 (ne (w8 r 160) 0), put bPort (w8 r 168), must 1362 (lt (at_ bPort) limit),
    must 1362 (ne out 0), must 1362 (le out (at_ bPort)),
    Crossing.next 1363 header 310, put keyBytes (w4 h 306), must 1363 (le len (at_ xLeft)),
    framed "solana-squared.vk.partition/v4" [(h + 56, 50), (h + 106, 200), (k, len)],
    same 1364 32 (lit lanes) r 0 32,
    framed "solana-squared.partition/v2" [(h, 32), (h + 32, 24), (k + len, at_ xLeft - len)],
    same 1365 32 (lit lanes) r 0 128,
    must 1366 (le (w8 h 40) 2), .ite (eq (w8 h 40) 1) (put valid 1)
      (.all [must 1366 (eq (w8 h 48) 0), put valid 0]),
    EscapeBasis.prices k len (at_ valid) (w8 h 48),
    must 1367 (lt which (at_ EscapeBasis.legs)),
    product units (w8 (lit EscapeBasis.pay + which * 8)),
    must 1368 (eq (at_ uHi) 0), must 1368 (eq (at_ uLo) out)]

/-- Accounts are payer, run, System and optionally a buffer of public opening bytes. -/
def partition : Stm := .all [
  need 1360 [eq (at_ countAt) 3, eq (at_ countAt) 4], must 1360 (lt (lit dSource) ixl),
  isSystem 1360 (acct 2), nonzero 1360 32 (dat dTo), nonzero 1360 32 (dat dItem),
  need 1360 [eq (w8 (dat dPins) 128) 1, eq (w8 (dat dPins) 128) 2],
  put (bNone + aLen) 0, put xFrom (lit bNone),
  .unless (eq (at_ countAt) 3) (put xFrom (acct 3)),
  put xAt (dat dSource), put xLeft (ixl - lit dSource), brought,
  put xAt (at_ xBytes), put xLeft (at_ xLen), readMarket,
  pins, framedTo (lit qScope) "solana-squared.shielded-scope/v1" [(dat dPins, 32), (Crossing.rec_, 32)],
  claimStatement, put bRun (acct 1), putName 0 rTag,
  create (acct 0) nrun [(lit (nameAt 0), 8), (acct 0 + lit aKey, 32), (ixd + 1, 8)] (lit nLen),
  .st .b8 nrun aData (.lit (word rTag)), copy 32 nrun (acct 0) (nk 0) aKey,
  copy 32 nrun (dat dVault) (nk 1), copy 32 nrun Crossing.rec_ (nk 2),
  copy 32 nrun (dat dTo) (nk 3), copy 64 nrun (dat dPins) (nk 4) 32,
  -- A market has its own tree of notes, which is of depth 12 and does not grow.
  copy 32 nrun (dat dPins) (nk 11) 64,
  copy 32 nrun (lit pOut) (nk 6), copy 32 nrun (dat dItem) (nk 7),
  copy 32 nrun (lit bName) (nk 8), copy 32 nrun (dat dMore) (nk 9),
  copy 32 nrun (at_ header) (nk 10), copy 32 nrun (dat dRoot) nRoot, copy 32 nrun (dat dItem) nItem,
  .st .b8 nrun (nw 0) (at_ bPort), .st .b8 nrun (nw 1) (w8 (dat dAmount)),
  .st .b8 nrun (nw 2) (w8 (dat dPins) 128), .st .b8 nrun (nw 7) (lit pState), .st .b1 nrun nShare 1]

end SolanaLift.Shown.EscapeItem
