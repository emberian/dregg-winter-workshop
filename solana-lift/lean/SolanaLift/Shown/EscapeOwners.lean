-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.EscapeShare

/-! The owner of a house, a bounty and the parties to a payment channel. -/
namespace SolanaLift.Shown.EscapeItem.Owners
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit
open SolanaLift.Shown.Notes
open SolanaLift.Vault.Crossing (xAt xLeft xAmount rec_)

set_option autoImplicit false

def opHouse := 25
def opBounty := 26
def opChannel := 27

def ownerId : Stm := .all [allZero 1470 32 (dat dSelector), putName 1 "SSQEACCT",
  hash (lit bItem) [(lit (nameAt 1), 8), (lit Out.oKey, 32)]]

/-- Consume a length-prefixed table of fixed-width rows. Bound the count before multiplying. -/
def rows (width : Nat) : Stm :=
  let n := at_ Out.oPort
  .all [Crossing.next 1471 Out.oPort 8, put Out.oPort (w8 n), must 1471 (le n (.bin .div (at_ xLeft) (lit width))),
    put Out.oFrom (at_ xAt), put xAt (at_ xAt + n * lit width), put xLeft (at_ xLeft - n * lit width)]

/-- The current signing key of the owner's ledger account, program digest and author list,
then House::commitment's bytes. The free map follows the members and the fixed-width cells. -/
def house : Stm :=
  let k := at_ Out.oSaid
  let authors := w4 k 50
  let a := at_ Out.oFrom
  publicShare <| .all [
    ledgerSigner, Crossing.next 1472 Out.oSaid 54, must 1472 (le authors (at_ xLeft)), must 1472 (eq (.bin .mod authors 50) 0),
    zero 50 (lit qX), copy 32 (lit qX) rec_,
    framed "solana-squared.vk.house/v1" [(k, 50), (lit qX, 50), (at_ xAt, authors)], same 1473 32 (lit lanes) (lit Out.oVk),
    put xAt (at_ xAt + authors), put xLeft (at_ xLeft - authors),
    framed "solana-squared.house/v1" [(at_ xAt, at_ xLeft)], same 1474 32 (lit lanes) (lit Out.oCm),
    rows 50, must 1475 (ne (at_ Out.oPort) 0), same 1475 50 a (lit qX), rows 472, rows 16, put xAmount 0,
    .unless (eq a (at_ xAt)) <| .loop (.all [
      .unless (ne (w8 a) 0) <| .all [must 1476 (lt (w8 a 8) limit), put xAmount (at_ xAmount + w8 a 8), must 1476 (lt (at_ xAmount) limit)],
      put Out.oFrom (a + 16)]) (lt a (at_ xAt)),
    rows 50, must 1477 (eq (at_ xLeft) 0), ownerId]

/-- The owner of the bounty's terms may take the contract's remaining lamports. -/
def bounty : Stm :=
  let k := at_ xAt
  publicShare <| .all [
    must 1480 (eq (at_ xLeft) 182), signer 1481 (acct 4),
    framed "solana-squared.vk.bounty/v1" [(acct 4 + lit aKey, 32), (k, 32), (k + 32, 50), (k + 82, 50), (k + 132, 50)],
    same 1482 32 (lit lanes) (lit Out.oVk), put xAmount (at_ Out.oLam), ownerId]

def channelId (selector : E) : Stm := .all [
  putName 1 "SSQECHAN", hash (lit bItem) [(lit (nameAt 1), 8), (lit Out.oKey, 32), (selector, 8)]]

/-- A payee finalizes the tick it has. The payer then opens that finalization in account 7.
Only the payee needs the word. The payer cannot choose a lower tick. -/
def channel : Stm :=
  let c := at_ xAt
  let side := w8 (dat dSelector)
  let p := acct 7
  let tick := w8 c 168
  let seeds : List (E × E) := [(lit (nameAt 0), 8), (dat dVault, 32), (dat dRoot, 32), (lit bItem, 32)]
  publicShare (.all [
    must 1490 (le side 1), allZero 1490 24 (dat dSelector) 8,
    must 1490 (eq (at_ xLeft) (208 - side * 40)), signer 1491 (acct 4),
    framed "solana-squared.vk.payword/v1" [(c, 128)], same 1492 32 (lit lanes) (lit Out.oVk),
    framed "solana-squared.payword/v1" [(c + 128, 40)], same 1493 32 (lit lanes) (lit Out.oCm),
    must 1494 (eq (w8 c 64) 0), must 1494 (le (w8 c 80) 16777216),
    .ite (eq side 0)
      (.all [
        same 1495 32 c (acct 4) 32 aKey, must 1495 (le (w8 c 128) tick), must 1495 (le tick (w8 c 80)),
        put Out.oNow (tick - w8 c 128), product (at_ Out.oNow) (w8 c 72), must 1496 (eq (at_ uHi) 0), put xAmount (at_ uLo),
        -- Channel::tag is unframed and includes all 50 bytes of the ledger key.
        zero 50 (lit qX), copy 32 (lit qX) (lit Out.oKey), clearFrom 0, put sPos 0,
        putText sText "solana-squared.payword/v1", absorb fAbsorb (lit sText) (lit "solana-squared.payword/v1".utf8ByteSize),
        absorb fAbsorb (lit qX) 50, absorb fAbsorb c 96, finish fPermute,
        copy 32 (lit Out.oLeg) (lit lanes), copy 32 (lit Out.oTx) c 0 176,
        .unless (eq (at_ Out.oNow) 0) <| .loop (.all [
          compress fPermute (lit Out.oTx) (lit Out.oTx) (lit Out.oLeg), put Out.oNow (at_ Out.oNow - 1)]) (ne (at_ Out.oNow) 0),
        same 1497 32 (lit Out.oTx) c 0 136])
      (.all [
        same 1495 32 c (acct 4) 0 aKey, zero 8 (lit Out.oZero), channelId (lit Out.oZero),
        owned 1498 p, putName 0 "SSQETAKN", findPda seeds, isPda 1498 p, must 1498 (eq (w8 p aLen) 48),
        must 1498 (eq (w8 p aData) (.lit (word "SSQETAKN"))), must 1499 (lt (w8 p (aData + 40)) (at_ Out.oLam)),
        put xAmount (at_ Out.oLam - w8 p (aData + 40))]),
    channelId (dat dSelector)]) (7 + side) true

end SolanaLift.Shown.EscapeItem.Owners
