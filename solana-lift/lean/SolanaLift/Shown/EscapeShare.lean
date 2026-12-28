-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.EscapeItemBase

/-! Common envelope of public shares. The transaction fixes the holding account, selector,
amount and destination even when the account openings travel in a rented buffer. -/
namespace SolanaLift.Shown.EscapeItem
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit
open SolanaLift.Shown.Notes
open SolanaLift.Vault.Crossing (xAt xLeft xBytes xLen xFrom xAmount zState zInbox rec_)

set_option autoImplicit false

def dSelector := dMore
def dProof := dSelector + 32

/-- Accounts in order are payer, receipt, System program, source, signer (where needed), share and count.
The count is by ledger address, never by the key or by the particular item. The transaction names what is paid; `named` is what it
names where the check itself finds how much that is (`PortOut`). -/
def publicShare (check : Stm) (accounts : E := 7) (allowZero : Bool := false) (named : E := at_ xAmount) : Stm := .all [
  must 1410 (lt (lit dProof) ixl), must 1410 (eq (at_ countAt) accounts), must 1410 (eq (w1 (dat dBy)) 0),
  isSystem 1411 (acct 2), nonzero 1411 32 (dat dTo),
  put xFrom (acct 3), put xAt (dat dProof), put xLeft (ixl - lit dProof), Crossing.brought,
  put xAt (at_ xBytes), put xLeft (at_ xLen), copy 32 (lit zState) (dat dRoot), put zInbox (w8 (dat dInbox)),
  .call Crossing.fAccount, put Out.oKind 0, Out.account, same 1412 32 (lit Out.oKey) (dat dItem),
  check, (if allowZero then .skip else must 1413 (ne (at_ xAmount) 0)), must 1413 (eq named (w8 (dat dAmount))),
  copy 32 (nameAt_ 0) (lit Out.oKey), put (mostAt 0) (at_ Out.oLam),
  shared_ (acct 5), .unless (eq (at_ bSeen) 1) (counted 0 (acct 6)), begun, become .skip]

def namedShare (label : String) (size : Nat := 8) : Stm := .all [
  allZero 1414 (32 - size) (dat dSelector) size, putName 1 label,
  hash (lit bItem) [(lit (nameAt 1), 8), (lit Out.oKey, 32), (dat dSelector, lit size)]]

/-- The owner is a ledger account. Follow the frozen record, including any rotation of its key. -/
def ledgerSigner : Stm := .all [
  .call Crossing.fAccount, need 1415 [eq (w8 rec_ 64) 5, eq (w8 rec_ 64) 6],
  signer 1416 (acct 4), framed "solana-squared.vk.signer/v1" [(acct 4 + lit aKey, 32)],
  same 1416 32 (lit lanes) rec_ 0 32]

/-- A chain of a positive number of four-word blocks. -/
def chainBlocks (dst : Nat) (base count : E) : Stm := .all [
  put Out.oFrom base, put Out.oTill (base + count * 32), zero 32 (lit dst),
  .loop (.all [compress fPermute (lit dst) (lit dst) (at_ Out.oFrom), put Out.oFrom (at_ Out.oFrom + 32)])
    (lt (at_ Out.oFrom) (at_ Out.oTill))]

end SolanaLift.Shown.EscapeItem
