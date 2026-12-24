-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Queue

/-!
# Orders from another chain

An order (`dsig_solana_wire::vault_order`, `PanZk.Zkvm.SolanaSquaredBook.OrderFill`) is filled by the deposit its terms name, or expired once its time is over. Both make the one
account at `[JSP2REV1, id]`, so an order has one record.

`FILL`: genesis hash, the terms, the invoice and the payee's address there. Accounts: payer (signer), vault, the record of the deposit, System program, the order's record.
`EXPIRE`: genesis hash and the terms. Accounts: payer (signer), vault, System program, the order's record. A frozen vault takes no deposit, and an order may still expire there.
-/

namespace SolanaLift.Vault.OrderFill
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false

def opFill := 67
def opExpire := 68

def termsLen := 376
def invoiceLen := 130
def payeeLen := 20
def recordLen := 101

/-- Of the instruction's data: the genesis hash, the terms, the invoice, the payee. -/
def genesis : E := ixd + 1
def tT := 33
def tI := tT + termsLen
def tP := tI + invoiceLen
def term (o : Nat) : Nat := tT + o

def oScope := own
def oId := own + 32
def oPin := own + 64
def oRecord := own + 96
def oKind := own + 104
def oTime := own + 136
def oText := own + 144

/-- The terms' scope is the vault's: the hash of the name at `oText`, the program, the cluster and the vault's address. -/
def ofScope : Stm :=
  hash (lit oScope) [(lit oText, 17), (pid, 32), (genesis, 32), (acct 1 + lit aKey, 32)] ++ same 42 32 (lit oScope) ixd 0 (term 32)

/-- The terms are an order at this vault: whose native lamports it asks for, how many, until when, and what deposit, each there. -/
def reads : Stm := .all [
  -- The vault, by its scope: the program, the cluster and the address.
  putText oText "DRGPOOL5/SCOPE/v1",
  ofScope,
  nonzero 40 32 ixd (term 0), differ 41 32 ixd ixd (term 0) (term 32),
  nonzero 43 32 ixd (term 64), allZero 44 32 ixd (term 96), nonzero 45 16 ixd (term 128), allZero 46 32 ixd (term 144),
  allZero 47 8 ixd (term 176), nonzero 48 8 ixd (term 184), nonzero 49 32 ixd (term 192), nonzero 50 32 ixd (term 224),
  nonzero 51 32 ixd (term 256), nonzero 52 8 ixd (term 288), nonzero 53 32 ixd (term 344),
  putText oText "DRGXC/TERMS/v1", hash (lit oId) [(lit oText, 14), (ixd + lit (term 0), lit termsLen)]]

/-- The terms' first pin is the hash of the invoice. -/
def pinned : Stm := hash (lit oPin) [(ixd + lit tI, lit invoiceLen)] ++ same 64 32 (lit oPin) ixd 0 (term 192)

/-- The invoice is the one that both fields of the terms name: for this vault, of the terms' lamports, with somebody who has them back. -/
def names_ : Stm := .all [
  must 60 (eq (w8 ixd tI) (.lit (word "SSQINV01"))), same 61 32 ixd ixd (tI + 8) (term 32), must 62 (eq (w8 ixd (tI + 40)) (be64 ixd (term 184))),
  nonzero 63 32 ixd (tI + 98), pinned,
  same 65 32 ixd ixd (term 256) (term 192)]

/-- The record: the order, what became of it, when, who wrote it and whom the other chain pays. -/
def record : Stm :=
  let r := at_ oRecord
  .all [
    putName 1 "JSP2REV1", create (acct 0) r [(lit (nameAt 1), 8), (lit oId, 32)] (lit recordLen),
    .st .b8 r aData (.lit (word "JSP2REV1")), copy 32 r (lit oId) (aData + 8) 0, .st .b1 r (aData + 40) (at_ oKind),
    putBe64 r (aData + 41) (at_ oTime), copy 32 r (acct 0) (aData + 49) aKey,
    .unless (ne (at_ oKind) 1) <| copy payeeLen r ixd (aData + 81) tP]

/-- The deposit of the invoice. -/
def deposit : Stm := .all [
  put ePayer (acct 0), put eVault (acct 1), put eRecord (acct 2), put eAmount (w8 ixd (tI + 40)), copy 50 (lit eTo) ixd 0 (tI + 48),
  copy 32 (lit eBack) ixd 0 (tI + 98), put eKind (lit kValue), zero 32 (lit eWhat), put eMessage (lit eWhat), put eMessageLen 0,
  .call fEnqueue, transfer (acct 0) (acct 1) (at_ eAmount)]

/-- The clock is read, and the test holds of it. -/
def timed (inTime : Test) : Stm := .all [clock, must 73 ⟨.sge, timeNow, 0⟩, must 74 inTime]

/-- What both do: the time is read, and which side of the order's it is on says which of the two may be written. -/
def common (accounts : Nat) (kind len : Nat) (inTime : Test) : Stm := .all [
  must 70 (eq (at_ countAt) (lit accounts)), must 71 (eq ixl (lit len)),
  put oRecord (acct (accounts - 1)), put oKind (lit kind),
  isSystem 72 (acct (accounts - 2)), isVault (acct 1), reads,
  timed inTime, put oTime timeNow, nonzero 75 32 (acct 0) aKey]

def expiry : E := be64 ixd (term 288)

/-- What is asked before anything is written but this handler's own words. -/
def fillChecks : Stm := .all [common 5 1 (tP + payeeLen) (le timeNow expiry), must 13 (eq (w1 (acct 1) (aData + vFrozen)) 0),
  -- The order's record is not the entry's.
  nonzero 76 payeeLen ixd tP ++ must 77 (ne (acct 4) (acct 2)), names_]
def expireChecks : Stm := common 4 2 tI (lt expiry timeNow)

def fill : Stm := fillChecks ++ (record ++ deposit)
def expire : Stm := expireChecks ++ record

end SolanaLift.Vault.OrderFill
