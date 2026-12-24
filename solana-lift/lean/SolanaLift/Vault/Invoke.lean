-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Life

/-!
# An exit that is a call, made once

`dsig_solana_wire::bridge_vault::Call`: an account of the ledger asked for an instruction of a program here, and the ledger's exit has its digest. `INVOKE` pays the exit's lamports to whom it names and then calls
the program, signed for the account that asked by the address `[SSQCALLR, vault, account]`, and never for the vault. Whoever sends it pays for its compute; where the program refuses, nothing has happened and the
exit waits.

The runtime weighs the caller's accounts when a program is called. So the lamports move in an instruction of their own, which this program sends to itself (`paid`): it takes an exit that is a call from the address
`[SSQINVOK, vault]` alone, and only this program signs for that one.

No theorem is about it yet: the called program may be any, and `Turn` has the System and the token programs. So it is in the node's program alone (`NodeProgram`).
-/

namespace SolanaLift.Vault.Invoke
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Crossing

set_option autoImplicit false

def opInvoke := 81

/-- After the claim: who asked, and the call: the program, whether it is told whose call it is, how many accounts, those with a byte each that says whether it is written, and its data. -/
def iFrom := claimLen
def iProgram := iFrom + 32
def iTold := iProgram + 32
def iCount := iTold + 1
def iAccounts := iCount + 1
def maxCallAccounts := 16
def maxCallData := 512

/-- The accounts before the call's own: a claim's four, who signs for the payment, this program, the program that is called. -/
def before := 7

def vI := own + 4096
/-- Of an account of the call: its header, its place in the data, whether it signs. -/
def vGiven := own + 4104
def vKey := own + 4112
def vSigns := own + 4120
def vLen := own + 4128
def vData := own + 4136
/-- What the runtime reads of the accounts, for as many as a call may have; and what the program is told. -/
def vMetas := own + 4160
def vInfos := vMetas + 16 * maxCallAccounts
def vSay := vInfos + 56 * maxCallAccounts
example : vSay + maxCallData + 64 ≤ heap + 32768 := by decide

def count : E := w1 ixd iCount

/-- Account `i` of an instruction is the one with the header `a`. -/
def account (i a writable signs : E) : Stm :=
  let m := lit vMetas + .bin .lsh i 4
  let f := lit vInfos + i * 56
  .all [.st .b8 m 0 (a + lit aKey), .st .b1 m 8 writable, .st .b1 m 9 signs,
    .st .b8 f 0 (a + lit aKey), .st .b8 f 8 (a + lit aLamports), .st .b8 f 16 (w8 a aLen), .st .b8 f 24 (a + lit aData), .st .b8 f 32 (a + lit aOwner),
    .st .b8 f 40 0, .st .b1 f 48 (w1 a aSigner), .st .b1 f 49 (w1 a aWritable), .st .b1 f 50 (w1 a aExecutable)]

/-- `program` is called with the first `n` of them and the `len` bytes at `data`. The first `seeds` slices and the bump sign. -/
def calls (program n data len : E) (seeds : Nat) : Stm := .all [
  slice seeds (lit bumpAt) 1,
  put ixAt program, put (ixAt + 8) (lit vMetas), put (ixAt + 16) n, put (ixAt + 24) data, put (ixAt + 32) len,
  put signersAt (lit slices), put (signersAt + 8) (lit (seeds + 1)), .sys sysInvoke [lit ixAt, lit vInfos, n, lit signersAt, 1]]

def signsPaid : Stm := putName 0 "SSQINVOK" ++ findPda [(lit (nameAt 0), 8), (vault + lit aKey, 32)]

/-- The exit is paid. Data: a claim's. Accounts: vault, batch record, whom it is paid to, who paid for the record, and the address that signs for this program. -/
def paid : Stm := .all <| [
  must 870 (eq (at_ countAt) 5), signer 871 (acct 4), signsPaid, isPda 871 (acct 4), must 872 (eq (w8 ixd cKind) (lit kCall)),
  otherKey 873 key vault, otherKey 873 key (at_ xBatch) ++ apart 873 [(3, 0), (3, 1)] ++ Life.notTheName 873 key] ++ Life.exitPaid

/-- Data: a claim's, who asked, the call. Accounts: those of `paid`, this program, the program that is called, and the call's in its order. -/
def make : Stm := .all [
  must 874 (le (lit iAccounts) ixl), must 875 (le (w1 ixd iTold) 1), must 875 (le count (lit maxCallAccounts)), put vLen (lit iAccounts + count * 33), must 875 (le (at_ vLen) ixl),
  put vData (ixd + at_ vLen), put vLen (ixl - at_ vLen), must 875 (le (at_ vLen) (lit maxCallData)),
  must 876 (eq (at_ countAt) (count + lit before)), same 877 32 (acct 5) pid aKey 0, same 878 32 (acct 6) ixd aKey iProgram,
  -- The exit is a call, and this one.
  must 872 (eq (w8 ixd cKind) (lit kCall)),
  begin fAbsorb "solana-squared.call/v1", part fAbsorb (ixd + lit iFrom) 32, part fAbsorb (ixd + lit iProgram) (ixl - lit iProgram), finish fPermute, same 879 32 (lit lanes) ixd 0 cWhat,
  signsPaid,
  .all <| (List.range 5).map fun i => account (lit i) (acct i) (if i = 4 then 0 else 1) (if i = 4 then 1 else 0),
  calls pid 5 ixd (lit claimLen) 2,
  -- The address that signs for who asked.
  putName 0 "SSQCALLR", findPda [(lit (nameAt 0), 8), (vault + lit aKey, 32), (ixd + lit iFrom, 32)],
  put vI 0, .unless (eq count 0) <| .loop (
    let d (j : Nat) : E := .bin .xor (w8 (at_ vKey) (8 * j)) (at_ (pdaAt + 8 * j))
    .all [
      put vGiven (w8 (lit (table + 8 * before) + .bin .lsh (at_ vI) 3)), put vKey (ixd + lit iAccounts + at_ vI * 33),
      same 880 32 (at_ vGiven) (at_ vKey) aKey 0, must 875 (le (w1 (at_ vKey) 32) 1),
      put vSigns 0, .unless (ne (.bin .or (.bin .or (d 0) (d 1)) (.bin .or (d 2) (d 3))) 0) <| put vSigns 1,
      account (at_ vI) (at_ vGiven) (w1 (at_ vKey) 32) (at_ vSigns), put vI (at_ vI + 1)]) (lt (at_ vI) count),
  -- The call's data, and whose it is when the call is to say that.
  copyN (lit vSay) (at_ vData) (at_ vLen),
  .unless (ne (w1 ixd iTold) 1) <|
    let o := lit vSay + at_ vLen
    .all [.st .b8 o 0 (.lit (word "SSQCALL1")), .st .b8 o 8 (w8 ixd cSeq), .st .b8 o 16 (w4 ixd cIndex), .st .b8 o 24 (w8 ixd cAmount), copy 32 o ixd 32 iFrom, put vLen (at_ vLen + 64)],
  calls (acct 6 + lit aKey) count (lit vSay) (at_ vLen) 3]

/-- The payment, which this program alone can ask for, or a call. -/
def invoke : Stm := .all [
  must 881 (le 5 (at_ countAt)), must 881 (le (lit claimLen) ixl), note [(xVault, 0), (xBatch, 1), (xKey, 2), (xSponsor, 3)],
  .unless (ne ixl (lit claimLen)) paid, .unless (eq ixl (lit claimLen)) make]

def instructions : List (Nat × Stm) := [(opInvoke, invoke)]

end SolanaLift.Vault.Invoke
