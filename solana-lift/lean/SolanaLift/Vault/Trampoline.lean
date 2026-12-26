-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Clean
import SolanaLift.Vault.Invoke

/-!
# Stateless external call-exit trampoline (`trampoline.so`)

`SolanaLift.Vault.Trampoline` executes call exits (`call_hash != [0; 32]`) outside `vault_node.so` so `vault_node.so`
has zero self-CPI and zero arbitrary external program CPI:

1. Checks that `acct 5` (`vault_program`) is distinct from `pid` (`trampoline.so`), owns `acct 0` (`vault`, `416` bytes),
   and pins `pid` at `vault.trampoline_program` (offset `104`), and that `acct 6` (`target_program`) is distinct from
   both `pid` and `acct 5` (no reentrancy into either).
2. Verifies `mint == [0; 32]`, `decimals == 0`, `call_hash != [0; 32]`, and the `solana-squared.call/v1` framed preimage
   `(from, call_bytes)` against `call_hash`.
3. Derives `[SSQTRAMP, vault]` under `pid`, checks `acct 4`, and CPIs `acct 5` (`vault_node.so`) at `Clean.opClaimExit` (`4`)
   with the 5 claim accounts and 481-byte claim payload signed by `[SSQTRAMP, vault, bump]` to verify the 11-level Merkle
   path, set bit `exit_idx` claimed FIRST, and transfer any attached native SOL.
4. Derives `[SSQCALLR, vault, from]` under `pid`, marks only matching call accounts as signers (never `vault`), appends the
   64-byte `SSQCALL1` origin trailer when `told = 1`, and CPIs `acct 6` (`target_program`).
-/

namespace SolanaLift.Vault.Trampoline
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Crossing Clean

set_option autoImplicit false

def opTrampoline : Nat := Invoke.opTrampoline
def maxCallAccounts : Nat := Invoke.maxCallAccounts
def maxCallData : Nat := Invoke.maxCallData
def before : Nat := Invoke.before

def iFrom : Nat := claimExitIxLen
def iProgram : Nat := iFrom + 32
def iTold : Nat := iProgram + 32
def iCount : Nat := iTold + 1
def iAccounts : Nat := iCount + 1

def vI := own + 4096
def vGiven := own + 4104
def vKey := own + 4112
def vSigns := own + 4120
def vLen := own + 4128
def vData := own + 4136
def vMetas := own + 4160
def vInfos := vMetas + 16 * maxCallAccounts
def vSay := vInfos + 56 * maxCallAccounts
def vClaimBuf := vSay + maxCallData + 64
example : vClaimBuf + claimExitIxLen + 16 ≤ heap + 32768 := by decide

def count : E := w1 ixd iCount

/-- Write CPI `SolAccountMeta` and `SolAccountInfo` slot `i` for account header `a`. -/
def account (i a writable signs : E) : Stm :=
  let m := lit vMetas + .bin .lsh i 4
  let f := lit vInfos + i * 56
  .all [.st .b8 m 0 (a + lit aKey), .st .b1 m 8 writable, .st .b1 m 9 signs,
    .st .b8 f 0 (a + lit aKey), .st .b8 f 8 (a + lit aLamports), .st .b8 f 16 (w8 a aLen), .st .b8 f 24 (a + lit aData), .st .b8 f 32 (a + lit aOwner),
    .st .b8 f 40 0, .st .b1 f 48 (w1 a aSigner), .st .b1 f 49 (w1 a aWritable), .st .b1 f 50 (w1 a aExecutable)]

/-- Invoke `program` (32-byte pubkey pointer) with `n` accounts at `vMetas`/`vInfos` and `len` bytes at `data`, signed by `seeds` slices + bump. -/
def calls (program n data len : E) (seeds : Nat) : Stm := .all [
  slice seeds (lit bumpAt) 1,
  put ixAt program, put (ixAt + 8) (lit vMetas), put (ixAt + 16) n, put (ixAt + 24) data, put (ixAt + 32) len,
  put signersAt (lit slices), put (signersAt + 8) (lit (seeds + 1)), .sys sysInvoke [lit ixAt, lit vInfos, n, lit signersAt, 1]]

/-- Execute a call exit via `vault_node.so`'s `OP_CLAIM_EXIT (4)` followed by external target CPI. -/
def execute : Stm := .all [
  note [(xVault, 0), (xBatch, 1), (xKey, 2), (xSponsor, 3)],
  must 874 (le (lit iAccounts) ixl), must 875 (le (w1 ixd iTold) 1), must 875 (le count (lit maxCallAccounts)),
  put vLen (lit iAccounts + count * 33), must 875 (le (at_ vLen) ixl),
  put vData (ixd + at_ vLen), put vLen (ixl - at_ vLen), must 875 (le (at_ vLen) (lit maxCallData)),
  must 876 (eq (at_ countAt) (count + lit before)),
  -- Non-reentrancy & 416-byte Vault v3 binding: `acct 5` (`vault_node.so`) != `pid`, owns `vault`, and pins `pid` at `v3Trampoline` (offset 104);
  -- `acct 6` (`target_program`) != `pid` and != `acct 5`.
  differ 877 32 (acct 5) pid aKey 0,
  must 877 (eq (w8 vault aLen) (lit vaultV3Len)), must 877 (eq (w8 vault aData) (.lit (word "SSQVAULT"))),
  same 877 32 vault (acct 5) aOwner aKey, same 882 32 vault pid (aData + v3Trampoline) 0,
  same 878 32 (acct 6) ixd aKey iProgram, differ 883 32 (acct 6) pid aKey 0, otherKey 884 (acct 6) (acct 5),
  -- Verify native SOL (`mint == [0; 32]`, `decimals == 0`), nonzero `call_hash`, and `solana-squared.call/v1` framed preimage.
  allZero 872 32 ixd cxMint, must 872 (eq (w8 ixd cxDecimals) 0), nonzero 872 32 ixd cxCallHash,
  begin fAbsorb "solana-squared.call/v1", part fAbsorb (ixd + lit iFrom) 32, part fAbsorb (ixd + lit iProgram) (ixl - lit iProgram), finish fPermute,
  same 879 32 (lit lanes) ixd 0 cxCallHash,
  -- Step 1: CPI `vault_node.so` `OP_CLAIM_EXIT (4)` (5 accounts, 481 bytes) signed by `[SSQTRAMP, vault]` to mark claimed FIRST and pay SOL.
  putName 0 Life.trampolineTag, findPda [(lit (nameAt 0), 8), (vault + lit aKey, 32)], isPda 871 (acct 4),
  .st .b1 (lit vClaimBuf) 0 (lit opClaimExit), copyN (lit (vClaimBuf + 1)) (ixd + 1) (lit (claimExitIxLen - 1)),
  .all <| (List.range 5).map fun i => account (lit i) (acct i) (if i = 4 then 0 else 1) (if i = 4 then 1 else 0),
  calls (acct 5 + lit aKey) 5 (lit vClaimBuf) (lit claimExitIxLen) 2,
  -- Step 2: CPI external target program `acct 6` signed for `[SSQCALLR, vault, from]`, never for `vault`.
  putName 0 "SSQCALLR", findPda [(lit (nameAt 0), 8), (vault + lit aKey, 32), (ixd + lit iFrom, 32)],
  put vI 0, .unless (eq count 0) <| .loop (
    let d (j : Nat) : E := .bin .xor (w8 (at_ vKey) (8 * j)) (at_ (pdaAt + 8 * j))
    .all [
      put vGiven (w8 (lit (table + 8 * before) + .bin .lsh (at_ vI) 3)), put vKey (ixd + lit iAccounts + at_ vI * 33),
      same 880 32 (at_ vGiven) (at_ vKey) aKey 0, must 875 (le (w1 (at_ vKey) 32) 1),
      put vSigns 0, .unless (ne (.bin .or (.bin .or (d 0) (d 1)) (.bin .or (d 2) (d 3))) 0) <| put vSigns 1,
      account (at_ vI) (at_ vGiven) (w1 (at_ vKey) 32) (at_ vSigns), put vI (at_ vI + 1)]) (lt (at_ vI) count),
  copyN (lit vSay) (at_ vData) (at_ vLen),
  .unless (ne (w1 ixd iTold) 1) <|
    let o := lit vSay + at_ vLen
    .all [.st .b8 o 0 (.lit (word "SSQCALL1")), .st .b8 o 8 (w8 ixd cxBatchSeq), .st .b8 o 16 (w8 ixd cxExitIdx), .st .b8 o 24 (w8 ixd cxAmount), copy 32 o ixd 32 iFrom, put vLen (at_ vLen + 64)],
  calls (acct 6 + lit aKey) count (lit vSay) (at_ vLen) 3]

def fExecute : Nat := 4

def main : Stm := .all [
  accounts, must 7 (ne ixl 0), put tagAt (w1 ixd),
  must 8 (eq (at_ tagAt) (lit opTrampoline)), .call fExecute]

def statements : List Stm := [main, roundF, permuteF fRound, absorbF fPermute, execute]

/-- Calls made inside a statement. -/
def called : Stm → List Nat
  | .call n => [n]
  | .seq a b | .ite _ a b => called a ++ called b
  | .unless _ s | .loop s _ => called s
  | _ => []

theorem calls_in_bounds : (statements.all fun s => (called s).all (· < statements.length)) = true := by decide

def build : Except String Assembled := buildOf statements

theorem trampoline_loaded {out : Assembled} (h : build = .ok out) : Loaded out.prog statements :=
  buildOf_loaded h

theorem trampoline_accepted {out : Assembled} (b : build = .ok out) {h : SyscallHandler} {S : Runtime} (hS : Answers h S)
    {vm v : VmState} (V : Entry vm) {k : Nat} (e : Accepts out.prog h k vm v) :
    main.eval S statements k 0 vm.mem = .ok v.mem :=
  accepted (trampoline_loaded b) hS rfl V e

theorem trampoline_taken {out : Assembled} (b : build = .ok out) {h : SyscallHandler} {S : Runtime} (hS : Answers h S)
    {vm : VmState} (V : Entry vm) {n : Nat} {g : GuestMem} (e : main.eval S statements n 0 vm.mem = .ok g) (k : Nat) :
    (∃ v, runFuel out.prog h k vm = .halt .outOfCompute v) ∨ ∃ v, Accepts out.prog h k vm v ∧ v.mem = g :=
  taken (trampoline_loaded b) hS rfl V e k

#assert_std_axioms calls_in_bounds trampoline_loaded trampoline_accepted trampoline_taken

end SolanaLift.Vault.Trampoline
