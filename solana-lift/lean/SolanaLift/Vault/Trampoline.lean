-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Clean
import SolanaLift.Vault.Invoke

/-!
# Stateless external call-exit trampoline (`trampoline.so`)

`SolanaLift.Vault.Trampoline` executes call exits (`call_hash != [0; 32]`) outside `vault_node.so` so `vault_node.so`
has zero self-CPI and zero arbitrary external program CPI:

1. Checks that `acct 5` (`vault_program`) is distinct from `pid` (`trampoline.so`), owns `acct 0` (`vault`, `424` bytes),
   and pins `pid` at `vault.trampoline_program` (offset `104`), and that `acct 6` (`target_program`) is distinct from
   both `pid` and `acct 5` (no reentrancy into either).
2. Verifies `mint == [0; 32]`, `decimals == 0`, `call_hash != [0; 32]`, and the `solana-squared.call/v1` framed preimage
   `(from, call_bytes)` against `call_hash`.
3. Derives `[SSQTRAMP, vault]` under `pid`, checks `acct 4`, and CPIs `acct 5` (`vault_node.so`) at `Clean.opClaimExit` (`4`)
   with the 5 claim accounts and 481-byte claim payload signed by `[SSQTRAMP, vault, bump]` to verify the 11-level Merkle
   path, set bit `exit_idx` claimed FIRST, and transfer any attached native SOL.
4. Derives `[SSQCALLR, vault, from]` under `pid`, marks only matching call accounts as signers (never `vault`), appends the
   64-byte `SSQCALL1` origin trailer when `told = 1`, and CPIs `acct 6` (`target_program`).
5. In mode 2 only, measures the SPL proceeds and native change over the pre-claim balances,
   enqueues them into the vault, and checks the returned records and inbox sequence.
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

/-! Mode 2. The last 136 bytes of the authenticated call are never sent to
the venue. They name the mint, floor, two ledger keys and the L1 recovery
key. The venue's first two accounts are the caller and its output account.
The trailing seven accounts belong to the return path only. -/

def sweepBytes := 136
def mode := w1 ixd iTold
def sweeping : E := .bin .rsh mode 1
def termsAt : E := ixd + ixl - lit sweepBytes
def minimum : E := w8 termsAt 32
def caller : E := acct 2
def output : E := acct (before + 1)
def extra (i : Nat) : E := w8 (lit (table + 8 * (before + i)) + count * 8)
def mint : E := extra 0
def reserve : E := extra 1
def token : E := extra 2
def sys : E := extra 3
def sponsor : E := extra 6

def sInput := vClaimBuf + 488
def sOutput := sInput + 8
def sChange := sOutput + 8
def sActual := sChange + 8
def sSeq := sActual + 8
example : sSeq + 8 ≤ heap + 32768 := by decide

def sol : E := w8 caller aLamports
def tokens : E := w8 output (aData + tkAmount)
def unspent : E := sol - at_ sInput
def actual : E := tokens - at_ sOutput

def checkAccounts : Stm := .all [
  allZero 885 32 caller aOwner, must 885 (eq (w8 caller aLen) 0),
  SealedQueue.isKey 886 token aKey Life.tokenKey,
  checkInitializedAta 886 output token termsAt (caller + lit aKey),
  -- No delegate, close authority or native wrapper on the return account.
  allZero 886 4 output (aData + 72), allZero 886 4 output (aData + 109),
  allZero 886 4 output (aData + 129)]

def snapshot : Stm := .unless (ne mode 2) <| .all [
  must 885 (le 2 count), sameKey 885 caller (acct before),
  otherKey 885 caller (acct 3), otherKey 885 caller sponsor,
  nonzero 886 32 termsAt, nonzero 886 32 termsAt 40, nonzero 886 32 termsAt 72,
  nonzero 886 32 termsAt 104, isSystem 886 sys, signer 886 sponsor,
  same 886 32 mint termsAt aKey 0,
  checkAccounts, put sInput sol, put sOutput tokens, put sSeq (vf vault v3InboxSeq)]

/-- The sponsor covers record rent separately. The reserve must already
exist. A prefunded record costs only the shortfall, as in Queue.createF. -/
def fundRecord (record : E) : Stm :=
  let need := least (lit inboxHeaderLen)
  let has := w8 record aLamports
  .unless (le need has) (transfer sponsor caller (need - has))

def deposit (spl : Bool) : Stm :=
  let record := extra (if spl then 4 else 5)
  let n := if spl then 8 else 4
  .all [
    fundRecord record,
    zero enqueueHeaderIxLen (lit vClaimBuf),
    .st .b1 (lit vClaimBuf) 0 (lit opEnqueue),
    .st .b8 (lit vClaimBuf) 33 (at_ (if spl then sActual else sChange)),
    copy 32 (lit vClaimBuf) termsAt 41 104,
    copy 32 (lit vClaimBuf) termsAt 73 (if spl then 40 else 72),
    account 0 caller 1 1, account 1 vault 1 0, account 2 record 1 0, account 3 sys 0 0,
    if spl then .all [
      copy 32 (lit vClaimBuf) termsAt 1 0,
      .st .b1 (lit vClaimBuf) 109 (w1 mint (aData + mintDecimalsOff)),
      account 4 output 1 0, account 5 mint 0 0, account 6 reserve 1 0, account 7 token 0 0] else .skip,
    putName 0 "SSQCALLR", findPda [(lit (nameAt 0), 8), (vault + lit aKey, 32), (ixd + lit iFrom, 32)],
    isPda 887 caller,
    calls (acct 5 + lit aKey) (lit n) (lit vClaimBuf) (lit enqueueHeaderIxLen) 3]

/-- Re-read both created records in the returned account buffers. Enforce
the cursor advance, not merely the CPI's zero return code. -/
def verifyAll : List Test → Stm
  | [] => .skip
  | t :: rest => .seq (must 896 t) (verifyAll rest)

def recordTests (spl : Bool) : List Test :=
  let r := extra (if spl then 4 else 5)
  let field := fun o => w8 r (aData + o)
  [eq (w8 r aLen) (lit inboxHeaderLen), eq (field 0) (.lit (word "SSQINBOX")),
   eq (field inSeq) (if spl then at_ sSeq else at_ sSeq + 1),
   eq (field inAmount) (at_ (if spl then sActual else sChange)),
   eq (w4 r (aData + inKindAndDecimals)) 0] ++
  (List.range 4).flatMap fun i =>
    [eq (field (inMint + 8*i)) (if spl then w8 termsAt (8*i) else 0),
     eq (field (inL2Recipient + 8*i)) (w8 termsAt ((if spl then 40 else 72) + 8*i)),
     eq (field (inRefundTo + 8*i)) (w8 termsAt (104 + 8*i))]

def finalTests : List Test :=
  [eq sol (at_ sInput), eq tokens (at_ sOutput),
   le minimum (at_ sActual), lt 0 (at_ sActual),
   le (at_ sChange) (w8 ixd cxAmount)] ++ recordTests true

def cursor (more : Bool) : Test :=
  eq (vf vault v3InboxSeq) (at_ sSeq + (if more then 2 else 1))

def checkResult : Stm := .all [
  verifyAll finalTests,
  .unless (ne (at_ sChange) 0) (verifyAll [cursor false]),
  .unless (eq (at_ sChange) 0) (verifyAll (cursor true :: recordTests false))]

def returnFunds : Stm := .all [
  checkAccounts, must 887 (le (lit tokenMinLen) (w8 reserve aLen)), rent,
  deposit true, .unless (eq (at_ sChange) 0) (deposit false),
  checkResult]

def sweep : Stm := .all [
  must 888 (le (at_ sInput) sol), must 889 (le unspent (w8 ixd cxAmount)),
  must 890 (le (at_ sOutput) tokens), must 891 (le minimum actual),
  must 892 (lt 0 actual), put sChange unspent, put sActual actual, returnFunds]

def afterTarget : Stm := .unless (ne mode 2) sweep

/-- Execute a call exit via `vault_node.so`'s `OP_CLAIM_EXIT (4)` followed by external target CPI. -/
def execute : Stm := .all [
  note [(xVault, 0), (xBatch, 1), (xKey, 2), (xSponsor, 3)],
  must 874 (le (lit iAccounts) ixl), must 875 (le (w1 ixd iTold) 2), must 875 (le count (lit maxCallAccounts)),
  put vLen (lit iAccounts + count * 33), must 875 (le (at_ vLen) ixl),
  put vData (ixd + at_ vLen), put vLen (ixl - at_ vLen - sweeping * lit sweepBytes), must 875 (le (at_ vLen) (lit maxCallData)),
  must 876 (le (lit before) (at_ countAt)),
  must 876 (eq (at_ countAt) (count + lit before + sweeping * 7)),
  -- Non-reentrancy & 424-byte Vault v3 binding: `acct 5` (`vault_node.so`) != `pid`, owns `vault`, and pins `pid` at `v3Trampoline` (offset 104);
  -- `acct 6` (`target_program`) != `pid` and != `acct 5`.
  differ 877 32 (acct 5) pid aKey 0,
  must 877 (eq (w8 vault aLen) (lit vaultV3Len)), must 877 (eq (w8 vault aData) (.lit (word "SSQVAULT"))),
  same 877 32 vault (acct 5) aOwner aKey, same 882 32 vault pid (aData + v3Trampoline) 0,
  same 878 32 (acct 6) ixd aKey iProgram, differ 883 32 (acct 6) pid aKey 0, otherKey 884 (acct 6) (acct 5),
  snapshot,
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
  .unless (ne mode 2) (isPda 885 caller),
  put vI 0, .unless (eq count 0) <| .loop (
    let d (j : Nat) : E := .bin .xor (w8 (at_ vKey) (8 * j)) (at_ (pdaAt + 8 * j))
    .all [
      put vGiven (w8 (lit (table + 8 * before) + .bin .lsh (at_ vI) 3)), put vKey (ixd + lit iAccounts + at_ vI * 33),
      same 880 32 (at_ vGiven) (at_ vKey) aKey 0, must 875 (le (w1 (at_ vKey) 32) 1),
      .unless (ne mode 2) <| .all [
        otherKey 893 (at_ vGiven) vault, otherKey 893 (at_ vGiven) (acct 5),
        otherKey 893 (at_ vGiven) (acct 4), differ 893 32 (at_ vGiven) pid aKey 0],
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
  must 8 (eq (at_ tagAt) (lit opTrampoline)), .call fExecute, afterTarget]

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
