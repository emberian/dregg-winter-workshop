-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Life

/-!
# Consent by a one-time key

An account of a ledger whose keys are one-time (`PanZk.Zkvm.SolanaSquaredBook`) leaves a frozen vault for the address that its last one-time key signed for (`dsig_solana_wire::wind_out::consent`,
`bridge.rs` `escape_consent`). The signature is 128 values, too many for one transaction. So a run of its own reads it: `open_` says what is signed and by whom, `items` takes in values, each walked to its
chain's end (`open_chain`), and at last the path from the one-time key to the account's key. `agreed` is what `ESCAPE` asks of the run.

The run's account is one that a batch's run has too, by the same layout. This one has the operation 3 in it, and no other item than those two goes in.
-/

namespace SolanaLift.Vault.Consent
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false

def opOpen := 63
def opItems := 43
def opClose := 44

/-! ## The run -/

def rPayer := 8
def rVault := 40
def counters := 72
/-- What is signed; it with the signature's salt, less the digits read; the one-time key so far; the account's key. -/
def rMessage := counters + 5 * 32
def rDigits := counters + 8 * 32
def rSoFar := rDigits + 32
def rKey := rSoFar + 32
/-- After three digests more, seven counters and the operation: which one-time key, how many values are to come and one for the path, and the sum of the digits read. -/
def rOp := counters + 11 * 32 + 8 * 8
def rWhich := rOp + 8
def rLeft := rWhich + 8
def rSum := rLeft + 8
def runLen := counters + 60 * 8 + 32 + 9 * 32

def kConsent := 3
def chains := 128
/-- What the digits of every signed message add up to. -/
def digits := 234
def keyDepth := 10
def lastKey := 1023
def iShown := 32
def iPath := 33

/-- Ledgers below the vault's that an account may lie in (`Out.maxWay`). -/
def maxWay := 3

def cName := own
def cMessage := own + 32
def cBlock := own + 64
def cZero := own + 96
def cAt := own + 128
def cLeft := own + 136
def cN := own + 144
def cSteps := own + 152
def cTag := own + 160
def cValue := own + 168

def run (i : Nat) : E := acct i

/-- The account is a run. -/
def isRun (a : E) : Stm := .all [owned 860 a, must 861 (eq (w8 a aLen) (lit runLen)), must 862 (eq (w8 a aData) (.lit (word "SSQRUN01")))]

/-- Data: a salt that tells the run from the payer's others; the account's address in the ledger, its key, and where its lamports go; the salt of the signature; the generation that the key is of, at
whose number the digest of its one-time keys starts; and, for an account of a ledger below, the addresses that lead to that ledger from the vault's, for whose name its holder then signs. Accounts: payer (signer), vault, the run, System program. -/
def open_ : Stm :=
  let r := run 2
  .all [
    must 870 (eq (at_ countAt) 4), must 871 (le 121 ixl), must 871 (le ixl (lit (121 + 32 * maxWay))), must 871 (eq (.bin .and (ixl - 121) 31) 0), isSystem 872 (acct 3), isFrozen (acct 1),
    zero 32 (lit cZero), copy 32 (lit cName) (acct 1) 0 aKey,
    .all <| (List.range maxWay).map fun i => .unless (lt ixl (lit (153 + 32 * i))) <| .all [compress fPermute (lit cName) (lit cZero) (lit cName), compress fPermute (lit cName) (lit cName) ixd 0 0 (121 + 32 * i)],
    compress fPermute (lit cMessage) (lit cZero) (lit cName), compress fPermute (lit cMessage) (lit cMessage) ixd 0 0 9, compress fPermute (lit cMessage) (lit cMessage) ixd 0 0 73,
    zero 32 (lit cBlock), put cBlock 10, compress fPermute (lit cMessage) (lit cMessage) (lit cBlock),
    putName 0 "SSQRUN01", create (acct 0) r [(lit (nameAt 0), 8), (acct 1 + lit aKey, 32), (acct 0 + lit aKey, 32), (ixd + 1, 8)] (lit runLen),
    .st .b8 r aData (.lit (word "SSQRUN01")), copy 32 r (acct 0) (aData + rPayer) aKey, copy 32 r (acct 1) (aData + rVault) aKey, copy 32 r (lit cMessage) (aData + rMessage) 0,
    put cBlock (w8 ixd 105), compress fPermute (r + lit (aData + rDigits)) (lit cMessage) (lit cBlock), copy 32 r ixd (aData + rKey) 41,
    .st .b8 r (aData + rOp) (lit kConsent), .st .b8 r (aData + rLeft) (lit (chains + 1)),
    -- The nonce it is for: the last of the generation.
    .st .b8 r (aData + rWhich) (.bin .or (.bin .lsh (w8 ixd 113) (lit keyDepth)) (lit lastKey)), .st .b8 r (aData + rSoFar + 8) (.bin .rsh (w8 r (aData + rWhich)) (lit keyDepth))]

/-- The first account signs, and the second is its run. -/
def ofPayer : Stm := .all [must 880 (eq (at_ countAt) 2), signer 881 (acct 0), isRun (run 1), same 882 32 (run 1) (acct 0) (aData + rPayer) aKey]

/-- The value at `cAt` is at the lowest digit of its chain: it is walked to the end, and that is hashed into the one-time key. -/
def value : Stm :=
  let r := run 1
  let d (i : Nat) : E := w8 r (aData + rDigits + 8 * i)
  .all [
    put cSteps (.bin .and (d 0) 3), .st .b8 r (aData + rSum) (w8 r (aData + rSum) + at_ cSteps), put cSteps (3 - at_ cSteps), copy 32 (lit cValue) (at_ cAt),
    .unless (eq (at_ cSteps) 0) <| .loop (.all [compress fPermute (lit cValue) (lit cValue) (lit cZero), put cSteps (at_ cSteps - 1)]) (ne (at_ cSteps) 0),
    compress fPermute (r + lit (aData + rSoFar)) r (lit cValue) 0 (aData + rSoFar) 0,
    .all <| (List.range 4).map fun i => .st .b8 r (aData + rDigits + 8 * i) (if i = 3 then .bin .rsh (d 3) 2 else .bin .or (.bin .rsh (d i) 2) (.bin .lsh (d (i + 1)) 62)),
    put cAt (at_ cAt + 32), put cN (at_ cN - 1)]

/-- As many values as the next byte says, of those that are to come. -/
def shown : Stm :=
  let left : E := w8 (run 1) (aData + rLeft)
  .all [
    must 890 (ne (at_ cLeft) 0), put cN (w1 (at_ cAt)), put cAt (at_ cAt + 1), put cLeft (at_ cLeft - 1),
    must 891 (ne (at_ cN) 0), must 891 (lt (at_ cN) left), must 892 (le (.bin .lsh (at_ cN) 5) (at_ cLeft)),
    put cLeft (at_ cLeft - .bin .lsh (at_ cN) 5), .st .b8 (run 1) (aData + rLeft) (left - at_ cN), .loop value (ne (at_ cN) 0)]

/-- The siblings of the one-time key from the leaf up. The last key is on the right at every level. -/
def path : Stm :=
  let r := run 1
  .all [
    must 893 (eq (w8 r (aData + rLeft)) 1), must 894 (eq (.bin .and (w8 r (aData + rWhich)) (lit lastKey)) (lit lastKey)), must 895 (eq (w8 r (aData + rSum)) (lit digits)), must 896 (le (lit (32 * keyDepth)) (at_ cLeft)),
    copy 32 (lit cValue) r 0 (aData + rSoFar),
    .all <| (List.range keyDepth).map fun l => compress fPermute (lit cValue) (at_ cAt) (lit cValue) 0 (32 * l) 0,
    same 897 32 (lit cValue) r 0 (aData + rKey), put cAt (at_ cAt + lit (32 * keyDepth)), put cLeft (at_ cLeft - lit (32 * keyDepth)), .st .b8 r (aData + rLeft) 0]

/-- Data: items. Accounts: the run's payer (signer), the run. -/
def items : Stm := .all [
  ofPayer, must 898 (eq (w8 (run 1) (aData + rOp)) (lit kConsent)), zero 32 (lit cZero), put cAt (ixd + 1), put cLeft (ixl - 1),
  .unless (eq (at_ cLeft) 0) <| .loop (.all [
      put cTag (w1 (at_ cAt)), put cAt (at_ cAt + 1), put cLeft (at_ cLeft - 1), need 899 [eq (at_ cTag) (lit iShown), eq (at_ cTag) (lit iPath)],
      .unless (ne (at_ cTag) (lit iShown)) shown, .unless (ne (at_ cTag) (lit iPath)) path])
    (ne (at_ cLeft) 0)]

/-- Accounts: the run's payer (signer), the run, whose lamports the payer has back. -/
def shut : Stm := .all [ofPayer, must 883 (eq ixl 1), close (run 1) (acct 0)]

/-- The holder of the key at `vk` signed the word at `m` for the vault with the header `v`: the run `r` has read all of it. -/
def agreed (r v m vk : E) : Stm := .all [
  isRun r, must 885 (eq (w8 r (aData + rOp)) (lit kConsent)), must 886 (eq (w8 r (aData + rLeft)) 0), same 887 32 r v (aData + rVault) aKey, same 888 32 r m (aData + rMessage) 0, same 889 32 r vk (aData + rKey) 0]

def instructions : List (Nat × Stm) := [(opOpen, open_), (opItems, items), (opClose, shut)]

example : runLen = 872 ∧ rSum + 8 * 5 = counters + 60 * 8 := by decide

end SolanaLift.Vault.Consent
