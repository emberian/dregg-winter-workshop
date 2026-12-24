-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Queue

/-!
# Accounts of written bytes

`dsig_solana_accounts::key`. What an instruction has no room for is written into an account first, piece by piece: the account that lands with more data than a transaction holds (`Crossing.brought`), and the
keys, circuits and programs that proofs are checked with. The account is at the address of who writes it and of 32 bytes that they choose. It is theirs until it is sealed; sealed, it has the digest of its
bytes where nobody writes any more, and whoever reads it asks for that digest.

`init`, `write`, `freeze` and `shut` are the four instructions. A sealed account may be closed too: nothing holds on to an address, only to a digest.
-/

namespace SolanaLift.Vault.Written
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false

def opInit := 0
def opWrite := 1
def opFreeze := 2
def opClose := 12

/-! ## The account -/

def hWriter := 8
def hDigest := 40
def hPhase := 72
def hTotal := 76
def hWritten := 80
def headLen := 84
def tag : UInt64 := word "WPRGVK01"

/-- It is being written; it is sealed; and between the two halves of a digest too long for one instruction. -/
def pWriting := 0
def pSealed := 1
def pLeft := 4
def pRight := 5

/-- The fewest bytes and the most, the most in one instruction, and how many are hashed at once. -/
def fewest := 44
def most := 4194304
def maxChunk := 3800
def once := 2790000

def bSeed := own
def bSize := own + 16
def bEnd := own + 24
def bLen := own + 32
def bText := own + 40
def bCount := own + 64
def bSide := own + 72
def bHalf := own + 80
def bFrom := own + 88

def writer : E := acct 0
def it : E := acct 1
def bytes : E := it + lit (aData + headLen)
def total : E := w4 it (aData + hTotal)

/-- The second account is one that the first, which signs, writes. -/
def ofWriter : Stm := .all [
  must 800 (eq (at_ countAt) 2), signer 801 writer, owned 802 it, must 803 (le (lit headLen) (w8 it aLen)), must 804 (eq (w8 it aData) (.lit tag)), same 805 32 it writer (aData + hWriter) aKey]

/-- Data: 32 bytes that tell it from the writer's others, and how many bytes are to come. Accounts: who writes (signer), the account, System program. It grows to its size as it is written, and has the
rent of all of it from the start. -/
def init : Stm :=
  let n : E := w4 ixd 33
  .all [
    must 810 (eq (at_ countAt) 3), must 811 (eq ixl 37), isSystem 812 (acct 2), must 813 (le (lit fewest) n), must 813 (le n (lit most)),
    put bSize (n + lit headLen), .unless (le (at_ bSize) (lit growth)) <| put bSize (lit growth),
    putText bSeed "pq-wprg-vk", create writer it [(lit bSeed, 10), (writer + lit aKey, 32), (ixd + 1, 32)] (at_ bSize),
    rent, .unless (le (least (n + lit headLen)) (w8 it aLamports)) <| transfer writer it (least (n + lit headLen) - w8 it aLamports),
    .st .b8 it aData (.lit tag), copy 32 it writer (aData + hWriter) aKey, .st .b1 it (aData + hPhase) (lit pWriting), .st .b4 it (aData + hTotal) n, .st .b4 it (aData + hWritten) 0]

/-- Data: where the piece begins, which is where the last one ended, and the piece. Accounts: who writes (signer), the account. -/
def write : Stm := .all [
  ofWriter, must 820 (lt 5 ixl), must 820 (le ixl (lit (5 + maxChunk))), must 821 (eq (w1 it (aData + hPhase)) (lit pWriting)),
  must 822 (eq (w4 ixd 1) (w4 it (aData + hWritten))), put bEnd (w4 ixd 1 + (ixl - 5)), must 823 (le (at_ bEnd) total),
  -- It grows by as much as an account may in one instruction.
  .unless (le (total + lit headLen) (w8 it aLen)) <| .all [
    put bSize (w8 it aLen + lit growth), .unless (le (at_ bSize) (total + lit headLen)) <| put bSize (total + lit headLen), .st .b8 it aLen (at_ bSize)],
  must 824 (le (at_ bEnd + lit headLen) (w8 it aLen)),
  copyN (bytes + w4 ixd 1) (ixd + 5) (ixl - 5), .st .b4 it (aData + hWritten) (at_ bEnd)]

/-- The bytes are what a proof is checked with: they begin with four of `0xff` and the name of one of the three kinds, and the words after those are whole and at multiples of eight. -/
def known : Stm := .all [
  must 830 (eq (w4 bytes) (.lit 0xffffffff)), need 831 (["SSQSVK07", "SSQROWS1", "SSQPROG1"].map fun s => eq (w8 bytes 4) (.lit (word s))), must 832 (eq (.bin .and total 7) 4)]

/-- The digest of one half, with the length of both and which it is: into the account. -/
def leaf (side : Nat) : Stm := .all [
  putText bText "DRG/SBF/VK/LEAF/v1", put bLen total, put bSide (lit side), put bHalf (.bin .rsh total 1),
  -- The second half has the odd byte.
  put bFrom bytes, .unless (ne (lit side) 1) <| .all [put bFrom (bytes + at_ bHalf), put bHalf (total - at_ bHalf)],
  hash (lit bCount) [(lit bText, 18), (lit bLen, 8), (lit bSide, 1), (at_ bFrom, at_ bHalf)]]

/-- Sealed under the digest of its bytes. A long one takes three instructions more, one for each half's digest and one before them. Accounts: who writes (signer), the account. -/
def freeze : Stm :=
  let phase : E := w1 it (aData + hPhase)
  let to (n : Nat) : Stm := .st .b1 it (aData + hPhase) (lit n)
  .all [
    ofWriter, must 840 (eq ixl 1), need 841 [eq phase (lit pWriting), eq phase (lit pLeft), eq phase (lit pRight)],
    must 842 (eq (w4 it (aData + hWritten)) total), must 843 (le (total + lit headLen) (w8 it aLen)), put bEnd phase,
    .unless (ne (at_ bEnd) (lit pWriting)) <| .all [
      known,
      .unless (lt (lit once) total) <| .all [hash (it + lit (aData + hDigest)) [(bytes, total)], to pSealed],
      .unless (le total (lit once)) <| to pLeft],
    .unless (ne (at_ bEnd) (lit pLeft)) <| .all [leaf 0, copy 32 it (lit bCount) (aData + hDigest) 0, to pRight],
    .unless (ne (at_ bEnd) (lit pRight)) <| .all [
      leaf 1, putText bText "DRG/SBF/VK/ROOT/v1",
      hash (it + lit (aData + hDigest)) [(lit bText, 18), (lit bLen, 8), (it + lit (aData + hDigest), 32), (lit bCount, 32)], to pSealed]]

/-- It goes, with its lamports to who wrote it. Accounts: those two. -/
def shut : Stm := .all [ofWriter, must 850 (eq ixl 1), close it writer]

def instructions : List (Nat × Stm) := [(opInit, init), (opWrite, write), (opFreeze, freeze), (opClose, shut)]

example : "DRG/SBF/VK/LEAF/v1".utf8ByteSize = 18 ∧ "pq-wprg-vk".utf8ByteSize = 10 ∧ headLen + maxChunk < growth := by decide

end SolanaLift.Vault.Written
