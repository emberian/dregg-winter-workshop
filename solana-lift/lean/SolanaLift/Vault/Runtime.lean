-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Stm

/-!
# What a handler asks of the runtime

The heap is laid out here, for every handler of the program. The input the runtime hands over starts at `input`; `accounts` walks it once and leaves the address of
each account's header in a table, that of the first of its kind for an account given twice, and where the instruction's data and the program's address are.

`hash` is Keccak-256 of some slices, `findPda` the address of some seeds with its bump, `invoke` an instruction of another program.
-/

namespace SolanaLift.Vault
open Trjitt.Sbpf SolanaLift.Asm Kit

set_option autoImplicit false

/-! ## The heap -/

def input : Nat := 0x400000000
def heap : Nat := 0x300000000

def lit (n : Nat) : E := .lit (.ofNat n)
/-- The word at a fixed address. -/
def at_ (n : Nat) : E := w8 (lit n)
def put (n : Nat) (v : E) : Stm := .st .b8 (lit n) 0 v

def countAt := heap
def dataAt := heap + 8
def lenAt := heap + 16
def idAt := heap + 24
def table := heap + 32
/-- Accounts an instruction may have. -/
def maxAccounts : Nat := 32
def walkP := heap + 288
def walkI := heap + 296
/-- What its first byte says, the header, and the bytes to the next. -/
def walkT := heap + 1152
def walkA := heap + 1160
def walkN := heap + 1168
/-- Slices for a hash or an address: a pointer and a length each. -/
def slices := heap + 304
/-- An instruction of another program: itself, its accounts, theirs, its data, and the seeds that sign. -/
def ixAt := heap + 512
def metasAt := heap + 552
def infosAt := heap + 616
def ixData := heap + 848
def signersAt := heap + 912
def seedsAt := heap + 928
def bumpAt := heap + 1008
def pdaAt := heap + 1016
def clockAt := heap + 1048
def rentAt := heap + 1088
def perByteAt := heap + 1112
/-- The words of the functions that handlers share, then those of the handler. -/
def shared := heap + 1200
def own := heap + 2304

/-- Fields of an account's header. -/
def aSigner := 1
def aWritable := 2
def aExecutable := 3
def aKey := 8
def aOwner := 40
def aLamports := 72
def aLen := 80
def aData := 88
/-- Bytes an account may grow by in one instruction. -/
def growth := 10240

/-- The header of account `i`. -/
def acct (i : Nat) : E := at_ (table + 8 * i)
def ixd : E := at_ dataAt
def ixl : E := at_ lenAt
def pid : E := at_ idAt

/-- The most bytes of an account or of an instruction's data that the walk goes over: more than the runtime ever hands over. So its pointers stay in the input, whatever the input is
(`Walk.walked`). -/
def maxLen : Nat := 2 ^ 24

/-- Walk the input. An account given before is one byte that says which, and seven more. -/
def accounts : Stm := .all [
  must 1 (le (w8 (lit input)) (lit maxAccounts)),
  put countAt (w8 (lit input)), put walkP (lit (input + 8)), put walkI 0,
  .unless (eq (at_ countAt) 0) <| .loop (.all [
      put walkT (w1 (at_ walkP)), put walkA (at_ walkP), put walkN 8,
      .unless (eq (at_ walkT) 0xff) <| .all [
        must 2 (lt (at_ walkT) (at_ walkI)),
        put walkA (w8 (lit table + .bin .lsh (at_ walkT) 3))],
      .unless (ne (at_ walkT) 0xff) <| .all [
        must 3 (le (w8 (at_ walkP) aLen) (lit maxLen)),
        put walkN (.bin .lsh (.bin .rsh (w8 (at_ walkP) aLen + lit (aData + growth + 15)) 3) 3)],
      .st .b8 (lit table + .bin .lsh (at_ walkI) 3) 0 (at_ walkA),
      put walkP (at_ walkP + at_ walkN), put walkI (at_ walkI + 1)])
    (lt (at_ walkI) (at_ countAt)),
  must 3 (le (w8 (at_ walkP)) (lit maxLen)), put lenAt (w8 (at_ walkP)), put dataAt (at_ walkP + 8), put idAt (at_ walkP + 8 + at_ lenAt)]

/-! ## Hashes -/

/-- Slice `i` is the `n` bytes at `a`. -/
def slice (i : Nat) (a n : E) : Stm := .st .b8 (lit slices) (16 * i) a ++ .st .b8 (lit slices) (16 * i + 8) n
def slicesOf (l : List (E × E)) : Stm := .all <| l.zipIdx.map fun ((a, n), i) => slice i a n

def sysKeccak : UInt32 := 0xd7793abb
def sysFindPda : UInt32 := 0x48504a38
def sysCreatePda : UInt32 := 0x9377323c
def sysInvoke : UInt32 := 0xa22b9c85
def sysClock : UInt32 := 0xd56b5fe9
def sysRent : UInt32 := 0xbf7188f6
def sysMemcpy : UInt32 := 0x717cc4a3
def sysMemset : UInt32 := 0x3770fb22
def sysMemcmp : UInt32 := 0x5fdcde31

/-- Keccak-256 of the slices, at `out`. -/
def hash (out : E) (l : List (E × E)) : Stm := slicesOf l ++ .sys sysKeccak [lit slices, lit l.length, out]

/-- The address of the seeds under this program at `pdaAt`, and its bump. -/
def findPda (l : List (E × E)) : Stm := slicesOf l ++ .sys sysFindPda [lit slices, lit l.length, pid, lit pdaAt, lit bumpAt]

/-- The key of the account with this header is `pdaAt`'s. -/
def isPda (r : Nat) (a : E) : Stm := same r 32 a (lit pdaAt) aKey

def clock : Stm := .sys sysClock [lit clockAt]
def slotNow : E := at_ clockAt
def timeNow : E := at_ (clockAt + 32)

/-- Lamports a byte, for the two thresholds that there have been, 1.0 and 2.0. -/
def rent : Stm := .all [
  .sys sysRent [lit rentAt], put perByteAt (at_ rentAt),
  need 4 [eq (at_ (rentAt + 8)) (.lit 0x3FF0000000000000), eq (at_ (rentAt + 8)) (.lit 0x4000000000000000)],
  when (eq (at_ (rentAt + 8)) (.lit 0x4000000000000000)) (put perByteAt (at_ perByteAt + at_ perByteAt))]
/-- What an account of `n` bytes needs, `n` at most 2^24. -/
def least (n : E) : E := (n + 128) * at_ perByteAt

def copyN (a b n : E) : Stm := .sys sysMemcpy [a, b, n]
def fillZero (a n : E) : Stm := .sys sysMemset [a, 0, n]

/-! ## Instructions of other programs -/

/-- Account `i` of the instruction is the one with the header `a`. -/
def ixAccount (i : Nat) (a : E) (writable signer : Bool) : Stm :=
  let m := metasAt + 16 * i
  let f := infosAt + 56 * i
  .all [put m (a + lit aKey), .st .b1 (lit m) 8 (if writable then 1 else 0), .st .b1 (lit m) 9 (if signer then 1 else 0),
    put f (a + lit aKey), put (f + 8) (a + lit aLamports), put (f + 16) (w8 a aLen), put (f + 24) (a + lit aData), put (f + 32) (a + lit aOwner),
    put (f + 40) 0, .st .b1 (lit f) 48 (w1 a aSigner), .st .b1 (lit f) 49 (w1 a aWritable), .st .b1 (lit f) 50 (w1 a aExecutable)]

/-- Invoke `program`, of which the accounts and the data are written, with `n` accounts and `len` bytes, signed by `seeds` seeds at `seedsAt` or by none. -/
def invoke (program n len : E) (seeds : Option E) : Stm := .all [
  put ixAt program, put (ixAt + 8) (lit metasAt), put (ixAt + 16) n, put (ixAt + 24) (lit ixData), put (ixAt + 32) len,
  put signersAt (lit seedsAt), put (signersAt + 8) (seeds.getD 0),
  .sys sysInvoke [lit ixAt, lit infosAt, n, lit signersAt, if seeds.isSome then 1 else 0]]

/-- An address of zeros: the System program's. -/
def systemId := heap + 1120
def system (n len : Nat) (seeds : Option E) : Stm := zero 32 (lit systemId) ++ invoke (lit systemId) (lit n) (lit len) seeds

/-- The account is the System program. -/
def isSystem (r : Nat) (a : E) : Stm := allZero r 32 a aKey

/-- `amount` lamports from one that signs. -/
def transfer (source target amount : E) : Stm := .all [
  ixAccount 0 source true true, ixAccount 1 target true false,
  .st .b4 (lit ixData) 0 2, .st .b8 (lit ixData) 4 amount, system 2 12 .none]

/-- The account, which signs, becomes the program's. -/
def assignToMe (a : E) : Stm := .all [ixAccount 0 a true true, .st .b4 (lit ixData) 0 1, copy 32 (lit ixData) pid 4 0, system 1 36 .none]

/-! ## Lamports, in the hands of the program -/

def debit (r : Nat) (a n : E) : Stm := .all [must r (le n (w8 a aLamports)), .st .b8 a aLamports (w8 a aLamports - n)]
def credit (r : Nat) (a n : E) : Stm := .all [must r (le n (.lit 0xffffffffffffffff - w8 a aLamports)), .st .b8 a aLamports (w8 a aLamports + n)]

def owned (r : Nat) (a : E) : Stm := same r 32 a pid aOwner 0
def signer (r : Nat) (a : E) : Stm := must r (ne (w1 a aSigner) 0)
def sameKey (r : Nat) (a b : E) : Stm := same r 32 a b aKey aKey
def otherKey (r : Nat) (a b : E) : Stm := differ r 32 a b aKey aKey

/-- The account's bytes to zero, its lamports to `to`, and it is gone. -/
def close (a target : E) : Stm := .all [
  otherKey 5 a target, fillZero (a + lit aData) (w8 a aLen), credit 6 target (w8 a aLamports),
  .st .b8 a aLamports 0, .st .b8 a aLen 0, zero 32 a aOwner]

end SolanaLift.Vault
