-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.AccountScanSound
import SolanaLift.Vault.OneRuntime

/-!
# Runs of `vault_node.so` on accounts that are written down

A runtime that hashes everything to one digest, finds one address and answers no invocation. It is one that the theorems about a vault's accounts are of (`flat_calls`). On it `Clean.main` is run, by
its own evaluator, from the bytes of an input: a settlement that takes two inbox entries, a claim of lamports whose recipient is also the outbox's opener, given twice, a refund out of a frozen vault, and the
closing of a record that was taken. Of the vault in it are read, before and after: the first word of the state root, the batches, the consumed cursor, the reserve and the lamports.
-/

namespace SolanaLift.Vault.Clean.Runs
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Clean AccountScan

set_option autoImplicit false

def flatRuntime : Runtime := fun name vs g =>
  let digest := List.replicate 32 (7 : UInt8)
  if name = sysKeccak then match vs with | [_, _, out] => (write digest out g).map (0, ·) | _ => none
  else if name = sysFindPda then match vs with | [_, _, _, out, bump] => ((write digest out g).bind (write [255] bump)).map (0, ·) | _ => none
  else if name = sysClock then match vs with | [a] => (write (leB 8 5000 ++ List.replicate 32 0) a g).map (0, ·) | _ => none
  else if name = sysRent then match vs with | [a] => (write (leB 8 6960 ++ (leB 8 0x3FF0000000000000 ++ leB 8 50)) a g).map (0, ·) | _ => none
  else if name = sysMemset then match vs with | [a, x, n] => (write (List.replicate n.toNat x.toUInt8) a g).map (0, ·) | _ => none
  else none

theorem flat_calls : Calls flatRuntime where
  tidy := by
    constructor
    · intro name vs l g r g' F ho h
      unfold outArgs at ho
      split at ho <;> cases ho
      · match vs, h with
        | [p, n, out], h =>
          obtain ⟨m, h, e⟩ := Option.map_eq_some_iff.1 (show (write (List.replicate 32 7) out g).map ((0 : UInt64), ·) = some (r, g') from h)
          cases e; exact (write_ok F h).1
        | [], h | [_], h | [_, _], h | _ :: _ :: _ :: _ :: _, h => cases h
      · match vs, h with
        | [p, n, q, out, bump], h =>
          obtain ⟨m, h, e⟩ := Option.map_eq_some_iff.1 (show ((write (List.replicate 32 7) out g).bind (write [255] bump)).map ((0 : UInt64), ·) = some (r, g') from h)
          cases e
          obtain ⟨u, h1, h2⟩ := Option.bind_eq_some_iff.1 h
          have K1 := (write_ok F h1).1
          exact (K1.mono (by simp)).trans ((write_ok K1.flat h2).1.mono (by simp))
        | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | _ :: _ :: _ :: _ :: _ :: _ :: _, h => cases h
      · cases h
      · match vs, h with
        | [a], h =>
          obtain ⟨m, h, e⟩ := Option.map_eq_some_iff.1 (show (write (leB 8 5000 ++ List.replicate 32 0) a g).map ((0 : UInt64), ·) = some (r, g') from h)
          cases e; exact (write_ok F h).1
        | [], h | _ :: _ :: _, h => cases h
      · match vs, h with
        | [a], h =>
          obtain ⟨m, h, e⟩ := Option.map_eq_some_iff.1 (show (write (leB 8 6960 ++ (leB 8 0x3FF0000000000000 ++ leB 8 50)) a g).map ((0 : UInt64), ·) = some (r, g') from h)
          cases e; exact (write_ok F h).1
        | [], h | _ :: _ :: _, h => cases h
      · cases h
      · cases h
    · intro name a b n g r g' hn F h
      rcases hn with rfl | rfl
      · obtain ⟨m, h, e⟩ := Option.map_eq_some_iff.1 (show (write (List.replicate n.toNat b.toUInt8) a g).map ((0 : UInt64), ·) = some (r, g') from h)
        cases e
        have := (write_ok F h).1
        rwa [List.length_replicate] at this
      · cases h
    · intro a b n g r g' _ h; cases h
    · intro a b n o g r g' _ h; cases h
    · intro a b c g r g' _ h; cases h
  system := { transfer := fun _ _ _ _ _ _ _ _ h => (by cases h), create := fun _ _ _ _ _ _ _ _ _ _ h => (by cases h), createFree := fun _ _ _ _ _ _ _ _ h => (by cases h), assign := fun _ _ _ _ _ h => (by cases h),
              token := fun _ _ _ _ _ _ _ _ _ _ h => by cases h }
  token := fun _ _ _ _ _ _ _ _ _ _ h => by cases h
  result := fun _ h => by cases h

/-! ## Inputs -/

inductive Given where
  | acc (signs writes : Bool) (key owner : List UInt8) (lamports : UInt64) (data : List UInt8)
  /-- The account that was given in this place. -/
  | again (i : Nat)

def bit (b : Bool) : UInt8 := if b then 1 else 0

def Given.bytes : Given → List UInt8
  | .acc s w k o l d =>
    let n := (d.length + (aData + growth + 15)) / 8 * 8
    let head := [255, bit s, bit w, 0, 0, 0, 0, 0] ++ k ++ o ++ leB 8 l ++ leB 8 (.ofNat d.length) ++ d
    head ++ List.replicate (n - head.length) 0
  | .again i => .ofNat i :: List.replicate 7 0

def pidB : List UInt8 := List.replicate 32 3
def inputOf (as : List Given) (ix : List UInt8) : List UInt8 := leB 8 (.ofNat as.length) ++ as.flatMap Given.bytes ++ leB 8 (.ofNat ix.length) ++ ix ++ pidB

def memory (as : List Given) (ix : List UInt8) : GuestMem where
  rodata := { vaddr := 0, data := .empty, writable := false }
  stack := { vaddr := 0x200000000, data := .empty, writable := true }
  heap := { vaddr := 0x300000000, data := ⟨Array.replicate 32768 0⟩, writable := true }
  input := { vaddr := 0x400000000, data := ⟨(inputOf as ix).toArray⟩, writable := true }

/-- Where the account in place `i` begins. -/
def at_ (as : List Given) (i : Nat) : Nat := input + 8 + ((as.take i).map (·.bytes.length)).sum

def look (g : GuestMem) (a : Nat) : List UInt64 := [aData + v3StateRoot, aData + v3BatchSeq, aData + v3ConsumedSeq, aData + v3SolReserve, aLamports].map fun o => (wd g (a + o)).getD 0

/-- The watched words of the account in place `i`, before and after; nothing when the program refuses. -/
def ran (as : List Given) (ix : List UInt8) (i : Nat) : Option (List UInt64 × List UInt64) :=
  match main.eval flatRuntime statements 200 0 (memory as ix) with
  | .ok m => some (look (memory as ix) (at_ as i), look m (at_ as i))
  | _ => none

/-! ## Accounts -/

def b32 (x : UInt8) : List UInt8 := List.replicate 32 x
def z (n : Nat) : List UInt8 := List.replicate n 0

/-- A vault with the state root of ones, 9 batches, `reserve` lamports set aside, 4 entries taken of 6. -/
def vaultData (reserve : UInt64) (frozen : UInt8) : List UInt8 :=
  leB 8 (word "SSQVAULT") ++ b32 11 ++ b32 12 ++ b32 13 ++ z 32 ++ b32 7 ++ b32 7 ++ b32 14 ++ z 32 ++ b32 1 ++ leB 8 0 ++ leB 8 9 ++ leB 8 6 ++ b32 15 ++ leB 8 4 ++ leB 8 100 ++ leB 8 100 ++ leB 8 50 ++ leB 8 60 ++
    leB 8 1000000 ++ leB 8 reserve ++ [254, frozen] ++ z 6
#guard (vaultData 0 0).length = 416

def vault (reserve lamports : UInt64) (frozen : UInt8) : Given := .acc false true (b32 21) pidB lamports (vaultData reserve frozen)
def wallet (k : UInt8) : Given := .acc true true (b32 k) (z 32) 1000 []

/-- A receipt that takes the two entries and moves the root to twos. -/
def receipt : Given := .acc false false (b32 22) (b32 13) 1000
  (leB 8 2 ++ z 128 ++ b32 21 ++ b32 1 ++ b32 2 ++ z 32 ++ z 32 ++ z 16 ++ b32 14 ++ b32 15 ++ leB 8 6 ++ leB 8 4000 ++ z 56)

-- A settlement: the root is the receipt's, one more batch, six entries taken; the reserve and the lamports stay.
#guard ran [wallet 30, vault 500 9000000 0, receipt, wallet 31, .acc false false (z 32) (z 32) 1 [], wallet 32, .again 5] [3] 1 =
  some ([0x0101010101010101, 9, 4, 500, 9000000], [0x0202020202020202, 10, 6, 500, 9000000])
-- Another vault among its accounts, where no text looks, stays.
#guard ran [wallet 30, vault 500 9000000 0, receipt, wallet 31, .acc false false (z 32) (z 32) 1 [], wallet 32, vault 77 88 0] [3] 6 =
  some ([0x0101010101010101, 9, 4, 77, 88], [0x0101010101010101, 9, 4, 77, 88])

def outbox : Given := .acc false true (b32 7) pidB 3000 (leB 8 (word "SSQOUTBX") ++ b32 7 ++ b32 40 ++ leB 8 2 ++ leB 8 0 ++ z 256)
def claim (amount : UInt64) : List UInt8 := [4] ++ leB 8 8 ++ leB 8 0 ++ z 32 ++ leB 8 amount ++ leB 8 0 ++ b32 40 ++ z 32 ++ z 352

-- A claim of 1000 lamports, whose recipient is the opener too: the vault has 1000 less, and its reserve stays.
#guard ran [vault 500 9000000 0, outbox, wallet 40, .again 2] (claim 1000) 0 = some ([0x0101010101010101, 9, 4, 500, 9000000], [0x0101010101010101, 9, 4, 500, 8999000])
-- The rent of 416 bytes is 3786240 here: a claim that would leave less than that and the reserve is refused.
#guard ran [vault 500 3787740 0, outbox, wallet 40, .again 2] (claim 1000) 0 = some ([0x0101010101010101, 9, 4, 500, 3787740], [0x0101010101010101, 9, 4, 500, 3786740])
#guard ran [vault 500 3787739 0, outbox, wallet 40, .again 2] (claim 1000) 0 = none
-- A claim to the vault itself is refused.
#guard ran [vault 500 9000000 0, outbox, .again 0, wallet 40] (claim 1000) 0 = none

def record (seq amount : UInt64) : Given := .acc false true (b32 7) pidB 2000 (leB 8 (word "SSQINBOX") ++ leB 8 seq ++ leB 8 0 ++ z 32 ++ leB 8 amount ++ b32 41 ++ z 104)

-- A refund of 300 lamports out of a frozen vault: the reserve and the lamports are both 300 less.
#guard ran [vault 500 9000000 1, record 4 300, wallet 41] [6] 0 = some ([0x0101010101010101, 9, 4, 500, 9000000], [0x0101010101010101, 9, 4, 200, 8999700])
#guard ran [vault 500 9000000 1, record 4 501, wallet 41] [6] 0 = none
-- The record of an entry that was taken goes to who is to have it back, and the vault stays.
#guard ran [vault 500 9000000 0, record 3 300, wallet 41] [5] 0 = some ([0x0101010101010101, 9, 4, 500, 9000000], [0x0101010101010101, 9, 4, 500, 9000000])
#guard ran [vault 500 9000000 0, record 4 300, wallet 41] [5] 0 = none

#assert_std_axioms flat_calls

end SolanaLift.Vault.Clean.Runs
