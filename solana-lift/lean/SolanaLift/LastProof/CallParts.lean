-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Steps
import SolanaLift.LastProof.Wired

/-!
# The unmarked dispatcher inside `inCalls`

Name the entry and exit of each slice and check their instruction layout against
the verifier by definitional equality. The state account can be remapped across
transactions, so `CutFrame` compares bytes at the two calls' own addresses.
-/

namespace SolanaLift.LastProof
open Trjitt.Sbpf SolanaLift.Asm

set_option autoImplicit false

/-- The two directions of `move` in `inCalls`, for the wired statement. -/
def moveHeap (toState : Bool) (count : Nat) : Code :=
  if toState then
    .seq [mov r1 r9, addi r1 (Int32.ofNat (savedAt statementBytes)), const r2 (.ofNat heap),
      movi r3 (Int32.ofNat count)] callCopy
  else
    .seq [const r1 (.ofNat heap), mov r2 r9, addi r2 (Int32.ofNat (savedAt statementBytes)),
      movi r3 (Int32.ofNat count)] callCopy

/-- The last branch of `left`. It loads the state account from the caller's frame. -/
def checkedCopy : Code :=
  .seq [ld64 r9 fp (-16), movi r0 (Int32.ofNat 2), st64 r9 0 r0,
    mov r1 r9, addi r1 (Int32.ofNat saidAt), const r2 (.ofNat statementAt), movi r3 (Int32.ofNat statementBytes)] callCopy

def statusCond (j : Nat) : Cond := ⟨.eq, r0, .imm (Int32.ofNat (callByte j))⟩

def writeStatus (i : Nat) : Code :=
  .ops [ld64 r9 fp (-16), movi r0 (Int32.ofNat (callByte (i + 1))), st64 r9 0 r0]

/-- The name, proof account and digest checks before the heap is restored. -/
def headerChecks (name : List UInt64) : List Code :=
  let four (f : Nat → Code) : Code := .all ((List.range 4).map f)
  let account (i : Nat) : Int16 := -88 + 8 * i16 i
  let is (at_ i : Nat) : Code := .seq [ld64 r1 r9 (i16 (at_ + 8 * i))] (require ⟨.eq, r0, .reg r1⟩)
  [ .all (name.zipIdx.map fun (v, i) => .seq [const r0 v] (is 8 i)),
        .ops [ld64 r2 fp (account 0)],
        four fun i => .seq [ld64 r0 r2 (i16 (8 + 8 * i))] (is 40 i),
        four fun i => .seq [ld64 r0 fp (-48 + i16 (8 * i))] (is 72 i) ]

/-- The entry checks and the optional restore of a selected part. -/
def callFound (name : List UInt64) (parts : List (Code × Nat)) (i : Nat) : Code :=
  let account (i : Nat) : Int16 := -88 + 8 * i16 i
  let accounts (n : Int32) : Code := require ⟨.eq, r6, .imm n⟩
  let signer (a : Reg) : Code := .seq [ld8 r0 a 1] (require ⟨.eq, r0, .imm 1⟩)
  match i with
    | 0 => .all [accounts 3, .ops [ld64 r2 fp (account 2)], signer r2, .ops [ld64 r0 r9 0], require ⟨.eq, r0, .imm 0⟩]
    | i + 1 => .all <|
      [ accounts 2, .ops [ld64 r0 r9 0], require (statusCond (i + 1)) ] ++ headerChecks name ++
      [ moveHeap false ((parts[i]?).map (·.2) |>.getD 0) ]

/-- The first part writes the name, proof account, digest and opener. -/
def headerStores (name : List UInt64) (i : Nat) : Code :=
  let four (f : Nat → Code) : Code := .all ((List.range 4).map f)
  let account (i : Nat) : Int16 := -88 + 8 * i16 i
  if i = 0 then .all
          [ .ops [ld64 r1 fp (account 0), ld64 r2 fp (account 2)],
            .ops (name.zipIdx.flatMap fun (v, i) => [const r0 v, st64 r9 (i16 (8 + 8 * i)) r0]),
            four fun i => .ops [ld64 r0 r1 (i16 (8 + 8 * i)), st64 r9 (i16 (40 + 8 * i)) r0,
              ld64 r0 fp (-48 + i16 (8 * i)), st64 r9 (i16 (72 + 8 * i)) r0,
              ld64 r0 r2 (i16 (8 + 8 * i)), st64 r9 (i16 (104 + 8 * i)) r0] ]
        else .ops []

/-- The stores and copy at the end of a selected part. -/
def callLeft (name : List UInt64) (parts : List (Code × Nat)) (i : Nat) : Code :=
  match parts[i]? with
    | some (_, inUse) => .all
      [ writeStatus i,
        headerStores name i,
        moveHeap true inUse, .ops [] ]
    | none => checkedCopy

/-- The unmarked part dispatcher. The count handed to restore comes from the
preceding cut, even when the next cut has a different count. -/
def callParts (name : List UInt64) (parts : List (Code × Nat)) (last : Code) : Code :=
  .all <| (parts.map (·.1) ++ [last]).zipIdx.map fun (part, i) =>
    .seq [ld64 r7 fp (-8)] <| .unless ⟨.ne, r7, .imm (Int32.ofNat (callByte i))⟩ <| .all [callFound name parts i, .ops [], part, callLeft name parts i]

/-- A definitional check against the actual code. The three unnamed prefixes
parse the input, handle close and set up the hash of the proof account. -/
theorem inCalls_dispatch (name : List UInt64) (used : Nat) (parts : List (Code × Nat)) (last : Code) :
    ∃ parse close setup : Code, inCalls name statementBytes used parts last false =
      .seq parse (.seq close (.unless ⟨.eq, r7, .imm 2⟩ (.seq setup (.seq callHash (callParts name parts last))))) :=
  ⟨_, _, _, rfl⟩

#assert_std_axioms inCalls_dispatch

/-- A selected part, with the machine states bracketing each of its three
pieces. An empty instrumentation block separates the checks from the body. -/
structure Selected (fs : List Code) (name : List UInt64) (parts : List (Code × Nat))
    (i : Nat) (body : Code) (s u v t : St) : Prop where
  ctx : Ctx 65 s
  exec : ∃ d nf nb nl, Exec fs d (callFound name parts i) s nf u ∧
    Exec fs d body u nb v ∧ Exec fs d (callLeft name parts i) v nl t

/-- The state-account data pointer saved in the current frame. -/
def statePtr (v : St) : UInt64 := get64 v.mem.byte (v.reg fp + off (-16))

/-- The state account lies after the heap. The runtime carries its first
`stateBytes statementBytes count` bytes to the next instruction. -/
structure CutFrame (count : Nat) (v t next : St) : Prop where
  fits : count < 2^31
  lo : input ≤ (statePtr v).toNat
  hi : (statePtr v).toNat + stateBytes statementBytes count ≤ 2^64
  carried : ∀ k, k < stateBytes statementBytes count →
    t.mem.byte (statePtr v + adr k) = next.mem.byte (next.reg r9 + adr k)

end SolanaLift.LastProof
