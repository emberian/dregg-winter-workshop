-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Program
import PanZk.Zkvm.SemVmLinkChecks
import Dsig.Tactics.StdAxioms

/-!
# NoteBox state book for ClosingBook paired lane (`StateAbi ⟨4, 22⟩`)

Single-source Lean SemVM book proving that a `NoteBox` account (`note_box_vk = pairedKey [shape] 0 0`)
with state commitment `stateCommit P notes note lamports fee memo` leaves its state unchanged,
drains exactly `-(lamports + fee)` native lamports (`0 < lamports`, `lamports + fee < 2^62`, `0` of
every other asset), binds `(tx, nonce, slot, account, inst)` with
`tx = landTx H (shieldSalt P note nonce) account notes`, and exports `(notes, lamports)` at outputs
`17..22` so the paired ClosingBook lane (`pairedProg`) checks that the immediately following claim is
a leg of `notes` in the same transaction, instance, and slot receiving `+lamports` native lamports
and no other asset (left in `left` for L1).

Both ordinary `LandNote` invoices (`fee ≥ 0`, `memo = 0` or `memo_digest`) and Mode-E gift
`InvoiceBox` refunds/graduations (`fee = 0`, `memo = mode_e_invoice_memo`) share this exact state
commitment and paired transaction binding.
-/

namespace PanZk.Zkvm.SolanaSquared.NoteBox

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

abbrev Wire := W .u64

/-- The 12-round Keccak-p permutation the hash port's aligned 25-word rows compute. -/
abbrev Permutation := List Word → List Word

/-- A row of 25 input words and 25 output words computes `P`. -/
def IsPerm (P : Permutation) (sponge : SpongeRel) : Prop :=
  ∀ a b : List Word, a.length = 25 → b.length = 25 → sponge (a ++ b) → b = P a

/-- Aligned 25-word hash-port permutation (`Keccak-p[1600, 12]`). -/
def permW (l : List (W .u64)) : SemM (List (W .u64)) := fun _ => do
  let a ← CertSP.emitOp (.hashAl (l.map (·.id)) 25) rfl
  return (List.range 25).map fun i => ⟨a + i⟩

/-- XOR a 17-word rate block into a 25-word state. -/
def absorbed (st block : List Word) : List Word :=
  List.zipWith (· ^^^ ·) (st.take 17) block ++ st.drop 17

/-- First 4 words of a sponge output state. -/
def headDg (l : List Word) : Dg :=
  ⟨l.getD 0 0#64, l.getD 1 0#64, l.getD 2 0#64, l.getD 3 0#64⟩

/-- Two-block padded sponge state under `P`. -/
def twoBlocks (P : Permutation) (l : List Word) : List Word :=
  P (absorbed (P (l.take 17 ++ List.replicate 8 0#64)) (l.drop 17))

/-- Ledger amount limit `2^62` (`step::LIMIT`). -/
def limitWord : Word := 0x4000000000000000#64

/-- Little-endian 64-bit words of `"solana-squared.note-box/state/v1"` (32 bytes). -/
def stateTag0 : Word := 0x732d616e616c6f73#64
def stateTag1 : Word := 0x6e2e646572617571#64
def stateTag2 : Word := 0x2f786f622d65746f#64
def stateTag3 : Word := 0x31762f6574617473#64

/-- Little-endian 64-bit words of `"solana-squared.shield/v1"` (24 bytes). -/
def shieldTag0 : Word := 0x732d616e616c6f73#64
def shieldTag1 : Word := 0x732e646572617571#64
def shieldTag2 : Word := 0x31762f646c656968#64

/-- RFC 9861 TurboSHAKE256 domain separation byte `0x1F` (`DOMAIN_IDEAL_ORACLE`) and final pad bit. -/
def domainByte : Word := 0x000000000000001f#64
def padLast : Word := 0x8000000000000000#64

/-- First 17-word rate block of `digest50("solana-squared.note-box/state/v1", [to_bytes])`. -/
def stateBlock1 (notes note : Dg) (lamports fee : Word) (memo : Dg) : List Word :=
  [32#64, stateTag0, stateTag1, stateTag2, stateTag3, 112#64] ++
    notes.words ++ note.words ++ [lamports, fee, memo.a]

/-- Second 17-word rate block of `digest50("solana-squared.note-box/state/v1", [to_bytes])`, padded. -/
def stateBlock2 (memo : Dg) : List Word :=
  [memo.b, memo.c, memo.d, domainByte] ++ List.replicate 12 0#64 ++ [padLast]

/-- Exact 4-word `NoteBox::commitment` under 12-round Keccak-p (`TurboSHAKE256`). -/
def stateCommit (P : Permutation) (notes note : Dg) (lamports fee : Word) (memo : Dg) : Dg :=
  headDg (twoBlocks P (stateBlock1 notes note lamports fee memo ++ stateBlock2 memo))

/-- Single padded 25-word Keccak-p state for `digest50("solana-squared.shield/v1", [note, nonce])`. -/
def shieldBlock (note : Dg) (nonce : Word) : List Word :=
  [24#64, shieldTag0, shieldTag1, shieldTag2, 32#64] ++ note.words ++
    [8#64, nonce, domainByte, 0#64, 0#64, 0#64, 0#64, padLast] ++ List.replicate 8 0#64

/-- Exact 4-word `shield_salt(&[note], nonce)` under 12-round Keccak-p (`TurboSHAKE256`). -/
def shieldSalt (P : Permutation) (note : Dg) (nonce : Word) : Dg :=
  headDg (P (shieldBlock note nonce))

/-- Exact `tx_of(salt, &[], [account, notes])`. -/
def landTx (H : Comp) (salt account notes : Dg) : Dg :=
  H (H (H Dg.zero (H salt Dg.zero)) account) notes

/-- Twenty-two outputs of ClosingBook paired lane (`StateAbi ⟨4, 22⟩`):
`[0, negTakes, 0] ++ tx ++ [nonce, slot] ++ account ++ inst ++ notes ++ [lamports]`. -/
def resultM (post : DW) (negTakes : Wire) (tx account inst notes : DW) (lamports nonce slot zero : Wire) : SemM Wire := do
  let root ← allocD post
  let mut tail := zero
  for x in ([zero, negTakes, zero] ++ tx.wires ++ [nonce, slot] ++ account.wires ++ inst.wires ++ notes.wires ++ [lamports]).reverse do
    tail := (← consAllocW x tail).fromConsPtr
  return (← consAllocW root.fromHashPtr tail).fromConsPtr

/-- Entry program (`regionId = 0`, `ncarry = 8`: `dwAt 2 = pre`, `dwAt 6 = terms`).
Heap cells `0..11` (24 words):
- `0..1`: `notes` (4 words)
- `2..3`: `note` (4 words)
- `4..5`: `memo` (4 words)
- `6..7`: `account` (4 words)
- `8..9`: `inst` (4 words)
- `10`: `(lamports, fee)`
- `11`: `(nonce, slot)` -/
def entryM : SemM Wire := do
  let zero ← constW 0#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  -- Pin `terms == Dg.zero`.
  sameD (dwAt 6) z
  -- Load witness from heap cells 0..11.
  let notes ← readD (← constW 0#64)
  let note ← readD (← constW 2#64)
  let memo ← readD (← constW 4#64)
  let account ← readD (← constW 6#64)
  let inst ← readD (← constW 8#64)
  let amtCell ← consReadW (← constW 10#64).toConsPtr
  let lamports := amtCell.1
  let fee := amtCell.2
  let metaCell ← consReadW (← constW 11#64).toConsPtr
  let nonce := metaCell.1
  let slot := metaCell.2
  -- Enforce `0 < lamports`, `lamports < 2^62`, `fee < 2^62`, `lamports + fee < 2^62`.
  let limW ← constW limitWord
  requireLtW zero lamports
  requireLtW lamports limW
  requireLtW fee limW
  let takes ← lamports +w fee
  requireLtW takes limW
  let negTakes ← zero -w takes
  -- Compute exact 2-block TurboSHAKE256 `NoteBox::commitment` and match `pre = dwAt 2`.
  let c32 ← constW 32#64
  let c112 ← constW 112#64
  let stTag0 ← constW stateTag0
  let stTag1 ← constW stateTag1
  let stTag2 ← constW stateTag2
  let stTag3 ← constW stateTag3
  let domW ← constW domainByte
  let padW ← constW padLast
  let b1 : List Wire :=
    [c32, stTag0, stTag1, stTag2, stTag3, c112] ++
      notes.wires ++ note.wires ++ [lamports, fee, memo.a] ++ List.replicate 8 zero
  let st1 ← permW b1
  let x0 ← (st1.getD 0 zero) ^w memo.b
  let x1 ← (st1.getD 1 zero) ^w memo.c
  let x2 ← (st1.getD 2 zero) ^w memo.d
  let x3 ← (st1.getD 3 zero) ^w domW
  let x16 ← (st1.getD 16 zero) ^w padW
  let st1' : List Wire := [x0, x1, x2, x3] ++ (st1.drop 4).take 12 ++ [x16] ++ st1.drop 17
  let st2 ← permW st1'
  let committed : DW := ⟨st2.getD 0 zero, st2.getD 1 zero, st2.getD 2 zero, st2.getD 3 zero⟩
  sameD committed (dwAt 2)
  -- Compute exact 1-block TurboSHAKE256 `shield_salt(&[note], nonce)`.
  let c24 ← constW 24#64
  let c8 ← constW 8#64
  let shTag0 ← constW shieldTag0
  let shTag1 ← constW shieldTag1
  let shTag2 ← constW shieldTag2
  let sb : List Wire :=
    [c24, shTag0, shTag1, shTag2, c32] ++ note.wires ++
      [c8, nonce, domW, zero, zero, zero, zero, padW] ++ List.replicate 8 zero
  let sst ← permW sb
  let salt : DW := ⟨sst.getD 0 zero, sst.getD 1 zero, sst.getD 2 zero, sst.getD 3 zero⟩
  -- Compute `tx = tx_of(salt, [], [account, notes])`.
  let t0 ← hashD salt z
  let t1 ← hashD z t0
  let t2 ← hashD t1 account
  let tx ← hashD t2 notes
  -- State is unchanged (`post = pre = dwAt 2`); emit paired-lane 22-word outputs.
  resultM (dwAt 2) negTakes tx account inst notes lamports nonce slot zero

def entryId : Nat := 0

def abi : StateAbi := ⟨4, 22⟩

def entrySrc : SemSrc := SemM.regionC entryId "ssq_note_box" 1 8 entryM

def noteBoxBook : SemBook where
  name := "ssq_note_box_v1"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := [entrySrc]

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "usage: ssq-note-box-emit OUT_DIR")
  unless checkBookCosts noteBoxBook && checkUniqueRegionIds noteBoxBook &&
      (chainedRegions noteBoxBook).isEmpty &&
      noteBoxBook.srcs.any (fun src => src.regionId == entryId) &&
      noteBoxBook.regions.all (fun r => decide (PanZk.Zkvm.SemVmLinks.RegionWF noteBoxBook r)) do
    throw (IO.userError "invalid ssq_note_box state book")
  IO.FS.createDirAll dir
  let bytes := encodeStateBook noteBoxBook abi
  IO.FS.writeBinFile s!"{dir}/note_box.semstate" bytes
  IO.println s!"note_box {bytes.size} bytes"

#assert_std_axioms stateCommit shieldSalt landTx resultM entryM noteBoxBook

end PanZk.Zkvm.SolanaSquared.NoteBox
