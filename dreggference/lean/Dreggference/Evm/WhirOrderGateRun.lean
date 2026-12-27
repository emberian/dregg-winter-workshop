-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.WhirOrderGate
import Dreggference.Evm.KeccakSlabVerifier
import Dreggference.Evm.KeccakSlabPcs
import Dreggference.Evm.SolanaRecordsWprg
import Dreggference.Evm.KeccakSlabSound
import Dreggference.Evm.SendRun

/-!
# `evm-order-gate`: the escrow, the gate of proved roots, and `KeccakSlabVerifierJ128` + `KeccakSlabPcs` under `V_solana_records_wprg`

    ORDER_RECORDS=DIR cargo test -p panzk-zkvm --test solana_squared_e2e -- an_order_is_filled
    evm-order-gate statement DIR
    erc8551_screen DIR j128   # produces DIR/records.batch.j128.env
    evm-order-gate run DIR

`statement` puts the two records in a depth-16 Keccak-256 tree, verifies the BLAKE3-anchored
`V_solana_records_wprg` witness solver accepts the honest batch (`verdict = 1`) and refuses
`madeRoot` (`verdict = 0`), and writes the `V_solana_records_wprg` verifying key (`records.vk`,
`records.wprg`, `records.vk.bin`), prover inputs (`records.pub`, `records.batch.in`), the
`SolanaKeccakSlab` statements roots (`batch.sroot`, `made.sroot`), and the public-word blocks
(`batch.pub.bin`, `made.pub.bin`). `run` deploys the compiled bytes of `KeccakSlab.stagedJ128` (the J128
verifier with the two-transaction entry, its `KeccakSlabPcs` address at `slotPcs = 0` from creation),
`KeccakSlabPcs`, `WhirOrderGate.gate` pinned to `V_solana_records_wprg`, and `OrderEscrow.escrow`, and
registers the batch anchor. It admits the batch in two transactions: `stageFront` at the verifier runs
the envelope's checks up to the opening and marks the opening's call, and `admitBatch` at the gate hands
that call to the verifier, which finds the mark and runs `KeccakSlabPcs` on it. Then it opens both
leaves and settles both orders. Every transaction must fit below
`2 ^ 24` gas and 131,072 bytes including the signed type-2 envelope. Refusals must be reverts.

In the forgery section, `made` is a tree over a forged record that no Solana program wrote (claiming
the expired order was filled for `strangerA`). The fixture authority registers the honest batch
anchor under the shared key. The bank hashes tried for `madeRoot` under that anchor give verdict 0.
The scenario supplies the authority's decision locally and assumes the honest batch is Solana's.

`evm-order-gate dry` needs no files: it runs the gate's full state-machine edge cases with stand-in
verifiers, runs the real `V_solana_records_wprg` `WPRG` trace solver on the honest batch (`verdict
= 1`) and on `madeRoot` / wrong `seq` / wrong `bankHash` (`verdict = 0`), AND deploys compiled
`KeccakSlabVerifierJ128` + `KeccakSlabPcs` (`slotPcs = 0`) + `WhirOrderGate` under
`V_solana_records_wprg` to verify uninitialized revert, `initialize(pcsA)`, and `strangerA`'s
refusal (`bal == 0`). `solana_squared_e2e` (`the_escrow_settles_by_the_records`) runs `statement`
and `dry`, then proves a batch and runs `run`.
-/

namespace Dreggference.Evm.WhirOrderGate.Run
open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551.Run
open Dreggference.Evm.KeccakSlab (keccakSlabVerifierJ128)
open Dreggference.Evm.KeccakSlab.Pcs (keccakSlabPcsProg)
open Dreggference.Evm.SolanaRecordsWprg (RecordsConfig recordsWprg recordsVkPayload vkDigest
  recordsWitnessInputs traceCheck recordsVerdictWord batchAnchorDigest)
set_option autoImplicit false

def pcsA : Nat := 0x7e41f1e40000000000000000000000000000000b
def verifierA : Nat := 0x7e41f1e40000000000000000000000000000000c
def gateA : Nat := 0x6a7e00000000000000000000000000000000000d
def otherGateA : Nat := 0x6a7e00000000000000000000000000000000000e
def escrowA : Nat := 0xe5c40000000000000000000000000000000000f
def anchorAuthA : Nat := 0xa4c404000000000000000000000000000000000a
def anyoneA : Nat := 0xa11
/-- Where the gate asks for finalized bank hashes: here a contract that answers with one. `alpenglow-cert` runs the real one. -/
def certA : Nat := 0xce47000000000000000000000000000000000001
def strangerA : Nat := 0x57a4

def num (b : List UInt8) : Nat := Bytes.toNat b
def tag (s : String) : List UInt8 := s.toUTF8.toList
def selector (n : Nat) : List UInt8 := (abi [n]).drop 28
#guard num (tag "DRGXC/RECORDS/v1" ++ List.replicate 16 0) == recordsTag

/-- The hash of a record as the escrow asks for it. -/
def leafOf (record : List UInt8) : Nat := keccakNat (tag "JSP2REV1/ACCOUNT/v1" ++ record)

/-! ## The tree of a batch -/

/-- The root of an empty tree of `k` levels. -/
def empty : Nat → Nat
  | 0 => 0
  | k + 1 => let z := empty k; node z z

/-- One level up; an odd end is paired with the empty tree `z`. -/
def up (z : Nat) : List Nat → List Nat
  | a :: b :: l => node a b :: up z l
  | [a] => [node a z]
  | [] => []

/-- The levels `k` to `k + n` of a tree whose level `k` begins with `l`, the rest empty. -/
def levels (l : List Nat) : Nat → Nat → List (List Nat)
  | _, 0 => [l]
  | k, n + 1 => l :: levels (up (empty k) l) (k + 1) n

def rootOf (leaves : List Nat) : Nat := (((levels leaves 0 depth).getLast?).bind (·.head?)).getD (empty depth)

/-- The siblings of leaf `i`, from the leaf up. -/
def pathOf (leaves : List Nat) (i : Nat) : List Nat :=
  ((levels leaves 0 depth).take depth).zipIdx.map fun (l, k) => l.getD ((i / 2 ^ k) ^^^ 1) (empty k)

#guard [0, 1, 2].all fun i => climbs ([11, 22, 33].getD i 0) i (pathOf [11, 22, 33] i) == rootOf [11, 22, 33]

/-! ## Call data -/

def be (n k : Nat) : List UInt8 := (abi [k]).drop (32 - n)

def fundData (t : List UInt8) : List UInt8 := selector OrderEscrow.Sel.fund ++ tag "DRGXC/TERMS/v1" ++ t
def settleData (t r : List UInt8) : List UInt8 :=
  selector OrderEscrow.Sel.settle ++ tag "DRGXC/TERMS/v1" ++ t ++ tag "JSP2REV1/ACCOUNT/v1" ++ r
def setAnchorData (anchor seq root bank : Nat) : List UInt8 := selector Sel.setAnchor ++ abi [anchor, seq, root, bank]
/-- A contract that answers `bank` to every question. -/
def bankCode (bank : Nat) : ByteArray := codeOf (.ret (.ofList [.lit bank]))
def admitData (root seq anchor : Nat) (π : List UInt8) : List UInt8 :=
  selector Sel.admitBatch ++ abi [root, seq, anchor, 128, π.length] ++ π ++ List.replicate ((32 - π.length % 32) % 32) 0
def openData (root leaf i : Nat) (sibs : List Nat) : List UInt8 := selector Sel.proveLeaf ++ abi ([root, leaf, i] ++ sibs)
def initPcsData (pcsAddr : Nat) : List UInt8 :=
  selector (abiSelector32 "initialize(address)").toNat ++ abi [pcsAddr]
def pcsQueryData : List UInt8 :=
  selector (abiSelector32 "pcs()").toNat

def u64sLE (ws : List (BitVec 64)) : ByteArray :=
  ws.foldl Dsig.Compiler.SlabCircuit.pushU64LE .empty

def pubWordsSpec : ByteArray :=
  let ws : List Nat := List.range 21 ++ [recordsVerdictWord]
  ws.foldl (fun acc w => acc.push (UInt8.ofNat (w % 256)) |>.push (UInt8.ofNat (w / 256))) (ByteArray.mk #[0])

/-! ## The scenario -/

/-- The immutable `V_solana_records_wprg` config, gate, escrow, dynamic batch anchor, and forged record. -/
structure Plan where
  cfg : RecordsConfig
  otherCfg : RecordsConfig
  bankHash : Nat
  anchor : Nat
  gate : Params
  other : Params
  escrow : OrderEscrow.Params
  leaves : List Nat
  made : List UInt8

def plan (filled fill expired : List UInt8) : Option Plan :=
  let (origin, target, program, genesis) := (num (filled.take 32), num ((filled.drop 32).take 32), num (fill.take 32), num ((fill.drop 32).take 32))
  if h : origin < 2 ^ 256 ∧ target < 2 ^ 256 ∧ program < 2 ^ 256 ∧ genesis < 2 ^ 256 ∧ gateA < 2 ^ 160 then
    let leaves := [leafOf fill, leafOf expired]
    let root := rootOf leaves
    let bankHash := keccakNat (tag "DRGXC/BANK/v1" ++ fill ++ expired)
    let anchor := batchAnchorDigest program genesis 1 root bankHash
    let cfg : RecordsConfig := ⟨program, genesis, 1, ⟨h.2.2.1, h.2.2.2.1, by decide⟩⟩
    let otherCfg : RecordsConfig := ⟨program, genesis, 2, ⟨h.2.2.1, h.2.2.2.1, by decide⟩⟩
    let vk := vkDigest cfg
    let otherVk := vkDigest otherCfg
    if g : verifierA < 2 ^ 160 ∧ vk < 2 ^ 256 ∧ program < 2 ^ 256 ∧ genesis < 2 ^ 256 ∧ anchorAuthA < 2 ^ 160 ∧ certA < 2 ^ 160 then
      if g' : verifierA < 2 ^ 160 ∧ otherVk < 2 ^ 256 ∧ program < 2 ^ 256 ∧ genesis < 2 ^ 256 ∧ anchorAuthA < 2 ^ 160 ∧ certA < 2 ^ 160 then
        some {
          cfg := cfg
          otherCfg := otherCfg
          bankHash := bankHash
          anchor := anchor
          gate := ⟨verifierA, vk, program, genesis, anchorAuthA, certA, g⟩
          other := ⟨verifierA, otherVk, program, genesis, anchorAuthA, certA, g'⟩
          escrow := ⟨origin, target, program, genesis, gateA, h⟩
          leaves := leaves
          -- The expired order's record with a fill's kind and time, and the stranger for its payee.
          made := expired.take 136 ++ [1] ++ (fill.drop 137).take 8 ++ (expired.drop 145).take 32 ++ (abi [strangerA]).drop 12 }
      else none
    else none
  else none

def hex (n : Nat) : String :=
  let d := Nat.toDigits 16 n
  String.ofList (List.replicate (64 - d.length) '0' ++ d)

def inputs (dir : System.FilePath) : IO (List UInt8 × List UInt8 × List UInt8 × List UInt8 × Plan) := do
  let read (n : String) : IO (List UInt8) := do
    let c := (← IO.FS.readBinFile (dir / n)).toList
    unless c.length = 610 do throw (.userError s!"{n} has {c.length} bytes and not 610")
    return c
  let (settle, settleLate) := (← read "filled.settle", ← read "expired.settle")
  -- A call is the selector, a tag, the terms, a tag and the record.
  let (termsOf, recordOf) := (fun (c : List UInt8) => (c.drop 18).take 376, fun (c : List UInt8) => c.drop 413)
  let (filled, fill, late, expired) := (termsOf settle, recordOf settle, termsOf settleLate, recordOf settleLate)
  unless settleData filled fill = settle ∧ settleData late expired = settleLate do throw (.userError "a call is not laid out as here")
  match plan filled fill expired with
  | some pl => return (filled, fill, late, expired, pl)
  | none => throw (.userError "the records are too short")

/-- Write the `V_solana_records_wprg` VK, prover inputs (`records.batch.in`, `records.pub`),
public blocks, and `SolanaKeccakSlab` statements roots, verifying in-circuit satisfaction on the
honest batch and unsatisfiability (`verdict = 0`) on `madeRoot`. -/
def statements (dir : System.FilePath) : IO UInt32 := do
  let (_, _, _, _, pl) ← inputs dir
  let (root, madeRoot) := (rootOf pl.leaves, rootOf [leafOf pl.made])
  let (sroot, madeSroot) := (statementsRoot pl.gate 1 root pl.anchor, statementsRoot pl.gate 1 madeRoot pl.anchor)
  let honestIn := recordsWitnessInputs pl.cfg 1 root pl.anchor pl.bankHash
  let madeIn := recordsWitnessInputs pl.cfg 1 madeRoot pl.anchor pl.bankHash
  unless traceCheck pl.cfg honestIn 1#64 do
    throw (.userError "V_solana_records_wprg did not accept the honest batch")
  unless traceCheck pl.cfg madeIn 0#64 do
    throw (.userError "V_solana_records_wprg accepted forged madeRoot")
  IO.FS.writeFile (dir / "batch.sroot") (hex sroot)
  IO.FS.writeFile (dir / "made.sroot") (hex madeSroot)
  IO.FS.writeFile (dir / "records.vk") (hex pl.gate.vk)
  IO.FS.writeFile (dir / "batch.anchor") (hex pl.anchor)
  IO.FS.writeBinFile (dir / "records.wprg") (recordsWprg pl.cfg)
  IO.FS.writeBinFile (dir / "records.vk.bin") (ByteArray.mk (recordsVkPayload pl.cfg).toArray)
  IO.FS.writeBinFile (dir / "records.pub") pubWordsSpec
  IO.FS.writeBinFile (dir / "records.batch.in") (u64sLE honestIn)
  IO.FS.writeBinFile (dir / "batch.pub.bin") (ByteArray.mk (Erc8551.Verifier.blockBytes (recordsPairs pl.gate 1 root pl.anchor)).toArray)
  IO.FS.writeBinFile (dir / "made.pub.bin") (ByteArray.mk (Erc8551.Verifier.blockBytes (recordsPairs pl.gate 1 madeRoot pl.anchor)).toArray)
  IO.println s!"V_solana_records_wprg vk {hex pl.gate.vk}"
  IO.println s!"batch 1: root {hex root}, anchor {hex pl.anchor}, statement {hex (statement pl.gate 1 root pl.anchor)}, sroot {hex sroot}"
  IO.println s!"made: root {hex madeRoot}, statement {hex (statement pl.gate 1 madeRoot pl.anchor)}, sroot {hex madeSroot}"
  return 0

structure Report where
  log : Array String := #[]
  transactions : Array String := #[]

abbrev Rehearsal := StateT Report (Except String)

/-- Pure replay for a supplied proof. The command and the executable gas regression use
the same transactions, including the staged bad opening and the stranger's settlement. -/
def replay (filled fill late expired : List UInt8) (pl : Plan) (proof : List UInt8)
    (madeProofOpt : Option (List UInt8) := none) : Rehearsal Unit := do
  let say (line : String) : Rehearsal Unit := modify fun r => { r with log := r.log.push line }
  let measure (what : String) (s : OrderTx) : Rehearsal Unit := do
    unless s.fits do throw s!"{what} took {s.tx} gas, {s.calldataBytes} calldata bytes, {s.signedBytes} signed bytes"
    let row := s!"{what}\t{s.tx}\t{s.calldataBytes}\t{s.signedBytes}"
    modify fun r => { r with transactions := r.transactions.push row }
  let send := sendOrder
  let (root, madeRoot) := (rootOf pl.leaves, rootOf [leafOf pl.made])
  let verifier := match KeccakSlab.stagedJ128.compile with | .ok b => b | .error _ => .empty
  let pcs := match keccakSlabPcsProg.compile with | .ok b => b | .error _ => .empty
  let (e, g, g') := (codeOf (OrderEscrow.escrow pl.escrow), codeOf (gate pl.gate), codeOf (gate pl.other))
  if e.size = 0 ∨ g.size = 0 ∨ g'.size = 0 ∨ verifier.size = 0 ∨ pcs.size = 0 then
    throw "a contract does not compile"
  say s!"escrow {e.size} bytes, gate {g.size} bytes, verifierJ128 {verifier.size} bytes, pcs {pcs.size} bytes, proof {proof.length} bytes"
  let maker := num ((filled.drop 224).take 32)
  let amount := num ((filled.drop 128).take 16)
  let payee := num (fill.drop 177)
  let (leaf0, leaf1, madeLeaf) := (leafOf fill, leafOf expired, leafOf pl.made)
  let mut w : Jaune.State := default
  w := w.setCode (adr escrowA) e
  w := w.setCode (adr gateA) g
  w := w.setCode (adr otherGateA) g'
  w := w.setCode (adr verifierA) verifier
  w := w.setCode (adr pcsA) pcs
  w := w.setCode (adr certA) (bankCode pl.bankHash)
  w := w.addBalance (adr maker) (Nat.toU256 (10 * amount))
  let bal (w : Jaune.State) (a : Nat) : Nat := (w.get (adr a)).balance.toNat
  let (fund, settle, admit, open_) := (fundData, settleData, admitData, openData)
  let reads (w : Jaune.State) (sel k : Nat) : Nat := num (send w 2000 anyoneA gateA 0 (selector sel ++ abi [k])).output
  let last (w : Jaune.State) : Nat := num (send w 2000 anyoneA gateA 0 (selector Sel.latest)).output
  let check (what : String) (ok : Bool) : Rehearsal Unit := unless ok do throw what
  let does (what : String) (s : OrderTx) : Rehearsal Jaune.State := do
    measure what s
    check what s.ok
    say s!"{what}: {s.gas} gas, {s.tx} transaction gas, {s.calldataBytes} calldata bytes, ≤{s.signedBytes} signed bytes"
    return s.world
  let refuses (what : String) (s : OrderTx) : Rehearsal Unit := do
    measure what s
    check s!"{what} did not revert within budget" s.reverted
  check "the paths" (climbs leaf0 0 (pathOf pl.leaves 0) == root && climbs leaf1 1 (pathOf pl.leaves 1) == root &&
    climbs madeLeaf 0 (pathOf [madeLeaf] 0) == madeRoot)
  let (frontEnv, opening) ← ofExcept (KeccakSlab.splitEnvelope proof)
  let sr := statementsRoot pl.gate 1 root pl.anchor
  let stage := KeccakSlab.stageData pl.gate.vk sr
  let ready := w.setStorageValue (adr verifierA) (Nat.toU256 KeccakSlab.slotPcs) (Nat.toU256 pcsA)
  -- An eth_call with a dummy digest, discarding all state changes.
  let preview := send ready 2000 anyoneA verifierA 0 (stage frontEnv 0)
  check "opening preview" (preview.fits && preview.ok && preview.output.length == 32 * KeccakSlab.stateWords)
  let packet := KeccakSlab.stagedReceipt opening preview.output
  let digest := keccakNat packet
  -- The staged deployment only accepts the PCS address from its creation code.
  let register := setAnchorData pl.anchor 1 root pl.bankHash
  refuses "strangerA setAnchor" (send w 2000 strangerA gateA 0 register)
  refuses "anchorAuthA setAnchor(0)" (send w 2000 anchorAuthA gateA 0 (setAnchorData 0 1 root pl.bankHash))
  refuses "setAnchor with a bank hash that is not finalized"
    (send w 2000 anchorAuthA gateA 0 (setAnchorData (batchAnchorDigest pl.cfg.program pl.cfg.genesis 1 root (pl.bankHash ^^^ 1)) 1 root (pl.bankHash ^^^ 1)))
  refuses "setAnchor where nothing is finalized" (send (w.setCode (adr certA) (bankCode 0)) 2000 anchorAuthA gateA 0 register)
  refuses "setAnchor where nothing is finalized, for no bank hash" (send (w.setCode (adr certA) (bankCode 0)) 2000 anchorAuthA gateA 0
    (setAnchorData (batchAnchorDigest pl.cfg.program pl.cfg.genesis 1 root 0) 1 root 0))
  refuses "setAnchor with another root under the digest" (send w 2000 anchorAuthA gateA 0 (setAnchorData pl.anchor 1 madeRoot pl.bankHash))
  refuses "setAnchor with another number under the digest" (send w 2000 anchorAuthA gateA 0 (setAnchorData pl.anchor 2 root pl.bankHash))
  refuses "admitBatch before setAnchor" (send w 2000 anyoneA gateA 0 (admit root 1 pl.anchor packet))
  w ← does "setAnchor(pl.anchor)" (send w 2000 anchorAuthA gateA 0 register)
  w ← does "setAnchor(pl.anchor) on otherGate" (send w 2000 anchorAuthA otherGateA 0 register)
  check "anchor registered" (reads w Sel.anchored pl.anchor == 1 && reads w Sel.anchored 0 == 0)
  refuses "stageFront with no PCS" (send w 2000 anyoneA verifierA 0 (stage frontEnv digest))
  w := w.setStorageValue (adr verifierA) (Nat.toU256 KeccakSlab.slotPcs) (Nat.toU256 pcsA)
  check "verifier pcs() == pcsA" (num (send w 900 anyoneA verifierA 0 pcsQueryData).output == pcsA)
  refuses "initialize(pcsA)" (send w 900 anyoneA verifierA 0 (initPcsData pcsA))
  w ← does "fund" (send w 900 maker escrowA amount (fund filled))
  w ← does "fund" (send w 900 maker escrowA amount (fund late))
  -- Before any root: no leaf is known, none can be opened, and nothing settles.
  check "a new gate knows nothing" (reads w OrderEscrow.Sel.known leaf0 == 0 && reads w Sel.admitted root == 0 && last w == 0)
  refuses "a question with ether" (send w 2000 maker gateA 1 (selector OrderEscrow.Sel.known ++ abi [leaf0]))
  refuses "a question cut short" (send w 2000 anyoneA gateA 0 (selector OrderEscrow.Sel.known ++ (abi [leaf0]).dropLast))
  refuses "a settlement with no root" (send w 2000 anyoneA escrowA 0 (settle filled fill))
  refuses "a leaf under a root not admitted" (send w 2000 anyoneA gateA 0 (open_ root leaf0 0 (pathOf pl.leaves 0)))
  refuses "stageFront with a changed key" (send w 2000 anyoneA verifierA 0 (stage (frontEnv.modify 40 (· ^^^ 1)) digest))
  refuses "stageFront past the cursor" (send w 2000 anyoneA verifierA 0 (stage (frontEnv ++ [0]) digest))
  refuses "stageFront short of the cursor" (send w 2000 anyoneA verifierA 0 (stage frontEnv.dropLast digest))
  -- Word 18 is unused by PCS. Even the correct digest for that altered packet
  -- must not authorize replacing the computed header.
  let other := packet.modify (4 + 32 * 18) (· ^^^ 1)
  let mismatch ← does "stageFront, mismatched state" (send w 2000 anyoneA verifierA 0 (stage frontEnv (keccakNat other)))
  refuses "digest alone" (send mismatch 2000 anyoneA gateA 0 (admit root 1 pl.anchor other))
  refuses "header alone" (send mismatch 2000 anyoneA gateA 0 (admit root 1 pl.anchor packet))
  let front := send w 2000 anyoneA verifierA 0 (stage frontEnv digest)
  let staged ← does "stageFront" front
  check "same state as the preview" (front.output == preview.output)
  let marker := KeccakSlab.Sound.Crank.marker pl.gate.vk sr packet
  check "the staged slot" (((staged.get (adr verifierA)).storage.get (Nat.toU256 marker)).toNat == 1)
  check "staging alone cannot admit" (reads staged Sel.admitted root == 0 && last staged == 0)
  refuses "no staged marker" (send w 2000 anyoneA gateA 0 (admit root 1 pl.anchor packet))
  w := staged
  let funded := w
  refuses "the proof for another root" (send w 2000 anyoneA gateA 0 (admit madeRoot 1 pl.anchor packet))
  refuses "the proof at another sequence number" (send w 2000 anyoneA gateA 0 (admit root 2 pl.anchor packet))
  refuses "the proof at sequence number 0" (send w 2000 anyoneA gateA 0 (admit root 0 pl.anchor packet))
  refuses "the proof under an unregistered anchor" (send w 2000 anyoneA gateA 0 (admit root 1 (pl.anchor ^^^ 1) packet))
  refuses "the proof under another key" (send w 2000 anyoneA otherGateA 0 (admit root 1 pl.anchor packet))
  refuses "a proof cut short" (send w 2000 anyoneA gateA 0 (admit root 1 pl.anchor packet.dropLast))
  for i in [4, 40, 4 + 32 * KeccakSlab.hoWords, 4 + 32 * 63, packet.length / 2, packet.length - 1] do
    refuses s!"a changed packet, byte {i}" (send w 2000 anyoneA gateA 0 (admit root 1 pl.anchor (packet.modify i (· ^^^ 1))))
  refuses "ether with a proof" (send w 2000 maker gateA 1 (admit root 1 pl.anchor packet))
  -- A bad opening can pass every front check. Even with a genuine marker for that
  -- packet, the gate must still ask the PCS contract before it admits the root.
  let bad := KeccakSlab.stagedReceipt (opening.modify (opening.length - 1) (· ^^^ 1)) preview.output
  let badFront := send w 2000 strangerA verifierA 0 (stage frontEnv (keccakNat bad))
  w ← does "stageFront, bad opening" badFront
  refuses "a staged bad opening" (send w 2000 strangerA gateA 0 (admit root 1 pl.anchor bad))
  -- A marked call with a different root in the compact proof must reach PCS.
  -- Call the verifier directly here, since the gate wraps callee errors.
  let wrongRoot := KeccakSlab.stagedReceipt (opening.modify 12 (· ^^^ 1)) preview.output
  let marked ← does "stageFront, changed opening root" (send w 2000 strangerA verifierA 0 (stage frontEnv (keccakNat wrongRoot)))
  let rejected := send marked 2000 strangerA verifierA 0
    (callInput Erc8551.Sel.verifyReceipt [pl.gate.vk, sr, 96, wrongRoot.length] wrongRoot)
  refuses "a staged opening with the wrong commitment root" rejected
  check "PCS root check" (rejected.output == KeccakSlab.sel "SlabReject(uint256)" ++ abi [KeccakSlab.errMerkle])
  check "the bad opening admitted nothing" (reads w Sel.admitted root == 0 && last w == 0)
  w ← does "admitBatch" (send w 2000 anyoneA gateA 0 (admit root 1 pl.anchor packet))
  let marks (w : Jaune.State) := (reads w Sel.admitted root, last w, reads w OrderEscrow.Sel.known leaf0, reads w OrderEscrow.Sel.known root,
    reads w Sel.admitted leaf0)
  check "the root is admitted" (marks w == (1, 1, 0, 0, 0))
  w ← does "admitBatch, again" (send w 2000 anyoneA gateA 0 (admit root 1 pl.anchor packet))
  check "the batch again changes nothing" (marks w == (1, 1, 0, 0, 0))
  -- A leaf is known once it is opened, by its own path.
  refuses "a settlement before the leaf is opened" (send w 2000 anyoneA escrowA 0 (settle filled fill))
  refuses "a leaf at another index" (send w 2000 anyoneA gateA 0 (open_ root leaf0 1 (pathOf pl.leaves 0)))
  refuses "an index past the tree" (send w 2000 anyoneA gateA 0 (open_ root leaf0 (2 ^ depth) (pathOf pl.leaves 0)))
  refuses "another leaf by this path" (send w 2000 anyoneA gateA 0 (open_ root madeLeaf 0 (pathOf pl.leaves 0)))
  for k in [0, 7, 15] do
    refuses s!"a changed sibling, level {k}" (send w 2000 anyoneA gateA 0 (open_ root leaf0 0 ((pathOf pl.leaves 0).modify k (· ^^^ 1))))
  refuses "a path one sibling short" (send w 2000 anyoneA gateA 0 (open_ root leaf0 0 (pathOf pl.leaves 0).dropLast))
  w ← does "proveLeaf" (send w 2000 anyoneA gateA 0 (open_ root leaf0 0 (pathOf pl.leaves 0)))
  check "the leaf is known" (reads w OrderEscrow.Sel.known leaf0 == 1 && reads w OrderEscrow.Sel.known leaf1 == 0 && reads w Sel.admitted root == 1)
  w ← does "proveLeaf, again" (send w 2000 anyoneA gateA 0 (open_ root leaf0 0 (pathOf pl.leaves 0)))
  -- The record of one order for the other, and every byte of the record.
  refuses "another order's record" (send w 2000 anyoneA escrowA 0 (settle late fill))
  refuses "the other order, its leaf unopened" (send w 2000 anyoneA escrowA 0 (settle late expired))
  for i in [0:fill.length] do
    refuses s!"a changed record, byte {i}" (send w 2000 anyoneA escrowA 0 (settle filled (fill.modify i (· ^^^ 1))))
  w ← does "settle, filled" (send w 2000 anyoneA escrowA 0 (settle filled fill))
  check "the payee's ether" (bal w payee == amount && bal w escrowA == amount)
  refuses "settling twice" (send w 2000 anyoneA escrowA 0 (settle filled fill))
  w ← does "proveLeaf" (send w 2000 anyoneA gateA 0 (open_ root leaf1 1 (pathOf pl.leaves 1)))
  let before := bal w maker
  w ← does "settle, expired" (send w 2000 anyoneA escrowA 0 (settle late expired))
  check "the maker's ether" (bal w maker == before + amount && bal w escrowA == 0)
  say "the batch's checks passed"
  -- Keep the registered anchor fixed while changing the root and trying two bank hashes.
  check "V_solana_records_wprg solver accepts honest batch (verdict = 1)"
    (traceCheck pl.cfg (recordsWitnessInputs pl.cfg 1 root pl.anchor pl.bankHash) 1#64)
  check "V_solana_records_wprg solver refuses madeRoot (verdict = 0)"
    (traceCheck pl.cfg (recordsWitnessInputs pl.cfg 1 madeRoot pl.anchor pl.bankHash) 0#64 &&
     traceCheck pl.cfg (recordsWitnessInputs pl.cfg 1 madeRoot pl.anchor (pl.bankHash ^^^ 1)) 0#64)
  let b := funded
  refuses "strangerA setAnchor for madeRoot" (send b 2000 strangerA gateA 0 (setAnchorData (batchAnchorDigest pl.cfg.program pl.cfg.genesis 1 madeRoot pl.bankHash) 1 madeRoot pl.bankHash))
  refuses "the batch's proof replayed for the made root" (send b 2000 strangerA gateA 0 (admit madeRoot 1 pl.anchor packet))
  if let some madeProof := madeProofOpt then
    match KeccakSlab.splitEnvelope madeProof with
    | .ok (madeFront, _) =>
      let madeStage := KeccakSlab.stageData pl.gate.vk (statementsRoot pl.gate 1 madeRoot pl.anchor) madeFront 0
      refuses "stageFront for the made root" (send b 2000 strangerA verifierA 0 madeStage)
    | .error _ =>
      refuses "admitBatch, a made.proof for the made root" (send b 2000 strangerA gateA 0 (admit madeRoot 1 pl.anchor madeProof))
  refuses "proveLeaf, the made record" (send b 2000 strangerA gateA 0 (open_ madeRoot madeLeaf 0 (pathOf [madeLeaf] 0)))
  let forged := send b 2000 strangerA escrowA 0 (settle late pl.made)
  refuses "settle, by the made record" forged
  check "the stranger's ether" (bal forged.world strangerA == 0 && bal forged.world escrowA == 2 * amount)
  say "the made root: no trace with the bank hashes tried, its proofs refused, and the stranger received 0"

def run (dir : System.FilePath) : IO UInt32 := do
  let (filled, fill, late, expired, pl) ← inputs dir
  let envelopePath := dir / "records.batch.j128.env"
  let proofPath ← if ← envelopePath.pathExists then pure envelopePath else pure (dir / "batch.proof")
  let proof := (← IO.FS.readBinFile proofPath).toList
  let madePath := dir / "made.proof"
  let madeProofOpt : Option (List UInt8) ← if ← madePath.pathExists then
      pure (some (← IO.FS.readBinFile madePath).toList)
    else
      pure none
  let (_, report) ← IO.ofExcept ((replay filled fill late expired pl proof madeProofOpt).run {})
  for line in report.log do IO.println line
  IO.FS.writeFile (dir / "transactions.tsv") (String.intercalate "\n" report.transactions.toList ++ "\n")
  return 0

/-! ## Without a prover -/

/-- Terms that the escrow of `origin`, `target` takes from `maker`: a million wei for five million lamports, until 1000. -/
def dryTerms (origin target maker nonce : Nat) : List UInt8 :=
  be 32 origin ++ be 32 target ++ be 32 7 ++ be 32 0 ++ be 16 1000000 ++ be 32 0 ++ be 16 5000000 ++ be 32 0xabc ++ be 32 maker ++
    be 32 0xabc ++ be 8 1000 ++ List.replicate 48 0 ++ be 32 nonce

/-- A record of the order with the terms `t`, as the evidence path has it. -/
def dryRecord (program genesis : Nat) (t : List UInt8) (kind time payee : Nat) : List UInt8 :=
  be 32 program ++ be 32 genesis ++ be 32 0xadd ++ tag "JSP2REV1" ++ be 32 (keccakNat (tag "DRGXC/TERMS/v1" ++ t)) ++ be 1 kind ++
    be 8 time ++ be 32 0x9a9e4 ++ be 20 payee

/-- Gates pinned to the stand-in that says yes (at `0x7e5`) and to the one that says no (at `0x70`), and the escrow asking the first. -/
def dryGate : Params := ⟨0x7e5, 0x5eed, 0x3333, 0x4444, anchorAuthA, certA, by decide⟩
def dryNoGate : Params := ⟨0x70, 0x5eed, 0x3333, 0x4444, anchorAuthA, certA, by decide⟩
def dryEscrow : OrderEscrow.Params := ⟨0x1111, 0x2222, 0x3333, 0x4444, gateA, by decide⟩

def dry : IO UInt32 := do
  let send := sendOrder
  let (makerA, payeeA, noGateA) := (0x3a4e4, 0x9a7ee, otherGateA)
  let (pg, pn, pe) := (dryGate, dryNoGate, dryEscrow)
  let (yesA, noA) := (pg.verifier, pn.verifier)
  let (t1, t2) := (dryTerms pe.origin pe.target makerA 1, dryTerms pe.origin pe.target makerA 2)
  let (r1, r2) := (dryRecord pg.program pg.genesis t1 1 1000 payeeA, dryRecord pg.program pg.genesis t2 2 1001 0)
  let (e, g, gn) := (codeOf (OrderEscrow.escrow pe), codeOf (gate pg), codeOf (gate pn))
  let (yes, no) := (codeOf (.ret (.ofList [1])), codeOf (.ret (.ofList [0])))
  if e.size = 0 ∨ g.size = 0 ∨ gn.size = 0 ∨ yes.size = 0 ∨ no.size = 0 then throw (.userError "a contract does not compile")
  IO.println s!"escrow {e.size} bytes, gate {g.size} bytes"
  let (leaf1, leaf2) := (leafOf r1, leafOf r2)
  let leaves := [leaf1, leaf2]
  let (root, root2) := (rootOf leaves, rootOf [leaf2])
  let bank1 : Nat := 0xba4c
  let anc1 := batchAnchorDigest pg.program pg.genesis 1 root bank1
  let mut w : Jaune.State := default
  w := w.setCode (adr escrowA) e
  w := w.setCode (adr gateA) g
  w := w.setCode (adr noGateA) gn
  w := w.setCode (adr yesA) yes
  w := w.setCode (adr noA) no
  w := w.setCode (adr certA) (bankCode bank1)
  w := w.addBalance (adr makerA) (Nat.toU256 (10 ^ 9))
  let bal (w : Jaune.State) (a : Nat) : Nat := (w.get (adr a)).balance.toNat
  let reads (w : Jaune.State) (sel k : Nat) : Nat := num (send w 2000 anyoneA gateA 0 (selector sel ++ abi [k])).output
  let last (w : Jaune.State) : Nat := num (send w 2000 anyoneA gateA 0 (selector Sel.latest)).output
  let check (what : String) (ok : Bool) : IO Unit := unless ok do throw (.userError what)
  let does (what : String) (s : OrderTx) : IO Jaune.State := do
    check what (s.ok && s.fits); IO.println s!"{what}: {s.gas} gas, {s.tx} as a transaction"; return s.world
  let refuses (what : String) (s : OrderTx) : IO Unit := check s!"{what} did not revert within budget" s.reverted
  let unfunded := send w 900 strangerA escrowA 1 (fundData t1)
  check "an unfunded call never runs" (!unfunded.ok && !unfunded.reverted && bal unfunded.world escrowA == 0)
  let boundary := send w 900 anyoneA gateA 0 (List.replicate (131072 - 243) 0)
  check "signed envelope at the byte limit" (boundary.signedBytes == 131072 && !boundary.fits)
  check "gas at the limit" (!({ unfunded with tx := 2 ^ 24 } : OrderTx).fits)
  let π : List UInt8 := List.replicate 100 7
  check "the paths" (climbs leaf1 0 (pathOf leaves 0) == root && climbs leaf2 1 (pathOf leaves 1) == root)
  w ← does "fund" (send w 900 makerA escrowA 1000000 (fundData t1))
  w ← does "fund" (send w 900 makerA escrowA 1000000 (fundData t2))
  -- Every entry: no ether, call data of its length.
  check "a new gate knows nothing" (reads w OrderEscrow.Sel.known leaf1 == 0 && reads w Sel.admitted root == 0 && reads w Sel.anchored anc1 == 0 && last w == 0)
  for sel in [OrderEscrow.Sel.known, Sel.admitted, Sel.anchored] do
    refuses "a question with ether" (send w 2000 makerA gateA 1 (selector sel ++ abi [7]))
    refuses "a question cut short" (send w 2000 anyoneA gateA 0 (selector sel ++ (abi [7]).dropLast))
    refuses "a question with more" (send w 2000 anyoneA gateA 0 (selector sel ++ abi [7, 7]))
  refuses "the sequence number asked with ether" (send w 2000 makerA gateA 1 (selector Sel.latest))
  refuses "the sequence number asked with an argument" (send w 2000 anyoneA gateA 0 (selector Sel.latest ++ abi [7]))
  refuses "an unknown selector" (send w 2000 anyoneA gateA 0 (selector 0xdeadbeef ++ abi [7]))
  refuses "a settlement with no root" (send w 2000 anyoneA escrowA 0 (settleData t1 r1))
  refuses "a leaf under a root not admitted" (send w 2000 anyoneA gateA 0 (openData root leaf1 0 (pathOf leaves 0)))
  -- Only `anchorAuthA` can register non-zero anchors, and unanchored batches are refused.
  refuses "strangerA setAnchor" (send w 2000 strangerA gateA 0 (setAnchorData anc1 1 root bank1))
  refuses "anchorAuthA setAnchor(0)" (send w 2000 anchorAuthA gateA 0 (setAnchorData 0 1 root bank1))
  refuses "admitBatch before setAnchor" (send w 2000 anyoneA gateA 0 (admitData root 1 anc1 π))
  w ← does "setAnchor(anc1)" (send w 2000 anchorAuthA gateA 0 (setAnchorData anc1 1 root bank1))
  w ← does "setAnchor(anc1) on noGate" (send w 2000 anchorAuthA noGateA 0 (setAnchorData anc1 1 root bank1))
  check "anc1 anchored and 0 never anchored" (reads w Sel.anchored anc1 == 1 && reads w Sel.anchored 0 == 0)
  -- A root is marked when the verifier says yes under a registered anchor, and only then.
  refuses "a batch the verifier says no to" (send w 2000 anyoneA noGateA 0 (admitData root 1 anc1 π))
  refuses "a batch under zero anchor" (send w 2000 anyoneA gateA 0 (admitData root 1 0 π))
  refuses "a batch under unregistered anchor" (send w 2000 anyoneA gateA 0 (admitData root 1 (anc1 + 1) π))
  refuses "a sequence number of 2^64" (send w 2000 anyoneA gateA 0 (admitData root (2 ^ 64) anc1 π))
  refuses "a batch with ether" (send w 2000 makerA gateA 1 (admitData root 1 anc1 π))
  refuses "a batch cut short" (send w 2000 anyoneA gateA 0 ((admitData root 1 anc1 π).take 200))
  refuses "a proof at another offset" (send w 2000 anyoneA gateA 0 (selector Sel.admitBatch ++ abi [root, 1, anc1, 160, π.length, 0] ++ π))
  w ← does "admitBatch" (send w 2000 anyoneA gateA 0 (admitData root 1 anc1 π))
  let marks (w : Jaune.State) := (reads w Sel.admitted root, last w, reads w OrderEscrow.Sel.known leaf1, reads w OrderEscrow.Sel.known root,
    reads w Sel.admitted leaf1)
  check "the root is admitted" (marks w == (1, 1, 0, 0, 0) && reads w Sel.anchored 0 == 0)
  w ← does "admitBatch, again" (send w 2000 anyoneA gateA 0 (admitData root 1 anc1 π))
  check "the batch again changes nothing" (marks w == (1, 1, 0, 0, 0))
  -- A leaf is marked by its own path of sixteen, at an index inside the tree.
  refuses "a settlement before the leaf is opened" (send w 2000 anyoneA escrowA 0 (settleData t1 r1))
  refuses "a leaf at another index" (send w 2000 anyoneA gateA 0 (openData root leaf1 1 (pathOf leaves 0)))
  refuses "an index past the tree" (send w 2000 anyoneA gateA 0 (openData root leaf1 (2 ^ depth) (pathOf leaves 0)))
  for k in [0:depth] do
    refuses s!"a changed sibling, level {k}" (send w 2000 anyoneA gateA 0 (openData root leaf1 0 ((pathOf leaves 0).modify k (· ^^^ 1))))
  refuses "a path one sibling short" (send w 2000 anyoneA gateA 0 (openData root leaf1 0 (pathOf leaves 0).dropLast))
  refuses "a path one sibling long" (send w 2000 anyoneA gateA 0 (openData root leaf1 0 (pathOf leaves 0 ++ [0])))
  refuses "a leaf with ether" (send w 2000 makerA gateA 1 (openData root leaf1 0 (pathOf leaves 0)))
  w ← does "proveLeaf" (send w 2000 anyoneA gateA 0 (openData root leaf1 0 (pathOf leaves 0)))
  check "the leaf is known" (marks w == (1, 1, 1, 0, 0) && reads w OrderEscrow.Sel.known leaf2 == 0)
  w ← does "proveLeaf, again" (send w 2000 anyoneA gateA 0 (openData root leaf1 0 (pathOf leaves 0)))
  check "the leaf again changes nothing" (marks w == (1, 1, 1, 0, 0))
  -- The escrow pays by the opened record alone.
  refuses "another order's record" (send w 2000 anyoneA escrowA 0 (settleData t2 r1))
  refuses "the other order, its leaf unopened" (send w 2000 anyoneA escrowA 0 (settleData t2 r2))
  for i in [0:r1.length] do
    refuses s!"a changed record, byte {i}" (send w 2000 anyoneA escrowA 0 (settleData t1 (r1.modify i (· ^^^ 1))))
  w ← does "settle, filled" (send w 2000 anyoneA escrowA 0 (settleData t1 r1))
  check "the payee's ether" (bal w payeeA == 1000000 && bal w escrowA == 1000000)
  refuses "settling twice" (send w 2000 anyoneA escrowA 0 (settleData t1 r1))
  -- Unbounded batches in any order under ONE deployed gate: admit seq = 2, 3, 4, 5, 6 and 2^64-1!
  w ← does "admitBatch 5" (send w 2000 anyoneA gateA 0 (admitData root2 5 anc1 π))
  w ← does "admitBatch 3, after 5" (send w 2000 anyoneA gateA 0 (admitData 77 3 anc1 π))
  check "three roots" (reads w Sel.admitted root == 1 && reads w Sel.admitted root2 == 1 && reads w Sel.admitted 77 == 1 && last w == 5 &&
    reads w OrderEscrow.Sel.known leaf1 == 1)
  w ← does "admitBatch at the highest number" (send w 2000 anyoneA gateA 0 (admitData 78 (2 ^ 64 - 1) anc1 π))
  w ← does "admitBatch after it" (send w 2000 anyoneA gateA 0 (admitData 79 4 anc1 π))
  check "the highest number" (last w == 2 ^ 64 - 1 && reads w Sel.admitted 78 == 1 && reads w Sel.admitted 79 == 1 && reads w Sel.anchored 0 == 0)
  -- Key 0 holds the number, and is a root and a leaf like any other (never an anchor).
  w ← does "admitBatch, root 0" (send w 2000 anyoneA gateA 0 (admitData 0 6 anc1 π))
  check "key 0 as a root" (reads w Sel.admitted 0 == 1 && last w == 2 ^ 64 - 1 && reads w OrderEscrow.Sel.known 0 == 0 && reads w Sel.anchored 0 == 0)
  w ← does "proveLeaf, leaf 0" (send w 2000 anyoneA gateA 0 (openData root 0 2 (pathOf leaves 2)))
  check "key 0 as a leaf" (reads w OrderEscrow.Sel.known 0 == 1 && reads w Sel.admitted 0 == 1 && last w == 2 ^ 64 - 1)
  -- The second order, under either of its roots.
  w ← does "proveLeaf, under the second root" (send w 2000 anyoneA gateA 0 (openData root2 leaf2 0 (pathOf [leaf2] 0)))
  let before := bal w makerA
  w ← does "settle, expired" (send w 2000 anyoneA escrowA 0 (settleData t2 r2))
  check "the maker's ether" (bal w makerA == before + 1000000 && bal w escrowA == 0)
  -- Live V_solana_records_wprg dynamic-anchor circuit solver across 5 sequential batches under ONE immutable VK:
  let dryBankHash := keccakNat (tag "DRGXC/DRY_BANK/v1" ++ r1 ++ r2)
  let dryRecordsCfg : RecordsConfig := ⟨pg.program, pg.genesis, 1, ⟨pg.small.2.2.1, pg.small.2.2.2.1, by decide⟩⟩
  let dryMade := dryRecord pg.program pg.genesis t2 1 1000 strangerA
  let (madeLeaf, madeRoot) := (leafOf dryMade, rootOf [leafOf dryMade])
  let dryAnchor1 := batchAnchorDigest dryRecordsCfg.program dryRecordsCfg.genesis 1 root dryBankHash
  for seq in [1, 2, 3, 4, 5] do
    let ri := root ^^^ (seq * 0x101)
    let bi := dryBankHash ^^^ (seq * 0x203)
    let ai := batchAnchorDigest dryRecordsCfg.program dryRecordsCfg.genesis seq ri bi
    check s!"WPRG solver: batch {seq} satisfies all 894 rows under ONE immutable VK"
      (traceCheck dryRecordsCfg (recordsWitnessInputs dryRecordsCfg seq ri ai bi) 1#64)
  check "WPRG solver: forged madeRoot evaluates to verdict = 0"
    (traceCheck dryRecordsCfg (recordsWitnessInputs dryRecordsCfg 1 madeRoot dryAnchor1 dryBankHash) 0#64 &&
     traceCheck dryRecordsCfg (recordsWitnessInputs dryRecordsCfg 1 madeRoot dryAnchor1 0) 0#64 &&
     traceCheck dryRecordsCfg (recordsWitnessInputs dryRecordsCfg 1 madeRoot dryAnchor1 (dryBankHash ^^^ 1)) 0#64)
  check "WPRG solver: wrong seq, wrong bankHash, or zero anchor evaluates to verdict = 0"
    (traceCheck dryRecordsCfg (recordsWitnessInputs dryRecordsCfg 2 root dryAnchor1 dryBankHash) 0#64 &&
     traceCheck dryRecordsCfg (recordsWitnessInputs dryRecordsCfg 1 root dryAnchor1 (dryBankHash ^^^ 1)) 0#64 &&
     traceCheck dryRecordsCfg (recordsWitnessInputs dryRecordsCfg 1 root 0 dryBankHash) 0#64)
  let verifier := match keccakSlabVerifierJ128.compile with | .ok b => b | .error _ => .empty
  let pcs := match keccakSlabPcsProg.compile with | .ok b => b | .error _ => .empty
  let dryVk := vkDigest dryRecordsCfg
  let drySlabGate : Params := ⟨verifierA, dryVk, dryRecordsCfg.program, dryRecordsCfg.genesis, anchorAuthA, certA,
    ⟨by decide, SolanaRecordsWprg.vkDigest_lt dryRecordsCfg, dryRecordsCfg.small.1, dryRecordsCfg.small.2.1, by decide, by decide⟩⟩
  let gSlab := codeOf (gate drySlabGate)
  if verifier.size = 0 ∨ pcs.size = 0 ∨ gSlab.size = 0 then
    throw (.userError "KeccakSlabVerifierJ128 / KeccakSlabPcs / gate did not compile")
  IO.println s!"live J128: verifier {verifier.size} bytes, pcs {pcs.size} bytes, gate {gSlab.size} bytes"
  let mut ws : Jaune.State := default
  ws := ws.setCode (adr escrowA) e
  ws := ws.setCode (adr gateA) gSlab
  ws := ws.setCode (adr verifierA) verifier
  ws := ws.setCode (adr pcsA) pcs
  ws := ws.setCode (adr certA) (bankCode dryBankHash)
  ws := ws.addBalance (adr makerA) (Nat.toU256 (10 ^ 9))
  ws ← does "fund (J128)" (send ws 900 makerA escrowA 1000000 (fundData t2))
  ws ← does "setAnchor (J128)" (send ws 2000 anchorAuthA gateA 0 (setAnchorData dryAnchor1 1 root dryBankHash))
  refuses "strangerA setAnchor (J128)" (send ws 2000 strangerA gateA 0 (setAnchorData (batchAnchorDigest dryRecordsCfg.program dryRecordsCfg.genesis 1 madeRoot dryBankHash) 1 madeRoot dryBankHash))
  refuses "uninitialized J128 admitBatch" (send ws 2000 strangerA gateA 0 (admitData madeRoot 1 dryAnchor1 π))
  ws ← does "initialize(pcsA) (J128)" (send ws 900 anyoneA verifierA 0 (initPcsData pcsA))
  check "J128 pcs() == pcsA" (num (send ws 900 anyoneA verifierA 0 pcsQueryData).output == pcsA)
  refuses "initialize(pcsA) twice (J128)" (send ws 900 anyoneA verifierA 0 (initPcsData pcsA))
  refuses "J128 admitBatch, non-proof bytes for madeRoot" (send ws 2000 strangerA gateA 0 (admitData madeRoot 1 dryAnchor1 π))
  refuses "J128 proveLeaf, forged madeLeaf" (send ws 2000 strangerA gateA 0 (openData madeRoot madeLeaf 0 (pathOf [madeLeaf] 0)))
  refuses "J128 settle, forged dryMade" (send ws 2000 strangerA escrowA 0 (settleData t2 dryMade))
  check "J128 stranger's ether" (bal ws strangerA == 0)
  IO.println "all checks passed"
  return 0

end Dreggference.Evm.WhirOrderGate.Run

def main : List String → IO UInt32
  | ["statement", dir] => Dreggference.Evm.WhirOrderGate.Run.statements dir
  | ["run", dir] => Dreggference.Evm.WhirOrderGate.Run.run dir
  | ["dry"] => Dreggference.Evm.WhirOrderGate.Run.dry
  | _ => do IO.eprintln "usage: evm-order-gate statement DIR | run DIR | dry"; return 2
