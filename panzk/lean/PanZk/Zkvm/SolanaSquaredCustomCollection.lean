-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredDirectoryLeg
import PanZk.Zkvm.SolanaSquaredStudio
import PanZk.Zkvm.SolanaSquaredClosingSound
import PanZk.Zkvm.SolanaSquaredFoldSound
import PanZk.Zkvm.TransparentMachineIs
import PanZk.Zkvm.MlDsaBook.Program
import Dsig.Tactics.StdAxioms

/-!
# Creator collections under a bound program key

The mint book uses the four-argument, seventeen-output bound program ABI.
A creator pins the ordered verifier descriptors of one to 64 drawing
programs in a depth-six Merkle tree. The registration binds the collection
digest, that tree, a separate delivery verifier and the drawing count.
The deployment must establish the correspondence between each descriptor
and the intended RV64 lift. A receiver selects the registered descriptor
with the kind index on the tape.

A mint checks a shown canvas, a gap split and the piece append. The three
writes use the paired Studio path traversal in region 10. All 250 drawing
bytes and the context are checked against the hiding child. The transaction
must open as a single-account transaction for this collection.

The separate swap book binds the account, piece, recipient and nonce in the
transaction salt. Its move/v2 context also includes the transaction, old and
new records, and the envelope. This book requires a registered delivery
verifier with 39 public words. A zero delivery pin cannot authorize a move.

`boundBook_run` establishes the registration opening, program selection,
transaction opening, child invocation and return layout. It exposes the
delivery output stream and the mint child descriptor. It does not establish
the full mint byte relation or the post-state preimages for the tree and
canvas checks. Those checks run in the emitted program.
-/

namespace PanZk.Zkvm.SolanaSquared.CustomCollection

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.Closing (meets_of_bwp)
open PanZk.Zkvm.SolanaSquared.DirectoryFrame (resultM)
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.MlDsaBook (permW xorL sameL)

set_option autoImplicit false

/-- Maximum number of custom RV64 drawing programs per permissionless collection (`2^6 = 64`). -/
def maxPrograms : Nat := 64
def programTreeDepth : Nat := 6

private abbrev Wire := W .u64
private abbrev Words := List Wire
private abbrev Part := Nat × Words

private def k (n : Nat) := constW (BitVec.ofNat 64 n)

private def literal (s : String) : SemM Part := do
  let bytes := s.toUTF8.data
  let mut ws := #[]
  for i in [0:(bytes.size + 7) / 8] do
    let mut n := 0
    for j in [0:8] do
      n := n + (bytes[8 * i + j]?.getD 0).toNat * 256 ^ j
    ws := ws.push (← k n)
  return (bytes.size, ws.toList)

private def pack (parts : List Part) : SemM Part := do
  let z ← k 0
  let size := parts.foldl (fun n p => n + p.1) 0
  let mut words := Array.replicate ((size + 7) / 8 + 1) z
  let mut len := 0
  for (n, xs) in parts do
    let mut atByte := len
    for x in xs do
      let i := atByte / 8
      let shift := (atByte % 8) * 8
      let lo ← if shift == 0 then pure x else shlW x (UInt8.ofNat shift)
      let hi ← if shift == 0 then pure z else shrW x (UInt8.ofNat (64 - shift))
      words := (words.set! i (← xorW (words[i]?.getD z) lo)).set! (i + 1) hi
      atByte := atByte + 8
    len := len + n
  return (len, words.toList.take ((len + 7) / 8))

private def spongeLoop (len : Nat) (words : Array Wire) (z : Wire) :
    Nat → Nat → Words → SemM Words
  | 0, _, st => pure st
  | rem + 1, i, st => do
    let mut block := #[]
    for j in [0:17] do
      let x := words[17 * i + j]?.getD z
      let w ← if j == 16 && (i + 1) * 136 ≥ len then xorW x (← constW 0x8000000000000000#64) else pure x
      block := block.push w
    let st' ← MlDsaBook.permW (← xorL block.toList st)
    spongeLoop len words z rem (i + 1) st'

private def spongeM (domain : Nat) (parts : List Part) : SemM Words := do
  let (len, packed) ← pack (parts ++ [(1, [← k domain])])
  let words := packed.toArray
  let z ← k 0
  let st ← spongeLoop len words z ((len + 135) / 136) 0 (List.replicate 25 z)
  let mask ← k 65535
  let w6 ← andW (st.getD 6 z) mask
  return st.take 6 ++ [w6]

private def framed (label : String) (parts : List Part) : SemM Words := do
  let mut msg := #[]
  for p in (← literal label) :: parts do
    msg := (msg.push (8, [← k p.1])).push p
  spongeM 31 msg.toList

private def dg (x : Words) : Part := (50, x)
private def num (x : Wire) : Part := (8, [x])

private def short (xs : Words) : SemM DW := do
  let z ← k 0
  return ⟨xs.getD 0 z, xs.getD 1 z, xs.getD 2 z, xs.getD 3 z⟩

private def less (a b : Words) : SemM Unit := do
  let mut lt ← neZeroW (← k 0)
  for x in a, y in b do
    lt ← orW (← ltW x y) (← andW lt (← eqW x y))
  requireW lt

private def pair (dom : Nat) (a b : Words) := spongeM dom [dg a, dg b]

private def replaceLoop (path : Words) : Nat → Nat → Words → Words → Wire → SemM (Words × Words)
  | 0, _, a, b, _ => pure (a, b)
  | rem + 1, level, a, b, i => do
    let sibling := (path.drop (7 * level)).take 7
    let right ← bit0W i
    let up := fun (x : Words) => do
      let l ← (sibling.zip x).mapM fun (s, t) => muxW right s t
      let r ← (sibling.zip x).mapM fun (s, t) => muxW right t s
      pair 27 l r
    let a' ← up a
    let b' ← up b
    let i' ← shrW i 1
    replaceLoop path rem (level + 1) a' b' i'

private def replace (root : Words) (index : Wire) (path old new : Words) : SemM Words := do
  requireW (← ltW index (← k (2 ^ 20)))
  let (a, b) ← replaceLoop path 20 0 old new index
  sameL a root
  return b

private def stateCommit (processes pieces : Words) (n : Wire) : SemM DW := do
  short (← framed "solana-squared.collection/v1" [dg processes, dg pieces, num n])

private def leaf (fields : List Words) (kind shown : Wire) (holder : Words) (moves : Wire) : SemM Words := do
  let tail ← pack [(1, [kind]), (1, [shown]), dg holder, num moves]
  framed "solana-squared.collection.piece/v1" (fields.map dg ++ [tail])

private def readCellRange : Nat → Nat → SemM Words
  | _, 0 => pure []
  | i, n + 1 => do
    let p ← k i
    let ab ← consReadW p.toConsPtr
    let rest ← readCellRange (i + 1) n
    return ab.1 :: ab.2 :: rest

private def readWords (start n : Nat) : SemM Words := do
  let xs ← readCellRange (start / 2) ((start + n + 1) / 2 - start / 2)
  return (xs.drop (start % 2)).take n

private def word (i : Nat) : SemM Wire := do
  let p ← k (i / 2)
  let ab ← consReadW p.toConsPtr
  return if i % 2 == 0 then ab.1 else ab.2

private def digests (offset n : Nat) : SemM Words := do
  let xs ← readWords offset (7 * n)
  let z ← k 0
  for i in [0:n] do
    requireEqW (← shrW (xs.getD (i * 7 + 6) z) 16) z
  return xs

private def digest (offset : Nat) := digests offset 1

private def readDgList (start : Nat) : Nat → SemM (List DW)
  | 0 => pure []
  | n + 1 => do
    let ws ← readWords start 4
    let d ← short ws
    let rest ← readDgList (start + 4) n
    return d :: rest

/-- Recursive Merkle climb matching `climbProgTree` (`depth = 6`, LSB-first). -/
def checkProgramLeafRec (cur : DW) (idx : Wire) : List DW → SemM DW
  | [] => pure cur
  | s :: rest => do
    let right ← bit0W idx
    let l ← muxD right s cur
    let r ← muxD right cur s
    let nxt ← hashD l r
    let idx' ← shrW idx 1
    checkProgramLeafRec nxt idx' rest

/-- Open `leaf` at index `kind < 64` in the depth-6 program-descriptor Merkle tree rooted at
`root` using `hashD` (TurboSHAKE12 binary Merkle, LSB-first). -/
def checkProgramLeafM (leaf root : DW) (kind : Wire) (sibs : List DW) : SemM Unit := do
  let computed ← checkProgramLeafRec leaf kind sibs
  sameD computed root

/-- Recursive transaction-digest fold checking `tx = txOfSpec H zeroD swapSalt txDue (keys.take nKeys)`
and `account ∈ keys.take nKeys`. -/
def txFoldRec (nKeys : Wire) (account : DW) : Nat → DW → W .mask → List DW → SemM (DW × W .mask)
  | _, txCur, hasSelf, [] => pure (txCur, hasSelf)
  | j, txCur, hasSelf, kd :: rest => do
    let kj ← k j
    let active ← ltW kj nKeys
    let stepped ← hashD txCur kd
    let txNext ← muxD active stepped txCur
    let eqAcc ← eqD kd account
    let isSelf ← andW active eqAcc
    let hasNext ← orW hasSelf isSelf
    txFoldRec nKeys account (j + 1) txNext hasNext rest

/-- Check a contiguous list of words in child verifier output stream `out` starting at `atWord`. -/
def checkStreamWords (out : Wire) : Nat → Words → SemM Unit
  | _, [] => pure ()
  | atWord, w :: rest => do
    let sw ← wordM out atWord
    requireEqW w sw
    checkStreamWords out (atWord + 1) rest

/-- Verify a hiding-slab child proof on `move_envelope.slbc` (39 public words + 7-word 50-byte
context `binding`). -/
def receiveMoveEnvelopeM (base : Wire) (shape : DW) (pubWords : Words) (binding : Words) : SemM Unit := do
  let out ← childM base
  let got ← fourM (fun i => wordM out (0 + i)) 0
  sameD shape got
  checkStreamWords out nameWords (pubWords ++ binding)

/-- Verify a hiding-slab child proof on a custom RV64 minting guest (250 public bytes + 7-word
50-byte context `binding`). -/
def receiveMintGuestM (base : Wire) (shape : DW) (ioDigests : List Words) (binding : Words) : SemM Unit := do
  let out ← childM base
  let got ← fourM (fun i => wordM out (0 + i)) 0
  sameD shape got
  let z ← k 0
  let mask ← k 255
  let mut atWord := nameWords
  for d in ioDigests do
    for i in [0:50] do
      let x ← shrW (d.getD (i / 8) z) (UInt8.ofNat (8 * (i % 8)))
      requireEqW (← andW x mask) (← wordM out atWord)
      atWord := atWord + 1
  checkStreamWords out atWord binding

/-- The shared Studio region reads pairs of adjacent siblings at odd word offsets.
Advice roots are checked by the second traversal of the same path. -/
private def writePath (cell : Word) (index : Wire) (root old new next : Words) : SemM Words := do
  requireW (← ltW index (← k (2^20)))
  Studio.pairedCallsM cell index old new root next

private def mintPrepM (z count kind shown : Wire)
    (collection account50 processes pieces f0 f1 f2 f3 holder envelope : Words) :
    SemM (Words × Words × Wire × List Words × Words) := do
  let zero50 := List.replicate 7 z
  let process ← digest 463
  let gapSlot ← word 470
  let lo ← digest 471
  let hi ← digest 478
  let canvas ← readWords 765 336
  let visible ← neZeroW shown
  let tag ← muxW visible (← k 0x53564E432F545241) (← k 0x485049432F545241)
  let picture ← spongeM 74 [num tag, (2688, canvas)]
  sameL picture (← (f0.zip f2).mapM fun (a, c) => muxW visible a c)
  less lo process
  less process hi
  let free ← addKW count 1#64
  requireW (← ltW gapSlot free)
  let mid ← writePath 242#64 gapSlot processes (← pair 26 lo hi) (← pair 26 lo process) (← digest 1109)
  let inserted ← writePath 312#64 free mid (← pair 26 zero50 zero50) (← pair 26 process hi) (← digest 1116)
  let record ← leaf [f0, f1, f2, f3] kind shown holder z
  let appended ← writePath 161#64 count pieces zero50 record (← digest 1123)
  let binding ← framed "solana-squared.collection.mint/v1"
    [dg collection, dg account50, dg record, dg envelope]
  return (inserted, appended, free, [f0, process, f1, f2, f3], binding)

/-- Modular Mint body: validates canvas, gap-tree split, piece-tree append, mint binding, and
returns `(ioDigests, binding, postCommit)`. -/
private def mintTreesM (z count kind shown : Wire)
    (collection account50 processes pieces f0 f1 f2 f3 holder envelope : Words) :
    SemM (List Words × Words × DW) := do
  let prep ← mintPrepM z count kind shown collection account50 processes pieces f0 f1 f2 f3 holder envelope
  let post ← stateCommit prep.1 prep.2.1 prep.2.2.1
  return (prep.2.2.2.1, prep.2.2.2.2, post)

private def movePrepM (count kind shown number moves : Wire)
    (f0 f1 f2 f3 beforeHolder holder path pieces : Words) : SemM (Words × Words × Words) := do
  requireW (← ltW number count)
  requireW (← ltW moves (← k (2 ^ 64 - 1)))
  let old ← leaf [f0, f1, f2, f3] kind shown beforeHolder moves
  let new ← leaf [f0, f1, f2, f3] kind shown holder (← addKW moves 1#64)
  let changed ← replace pieces number path old new
  return (old, new, changed)

/-- Modular Move body: validates piece-tree update, computes `swapSalt`, `move/v2` binding
(eight parts including `recipient`), and `postCommit`. -/
private def moveTreesM (count kind shown number moves : Wire)
    (collection account50 tx50 processes pieces f0 f1 f2 f3 beforeHolder holder envelope path swapNonce : Words)
    (rcptHash : DW) : SemM (DW × Words × DW) := do
  let prep ← movePrepM count kind shown number moves f0 f1 f2 f3 beforeHolder holder path pieces
  let swapSaltW ← framed "solana-squared.collection.swap/v1"
    [dg collection, dg account50, num number, dg prep.1, (32, rcptHash.wires), (32, swapNonce)]
  let swapSalt ← short swapSaltW
  let binding ← framed "solana-squared.collection.move/v2"
    [dg collection, dg account50, dg tx50, num number, dg prep.1, dg prep.2.1, dg envelope,
     (32, rcptHash.wires)]
  let post ← stateCommit processes prep.2.2 count
  return (swapSalt, binding, post)

/-- Header & body layout for `boundEntry`:
* Header words `0..56`: `tx(4)`, `account(4)`, `[nonce, slot, childBase, programCount]`, `inst(4)`,
  `programsRoot(4)`, `moveShape(4)`, `selectedShape(4)`, `programSibs(24)`, `recipientHash(4)`.
* Body words `56..`: `collection(7)`, `processes(7)`, `pieces(7)`, `count(1)`, `kind(1)`, `shown(1)`,
  `fields(28)`, `holder(7)`, `envelope(207)`, `path(140)`, plus Mint/Move tail starting at `462`. -/
def boundEntry (mint : Bool) : SemM Wire := do
  let z ← k 0
  let zeroD : DW := ⟨z, z, z, z⟩
  let hdr := (← cellsM z 28).toArray
  let h := fun (i : Nat) => hdr[i]?.getD z
  let blk := fun (i : Nat) => (⟨h (4 * i), h (4 * i + 1), h (4 * i + 2), h (4 * i + 3)⟩ : DW)
  let tx := blk 0
  let account := blk 1
  let nonce := h 8
  let slot := h 9
  let childBase := h 10
  let progCount := h 11
  let inst := blk 3
  let progsRoot := blk 4
  let moveShape := blk 5
  let selShape := blk 6
  let progSibs := (List.range programTreeDepth).map fun j => blk (7 + j)
  let rcptHash := blk 13

  let collection ← digest 56
  let colShort ← short collection
  let cMax ← k maxPrograms
  let cPos ← ltW z progCount
  requireW cPos
  let cLe ← leW progCount cMax
  requireW cLe
  let terms ← chainM zeroD [colShort, progsRoot, moveShape, ⟨progCount, z, z, z⟩]
  sameD terms (dwAt 6)

  let processes ← digest 63
  let pieces ← digest 70
  let count ← word 77
  requireW (← ltW count (← k (2 ^ 20)))
  let preCommit ← stateCommit processes pieces count
  sameD (dwAt 2) preCommit

  let kind ← word 78
  let shown ← word 79
  let kOk ← ltW kind progCount
  requireW kOk
  requireW (← ltW shown (← k 2))
  let f0 ← digest 80
  let f1 ← digest 87
  let f2 ← digest 94
  let f3 ← digest 101
  let holder ← digest 108
  let kemWs ← readWords 115 198
  let bodyWs ← readWords 313 9
  let envelope ← framed "solana-squared.collection.envelope/v1" [(1584, kemWs), (72, bodyWs)]
  let path ← digests 322 (if mint then 0 else 20)
  let account50 := account.wires ++ [z, z, z]
  let tx50 := tx.wires ++ [z, z, z]

  if mint then
    -- refuse hidden custom mints until StudioMintSeal is wired as a second child proof.
    let shownOk ← neZeroW shown
    requireW shownOk
    let selEq0 ← eqD selShape zeroD
    let selNe0 ← ~w selEq0
    requireW selNe0
    checkProgramLeafM selShape progsRoot kind progSibs
    -- Mint must open `tx` as a single-account transaction `txOfSpec H zeroD mintSalt mintDue [account]`.
    let mintSaltWs ← readWords 1101 4
    let mintSalt ← short mintSaltWs
    let mintDueWs ← readWords 1105 4
    let mintDue ← short mintDueWs
    let mh1 ← hashD mintSalt mintDue
    let mh2 ← hashD zeroD mh1
    let mintTx ← hashD mh2 account
    sameD tx mintTx
    let res ← mintTreesM z count kind shown collection account50 processes pieces f0 f1 f2 f3 holder envelope
    requireLtW z childBase
    receiveMintGuestM childBase selShape res.1 res.2.1
    resultM res.2.2 tx account inst nonce slot z
  else
    let mvEq0 ← eqD moveShape zeroD
    let mvNe0 ← ~w mvEq0
    requireW mvNe0
    let number ← word 462
    let beforeHolder ← digest 463
    let moves ← word 470
    let swapNonce ← readWords 471 4
    let txDueWs ← readWords 475 4
    let txDue ← short txDueWs
    let nKeys ← word 479
    let c8 ← k 8
    let nkPos ← ltW z nKeys
    requireW nkPos
    let nkLe ← leW nKeys c8
    requireW nkLe
    let res ← moveTreesM count kind shown number moves collection account50 tx50 processes pieces
      f0 f1 f2 f3 beforeHolder holder envelope path swapNonce rcptHash
    let txKeys ← readDgList 480 8
    let hSaltDue ← hashD res.1 txDue
    let txInit ← hashD zeroD hSaltDue
    let hasSelf0 ← neZeroW z
    let txPair ← txFoldRec nKeys account 0 txInit hasSelf0 txKeys
    requireW txPair.2
    sameD tx txPair.1
    let pubWords := beforeHolder ++ f3 ++ f1 ++ holder ++ envelope ++ rcptHash.wires
    requireLtW z childBase
    receiveMoveEnvelopeM childBase moveShape pubWords res.2.1
    resultM res.2.2 tx account inst nonce slot z

def boundBook (mint : Bool) : SemBook :=
  { name := if mint then "custom_collection_mint_bound" else "custom_collection_move_bound"
    hashKind := .turboShake12
    rootMode := .arenaHashPtr
    srcs := TransparentMachine.machineBook.srcs ++ [SemM.regionC 9 "custom_collection_bound" 1 8 (boundEntry mint)] ++
      [SemM.regionC 10 "studio_climb" 1 15 Studio.climbM] }

def abi : StateAbi := ⟨4, 17⟩

/-! ## Pure Specifications & Collision-Resistance Theorems (`Asked` + `¬ Broken H Q`) -/

/-- Pure Merkle climb matching `checkProgramLeafM` (`depth = 6`, LSB-first). -/
def climbProgTree (H : Comp) : Dg → Nat → List Dg → Dg
  | cur, _, [] => cur
  | cur, idx, s :: rest =>
    climbProgTree H (if idx % 2 = 1 then H s cur else H cur s) (idx / 2) rest

/-- Every hash compression performed during `climbProgTree` is recorded in `Q`. -/
def ClimbIn (H : Comp) (Q : Asked) : Dg → Nat → List Dg → Prop
  | _, _, [] => True
  | cur, idx, s :: rest =>
    (if idx % 2 = 1 then Q s cur else Q cur s) ∧
    ClimbIn H Q (if idx % 2 = 1 then H s cur else H cur s) (idx / 2) rest

/-- Pure transaction-digest fold matching `step::tx_of` and `boundEntry false`. -/
def txOfSpec (H : Comp) (zeroDg salt due : Dg) (keys : List Dg) : Dg :=
  keys.foldl H (H zeroDg (H salt due))

/-- Every hash compression performed during `txOfSpec` is recorded in `Q`. -/
def FoldIn (H : Comp) (Q : Asked) : Dg → List Dg → Prop
  | _, [] => True
  | acc, k :: rest => Q acc k ∧ FoldIn H Q (H acc k) rest

def TxIn (H : Comp) (Q : Asked) (zeroDg salt due : Dg) (keys : List Dg) : Prop :=
  Q salt due ∧ Q zeroDg (H salt due) ∧ FoldIn H Q (H zeroDg (H salt due)) keys

/-- Constructive query-table establishment of `ClimbIn` for a single Merkle step and arbitrary depths. -/
theorem climbIn_singleton {H : Comp} {Q : Asked} {cur s : Dg} {idx : Nat}
    (hstep : if idx % 2 = 1 then Q s cur else Q cur s) :
    ClimbIn H Q cur idx [s] := ⟨hstep, trivial⟩

theorem climbIn_cons {H : Comp} {Q : Asked} {cur s : Dg} {idx : Nat} {rest : List Dg}
    (hstep : if idx % 2 = 1 then Q s cur else Q cur s)
    (hrest : ClimbIn H Q (if idx % 2 = 1 then H s cur else H cur s) (idx / 2) rest) :
    ClimbIn H Q cur idx (s :: rest) := ⟨hstep, hrest⟩

/-- Constructive query-table establishment of `FoldIn` for one key and arbitrary key lists. -/
theorem foldIn_singleton {H : Comp} {Q : Asked} {acc k : Dg} (hstep : Q acc k) :
    FoldIn H Q acc [k] := ⟨hstep, trivial⟩

theorem foldIn_cons {H : Comp} {Q : Asked} {acc k : Dg} {rest : List Dg}
    (hstep : Q acc k) (hrest : FoldIn H Q (H acc k) rest) :
    FoldIn H Q acc (k :: rest) := ⟨hstep, hrest⟩

/-- Constructive query-table establishment of `TxIn` for single-account Mint and multi-account Move. -/
theorem txIn_singleton {H : Comp} {Q : Asked} {zeroDg salt due k : Dg}
    (h1 : Q salt due) (h2 : Q zeroDg (H salt due)) (h3 : Q (H zeroDg (H salt due)) k) :
    TxIn H Q zeroDg salt due [k] := ⟨h1, h2, h3, trivial⟩

theorem txIn_of_fold {H : Comp} {Q : Asked} {zeroDg salt due : Dg} {keys : List Dg}
    (h1 : Q salt due) (h2 : Q zeroDg (H salt due))
    (h3 : FoldIn H Q (H zeroDg (H salt due)) keys) :
    TxIn H Q zeroDg salt due keys := ⟨h1, h2, h3⟩

/-- **B3 (Merkle Program-Tree Uniqueness under `¬ Broken H Q`)**: uses `Book.block_inj` on
actually queried blocks `Q` (zero unsatisfiable global injectivity assumptions!). -/
theorem climbProgTree_unique_depth6 {H : Comp} {Q : Asked} (nb : ¬ Book.Broken H Q)
    {l₁ l₂ : Dg} {idx : Nat} {s₁ s₂ : List Dg}
    (hlen : s₁.length = s₂.length)
    (hq₁ : ClimbIn H Q l₁ idx s₁) (hq₂ : ClimbIn H Q l₂ idx s₂)
    (heq : climbProgTree H l₁ idx s₁ = climbProgTree H l₂ idx s₂) :
    l₁ = l₂ ∧ s₁ = s₂ := by
  induction s₁ generalizing l₁ l₂ idx s₂ with
  | nil =>
    cases s₂ with
    | nil => exact ⟨heq, rfl⟩
    | cons _ _ => simp at hlen
  | cons a rest ih =>
    cases s₂ with
    | nil => simp at hlen
    | cons b rest' =>
      simp only [climbProgTree] at heq
      obtain ⟨hstep₁, hrest₁⟩ := hq₁
      obtain ⟨hstep₂, hrest₂⟩ := hq₂
      obtain ⟨hstep, hrest⟩ := ih (by simpa using hlen) hrest₁ hrest₂ heq
      by_cases hb : idx % 2 = 1
      · simp only [hb, ↓reduceIte] at hstep hstep₁ hstep₂
        obtain ⟨rfl, rfl⟩ := Book.block_inj nb hstep₁ hstep₂ hstep
        exact ⟨rfl, congrArg (a :: ·) hrest⟩
      · simp only [hb, ↓reduceIte] at hstep hstep₁ hstep₂
        obtain ⟨rfl, rfl⟩ := Book.block_inj nb hstep₁ hstep₂ hstep
        exact ⟨rfl, congrArg (a :: ·) hrest⟩

private theorem foldl_ne_zero_of_not_broken {H : Comp} {Q : Asked} (nb : ¬ Book.Broken H Q)
    {acc : Dg} {xs : List Dg} (hacc : acc ≠ Dg.zero) (hq : FoldIn H Q acc xs) :
    xs.foldl H acc ≠ Dg.zero := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x rest ih =>
    obtain ⟨hx, hr⟩ := hq
    exact ih (Book.block_ne_zero nb hx) hr

private theorem exists_snoc {α : Type} : ∀ {l : List α}, l ≠ [] → ∃ init last, l = init ++ [last]
  | [], h => absurd rfl h
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: rest, _ => by
    obtain ⟨init, last, h⟩ := exists_snoc (List.cons_ne_nil b rest)
    exact ⟨a :: init, last, by simp [h]⟩

/-- **B1/B3/D5 (Arbitrary-Length Atomic-Swap `tx` Binding under `¬ Broken H Q`)**: any two queried
transaction digests—even of UNEQUAL account-list lengths!—either bind the exact same
`(swapSalt, due, keys)` or break `H` on `Q` (via collision or `ZeroBlock`). -/
theorem txOf_commits_swapSalt_any_len {H : Comp} {Q : Asked} (nb : ¬ Book.Broken H Q)
    {s₁ s₂ d₁ d₂ : Dg} {ks₁ ks₂ : List Dg}
    (hq₁ : TxIn H Q Dg.zero s₁ d₁ ks₁) (hq₂ : TxIn H Q Dg.zero s₂ d₂ ks₂)
    (heq : txOfSpec H Dg.zero s₁ d₁ ks₁ = txOfSpec H Dg.zero s₂ d₂ ks₂) :
    s₁ = s₂ ∧ d₁ = d₂ ∧ ks₁ = ks₂ := by
  unfold txOfSpec at heq
  obtain ⟨h1a, h1b, h1f⟩ := hq₁
  obtain ⟨h2a, h2b, h2f⟩ := hq₂
  have haux : ∀ (n : Nat) (xs ys : List Dg), xs.length = n →
      FoldIn H Q (H Dg.zero (H s₁ d₁)) xs → FoldIn H Q (H Dg.zero (H s₂ d₂)) ys →
      xs.foldl H (H Dg.zero (H s₁ d₁)) = ys.foldl H (H Dg.zero (H s₂ d₂)) →
      H s₁ d₁ = H s₂ d₂ ∧ xs = ys := by
    intro n
    induction n with
    | zero =>
      intro xs ys hxn hfx hfy he
      cases xs with
      | cons _ _ => simp at hxn
      | nil =>
        cases ys with
        | nil =>
          simp only [List.foldl_nil] at he
          exact ⟨(Book.block_inj nb h1b h2b he).2, rfl⟩
        | cons y rest =>
          exfalso
          obtain ⟨init, last, hsp⟩ := exists_snoc (List.cons_ne_nil y rest)
          rw [hsp] at hfy he
          have hfin : ∀ (a : Dg) (l : List Dg) (z : Dg),
              FoldIn H Q a (l ++ [z]) → FoldIn H Q a l ∧ Q (l.foldl H a) z := by
            intro a l z
            induction l generalizing a with
            | nil => intro ⟨h, _⟩; exact ⟨trivial, h⟩
            | cons u us ih =>
              intro ⟨hu, hrest⟩
              obtain ⟨ha, hb⟩ := ih (H a u) hrest
              exact ⟨⟨hu, ha⟩, hb⟩
          obtain ⟨hfi, hlq⟩ := hfin _ init last hfy
          simp only [List.foldl_nil, List.foldl_append, List.foldl_cons] at he
          obtain ⟨hz, _⟩ := Book.block_inj nb h1b hlq he
          exact foldl_ne_zero_of_not_broken nb (Book.block_ne_zero nb h2b) hfi hz.symm
    | succ k ih =>
      intro xs ys hxn hfx hfy he
      have hne1 : xs ≠ [] := by intro h; rw [h] at hxn; simp at hxn
      obtain ⟨i1, l1, hs1⟩ := exists_snoc hne1
      have hfin : ∀ (a : Dg) (l : List Dg) (z : Dg),
          FoldIn H Q a (l ++ [z]) → FoldIn H Q a l ∧ Q (l.foldl H a) z := by
        intro a l z
        induction l generalizing a with
        | nil => intro ⟨h, _⟩; exact ⟨trivial, h⟩
        | cons u us ih =>
          intro ⟨hu, hrest⟩
          obtain ⟨ha, hb⟩ := ih (H a u) hrest
          exact ⟨⟨hu, ha⟩, hb⟩
      cases ys with
      | nil =>
        exfalso
        rw [hs1] at hfx he
        obtain ⟨hfi, hlq⟩ := hfin _ i1 l1 hfx
        simp only [List.foldl_nil, List.foldl_append, List.foldl_cons] at he
        obtain ⟨hz, _⟩ := Book.block_inj nb hlq h2b he
        exact foldl_ne_zero_of_not_broken nb (Book.block_ne_zero nb h1b) hfi hz
      | cons y rest =>
        obtain ⟨i2, l2, hs2⟩ := exists_snoc (List.cons_ne_nil y rest)
        rw [hs1] at hfx he
        rw [hs2] at hfy he
        obtain ⟨hfi1, hlq1⟩ := hfin _ i1 l1 hfx
        obtain ⟨hfi2, hlq2⟩ := hfin _ i2 l2 hfy
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at he
        obtain ⟨hpre, rfl⟩ := Book.block_inj nb hlq1 hlq2 he
        have hi1len : i1.length = k := by
          have := congrArg List.length hs1; simp at this; omega
        obtain ⟨hh, heqi⟩ := ih i1 i2 hi1len hfi1 hfi2 hpre
        exact ⟨hh, by rw [hs1, hs2, heqi]⟩
  obtain ⟨hh, hks⟩ := haux ks₁.length ks₁ ks₂ rfl h1f h2f heq
  obtain ⟨rfl, rfl⟩ := Book.block_inj nb h1a h2a hh
  exact ⟨rfl, rfl, hks⟩

/-- **Single-account mint**: under `¬ Book.Broken H Q`, a 1-account Mint `tx`
(`ks₁ = [account]`) can NEVER equal a multi-account atomic-swap `tx` (`ks₂.length ≠ 1`). -/
theorem mint_tx_ne_multi_account_tx {H : Comp} {Q : Asked} (nb : ¬ Book.Broken H Q)
    {s₁ s₂ d₁ d₂ account : Dg} {ks₂ : List Dg}
    (hmulti : ks₂.length ≠ 1)
    (hq₁ : TxIn H Q Dg.zero s₁ d₁ [account]) (hq₂ : TxIn H Q Dg.zero s₂ d₂ ks₂) :
    txOfSpec H Dg.zero s₁ d₁ [account] ≠ txOfSpec H Dg.zero s₂ d₂ ks₂ := by
  intro heq
  obtain ⟨_, _, hks⟩ := txOf_commits_swapSalt_any_len nb hq₁ hq₂ heq
  rw [← hks] at hmulti
  exact hmulti rfl

/-! ## Whole-Book `BookSem` Soundness (`B4`, via `SemBWP` + `meets_of_bwp`) -/

-- The climb computes in full when a proof unfolds it. Nothing below looks inside.
attribute [local irreducible] Studio.climbM

private theorem regionC_id (id : Nat) (name : String) (cost ncarry : Nat) {α : SemTy} (p : SemM (W α)) :
    (SemM.regionC id name cost ncarry p).regionId = id := by
  have h := (semRegionC_no_slots id name cost ncarry p).1
  rw [h]

/-- Structural region-ID check: `boundBook mint` appends region 9 cleanly after `TransparentMachine`'s
9 regions (`0..8`), matching `StateAbi ⟨4, 17⟩`, `turboShake12`, and `arenaHashPtr`. -/
theorem boundBook_region_ids (mint : Bool) :
    (boundBook mint).srcs.map (·.regionId) = List.range 11 ∧
    (boundBook mint).hashKind = .turboShake12 ∧
    (boundBook mint).rootMode = .arenaHashPtr := by
  refine ⟨?_, rfl, rfl⟩
  simp only [boundBook, List.map_append, List.map_singleton, regionC_id, TransparentMachine.ids]
  decide

private theorem mem_append_singleton_id {α : Type} (f : α → Nat) (l : List α) (x y : α)
    (hl : l.map f = [0, 1, 2, 3, 4, 5, 6, 7, 8]) (h : x ∈ l ++ [y]) (hx : f x = 9) : x = y := by
  rw [List.mem_append, List.mem_singleton] at h
  rcases h with h1 | h2
  · exfalso
    have hm : f x ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8] := by rw [← hl]; exact List.mem_map.mpr ⟨x, h1, rfl⟩
    rw [hx] at hm; simp at hm
  · exact h2

private theorem boundBook_entrySrc (mint : Bool) {src}
    (hsrc : src ∈ (boundBook mint).srcs) (hid : src.regionId = 9) :
    src = SemM.regionC 9 "custom_collection_bound" 1 8 (boundEntry mint) := by
  change src ∈ (_ ++ [_]) ++ [SemM.regionC 10 "studio_climb" 1 15 Studio.climbM] at hsrc
  rw [List.mem_append, List.mem_singleton] at hsrc
  rcases hsrc with hsrc | rfl
  · exact mem_append_singleton_id (·.regionId) TransparentMachine.machineBook.srcs src
      (SemM.regionC 9 "custom_collection_bound" 1 8 (boundEntry mint)) TransparentMachine.ids hsrc hid
  · rw [regionC_id] at hid; omega

private theorem dw_lt_of {a b c d : Wire} {n : Nat}
    (ha : a.id < n) (hb : b.id < n) (hc : c.id < n) (hd : d.id < n) :
    (⟨a, b, c, d⟩ : DW).Lt n := ⟨ha, hb, hc, hd⟩

private theorem dw_lt_mono {d : DW} {n m : Nat} (h : d.Lt n) (hle : n ≤ m) : d.Lt m :=
  ⟨Nat.lt_of_lt_of_le h.a hle, Nat.lt_of_lt_of_le h.b hle,
   Nat.lt_of_lt_of_le h.c hle, Nat.lt_of_lt_of_le h.d hle⟩

private theorem dwAt_lt (k n : Nat) (h : k + 3 < n) : (dwAt k).Lt n :=
  dw_lt_of (by dsimp [dwAt]; omega) (by dsimp [dwAt]; omega) (by dsimp [dwAt]; omega) (by dsimp [dwAt]; omega)

private theorem bwp_skip {mem : Heap} {sp : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} {α : Type} (m : SemM α) :
    SemBWP mem sp C V g true n es m (fun _ n' _ => n ≤ n') :=
  ⟨fun _ _ _ _ _ _ => ((m g).wf n 0 []).2.2.2.2.1⟩

private theorem permW_lt_bwp {mem : Heap} {sp : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} (st : Words) :
    SemBWP mem sp C V g true n es (MlDsaBook.permW st)
      (fun out n' _ => n ≤ n' ∧ out.length = 25 ∧ ∀ x ∈ out, x.id < n') := ⟨by
  intro _ _ _ _ _ _
  have h : runSem (MlDsaBook.permW st) g n =
      ((List.range 25).map (fun i => ⟨n + i⟩), n + 25, [SOp.hashAl (st.map W.id) 25]) := rfl
  rw [h]; dsimp only
  refine ⟨by omega, by simp, ?_⟩
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  dsimp only; omega⟩

private theorem spongeLoop_lt_bwp {mem : Heap} {sp : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} (len : Nat) (words : Array Wire) (z : Wire) :
    ∀ (rem i : Nat) (st : Words) {n : Nat} {es : ESt},
      st.length = 25 → (∀ x ∈ st, x.id < n) →
      SemBWP mem sp C V g true n es (spongeLoop len words z rem i st)
        (fun out n' _ => n ≤ n' ∧ out.length = 25 ∧ ∀ x ∈ out, x.id < n')
  | 0, _, st, n, _, hlen, hst => .pure fun _ _ _ => ⟨Nat.le_refl n, hlen, hst⟩
  | rem + 1, i, st, n, _, _, _ => by
    unfold spongeLoop
    refine (bwp_skip _).step fun _ n₁ _ h1 _ => ?_
    refine (bwp_skip _).step fun _ n₂ _ h2 _ => ?_
    refine (permW_lt_bwp _).step fun st' n₃ _ h3 ⟨_, hlen', hst'⟩ => ?_
    exact (spongeLoop_lt_bwp len words z rem (i + 1) st' hlen' hst').weaken fun out n₄ _ _ ⟨h4, hl, ho⟩ =>
      ⟨by omega, hl, ho⟩

private theorem spongeM_lt_bwp {mem : Heap} {sp : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} (dom : Nat) (parts : List Part) :
    SemBWP mem sp C V g true n es (spongeM dom parts)
      (fun out n' _ => n ≤ n' ∧ out.length = 7 ∧ ∀ x ∈ out, x.id < n') := by
  unfold spongeM
  refine (bwp_skip _).step fun _ n₀ _ h0 _ => ?_
  refine (bwp_skip _).step fun p n₁ _ h1 _ => ?_
  refine (SemBWP.of_semWP (wp_constW 0#64)).step fun z n₂ _ h2 ⟨_, hz, _, _⟩ => ?_
  have hrep : ∀ x ∈ List.replicate 25 z, x.id < n₂ := by
    intro x hx; rw [List.mem_replicate] at hx; rw [hx.2]; exact hz
  refine (spongeLoop_lt_bwp p.1 p.2.toArray z ((p.1 + 135) / 136) 0 _ (by simp) hrep).step fun st n₃ _ h3 ⟨_, hstLen, hst⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 65535))).step fun mask n₄ _ h4 ⟨_, hmask, _, _⟩ => ?_
  have hget : (st.getD 6 z).id < n₄ := by
    cases h6 : st[6]? with
    | none => simp [List.getD_eq_getElem?_getD, h6]; omega
    | some w =>
      simp [List.getD_eq_getElem?_getD, h6]
      exact Nat.lt_of_lt_of_le (hst w (List.mem_of_getElem? h6)) (by omega)
  refine (SemBWP.of_semWP (wp_andW hget hmask)).step fun w6 n₅ _ h5 ⟨_, hw6, _, _⟩ => ?_
  exact .pure fun _ _ _ => ⟨by omega, by simp [hstLen], fun x hx => by
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact Nat.lt_of_lt_of_le (hst x (List.mem_of_mem_take hx)) (by omega)
    · exact hw6⟩

private theorem framed_lt_bwp {mem : Heap} {sp : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} (lbl : String) (parts : List Part) :
    SemBWP mem sp C V g true n es (framed lbl parts)
      (fun out n' _ => n ≤ n' ∧ out.length = 7 ∧ ∀ x ∈ out, x.id < n') := by
  unfold framed
  refine (bwp_skip _).step fun _ n₁ _ h1 _ => ?_
  refine (bwp_skip _).step fun _ n₂ _ h2 _ => ?_
  exact (spongeM_lt_bwp 31 _).weaken fun out n₃ _ _ ⟨h3, hl, ho⟩ => ⟨by omega, hl, ho⟩

private theorem short_lt_bwp {mem : Heap} {sp : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} {xs : Words} (hxs : ∀ x ∈ xs, x.id < n) :
    SemBWP mem sp C V g true n es (short xs) (fun d n' _ => n ≤ n' ∧ d.Lt n') := by
  unfold short
  refine (SemBWP.of_semWP (wp_constW 0#64)).step fun z n₁ _ h1 ⟨_, hz, _, _⟩ => ?_
  have hg : ∀ i, (xs.getD i z).id < n₁ := fun i => by
    cases h : xs[i]? with
    | none => simp [List.getD_eq_getElem?_getD, h]; exact hz
    | some w => simp [List.getD_eq_getElem?_getD, h]; exact Nat.lt_of_lt_of_le (hxs w (List.mem_of_getElem? h)) h1
  exact .pure fun _ _ _ => ⟨h1, ⟨hg 0, hg 1, hg 2, hg 3⟩⟩

private theorem stateCommit_lt_bwp {mem : Heap} {sp : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} (pr pi : Words) (cnt : Wire) :
    SemBWP mem sp C V g true n es (stateCommit pr pi cnt) (fun d n' _ => n ≤ n' ∧ d.Lt n') := by
  unfold stateCommit
  refine (framed_lt_bwp _ _).step fun xs n₁ _ h1 ⟨_, _, hxs⟩ => ?_
  exact (short_lt_bwp hxs).weaken fun d n₂ _ _ ⟨h2, hd⟩ => ⟨by omega, hd⟩

private theorem readCellRange_lt_bwp {mem : Heap} {sp : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} :
    ∀ (i cnt : Nat) {n : Nat} {es : ESt},
      SemBWP mem sp C V g true n es (readCellRange i cnt)
        (fun out n' _ => n ≤ n' ∧ out.length = 2 * cnt ∧ ∀ x ∈ out, x.id < n')
  | _, 0, n, _ => .pure fun _ _ _ => ⟨Nat.le_refl n, rfl, fun _ h => by cases h⟩
  | i, cnt + 1, n, _ => by
    unfold readCellRange
    refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 i))).step fun p n₁ _ h1 ⟨_, hp, _, _⟩ => ?_
    refine (bwp_consReadW (p := p.toConsPtr) hp).step fun ab n₂ _ h2 ⟨_, ha, hb, _, _⟩ => ?_
    refine (readCellRange_lt_bwp (i + 1) cnt).step fun rest n₃ _ h3 ⟨_, hlen, hrest⟩ => ?_
    exact .pure fun _ _ _ => ⟨by omega, by simp [hlen]; omega, fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · exact hrest x hx⟩

private theorem readWords_lt_bwp {mem : Heap} {sp : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} (start cnt : Nat) :
    SemBWP mem sp C V g true n es (readWords start cnt)
      (fun out n' _ => n ≤ n' ∧ out.length = cnt ∧ ∀ x ∈ out, x.id < n') := by
  unfold readWords
  refine (readCellRange_lt_bwp _ _).step fun xs n₁ _ h1 ⟨_, hlen, hxs⟩ => ?_
  exact .pure fun _ _ _ => ⟨h1, by simp [List.length_take, List.length_drop, hlen]; omega,
    fun x hx => hxs x (List.mem_of_mem_drop (List.mem_of_mem_take hx))⟩

private theorem word_lt_bwp {mem : Heap} {sp : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} (i : Nat) :
    SemBWP mem sp C V g true n es (word i) (fun w n' _ => n ≤ n' ∧ w.id < n') := by
  unfold word
  refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 (i / 2)))).step fun p n₁ _ h1 ⟨_, hp, _, _⟩ => ?_
  refine (bwp_consReadW (p := p.toConsPtr) hp).step fun ab n₂ _ h2 ⟨_, ha, hb, _, _⟩ => ?_
  exact .pure fun _ _ _ => by by_cases he : i % 2 = 0 <;> simp [he] <;> omega

private theorem digests_lt_bwp {mem : Heap} {sp : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} (off cnt : Nat) :
    SemBWP mem sp C V g true n es (digests off cnt)
      (fun out n' _ => n ≤ n' ∧ out.length = 7 * cnt ∧ ∀ x ∈ out, x.id < n') := by
  unfold digests
  refine (readWords_lt_bwp off (7 * cnt)).step fun xs n₁ _ h1 ⟨_, hlen, hxs⟩ => ?_
  refine (bwp_skip _).step fun _ n₂ _ h2 _ => ?_
  refine (bwp_skip _).step fun _ n₃ _ h3 _ => ?_
  exact .pure fun _ _ _ => ⟨by omega, hlen, fun x hx => Nat.lt_of_lt_of_le (hxs x hx) (by omega)⟩

private theorem readDgList_lt_bwp {mem : Heap} {sp : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} :
    ∀ (start cnt : Nat) {n : Nat} {es : ESt},
      SemBWP mem sp C V g true n es (readDgList start cnt)
        (fun ds n' _ => n ≤ n' ∧ ds.length = cnt ∧ ∀ d ∈ ds, d.Lt n')
  | _, 0, n, _ => .pure fun _ _ _ => ⟨Nat.le_refl n, rfl, fun _ h => by cases h⟩
  | start, cnt + 1, n, _ => by
    unfold readDgList
    refine (readWords_lt_bwp start 4).step fun ws n₁ _ h1 ⟨_, _, hws⟩ => ?_
    refine (short_lt_bwp hws).step fun d n₂ _ h2 ⟨_, hd⟩ => ?_
    refine (readDgList_lt_bwp (start + 4) cnt).step fun rest n₃ _ h3 ⟨_, hlen, hrest⟩ => ?_
    exact .pure fun _ _ _ => ⟨by omega, by simp [hlen], fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · obtain ⟨_, _, _, _⟩ := hd; exact ⟨by omega, by omega, by omega, by omega⟩
      · exact hrest x hx⟩

private theorem mintTreesM_lt_bwp {mem : Heap} {sp : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    (z count kind shown : Wire) (collection account50 processes pieces f0 f1 f2 f3 holder envelope : Words) :
    SemBWP mem sp C V g true n es
      (mintTreesM z count kind shown collection account50 processes pieces f0 f1 f2 f3 holder envelope)
      (fun res n' _ => n ≤ n' ∧ res.2.2.Lt n') := by
  unfold mintTreesM
  refine (bwp_skip _).step fun prep n₁ _ h1 _ => ?_
  refine (stateCommit_lt_bwp _ _ _).step fun post n₂ _ h2 ⟨_, hp⟩ => ?_
  exact .pure fun _ _ _ => ⟨by omega, hp⟩

private theorem moveTreesM_lt_bwp {mem : Heap} {sp : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    (count kind shown number moves : Wire)
    (collection account50 tx50 processes pieces f0 f1 f2 f3 beforeHolder holder envelope path swapNonce : Words)
    (rcptHash : DW) :
    SemBWP mem sp C V g true n es
      (moveTreesM count kind shown number moves collection account50 tx50 processes pieces
        f0 f1 f2 f3 beforeHolder holder envelope path swapNonce rcptHash)
      (fun res n' _ => n ≤ n' ∧ res.1.Lt n' ∧ res.2.1.length = 7 ∧ (∀ w ∈ res.2.1, w.id < n') ∧ res.2.2.Lt n') := by
  unfold moveTreesM
  refine (bwp_skip _).step fun prep n₁ _ h1 _ => ?_
  refine (framed_lt_bwp _ _).step fun ssw n₂ _ h2 ⟨_, _, hssw⟩ => ?_
  refine (short_lt_bwp hssw).step fun swapSalt n₃ _ h3 ⟨_, hss⟩ => ?_
  refine (framed_lt_bwp _ _).step fun binding n₄ _ h4 ⟨_, hbindLen, hbind⟩ => ?_
  refine (stateCommit_lt_bwp _ _ _).step fun post n₅ _ h5 ⟨_, hpost⟩ => ?_
  exact .pure fun _ _ _ => by
    obtain ⟨_, _, _, _⟩ := hss
    dsimp only
    exact ⟨by omega, ⟨by omega, by omega, by omega, by omega⟩, hbindLen,
      fun w hw => Nat.lt_of_lt_of_le (hbind w hw) h5, hpost⟩

private theorem checkProgramLeafRec_bwp {H : Comp} {Q : Asked} {mem : Heap} {sp : SpongeRel}
    {C : SRec → Prop} {V : Nat → Word} {g : W .mask} (hs : IsComp H Q sp) :
    ∀ (sibs : List DW) {cur : DW} {idx : Wire} {n : Nat} {es : ESt},
      cur.Lt n → idx.id < n → (∀ s ∈ sibs, s.Lt n) →
      SemBWP mem sp C V g true n es (checkProgramLeafRec cur idx sibs)
        (fun out n' _ => n ≤ n' ∧ out.Lt n' ∧
          ClimbIn H Q (cur.v V) (V idx.id).toNat (sibs.map (DW.v V ·)) ∧
          out.v V = climbProgTree H (cur.v V) (V idx.id).toNat (sibs.map (DW.v V ·)))
  | [], cur, idx, n, _, hcur, _, _ => .pure fun _ _ _ => ⟨Nat.le_refl n, hcur, trivial, rfl⟩
  | s :: rest, cur, idx, n, _, hcur, hidx, hsibs => by
    unfold checkProgramLeafRec
    have hs0 : s.Lt n := hsibs s List.mem_cons_self
    obtain ⟨_, _, _, _⟩ := hcur
    obtain ⟨_, _, _, _⟩ := hs0
    refine (SemBWP.of_semWP (wp_bit0W hidx)).step fun right n₁ _ h1 ⟨_, hrt, hrtv⟩ => ?_
    refine (muxD_bwp hrt ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩).step
      fun l n₂ _ h2 ⟨_, hl, hlv⟩ => ?_
    obtain ⟨_, _, _, _⟩ := hl
    refine (muxD_bwp (by omega) ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩).step
      fun r n₃ _ h3 ⟨_, hr, hrv⟩ => ?_
    refine (hashD_bwp hs ⟨by omega, by omega, by omega, by omega⟩ hr).step
      fun nxt n₄ _ h4 ⟨_, hnxt, hhash⟩ => ?_
    obtain ⟨hnv, hq⟩ := hhash rfl
    obtain ⟨_, _, _, _⟩ := hnxt
    refine (SemBWP.of_semWP (wp_shrW (by omega))).step fun idx' n₅ _ h5 ⟨_, hidx', _, hidx'v⟩ => ?_
    have hrest_lt : ∀ d ∈ rest, d.Lt n₅ := fun d hd => by
      obtain ⟨_, _, _, _⟩ := hsibs d (List.mem_cons_of_mem _ hd)
      exact ⟨by omega, by omega, by omega, by omega⟩
    refine (checkProgramLeafRec_bwp hs rest ⟨by omega, by omega, by omega, by omega⟩ hidx' hrest_lt).weaken
      fun out n₆ _ _ ⟨h6, hout, hci, hcv⟩ => ?_
    have hbit : (V right.id).getLsbD 0 = decide ((V idx.id).toNat % 2 = 1) := by
      rw [hrtv.2, maskOf_getLsbD_zero]
      simp [BitVec.getLsbD, Nat.testBit_zero]
    have hdiv : (V idx'.id).toNat = (V idx.id).toNat / 2 := by
      rw [hidx'v, BitVec.toNat_ushiftRight]
      exact Nat.shiftRight_eq_div_pow _ 1
    refine ⟨by omega, hout, ?_, ?_⟩
    · simp only [List.map_cons, ClimbIn]
      by_cases hb : (V idx.id).toNat % 2 = 1
      · have hbt : (V right.id).getLsbD 0 = true := by rw [hbit, hb]; rfl
        simp only [hlv, hrv, hbt, ↓reduceIte] at hq hnv
        simp only [hb, ↓reduceIte]
        exact ⟨hq, by rwa [← hnv, ← hdiv]⟩
      · have hbf : (V right.id).getLsbD 0 = false := by rw [hbit]; simp [hb]
        simp only [hlv, hrv, hbf, Bool.false_eq_true, ↓reduceIte] at hq hnv
        simp only [hb, ↓reduceIte]
        exact ⟨hq, by rwa [← hnv, ← hdiv]⟩
    · simp only [List.map_cons, climbProgTree]
      by_cases hb : (V idx.id).toNat % 2 = 1
      · have hbt : (V right.id).getLsbD 0 = true := by rw [hbit, hb]; rfl
        simp only [hlv, hrv, hbt, ↓reduceIte] at hnv
        simp only [hb, ↓reduceIte]
        rwa [← hnv, ← hdiv]
      · have hbf : (V right.id).getLsbD 0 = false := by rw [hbit]; simp [hb]
        simp only [hlv, hrv, hbf, Bool.false_eq_true, ↓reduceIte] at hnv
        simp only [hb, ↓reduceIte]
        rwa [← hnv, ← hdiv]

private theorem checkProgramLeafM_bwp {H : Comp} {Q : Asked} {mem : Heap} {sp : SpongeRel}
    {C : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} (hs : IsComp H Q sp)
    {leaf root : DW} {kind : Wire} {sibs : List DW}
    (hl : leaf.Lt n) (hr : root.Lt n) (hk : kind.id < n) (hsibs : ∀ s ∈ sibs, s.Lt n) :
    SemBWP mem sp C V g true n es (checkProgramLeafM leaf root kind sibs)
      (fun _ n' _ => n ≤ n' ∧
        ClimbIn H Q (leaf.v V) (V kind.id).toNat (sibs.map (DW.v V ·)) ∧
        climbProgTree H (leaf.v V) (V kind.id).toNat (sibs.map (DW.v V ·)) = root.v V) := by
  unfold checkProgramLeafM
  refine (checkProgramLeafRec_bwp hs sibs hl hk hsibs).step fun comp n₁ _ h1 ⟨_, hcompLt, hci, hcv⟩ => ?_
  refine (sameD_bwp hcompLt (dw_lt_mono hr h1)).weaken fun _ n₂ _ _ ⟨h2, heq⟩ => ?_
  exact ⟨by omega, hci, by rw [← hcv, heq rfl]⟩

private theorem txFoldRec_bwp {H : Comp} {Q : Asked} {mem : Heap} {sp : SpongeRel}
    {C : SRec → Prop} {V : Nat → Word} {g : W .mask} (hs : IsComp H Q sp)
    (nKeys : Wire) (account : DW) :
    ∀ (j : Nat) (ks : List DW) {txCur : DW} {hasSelf : W .mask} {n : Nat} {es : ESt},
      j + ks.length < 2 ^ 64 →
      nKeys.id < n → account.Lt n → txCur.Lt n → hasSelf.id < n → (∀ k ∈ ks, k.Lt n) →
      SemBWP mem sp C V g true n es (txFoldRec nKeys account j txCur hasSelf ks)
        (fun out n' _ => n ≤ n' ∧ out.1.Lt n' ∧ out.2.id < n' ∧
          let active := (ks.map (DW.v V ·)).take ((V nKeys.id).toNat - j)
          FoldIn H Q (txCur.v V) active ∧
          out.1.v V = active.foldl H (txCur.v V) ∧
          ((V out.2.id).getLsbD 0 = true ↔ (V hasSelf.id).getLsbD 0 = true ∨ account.v V ∈ active))
  | j, [], txCur, hasSelf, n, _, _, _, _, htx, hhs, _ =>
    .pure fun _ _ _ => ⟨Nat.le_refl n, htx, hhs, by simp [FoldIn]⟩
  | j, kd :: rest, txCur, hasSelf, n, _, hj, hnk, hacc, htx, hhs, hks => by
    unfold txFoldRec
    have hkd : kd.Lt n := hks kd List.mem_cons_self
    obtain ⟨_, _, _, _⟩ := hacc
    obtain ⟨_, _, _, _⟩ := htx
    obtain ⟨_, _, _, _⟩ := hkd
    refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 j))).step fun kj n₁ _ h1 ⟨_, hkj, _, hkjv⟩ => ?_
    refine (SemBWP.of_semWP (wp_ltW hkj (by omega))).step fun active n₂ _ h2 ⟨_, hact, hactv⟩ => ?_
    refine (hashD_bwp hs ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩).step
      fun stepped n₃ _ h3 ⟨_, hst, hhash⟩ => ?_
    obtain ⟨hstv, hq⟩ := hhash rfl
    refine (muxD_bwp (by omega) hst ⟨by omega, by omega, by omega, by omega⟩).step
      fun txNext n₄ _ h4 ⟨_, htxN, htxNv⟩ => ?_
    obtain ⟨_, _, _, _⟩ := htxN
    refine (eqD_bwp ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩).step
      fun eqAcc n₅ _ h5 ⟨_, heqA, heqAv⟩ => ?_
    refine (SemBWP.of_semWP (wp_andW (by omega) heqA)).step fun isSelf n₆ _ h6 ⟨_, hisS, _, hisSv⟩ => ?_
    refine (SemBWP.of_semWP (wp_orW (by omega) hisS)).step fun hasNext n₇ _ h7 ⟨_, hhasN, _, hhasNv⟩ => ?_
    have hrest_lt : ∀ d ∈ rest, d.Lt n₇ := fun d hd => by
      obtain ⟨_, _, _, _⟩ := hks d (List.mem_cons_of_mem _ hd)
      exact ⟨by omega, by omega, by omega, by omega⟩
    have hj' : j + 1 + rest.length < 2 ^ 64 := by simp at hj; omega
    refine (txFoldRec_bwp hs nKeys account (j + 1) rest hj' (by omega)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩ hhasN hrest_lt).weaken
      fun out n₈ _ _ ⟨h8, hout1, hout2, hfi, hfv, hmem⟩ => ?_
    have hjLt : j < 2 ^ 64 := by simp at hj; omega
    have hact_b : (V active.id).getLsbD 0 = decide (j < (V nKeys.id).toNat) := by
      rw [hactv.2, hkjv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hjLt]
      simp
    refine ⟨by omega, hout1, hout2, ?_⟩
    dsimp only at hfi hfv hmem ⊢
    by_cases hlt : j < (V nKeys.id).toNat
    · have hat : (V active.id).getLsbD 0 = true := by rw [hact_b, decide_eq_true hlt]
      have hsub : (V nKeys.id).toNat - j = ((V nKeys.id).toNat - (j + 1)) + 1 := by omega
      rw [List.map_cons, hsub, List.take_succ_cons]
      have htx_eq : txNext.v V = H (txCur.v V) (kd.v V) := by
        simp only [htxNv, hat, ↓reduceIte, hstv]
      have hhas_iff : (V hasNext.id).getLsbD 0 = true ↔
          (V hasSelf.id).getLsbD 0 = true ∨ account.v V = kd.v V := by
        rw [hhasNv, BitVec.getLsbD_or, Bool.or_eq_true, hisSv, BitVec.getLsbD_and,
          Bool.and_eq_true, hat, heqAv]
        simp only [true_and, decide_eq_true_eq]
        constructor
        · rintro (h | h); exact Or.inl h; exact Or.inr h.symm
        · rintro (h | h); exact Or.inl h; exact Or.inr h.symm
      refine ⟨⟨hq, by rwa [← htx_eq]⟩, ?_, ?_⟩
      · simp only [List.foldl_cons]; rwa [← htx_eq]
      · rw [hmem, hhas_iff, List.mem_cons]
        constructor
        · rintro ((h | h) | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · rintro (h | h | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
    · have haf : (V active.id).getLsbD 0 = false := by rw [hact_b, decide_eq_false hlt]
      have hsub0 : (V nKeys.id).toNat - j = 0 := by omega
      have hsub1 : (V nKeys.id).toNat - (j + 1) = 0 := by omega
      rw [hsub0, List.take_zero]
      rw [hsub1, List.take_zero] at hfi hfv hmem
      have htx_eq : txNext.v V = txCur.v V := by
        simp only [htxNv, haf, Bool.false_eq_true, ↓reduceIte]
      have hhas_iff : (V hasNext.id).getLsbD 0 = true ↔ (V hasSelf.id).getLsbD 0 = true := by
        rw [hhasNv, BitVec.getLsbD_or, Bool.or_eq_true, hisSv, BitVec.getLsbD_and, haf]
        simp
      refine ⟨trivial, ?_, ?_⟩
      · simpa [htx_eq] using hfv
      · rw [hmem, hhas_iff]

private theorem checkStreamWords_bwp {mem : Heap} {sp : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} (out : Wire) :
    ∀ (atWord : Nat) (ws : Words) {n : Nat} {es : ESt},
      out.id < n → (∀ w ∈ ws, w.id < n) →
      SemBWP mem sp C V g true n es (checkStreamWords out atWord ws)
        (fun _ n' _ => n ≤ n' ∧
          ∀ i, i < ws.length → V (ws.getD i out).id = heapStream mem (V out.id) (atWord + i))
  | _, [], n, _, _, _ => .pure fun _ _ _ => ⟨Nat.le_refl n, fun _ hi => by cases hi⟩
  | atWord, w :: rest, n, _, hout, hws => by
    unfold checkStreamWords
    have hw : w.id < n := hws w List.mem_cons_self
    refine (wordM_bwp hout atWord).step fun sw n₁ _ h1 ⟨_, hsw, hswv⟩ => ?_
    refine (SemBWP.of_semWP (wp_requireEqW (by omega) hsw)).step fun _ n₂ _ h2 ⟨_, heq⟩ => ?_
    have hrest_lt : ∀ x ∈ rest, x.id < n₂ := fun x hx =>
      Nat.lt_of_lt_of_le (hws x (List.mem_cons_of_mem _ hx)) (by omega)
    refine (checkStreamWords_bwp out (atWord + 1) rest (by omega) hrest_lt).weaken fun _ n₃ _ _ ⟨h3, hrec⟩ => ?_
    refine ⟨by omega, fun i hi => ?_⟩
    cases i with
    | zero => simpa [hswv] using heq.2
    | succ k =>
      have hk : k < rest.length := by simpa using hi
      have h := hrec k hk
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using h

private theorem receiveMoveEnvelopeM_bwp {mem : Heap} {sp : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    {base : Wire} {shape : DW} {pubWords binding : Words}
    (hb : base.id < n) (hs : shape.Lt n) (hp : ∀ w ∈ pubWords, w.id < n) (hbd : ∀ w ∈ binding, w.id < n) :
    SemBWP mem sp C V g true n es (receiveMoveEnvelopeM base shape pubWords binding)
      (fun _ n' _ => n ≤ n' ∧
        let outPtr := V base.id + (mem (V base.id + 4#64)).2
        (∃ f f', C ⟨0#64, 0#64, V base.id, f, (mem (V base.id + 4#64)).2, f', 0#64, []⟩) ∧
        dgS (heapStream mem outPtr) 0 = shape.v V ∧
        (∀ i, i < (pubWords ++ binding).length →
          V ((pubWords ++ binding).getD i base).id = heapStream mem outPtr (nameWords + i))) := by
  unfold receiveMoveEnvelopeM
  obtain ⟨_, _, _, _⟩ := hs
  refine (childM_bwp hb).step fun out n₁ _ h1 ⟨_, hout, _, _, hcall, houtEq⟩ => ?_
  refine (fourM_bwp hout 0 0).step fun got n₂ _ h2 ⟨_, hgot, hgotv⟩ => ?_
  refine (sameD_bwp ⟨by omega, by omega, by omega, by omega⟩ hgot).step fun _ n₃ _ h3 ⟨_, hsh⟩ => ?_
  have hall : ∀ w ∈ pubWords ++ binding, w.id < n₃ := fun w hw => by
    rcases List.mem_append.1 hw with hw | hw
    · exact Nat.lt_of_lt_of_le (hp w hw) (by omega)
    · exact Nat.lt_of_lt_of_le (hbd w hw) (by omega)
  refine (checkStreamWords_bwp out nameWords (pubWords ++ binding) (by omega) hall).weaken
    fun _ n₄ _ _ ⟨h4, hstream⟩ => ?_
  refine ⟨by omega, hcall, by rw [← houtEq, hsh rfl, hgotv], fun i hi => ?_⟩
  have h := hstream i hi
  have hget : ((pubWords ++ binding).getD i base) = ((pubWords ++ binding).getD i out) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rwa [hget, ← houtEq]

private theorem receiveMintGuestM_bwp {mem : Heap} {sp : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    {base : Wire} {shape : DW} {ioDigests : List Words} {binding : Words}
    (hb : base.id < n) (hs : shape.Lt n) :
    SemBWP mem sp C V g true n es (receiveMintGuestM base shape ioDigests binding)
      (fun _ n' _ => n ≤ n' ∧
        let outPtr := V base.id + (mem (V base.id + 4#64)).2
        (∃ f f', C ⟨0#64, 0#64, V base.id, f, (mem (V base.id + 4#64)).2, f', 0#64, []⟩) ∧
        dgS (heapStream mem outPtr) 0 = shape.v V) := by
  unfold receiveMintGuestM
  obtain ⟨_, _, _, _⟩ := hs
  refine (childM_bwp hb).step fun out n₁ _ h1 ⟨_, hout, _, _, hcall, houtEq⟩ => ?_
  refine (fourM_bwp hout 0 0).step fun got n₂ _ h2 ⟨_, hgot, hgotv⟩ => ?_
  refine (sameD_bwp ⟨by omega, by omega, by omega, by omega⟩ hgot).step fun _ n₃ _ h3 ⟨_, hsh⟩ => ?_
  refine (bwp_skip _).step fun _ n₄ _ h4 _ => ?_
  refine (bwp_skip _).step fun _ n₅ _ h5 _ => ?_
  refine (bwp_skip _).step fun _ n₆ _ h6 _ => ?_
  refine (bwp_skip _).weaken fun _ n₇ _ _ h7 => ?_
  exact ⟨by omega, hcall, by rw [← houtEq, hsh rfl, hgotv]⟩

private theorem spineWord_cons {mem : Heap} {p x t : Word} (hp : mem p = (x, t)) :
    spineWord mem p 0 = x ∧ ∀ i, spineWord mem p (i + 1) = spineWord mem t i := by
  refine ⟨by simp [spineWord, spinePtr, hp], fun i => ?_⟩
  have hptr : ∀ j, spinePtr mem p (j + 1) = spinePtr mem t j := by
    intro j
    induction j with
    | zero => simp [spinePtr, hp]
    | succ j ih =>
      show (mem (spinePtr mem p (j + 1))).2 = (mem (spinePtr mem t j)).2
      rw [ih]
  simp only [spineWord, hptr]

private theorem consRev_bwp {mem : Heap} {sp : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} :
    ∀ (xs : List Wire) (acc : List Word) {n : Nat} {es : ESt} {tail : Wire},
      tail.id < n → (∀ x ∈ xs, x.id < n) →
      (List.range acc.length).map (spineWord mem (V tail.id)) = acc →
      SemBWP mem sp C V g true n es
        (forIn xs tail fun x t => do
          let c ← consAllocW x t
          pure (ForInStep.yield c.fromConsPtr))
        (fun r m _ => n ≤ m ∧ r.id < m ∧
          (List.range (xs.length + acc.length)).map (spineWord mem (V r.id)) =
            (xs.reverse.map fun x => V x.id) ++ acc)
  | [], acc, n, _, tail, ht, _, hacc => by
    simp only [List.forIn_nil, List.length_nil, Nat.zero_add, List.reverse_nil, List.map_nil, List.nil_append]
    exact .pure fun _ _ _ => ⟨Nat.le_refl n, ht, hacc⟩
  | x :: xs, acc, n, _, tail, ht, hxs, hacc => by
    simp only [List.forIn_cons, bind_assoc, pure_bind]
    refine SemBWP.step (bwp_consAllocW (hxs x List.mem_cons_self) ht) ?_
    intro c n₁ _ _ ⟨l₁, hc, hvc, _⟩
    have hv1 : mem (V c.fromConsPtr.id) = (V x.id, V tail.id) := hvc rfl
    obtain ⟨h0, hs⟩ := spineWord_cons hv1
    have hacc' : (List.range (V x.id :: acc).length).map (spineWord mem (V c.fromConsPtr.id)) = V x.id :: acc := by
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, h0]
      congr 1
      simpa only [Function.comp_def, hs] using hacc
    refine (consRev_bwp xs (V x.id :: acc) (tail := c.fromConsPtr) hc
      (fun y hy => Nat.lt_of_lt_of_le (hxs y (List.mem_cons_of_mem _ hy)) (Nat.le_of_lt l₁)) hacc').weaken ?_
    intro r m _ _ ⟨l₂, hr, hmap⟩
    refine ⟨by omega, hr, ?_⟩
    rw [List.length_cons, List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
      List.singleton_append]
    rw [show xs.length + 1 + acc.length = xs.length + (V x.id :: acc).length by simp; omega]
    exact hmap

private theorem resultM_bwp {mem : Heap} {sp : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    {post tx key inst : DW} {nonce slot zero : Wire}
    (hp : post.Lt n) (htx : tx.Lt n) (hk : key.Lt n) (hi : inst.Lt n)
    (hn : nonce.id < n) (hs : slot.id < n) (hz : zero.id < n) (hz0 : V zero.id = 0#64) :
    SemBWP mem sp C V g true n es (resultM post tx key inst nonce slot zero)
      (fun r m _ => n ≤ m ∧ r.id < m ∧
        recAt mem (mem (V r.id)).1 = post.v V ∧
        (List.range 17).map (spineWord mem (mem (V r.id)).2) =
          [0#64, 0#64, 0#64] ++ (tx.v V).words ++ [V nonce.id, V slot.id] ++ (key.v V).words ++ (inst.v V).words) := by
  unfold resultM
  refine SemBWP.step (allocD_bwp hp) ?_
  intro root n₁ _ _ ⟨l₁, hroot, hval⟩
  let xs : List Wire := [zero, zero, zero] ++ tx.wires ++ [nonce, slot] ++ key.wires ++ inst.wires
  have hxs_lt : ∀ x ∈ xs.reverse, x.id < n₁ := by
    intro x hx
    rw [List.mem_reverse] at hx
    simp only [xs, DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨_, _, _, _⟩ := htx
    obtain ⟨_, _, _, _⟩ := hk
    obtain ⟨_, _, _, _⟩ := hi
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  refine SemBWP.step (consRev_bwp xs.reverse [] (tail := zero) (Nat.lt_of_lt_of_le hz l₁) hxs_lt rfl) ?_
  intro tail n₂ _ _ ⟨l₂, htail, hmap⟩
  have hroot' : root.fromHashPtr.id < n₂ := Nat.lt_of_lt_of_le hroot l₂
  refine SemBWP.step (bwp_consAllocW hroot' htail) ?_
  intro r m _ _ ⟨l₃, hr, hvr, _⟩
  have hpair : mem (V r.fromConsPtr.id) = (V root.fromHashPtr.id, V tail.id) := hvr rfl
  refine .pure fun _ _ _ => ⟨by omega, hr, ?_, ?_⟩
  · rw [hpair]; exact hval rfl
  · rw [hpair]
    have hlen : xs.reverse.length + ([] : List Word).length = 17 := by simp [xs, DW.wires]
    rw [hlen, List.reverse_reverse, List.append_nil] at hmap
    rw [hmap]
    simp only [xs, DW.wires, Dg.words, DW.v, List.cons_append, List.nil_append, List.map_cons, List.map_nil, hz0]

/-- **Whole-book semantic postcondition of `boundBook mint`** (child output stream pinned to exact
`childBase + (mem (childBase + 4#64)).2`; C1/Mint enforces `shown ≠ 0` and single-account `tx`). -/
def CustomCollectionRun (H : Comp) (Q : Asked) (CallOk : SRec → Prop) (mem : Heap)
    (mint : Bool) (pre config : Dg) (ret : Word) : Prop :=
  ∃ (tx account inst colShort progsRoot moveShape preState post : Dg)
    (nonce slot childBase progCount kind : Word),
    pre = preState ∧
    0 < progCount.toNat ∧ progCount.toNat ≤ maxPrograms ∧ kind.toNat < progCount.toNat ∧
    config = chain H [colShort, progsRoot, moveShape, ⟨progCount, 0#64, 0#64, 0#64⟩] ∧
    ChainIn H Q Dg.zero [colShort, progsRoot, moveShape, ⟨progCount, 0#64, 0#64, 0#64⟩] ∧
    recAt mem (mem ret).1 = post ∧
    (List.range 17).map (spineWord mem (mem ret).2) =
      [0#64, 0#64, 0#64] ++ tx.words ++ [nonce, slot] ++ account.words ++ inst.words ∧
    (if mint then
      ∃ (selShape mintSalt mintDue : Dg) (sibs : List Dg) (shownW : Word),
        shownW ≠ 0#64 ∧
        selShape ≠ Dg.zero ∧
        sibs.length = programTreeDepth ∧
        ClimbIn H Q selShape kind.toNat sibs ∧
        climbProgTree H selShape kind.toNat sibs = progsRoot ∧
        TxIn H Q Dg.zero mintSalt mintDue [account] ∧
        tx = txOfSpec H Dg.zero mintSalt mintDue [account] ∧
        (∃ f f', CallOk ⟨0#64, 0#64, childBase, f, (mem (childBase + 4#64)).2, f', 0#64, []⟩) ∧
        dgS (heapStream mem (childBase + (mem (childBase + 4#64)).2)) 0 = selShape
    else
      ∃ (swapSalt txDue rcptHash : Dg) (ks : List Dg) (pubWordsW bindingW : List Word),
        moveShape ≠ Dg.zero ∧
        1 ≤ ks.length ∧ ks.length ≤ 8 ∧
        account ∈ ks ∧
        TxIn H Q Dg.zero swapSalt txDue ks ∧
        tx = txOfSpec H Dg.zero swapSalt txDue ks ∧
        (∃ f f', CallOk ⟨0#64, 0#64, childBase, f, (mem (childBase + 4#64)).2, f', 0#64, []⟩) ∧
        dgS (heapStream mem (childBase + (mem (childBase + 4#64)).2)) 0 = moveShape ∧
        pubWordsW.length = 39 ∧
        bindingW.length = 7 ∧
        (∀ i, i < 46 →
          (pubWordsW ++ bindingW).getD i 0#64 =
            heapStream mem (childBase + (mem (childBase + 4#64)).2) (nameWords + i)) ∧
        pubWordsW.drop 35 = rcptHash.words)

set_option maxHeartbeats 800000 in
theorem boundEntry_bwp {H : Comp} {Q : Asked} {mem : Heap} {sp : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} (hs : IsComp H Q sp) (mint : Bool)
    (hn : 10 ≤ n) :
    SemBWP mem sp C V g true n es (boundEntry mint)
      (fun r _ _ => CustomCollectionRun H Q C mem mint ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
  unfold boundEntry
  refine (SemBWP.of_semWP (wp_constW 0#64)).step fun z n₁ _ h1 ⟨_, hz, _, hzv⟩ => ?_
  refine (cellsM_bwp 28 hz).step fun hdrL n₂ _ h2 ⟨_, _, hhdrL⟩ => ?_
  have hh_lt : ∀ (i : Nat), (hdrL.toArray[i]?.getD z).id < n₂ := fun i => by
    cases hget : hdrL.toArray[i]? with
    | none => simp [Option.getD]; omega
    | some w =>
      simp [Option.getD]
      have hmem : w ∈ hdrL := List.mem_toArray.mp (Array.mem_of_getElem? hget)
      exact hhdrL w hmem
  have hblk_lt : ∀ (i : Nat), (⟨hdrL.toArray[4 * i]?.getD z, hdrL.toArray[4 * i + 1]?.getD z,
      hdrL.toArray[4 * i + 2]?.getD z, hdrL.toArray[4 * i + 3]?.getD z⟩ : DW).Lt n₂ :=
    fun i => ⟨hh_lt _, hh_lt _, hh_lt _, hh_lt _⟩
  refine (digests_lt_bwp 56 1).step fun collection n₃ _ h3 ⟨_, _, hcol⟩ => ?_
  refine (short_lt_bwp hcol).step fun colShort n₄ _ h4 ⟨_, hcolS⟩ => ?_
  refine (SemBWP.of_semWP (wp_constW (BitVec.ofNat 64 maxPrograms))).step fun cMax n₅ _ h5 ⟨_, hcMax, _, hcMaxv⟩ => ?_
  refine (SemBWP.of_semWP (wp_ltW (by omega) (by dsimp only; have := hh_lt 11; omega))).step fun cPos n₆ _ h6 ⟨_, hcPos, hcPosv⟩ => ?_
  refine (SemBWP.of_semWP (wp_requireW hcPos)).step fun _ n₇ _ h7 ⟨_, hcPosT⟩ => ?_
  refine (SemBWP.of_semWP (wp_leW (by dsimp only; have := hh_lt 11; omega) (by omega))).step fun cLe n₈ _ h8 ⟨_, hcLe, hcLev⟩ => ?_
  refine (SemBWP.of_semWP (wp_requireW hcLe)).step fun _ n₉ _ h9 ⟨_, hcLeT⟩ => ?_
  have hpcPos : 0 < (V (hdrL.toArray[11]?.getD z).id).toNat := by
    have h := hcPosT.2 rfl
    rw [hcPosv.2, hzv] at h; simpa using h
  have hpcLe : (V (hdrL.toArray[11]?.getD z).id).toNat ≤ maxPrograms := by
    have h := hcLeT.2 rfl
    rw [hcLev.2, hcMaxv] at h; simpa [maxPrograms] using h
  have hzeroD_lt : (⟨z, z, z, z⟩ : DW).Lt n₉ := dw_lt_of (by omega) (by omega) (by omega) (by omega)
  have hterms_in : ∀ d ∈ [colShort,
      ⟨hdrL.toArray[16]?.getD z, hdrL.toArray[17]?.getD z, hdrL.toArray[18]?.getD z, hdrL.toArray[19]?.getD z⟩,
      ⟨hdrL.toArray[20]?.getD z, hdrL.toArray[21]?.getD z, hdrL.toArray[22]?.getD z, hdrL.toArray[23]?.getD z⟩,
      ⟨hdrL.toArray[11]?.getD z, z, z, z⟩], d.Lt n₉ := by
    intro d hd
    have h11 := hh_lt 11
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact dw_lt_mono hcolS (by omega)
    · exact dw_lt_mono (hblk_lt 4) (by omega)
    · exact dw_lt_mono (hblk_lt 5) (by omega)
    · exact dw_lt_of (by omega) (by omega) (by omega) (by omega)
  refine (chainM_bwp hs _ hzeroD_lt hterms_in).step fun terms n₁₀ _ h10 ⟨_, htermsLt, hchain⟩ => ?_
  obtain ⟨htermsV, hchainIn⟩ := hchain rfl
  have hdw6 : (dwAt 6).Lt n₁₀ := dwAt_lt 6 n₁₀ (by omega)
  refine (sameD_bwp htermsLt hdw6).step fun _ n₁₁ _ h11 ⟨_, hcfgEq⟩ => ?_
  have hcfgEq := hcfgEq rfl
  refine (digests_lt_bwp 63 1).step fun processes n₁₂ _ h12 ⟨_, _, _⟩ => ?_
  refine (digests_lt_bwp 70 1).step fun pieces n₁₃ _ h13 ⟨_, _, _⟩ => ?_
  refine (word_lt_bwp 77).step fun count n₁₄ _ h14 ⟨_, _⟩ => ?_
  refine (bwp_skip _).step fun _ n₁₅ _ h15 _ => ?_
  refine (bwp_skip _).step fun _ n₁₆ _ h16 _ => ?_
  refine (bwp_skip _).step fun _ n₁₇ _ h17 _ => ?_
  refine (stateCommit_lt_bwp processes pieces count).step fun preCommit n₁₈ _ h18 ⟨_, hpreLt⟩ => ?_
  have hdw2 : (dwAt 2).Lt n₁₈ := dwAt_lt 2 n₁₈ (by omega)
  refine (sameD_bwp hdw2 hpreLt).step fun _ n₁₉ _ h19 ⟨_, hpreEq⟩ => ?_
  have hpreEq := hpreEq rfl
  refine (word_lt_bwp 78).step fun kind n₂₀ _ h20 ⟨_, hkind⟩ => ?_
  refine (word_lt_bwp 79).step fun shown n₂₁ _ h21 ⟨_, hshown⟩ => ?_
  refine (SemBWP.of_semWP (wp_ltW (by omega) (by dsimp only; have := hh_lt 11; omega))).step fun kOk n₂₂ _ h22 ⟨_, hkOk, hkOkv⟩ => ?_
  refine (SemBWP.of_semWP (wp_requireW hkOk)).step fun _ n₂₃ _ h23 ⟨_, hkOkT⟩ => ?_
  have hkindLt : (V kind.id).toNat < (V (hdrL.toArray[11]?.getD z).id).toNat := by
    have h := hkOkT.2 rfl
    rw [hkOkv.2] at h; simpa using h
  refine (bwp_skip _).step fun _ n₂₄ _ h24 _ => ?_
  refine (bwp_skip _).step fun _ n₂₅ _ h25 _ => ?_
  refine (bwp_skip _).step fun _ n₂₆ _ h26 _ => ?_
  refine (digests_lt_bwp 80 1).step fun f0 n₂₇ _ h27 ⟨_, _, _⟩ => ?_
  refine (digests_lt_bwp 87 1).step fun f1 n₂₈ _ h28 ⟨_, hf1Len, hf1⟩ => ?_
  refine (digests_lt_bwp 94 1).step fun f2 n₂₉ _ h29 ⟨_, _, _⟩ => ?_
  refine (digests_lt_bwp 101 1).step fun f3 n₃₀ _ h30 ⟨_, hf3Len, hf3⟩ => ?_
  refine (digests_lt_bwp 108 1).step fun holder n₃₁ _ h31 ⟨_, hholdLen, hhold⟩ => ?_
  refine (readWords_lt_bwp 115 198).step fun kemWs n₃₂ _ h32 ⟨_, _, _⟩ => ?_
  refine (readWords_lt_bwp 313 9).step fun bodyWs n₃₃ _ h33 ⟨_, _, _⟩ => ?_
  refine (framed_lt_bwp _ _).step fun envelope n₃₄ _ h34 ⟨_, henvLen, henv⟩ => ?_
  refine (digests_lt_bwp 322 (if mint then 0 else 20)).step fun path n₃₅ _ h35 ⟨_, _, _⟩ => ?_
  have hzeroDg : (⟨z, z, z, z⟩ : DW).v V = Dg.zero := Dg.ext hzv hzv hzv hzv
  have hcfg : (dwAt 6).v V = chain H [colShort.v V,
      (⟨hdrL.toArray[16]?.getD z, hdrL.toArray[17]?.getD z, hdrL.toArray[18]?.getD z, hdrL.toArray[19]?.getD z⟩ : DW).v V,
      (⟨hdrL.toArray[20]?.getD z, hdrL.toArray[21]?.getD z, hdrL.toArray[22]?.getD z, hdrL.toArray[23]?.getD z⟩ : DW).v V,
      ⟨V (hdrL.toArray[11]?.getD z).id, 0#64, 0#64, 0#64⟩] := by
    rw [← hcfgEq, htermsV, hzeroDg]; simp [DW.v, hzv, chain]
  have hchainIn' : ChainIn H Q Dg.zero [colShort.v V,
      (⟨hdrL.toArray[16]?.getD z, hdrL.toArray[17]?.getD z, hdrL.toArray[18]?.getD z, hdrL.toArray[19]?.getD z⟩ : DW).v V,
      (⟨hdrL.toArray[20]?.getD z, hdrL.toArray[21]?.getD z, hdrL.toArray[22]?.getD z, hdrL.toArray[23]?.getD z⟩ : DW).v V,
      ⟨V (hdrL.toArray[11]?.getD z).id, 0#64, 0#64, 0#64⟩] := by
    rw [hzeroDg] at hchainIn; simpa [DW.v, hzv] using hchainIn
  cases mint with
  | true =>
    simp only [↓reduceIte]
    refine (SemBWP.of_semWP (wp_neZeroW (by omega))).step fun shownOk n₃₅a _ h35a ⟨_, hshOk, hshOkv⟩ => ?_
    refine (SemBWP.of_semWP (wp_requireW hshOk)).step fun _ n₃₅b _ h35b ⟨_, hshOkT⟩ => ?_
    have hshownNe0 : V shown.id ≠ 0#64 := by
      have h := hshOkT.2 rfl
      rw [hshOkv.2] at h; simpa using h
    have hsel_lt : (⟨hdrL.toArray[24]?.getD z, hdrL.toArray[25]?.getD z, hdrL.toArray[26]?.getD z, hdrL.toArray[27]?.getD z⟩ : DW).Lt n₃₅b :=
      dw_lt_mono (hblk_lt 6) (by omega)
    refine (eqD_bwp hsel_lt (dw_lt_of (by omega) (by omega) (by omega) (by omega))).step fun selEq0 n₃₆ _ h36 ⟨_, hse, hsev⟩ => ?_
    refine (SemBWP.of_semWP (wp_notW hse)).step fun selNe0 n₃₇ _ h37 ⟨_, hsn, _, hsnv⟩ => ?_
    refine (SemBWP.of_semWP (wp_requireW hsn)).step fun _ n₃₈ _ h38 ⟨_, hsnT⟩ => ?_
    have hselNe0 : (⟨hdrL.toArray[24]?.getD z, hdrL.toArray[25]?.getD z, hdrL.toArray[26]?.getD z, hdrL.toArray[27]?.getD z⟩ : DW).v V ≠ Dg.zero := by
      have h := hsnT.2 rfl
      rw [hsnv, BitVec.getLsbD_not, hsev, hzeroDg] at h; simpa using h
    have hsibs_lt : ∀ d ∈ (List.range programTreeDepth).map (fun j =>
        (⟨hdrL.toArray[4 * (7 + j)]?.getD z, hdrL.toArray[4 * (7 + j) + 1]?.getD z,
          hdrL.toArray[4 * (7 + j) + 2]?.getD z, hdrL.toArray[4 * (7 + j) + 3]?.getD z⟩ : DW)), d.Lt n₃₈ := by
      intro d hd; simp only [List.mem_map, List.mem_range] at hd
      obtain ⟨j, _, rfl⟩ := hd; exact dw_lt_mono (hblk_lt (7 + j)) (by omega)
    refine (checkProgramLeafM_bwp hs (dw_lt_mono hsel_lt (by omega)) (dw_lt_mono (hblk_lt 4) (by omega)) (by omega) hsibs_lt).step
      fun _ n₄₀ _ h40 ⟨_, hclimbIn, hclimbEq⟩ => ?_
    refine (readWords_lt_bwp 1101 4).step fun mintSaltWs n₄₀a _ h40a ⟨_, _, hmsw⟩ => ?_
    refine (short_lt_bwp hmsw).step fun mintSalt n₄₀b _ h40b ⟨_, hms⟩ => ?_
    refine (readWords_lt_bwp 1105 4).step fun mintDueWs n₄₀c _ h40c ⟨_, _, hmdw⟩ => ?_
    refine (short_lt_bwp hmdw).step fun mintDue n₄₀d _ h40d ⟨_, hmd⟩ => ?_
    refine (hashD_bwp hs (dw_lt_mono hms (by omega)) hmd).step fun mh1 n₄₀e _ h40e ⟨_, hmh1, hmhh1⟩ => ?_
    obtain ⟨hmh1V, hmq1⟩ := hmhh1 rfl
    refine (hashD_bwp hs (dw_lt_of (by omega) (by omega) (by omega) (by omega)) hmh1).step fun mh2 n₄₀f _ h40f ⟨_, hmh2, hmhh2⟩ => ?_
    obtain ⟨hmh2V, hmq2⟩ := hmhh2 rfl
    refine (hashD_bwp hs hmh2 (dw_lt_mono (hblk_lt 1) (by omega))).step fun mintTx n₄₀g _ h40g ⟨_, hmtx, hmh3⟩ => ?_
    obtain ⟨hmtxV, hmq3⟩ := hmh3 rfl
    refine (sameD_bwp (dw_lt_mono (hblk_lt 0) (by omega)) hmtx).step fun _ n₄₀h _ h40h ⟨_, hmtxEq⟩ => ?_
    have hmtxEq := hmtxEq rfl
    refine (mintTreesM_lt_bwp z count kind shown collection _ processes pieces f0 f1 f2 f3 holder envelope).step
      fun res n₄₁ _ h41 ⟨_, hpostLt⟩ => ?_
    refine (bwp_skip _).step fun _ n₄₂ _ h42 _ => ?_
    refine (receiveMintGuestM_bwp (by have := hh_lt 10; omega) (dw_lt_mono (hblk_lt 6) (by omega))).step
      fun _ n₄₃ _ h43 ⟨_, hcall, hshape⟩ => ?_
    refine (resultM_bwp (dw_lt_mono hpostLt (by omega)) (dw_lt_mono (hblk_lt 0) (by omega))
      (dw_lt_mono (hblk_lt 1) (by omega)) (dw_lt_mono (hblk_lt 3) (by omega))
      (by have := hh_lt 8; omega) (by have := hh_lt 9; omega) (by omega) hzv).weaken
      fun r _ _ _ ⟨_, _, hretPost, hretSpine⟩ => ?_
    have hmintTxIn : TxIn H Q Dg.zero (mintSalt.v V) (mintDue.v V)
        [(⟨hdrL.toArray[4]?.getD z, hdrL.toArray[5]?.getD z, hdrL.toArray[6]?.getD z, hdrL.toArray[7]?.getD z⟩ : DW).v V] := by
      refine ⟨hmq1, ?_, ?_, trivial⟩
      · simpa [hzeroDg, hmh1V] using hmq2
      · simpa [hmh2V, hzeroDg, hmh1V] using hmq3
    have hmintTxSpec : (⟨hdrL.toArray[0]?.getD z, hdrL.toArray[1]?.getD z, hdrL.toArray[2]?.getD z, hdrL.toArray[3]?.getD z⟩ : DW).v V =
        txOfSpec H Dg.zero (mintSalt.v V) (mintDue.v V)
          [(⟨hdrL.toArray[4]?.getD z, hdrL.toArray[5]?.getD z, hdrL.toArray[6]?.getD z, hdrL.toArray[7]?.getD z⟩ : DW).v V] := by
      unfold txOfSpec; simp only [List.foldl_cons, List.foldl_nil]
      rw [hmtxEq, hmtxV, hmh2V, hzeroDg, hmh1V]
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hpreEq, hpcPos, hpcLe, hkindLt, hcfg, hchainIn', hretPost, hretSpine,
      _, mintSalt.v V, mintDue.v V, _, V shown.id, hshownNe0, hselNe0, by simp [programTreeDepth], hclimbIn, hclimbEq,
      hmintTxIn, hmintTxSpec, hcall, hshape⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hmv_lt : (⟨hdrL.toArray[20]?.getD z, hdrL.toArray[21]?.getD z, hdrL.toArray[22]?.getD z, hdrL.toArray[23]?.getD z⟩ : DW).Lt n₃₅ :=
      dw_lt_mono (hblk_lt 5) (by omega)
    refine (eqD_bwp hmv_lt (dw_lt_of (by omega) (by omega) (by omega) (by omega))).step fun mvEq0 n₃₆ _ h36 ⟨_, hme, hmev⟩ => ?_
    refine (SemBWP.of_semWP (wp_notW hme)).step fun mvNe0 n₃₇ _ h37 ⟨_, hmn, _, hmnv⟩ => ?_
    refine (SemBWP.of_semWP (wp_requireW hmn)).step fun _ n₃₈ _ h38 ⟨_, hmnT⟩ => ?_
    have hmvNe0 : (⟨hdrL.toArray[20]?.getD z, hdrL.toArray[21]?.getD z, hdrL.toArray[22]?.getD z, hdrL.toArray[23]?.getD z⟩ : DW).v V ≠ Dg.zero := by
      have h := hmnT.2 rfl
      rw [hmnv, BitVec.getLsbD_not, hmev, hzeroDg] at h; simpa using h
    refine (word_lt_bwp 462).step fun number n₃₉ _ h39 ⟨_, _⟩ => ?_
    refine (digests_lt_bwp 463 1).step fun beforeHolder n₄₀ _ h40 ⟨_, hbhLen, hbh⟩ => ?_
    refine (word_lt_bwp 470).step fun moves n₄₁ _ h41 ⟨_, _⟩ => ?_
    refine (readWords_lt_bwp 471 4).step fun swapNonce n₄₂ _ h42 ⟨_, _, _⟩ => ?_
    refine (readWords_lt_bwp 475 4).step fun txDueWs n₄₃ _ h43 ⟨_, _, htdw⟩ => ?_
    refine (short_lt_bwp htdw).step fun txDue n₄₄ _ h44 ⟨_, htxDue⟩ => ?_
    refine (word_lt_bwp 479).step fun nKeys n₄₅ _ h45 ⟨_, hnKeys⟩ => ?_
    refine (SemBWP.of_semWP (wp_constW 8#64)).step fun c8 n₄₆ _ h46 ⟨_, hc8, _, hc8v⟩ => ?_
    refine (SemBWP.of_semWP (wp_ltW (by omega) (by omega))).step fun nkPos n₄₇ _ h47 ⟨_, hnkPos, hnkPosv⟩ => ?_
    refine (SemBWP.of_semWP (wp_requireW hnkPos)).step fun _ n₄₈ _ h48 ⟨_, hnkPosT⟩ => ?_
    refine (SemBWP.of_semWP (wp_leW (by omega) (by omega))).step fun nkLe n₄₉ _ h49 ⟨_, hnkLe, hnkLev⟩ => ?_
    refine (SemBWP.of_semWP (wp_requireW hnkLe)).step fun _ n₅₀ _ h50 ⟨_, hnkLeT⟩ => ?_
    have hnk1 : 1 ≤ (V nKeys.id).toNat := by
      have h := hnkPosT.2 rfl
      rw [hnkPosv.2, hzv] at h; have : 0 < (V nKeys.id).toNat := by simpa using h
      omega
    have hnk8 : (V nKeys.id).toNat ≤ 8 := by
      have h := hnkLeT.2 rfl
      rw [hnkLev.2, hc8v] at h; simpa using h
    refine (moveTreesM_lt_bwp count kind shown number moves collection _ _ processes pieces
      f0 f1 f2 f3 beforeHolder holder envelope path swapNonce _).step
      fun res n₅₁ _ h51 ⟨_, hss, hbindLen, hbind, hpostLt⟩ => ?_
    refine (readDgList_lt_bwp 480 8).step fun txKeys n₅₂ _ h52 ⟨_, htkLen, htkLt⟩ => ?_
    refine (hashD_bwp hs (dw_lt_mono hss (by omega)) (dw_lt_mono htxDue (by omega))).step
      fun hSaltDue n₅₃ _ h53 ⟨_, hsdLt, hhash1⟩ => ?_
    obtain ⟨hsdV, hq1⟩ := hhash1 rfl
    refine (hashD_bwp hs (dw_lt_of (by omega) (by omega) (by omega) (by omega)) hsdLt).step
      fun txInit n₅₄ _ h54 ⟨_, htiLt, hhash2⟩ => ?_
    obtain ⟨htiV, hq2⟩ := hhash2 rfl
    refine (SemBWP.of_semWP (wp_neZeroW (by omega))).step fun hasSelf0 n₅₅ _ h55 ⟨_, hhs0, hhs0v⟩ => ?_
    have htk55 : ∀ d ∈ txKeys, d.Lt n₅₅ := fun d hd => dw_lt_mono (htkLt d hd) (by omega)
    refine (txFoldRec_bwp hs nKeys _ 0 txKeys (by rw [htkLen]; decide) (by omega)
      (dw_lt_mono (hblk_lt 1) (by omega)) (dw_lt_mono htiLt (by omega)) hhs0 htk55).step
      fun txPair n₅₆ _ h56 ⟨_, htxCurLt, hhsLt, hfoldIn, hfoldV, hhasIff⟩ => ?_
    refine (SemBWP.of_semWP (wp_requireW hhsLt)).step fun _ n₅₇ _ h57 ⟨_, hhasT⟩ => ?_
    have hhasT := hhasT.2 rfl
    refine (sameD_bwp (dw_lt_mono (hblk_lt 0) (by omega)) (dw_lt_mono htxCurLt (by omega))).step
      fun _ n₅₈ _ h58 ⟨_, htxEq⟩ => ?_
    have htxEq := htxEq rfl
    refine (bwp_skip _).step fun _ n₅₉ _ h59 _ => ?_
    have hpub_lt : ∀ w ∈ beforeHolder ++ f3 ++ f1 ++ holder ++ envelope ++
        (⟨hdrL.toArray[52]?.getD z, hdrL.toArray[53]?.getD z, hdrL.toArray[54]?.getD z, hdrL.toArray[55]?.getD z⟩ : DW).wires, w.id < n₅₉ := by
      intro w hw
      have h13 := hblk_lt 13
      simp only [List.mem_append, DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with (((((hw | hw) | hw) | hw) | hw) | (rfl | rfl | rfl | rfl))
      · exact Nat.lt_of_lt_of_le (hbh w hw) (by omega)
      · exact Nat.lt_of_lt_of_le (hf3 w hw) (by omega)
      · exact Nat.lt_of_lt_of_le (hf1 w hw) (by omega)
      · exact Nat.lt_of_lt_of_le (hhold w hw) (by omega)
      · exact Nat.lt_of_lt_of_le (henv w hw) (by omega)
      · exact Nat.lt_of_lt_of_le h13.a (by omega)
      · exact Nat.lt_of_lt_of_le h13.b (by omega)
      · exact Nat.lt_of_lt_of_le h13.c (by omega)
      · exact Nat.lt_of_lt_of_le h13.d (by omega)
    have hbind_lt : ∀ w ∈ res.2.1, w.id < n₅₉ := fun w hw => Nat.lt_of_lt_of_le (hbind w hw) (by omega)
    refine (receiveMoveEnvelopeM_bwp (by have := hh_lt 10; omega)
      (dw_lt_mono (hblk_lt 5) (by omega)) hpub_lt hbind_lt).step
      fun _ n₆₀ _ h60 ⟨_, hcall, hshape, hstream⟩ => ?_
    refine (resultM_bwp (dw_lt_mono hpostLt (by omega)) (dw_lt_mono (hblk_lt 0) (by omega))
      (dw_lt_mono (hblk_lt 1) (by omega)) (dw_lt_mono (hblk_lt 3) (by omega))
      (by have := hh_lt 8; omega) (by have := hh_lt 9; omega) (by omega) hzv).weaken
      fun r _ _ _ ⟨_, _, hretPost, hretSpine⟩ => ?_
    have hhs0F : (V hasSelf0.id).getLsbD 0 ≠ true := by
      rw [hhs0v.2, hzv]; simp
    have hmemAcc : (⟨hdrL.toArray[4]?.getD z, hdrL.toArray[5]?.getD z, hdrL.toArray[6]?.getD z, hdrL.toArray[7]?.getD z⟩ : DW).v V ∈
        (txKeys.map (DW.v V ·)).take (V nKeys.id).toNat := by
      rcases (hhasIff.1 hhasT) with hF | hIn
      · exact absurd hF hhs0F
      · simpa using hIn
    have hksLen : ((txKeys.map (DW.v V ·)).take (V nKeys.id).toNat).length = (V nKeys.id).toNat := by
      simp [htkLen, Nat.min_eq_left hnk8]
    have htiEq : txInit.v V = H Dg.zero (H (res.1.v V) (txDue.v V)) := by
      rw [htiV, hzeroDg, hsdV]
    have htxIn : TxIn H Q Dg.zero (res.1.v V) (txDue.v V) ((txKeys.map (DW.v V ·)).take (V nKeys.id).toNat) := by
      refine ⟨hq1, ?_, ?_⟩
      · simpa [hzeroDg, hsdV] using hq2
      · simpa [htiEq] using hfoldIn
    have htxSpec : (⟨hdrL.toArray[0]?.getD z, hdrL.toArray[1]?.getD z, hdrL.toArray[2]?.getD z, hdrL.toArray[3]?.getD z⟩ : DW).v V =
        txOfSpec H Dg.zero (res.1.v V) (txDue.v V) ((txKeys.map (DW.v V ·)).take (V nKeys.id).toNat) := by
      unfold txOfSpec
      rw [htxEq, hfoldV, htiEq]; simp
    let rcptDW : DW := ⟨hdrL.toArray[52]?.getD z, hdrL.toArray[53]?.getD z, hdrL.toArray[54]?.getD z, hdrL.toArray[55]?.getD z⟩
    let pfxWs : Words := beforeHolder ++ f3 ++ f1 ++ holder ++ envelope
    let pubWs : Words := pfxWs ++ rcptDW.wires
    have hpfxLen : pfxWs.length = 35 := by
      simp [pfxWs, hbhLen, hf3Len, hf1Len, hholdLen, henvLen]
    have hpubLen : (pubWs.map (fun w => V w.id)).length = 39 := by
      simp [pubWs, hpfxLen, DW.wires]
    have hbindLen' : (res.2.1.map (fun w => V w.id)).length = 7 := by
      simp [hbindLen]
    have hstream' : ∀ i, i < 46 →
        (pubWs.map (fun w => V w.id) ++ res.2.1.map (fun w => V w.id)).getD i 0#64 =
          heapStream mem (V (hdrL.toArray[10]?.getD z).id + (mem (V (hdrL.toArray[10]?.getD z).id + 4#64)).2) (nameWords + i) := by
      intro i hi
      have hi' : i < (pubWs ++ res.2.1).length := by
        simp only [List.length_append, pubWs, DW.wires, hpfxLen, hbindLen]; omega
      rw [← List.map_append]
      have hget : ((pubWs ++ res.2.1).map (fun w => V w.id)).getD i 0#64 =
          V ((pubWs ++ res.2.1).getD i (hdrL.toArray[10]?.getD z)).id := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem hi']
        rfl
      rw [hget]
      exact hstream i hi'
    have hdropRcpt : (pubWs.map (fun w => V w.id)).drop 35 = (rcptDW.v V).words := by
      simp only [pubWs, List.map_append]
      rw [List.drop_append_of_le_length (by simp [hpfxLen])]
      simp [hpfxLen, DW.wires, DW.v, Dg.words]
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hpreEq, hpcPos, hpcLe, hkindLt, hcfg, hchainIn', hretPost, hretSpine,
      res.1.v V, txDue.v V, rcptDW.v V, (txKeys.map (DW.v V ·)).take (V nKeys.id).toNat,
      pubWs.map (fun w => V w.id), res.2.1.map (fun w => V w.id),
      hmvNe0, by omega, by omega, hmemAcc, htxIn, htxSpec, hcall, hshape, hpubLen, hbindLen', hstream', hdropRcpt⟩

/-- **Whole-book `BookSem` soundness for `boundBook mint`** (matching `SolanaSquaredDirectoryBookSound.book_run`):
any accepted execution of `boundBook mint` from region `9` with status `0` satisfies `CustomCollectionRun`,
with verified recursive child calls in `BookSem (boundBook mint) mem sponge`. -/
theorem boundBook_run {H : Comp} {Q : Asked} {sp : SpongeRel} (hs : IsComp H Q sp)
    (mint : Bool) (mem : Heap) (r : SRec)
    (hder : BookSem (boundBook mint) mem sp r)
    (hreg : r.region = 9#64) (hst : r.status = 0#64) :
    CustomCollectionRun H Q (fun c => BookSem (boundBook mint) mem sp c) mem mint
      (dgAt r.carry 0) (dgAt r.carry 4) r.ret := by
  cases hder with
  | mk _ calls hruns hcalls =>
    obtain ⟨src, hsrc, hid0, hclen, rs, hret, _, hstatus, hfilt, hlogOk⟩ := hruns
    have hreg9 : src.regionId = 9 := by
      have h := hid0.trans hreg
      have hlt : src.regionId < 11 := by
        have hids := (boundBook_region_ids mint).1
        have hmem : src.regionId ∈ List.range 11 := by
          rw [← hids]; exact List.mem_map.mpr ⟨src, hsrc, rfl⟩
        exact List.mem_range.mp hmem
      have hv := congrArg BitVec.toNat h
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : src.regionId < 2 ^ 64)] at hv
      exact hv
    have hsrcEq : src = SemM.regionC 9 "custom_collection_bound" 1 8 (boundEntry mint) :=
      boundBook_entrySrc mint hsrc hreg9
    rw [hsrcEq] at hclen hret hstatus hfilt hlogOk
    have hlog : ∀ qr ∈ (evalSrc (SemM.regionC 9 "custom_collection_bound" 1 8 (boundEntry mint))
        r.arg0 r.arg1 r.fuelIn r.carry rs).log,
        EnvLogOk mem sp (fun c => BookSem (boundBook mint) mem sp c) qr := by
      intro qr hqr
      exact ⟨hlogOk qr hqr, fun c hc => hcalls c (by rw [← hfilt]; exact List.mem_filterMap.mpr ⟨qr, hqr, hc⟩)⟩
    have res := meets_of_bwp (sponge := sp) (K := fun c => BookSem (boundBook mint) mem sp c)
      (mem := mem)
      (P := fun _ _ cs ret => CustomCollectionRun H Q (fun c => BookSem (boundBook mint) mem sp c)
        mem mint (dgAt cs 0) (dgAt cs 4) ret)
      9 "custom_collection_bound" 1 8 (boundEntry mint)
      (fun _ _ cs _ V es₁ _ _ hvc => by
        have hpre : (dwAt 2).v V = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
        have hcfg : (dwAt 6).v V = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
        exact (boundEntry_bwp hs mint (by decide)).weaken fun _ _ _ _ hrun => by rwa [hpre, hcfg] at hrun)
      r.arg0 r.arg1 r.fuelIn r.carry rs hclen (hstatus.trans hst) hlog
    rwa [hret] at res

#assert_std_axioms climbProgTree_unique_depth6 txOf_commits_swapSalt_any_len
  mint_tx_ne_multi_account_tx boundBook_region_ids boundEntry_bwp boundBook_run

end PanZk.Zkvm.SolanaSquared.CustomCollection
