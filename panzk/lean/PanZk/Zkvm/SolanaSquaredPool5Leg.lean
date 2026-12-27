-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredFold
import Dsig.Emit.TurboShake

/-!
# `Pool5Spend` (`ShieldedLeg`) Lane-18 `SemBook` (`StateAbi ⟨4, 17⟩`, `boundKey` head 23)

Verifies a `DRGPOOL5` hiding-slab spend child (`pool5/verifier.desc`) through `TransparentMachine`
(regions `0..8`) and advances the shielded pool account commitment across all four state components:

1. **Tree frontier (`frontier`)**: depth-12 4-ary `DRGPOOL5` note tree (`POOL5_QUAD_DEPTH = 12`),
   pushing the three output commitments `cm_out[0..3]` via exact `quad_node_hash` (`keccak_p12`
   over `"DRGPQN1"`) and computing the new root with exact `POOL5_QUAD_ZERO_HASHES`.
2. **Anchors (`anchors`)**: 256-slot rolling Merkle ring buffer (`ANCHORS = 256`) verifying that
   the spend's `pool_root` is a recorded anchor and inserting the post-spend frontier root.
3. **Nullifier ladder (`ladder`)**: horizon-routed epoch nullifier ladder (`L = 8` levels,
   depth-16 sorted-gap blocks, depth-44 closed-block map keyed injectively by `(run <<< 4) ||| level`)
   with three small recursive regions:
   - region `10` (`pool5_rollover`): advances `curEpoch → slot / epochSlots`, closing completed
     blocks into `closedRoot` and resetting open blocks to the genesis gap `(Dg.zero, Dg.max)`;
   - region `11` (`pool5_cover`): verifies an exact `Chain born epoch` tiling of `[born, epoch)`
     and checks depth-16 sorted-gap non-membership of both `nf0` and `nf1` in every closed block;
   - region `12` (`pool5_insert`): inserts each routed nullifier into all 9 open blocks `0..=8`.
4. **Waiting escrows (`escrows`)**: committed in the 4-component state frame and preserved across
   pure `Pool5Spend` legs.

Computes `scope(instance, account)` and `binding` (`renew_binding`, `exit_binding`, `pay_binding`)
with exact `digest50_framed` (`TurboSHAKE256` domain `0x1F`) matching `shielded_note.rs` and
`wallet.wasm` (`0 B` added to `wallet.wasm`), binds `tx_of` for `Renew` and `Exit`, and returns all
17 outputs checked by `ClosingBook` lane 18 (`boundProg`, `boundKey` head `23`).
-/

namespace PanZk.Zkvm.SolanaSquared.Pool5Leg

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold

set_option autoImplicit false

abbrev Wire := W .u64

/-! ## Constants & Domain Tags -/

def tagPool5Leg : Word := 0x53535150354c4547#64  -- "SSQP5LEG"
def tagFrontier : Word := 0x5353515035465231#64  -- "SSQP5FR1"
def tagAnchors  : Word := 0x5353515035414e31#64  -- "SSQP5AN1"
def tagLadder   : Word := 0x53535150354c4431#64  -- "SSQP5LD1"
def tagRnf      : Word := 0x5353515035524e31#64  -- "SSQP5RN1"

/-- `"DRGPQN1"` packed little-endian in bytes `0..7` (byte 7 = 0). -/
def poolNodeTagWord : Word := 0x00314e5150475244#64
/-- Domain byte `0x1F` XOR final padding `0x80` at byte 135 (byte 7 of word 16). -/
def poolNodePadWord : Word := 0x9f00000000000000#64

def pool5Depth : Nat := 12
def pool5Cap : Nat := 16777216        -- 4^12
def anchorDepth : Nat := 8            -- 2^8 = 256 = ANCHORS
def ladderLevels : Nat := 9           -- levels 0..=8 (LADDER_LEVELS = 8)
def gapDepth : Nat := 16              -- LADDER_DEPTH = 16
def closedDepth : Nat := 44           -- (run < 2^40) <<< 4 ||| (level < 16)
def openDepth : Nat := 4              -- 2^4 = 16 slots for 9 open blocks (0..8)
def epochCap : Nat := 1099511627776   -- 2^40
def amountLimit : Nat := 4611686018427387904 -- 2^62 = step::LIMIT

def entryId : Nat := 9
def rolloverId : Nat := 10
def coverId : Nat := 11
def insertId : Nat := 12

def dgMax : Dg := ⟨0xffffffffffffffff#64, 0xffffffffffffffff#64, 0xffffffffffffffff#64, 0xffffffffffffffff#64⟩

/-- `"DRGPQN1"` domain prefix bytes for `quad_node_hash` (`TurboSHAKE256`, domain `0x1F`). -/
private def poolNodeTagBytes : List UInt8 := "DRGPQN1".toUTF8.toList

private def bytesOfWord (w : Word) : List UInt8 :=
  (List.range 8).map fun i => UInt8.ofNat ((w.toNat >>> (8 * i)) % 256)

private def wordOfBytes (bs : List UInt8) (off : Nat) : Word :=
  BitVec.ofNat 64 <| (List.range 8).foldl (fun acc i => acc + (bs.getD (off + i) 0).toNat * 256 ^ i) 0

/-- Pure `Dg` quad-node hash matching `PanZk.Pool.PoolSpend.quadNode` and `dreggference_wire::pool_spend::quad_node_hash`. -/
def quadNodeDg (c0 c1 c2 c3 : Dg) : Dg :=
  let msg := poolNodeTagBytes ++ (c0.words ++ c1.words ++ c2.words ++ c3.words).flatMap bytesOfWord
  let out := Dsig.Emit.turboShake256List msg 0x1F 32
  ⟨wordOfBytes out 0, wordOfBytes out 8, wordOfBytes out 16, wordOfBytes out 24⟩

private def mulW (a b : Wire) : SemM (Wire × Wire) := do
  let lo ← emitW .u64 (.mul a.id b.id)
  pure (lo, ⟨lo.id + 1⟩)

private def permW (st : List Wire) : SemM (List Wire) := fun _ => do
  let a ← CertSP.emitOp (.hashAl (st.map W.id) 25) rfl
  return (List.range 25).map fun i => ⟨a + i⟩

private def xorL : List Wire → List Wire → SemM (List Wire)
  | x :: xs, y :: ys => do
    let z ← x ^w y
    let r ← xorL xs ys
    pure (z :: r)
  | _, ys => pure ys

/-- Empty 4-ary subtree root at level `l` (`POOL5_QUAD_ZERO_HASHES[l]`). -/
def pool5Zero : Nat → Dg
  | 0 => Dg.zero
  | l + 1 =>
    let z := pool5Zero l
    quadNodeDg z z z z

/-- Precomputed empty subtree roots for levels `0..12`. -/
def pool5Zeros : Array Dg := (List.range (pool5Depth + 1)).toArray.map pool5Zero

/-- Empty subtree root of a depth-`d` binary `H` tree (`treeRoot H d (fun _ => Dg.zero)`). -/
def zeroNode (H : Comp) : Nat → Dg
  | 0 => Dg.zero
  | d + 1 =>
    let z := zeroNode H d
    H z z

/-- Genesis root of a depth-`d` binary `H` tree whose slot 0 holds `leaf0` and all other slots are `Dg.zero`. -/
def gapGenesisAt (H : Comp) : Nat → Dg → Dg → Dg
  | 0, x, _ => x
  | d + 1, x, empty => gapGenesisAt H d (H x empty) (H empty empty)

def gapGenesisLeaf (H : Comp) : Dg := H Dg.zero dgMax

def gapGenesisRoot (H : Comp) : Dg := gapGenesisAt H gapDepth (gapGenesisLeaf H) Dg.zero

/-! ## Pure State & Ordering Primitives -/

/-- Strict 256-bit unsigned comparison `(a.d, a.c, a.b, a.a) < (b.d, b.c, b.b, b.a)` on `Dg`. -/
def dgLt (a b : Dg) : Bool :=
  if a.d != b.d then a.d < b.d
  else if a.c != b.c then a.c < b.c
  else if a.b != b.b then a.b < b.b
  else a.a < b.a

/-- Terms committed under `boundKey` head `23`. -/
structure PoolTerms where
  asset : Word
  epochSlots : Word
  bornEpoch : Word
  pool5Desc : Dg

def PoolTerms.commit (H : Comp) (t : PoolTerms) : Dg :=
  chain H [⟨tagPool5Leg, t.asset, t.epochSlots, t.bornEpoch⟩, t.pool5Desc]

/-- The four-component shielded pool account commitment. -/
structure PoolState where
  frontier : Dg
  anchors : Dg
  ladder : Dg
  escrows : Dg

def PoolState.commit (H : Comp) (s : PoolState) : Dg :=
  chain H [s.frontier, s.anchors, s.ladder, s.escrows]

/-! ## `SemM` Helpers: Framing, `quadNodeM`, Comparisons, and Merkle Climbs -/

private def k (n : Nat) : SemM Wire := constW (BitVec.ofNat 64 n)

def constDg (d : Dg) : SemM DW := do
  return ⟨← constW d.a, ← constW d.b, ← constW d.c, ← constW d.d⟩

private def readArr (base : Wire) (n : Nat) : SemM (Array Wire) := do
  let mut out := #[]
  for i in [0:(n + 1) / 2] do
    let p ← addKW base (BitVec.ofNat 64 i)
    let (a, b) ← consReadW p.toConsPtr
    out := (out.push a).push b
  return out.take n

private def readDgs (base : Wire) (n : Nat) : SemM (List DW) := do
  let mut out := #[]
  for i in [0:n] do
    let p ← addKW base (BitVec.ofNat 64 (2 * i))
    out := out.push (← readD p)
  return out.toList

private def eqDM' (a b : DW) : SemM (W .mask) := do
  let ab ← (← eqW a.a b.a) &&w (← eqW a.b b.b)
  let cd ← (← eqW a.c b.c) &&w (← eqW a.d b.d)
  ab &&w cd

private def neZeroD (a z : DW) : SemM Unit := do
  requireW (← ~w (← eqDM' a z))

/-- In-circuit `dgLt a b`: returns `1` iff `(a.d, a.c, a.b, a.a) < (b.d, b.c, b.b, b.a)`. -/
def ltDM (a b : DW) : SemM (W .mask) := do
  let l0 ← ltW a.a b.a
  let t1 ← ltW a.b b.b
  let e1 ← eqW a.b b.b
  let a1 ← andW e1 l0
  let l1 ← orW t1 a1
  let t2 ← ltW a.c b.c
  let e2 ← eqW a.c b.c
  let a2 ← andW e2 l1
  let l2 ← orW t2 a2
  let t3 ← ltW a.d b.d
  let e3 ← eqW a.d b.d
  let a3 ← andW e3 l2
  let l3 ← orW t3 a3
  return l3

/-- Exact `TurboSHAKE256` (`digest50_framed`, domain `0x1F`) truncated to 32 bytes (`DW`),
matching `shielded_note::hash32` and `wallet.wasm`. -/
private abbrev Part := Nat × List Wire

private def literalPart (s : String) : SemM Part := do
  let bytes := s.toUTF8.data
  let mut ws := #[]
  for i in [0:(bytes.size + 7) / 8] do
    let mut n := 0
    for j in [0:8] do
      n := n + (bytes[8 * i + j]?.getD 0).toNat * 256 ^ j
    ws := ws.push (← k n)
  return (bytes.size, ws.toList)

private def packParts (parts : List Part) : SemM Part := do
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

def hash32FramedM (label : String) (parts : List Part) : SemM DW := do
  let mut msg := #[]
  for p in (← literalPart label) :: parts do
    msg := (msg.push (8, [← k p.1])).push p
  let (len, packed) ← packParts (msg.toList ++ [(1, [← k 31])])
  let words := packed.toArray
  let z ← k 0
  let mut st := List.replicate 25 z
  for i in [0:(len + 135) / 136] do
    let mut block := #[]
    for j in [0:17] do
      let x := words[17 * i + j]?.getD z
      let w ← if j == 16 && (i + 1) * 136 ≥ len then xorW x (← constW 0x8000000000000000#64) else pure x
      block := block.push w
    st ← permW (← xorL block.toList st)
  return ⟨st.getD 0 z, st.getD 1 z, st.getD 2 z, st.getD 3 z⟩

/-- Exact `quad_node_hash([c0, c1, c2, c3])` in ONE `permW` call (`"DRGPQN1" || 128 B || 0x1F ^ 0x80`). -/
def quadNodeM (c0 c1 c2 c3 : DW) : SemM DW := do
  let z ← k 0
  let ws : Array Wire := #[c0.a, c0.b, c0.c, c0.d, c1.a, c1.b, c1.c, c1.d,
                           c2.a, c2.b, c2.c, c2.d, c3.a, c3.b, c3.c, c3.d]
  let mut blk : Array Wire := #[]
  let tag ← constW poolNodeTagWord
  let w0 ← xorW tag (← shlW (ws[0]?.getD z) 56)
  blk := blk.push w0
  for i in [1:16] do
    let prev ← shrW (ws[i - 1]?.getD z) 8
    let cur ← shlW (ws[i]?.getD z) 56
    blk := blk.push (← xorW prev cur)
  let pad ← constW poolNodePadWord
  let w16 ← xorW (← shrW (ws[15]?.getD z) 8) pad
  blk := blk.push w16
  let st ← permW (blk.toList ++ List.replicate 8 z)
  return ⟨st.getD 0 z, st.getD 1 z, st.getD 2 z, st.getD 3 z⟩

/-- Climb a binary `hashD` Merkle tree of depth `d` from `leaf` at index `idx` (LSB-first). -/
def climbM (leaf : DW) (idx : Wire) : List DW → SemM DW
  | [] => pure leaf
  | s :: rest => do
    let side ← bit0W idx
    let next ← hashD (← muxD side s leaf) (← muxD side leaf s)
    climbM next (← shrW idx 1) rest

/-- Simultaneously climb `oldLeaf` and `newLeaf` along the SAME siblings at index `idx`. -/
def climbPairM (oldLeaf newLeaf : DW) (idx : Wire) : List DW → SemM (DW × DW)
  | [] => pure (oldLeaf, newLeaf)
  | s :: rest => do
    let side ← bit0W idx
    let a ← hashD (← muxD side s oldLeaf) (← muxD side oldLeaf s)
    let b ← hashD (← muxD side s newLeaf) (← muxD side newLeaf s)
    climbPairM a b (← shrW idx 1) rest

/-- Routed nullifier `hashD ⟨tagRnf, level, run, 0⟩ nf`, verified strictly inside `(Dg.zero, dgMax)`. -/
def rnfM (nf : DW) (level run zero : Wire) : SemM DW := do
  let x ← hashD ⟨← constW tagRnf, level, run, zero⟩ nf
  let z : DW := ⟨zero, zero, zero, zero⟩
  let mx ← constDg dgMax
  requireW (← ltDM z x)
  requireW (← ltDM x mx)
  return x

/-- Shift `w >>> l` for `l < 9` using constant shifts. -/
def shrLevelM (w l : Wire) : SemM Wire := do
  let mut acc := w
  for i in [1:ladderLevels] do
    let hit ← eqW l (← k i)
    let shifted ← shrW w (UInt8.ofNat i)
    acc ← muxW hit shifted acc
  return acc

/-- Shift `w <<< l` for `l < 9` using constant shifts. -/
def shlLevelM (w l : Wire) : SemM Wire := do
  let mut acc := w
  for i in [1:ladderLevels] do
    let hit ← eqW l (← k i)
    let shifted ← shlW w (UInt8.ofNat i)
    acc ← muxW hit shifted acc
  return acc

/-- Mask `(1 <<< l) - 1` for `l < 9`. -/
def maskLevelM (l : Wire) : SemM Wire := do
  let mut acc ← k 0
  for i in [1:ladderLevels] do
    let hit ← eqW l (← k i)
    acc ← muxW hit (← k ((1 <<< i) - 1)) acc
  return acc

/-- Genesis root of a depth-16 sorted-gap tree computed directly via `hashD` inside `SemM`
(matching `treeRoot H 16 (set (fun _ => Dg.zero) 0 (H Dg.zero dgMax))`). -/
def gapGenesisRootM (z : DW) : SemM DW := do
  let mx ← constDg dgMax
  let mut cur ← hashD z mx
  let mut empty := z
  for _ in [0:gapDepth] do
    cur ← hashD cur empty
    empty ← hashD empty empty
  return cur

/-! ## Frontier Push & Root (Depth-12 4-ary `DRGPOOL5` Tree) -/

/-- Commit to `(next, left[12][3])` via `chainM`. -/
def frontierCommitM (next : Wire) (left : Array (Array DW)) (z : DW) : SemM DW := do
  let mut blocks : List DW := [⟨← constW tagFrontier, next, z.a, z.a⟩]
  for l in [0:pool5Depth] do
    let row := left[l]?.getD #[]
    for d in [0:3] do
      blocks := blocks ++ [row[d]?.getD z]
  chainM z blocks

/-- Enforce canonical zeros in `left[l][d]` for `d ≥ (next >>> (2*l)) & 3`. -/
def checkCanonicalFrontierM (next : Wire) (left : Array (Array DW)) (z : DW) : SemM Unit := do
  let mut cur := next
  let three ← k 3
  for l in [0:pool5Depth] do
    let digit ← andW cur three
    let row := left[l]?.getD #[]
    for d in [0:3] do
      let unused ← leW digit (← k d)
      let cell := row[d]?.getD z
      let eqZ ← eqDM' cell z
      requireW (← orW (← ~w unused) eqZ)
    cur ← shrW cur 2

/-- Push one non-zero note commitment `cm` into the depth-12 quad frontier. -/
def frontierPushM (next : Wire) (left : Array (Array DW)) (cm z : DW) : SemM (Wire × Array (Array DW)) := do
  neZeroD cm z
  let mut carry := cm
  let mut active ← neZeroW (← k 1)
  let mut curNext := next
  let mut out := left
  let three ← k 3
  for l in [0:pool5Depth] do
    let digit ← andW curNext three
    let row := out[l]?.getD #[z, z, z]
    let c0 := row[0]?.getD z
    let c1 := row[1]?.getD z
    let c2 := row[2]?.getD z
    let is0 ← andW active (← eqW digit (← k 0))
    let is1 ← andW active (← eqW digit (← k 1))
    let is2 ← andW active (← eqW digit (← k 2))
    let is3 ← andW active (← eqW digit three)
    let parent ← quadNodeM c0 c1 c2 carry
    let n0 ← muxD is3 z (← muxD is0 carry c0)
    let n1 ← muxD is3 z (← muxD is1 carry c1)
    let n2 ← muxD is3 z (← muxD is2 carry c2)
    out := out.set! l #[n0, n1, n2]
    carry ← muxD is3 parent carry
    active := is3
    curNext ← shrW curNext 2
  let next' ← addKW next 1#64
  return (next', out)

/-- Compute the current `DRGPOOL5` Merkle root from `(next, left[12][3])` using exact `pool5Zeros`. -/
def frontierRootM (next : Wire) (left : Array (Array DW)) (z : DW) : SemM DW := do
  let mut acc := z
  let mut cur := next
  let three ← k 3
  for l in [0:pool5Depth] do
    let digit ← andW cur three
    let row := left[l]?.getD #[z, z, z]
    let zl ← constDg (pool5Zeros[l]?.getD Dg.zero)
    let d0 ← eqW digit (← k 0)
    let d1 ← eqW digit (← k 1)
    let d2 ← eqW digit (← k 2)
    let c0 ← muxD d0 acc (row[0]?.getD z)
    let c1 ← muxD d0 zl (← muxD d1 acc (row[1]?.getD z))
    let c2 ← muxD (← orW d0 d1) zl (← muxD d2 acc (row[2]?.getD z))
    let c3 ← muxD (← eqW digit three) acc zl
    acc ← quadNodeM c0 c1 c2 c3
    cur ← shrW cur 2
  return acc

/-! ## Recursive Regions 10, 11, 12: Epoch Rollover, Cover Check, and Open-Block Insertion -/

/-- Pack two `DW`s into a freshly allocated heap cons cell pointing to two hash pointers. -/
private def packTwoDgs (a b : DW) : SemM Wire := do
  let pa ← allocD a
  let pb ← allocD b
  let c ← consAllocW pa.fromHashPtr pb.fromHashPtr
  return c.fromConsPtr

/-- Region `10`: Advance nullifier ladder epochs `c → targetEpoch`, closing completed blocks into
`closedRoot` (depth-44 map at `(run <<< 4) ||| l`) and resetting `open[l]` in `openRoot` (depth-4 tree).
Carry (12 words): `[c, target, l, ptr, openRoot(4), closedRoot(4)]`. -/
def rolloverProg : SemM Wire := do
  let zero ← k 0
  let z : DW := ⟨zero, zero, zero, zero⟩
  let c := (dwAt 2).a
  let target := (dwAt 2).b
  let l := (dwAt 2).c
  let ptr := (dwAt 2).d
  let openRoot := dwAt 6
  let closedRoot := dwAt 10
  let done ← eqW c target
  ifW done
    (packTwoDgs openRoot closedRoot)
    (do
      requireLtW c target
      let c1 ← addKW c 1#64
      let inRange ← ltW l (← k ladderLevels)
      let mask ← maskLevelM l
      let divides ← eqW (← andW c1 mask) zero
      let doClose ← andW inRange divides
      ifW doClose
        (do
          -- Record at even `ptr` (100 cells total, every `readD` address even):
          -- cell 0 = `(next, pad)`, cells 2..3 = `root` (DW),
          -- cells 4..11 = `openPath[4]` (4 DWs), cells 12..99 = `closedPath[44]` (44 DWs).
          let head ← consReadW ptr.toConsPtr
          let next := head.1
          let root ← readD (← addKW ptr 2#64)
          neZeroD root z
          let openPath ← readDgs (← addKW ptr 4#64) openDepth
          let closedPath ← readDgs (← addKW ptr 12#64) closedDepth
          let run ← shrLevelM c l
          let nextRun ← shrLevelM c1 l
          let oldLeaf ← hashD ⟨l, run, next, zero⟩ root
          let genRoot ← gapGenesisRootM z
          let newLeaf ← hashD ⟨l, nextRun, ← k 1, zero⟩ genRoot
          let (oPre, oPost) ← climbPairM oldLeaf newLeaf l openPath
          sameD oPre openRoot
          let key ← orW (← shlW run 4) l
          let (cPre, cPost) ← climbPairM z root key closedPath
          sameD cPre closedRoot
          let l' ← addKW l 1#64
          let ptr' ← addKW ptr 100#64
          callW (← k rolloverId) zero zero
            ([c, target, l', ptr'] ++ oPost.wires ++ cPost.wires))
        (do
          callW (← k rolloverId) zero zero
            ([c1, target, zero, ptr] ++ openRoot.wires ++ closedRoot.wires)))

/-- Region `11`: Verify an exact `Chain born epoch` cover of `[born, epoch)` and depth-16
sorted-gap non-membership of both `nf0` and `nf1` in every closed block of the cover.
Carry (16 words): `[pos, epoch, ptr, pad, closedRoot(4), nf0(4), nf1(4)]`. -/
def coverProg : SemM Wire := do
  let zero ← k 0
  let z : DW := ⟨zero, zero, zero, zero⟩
  let pos := (dwAt 2).a
  let epoch := (dwAt 2).b
  let ptr := (dwAt 2).c
  let closedRoot := dwAt 6
  let nf0 := dwAt 10
  let nf1 := dwAt 14
  let done ← eqW pos epoch
  ifW done
    (pure zero)
    (do
      requireLtW pos epoch
      -- Record at even `ptr` (168 cells total, every `readD` address even):
      -- cell 0: `(level, run)`
      -- cells 2..3: `blockRoot` (DW)
      -- cells 4..91: `closedPath[44]` (44 DWs)
      -- Opening 0: cell 92 = `(idx0, 0)`, 94..95 = `lo0`, 96..97 = `hi0`, 98..129 = `sibs0[16]`
      -- Opening 1: cell 130 = `(idx1, 0)`, 132..133 = `lo1`, 134..135 = `hi1`, 136..167 = `sibs1[16]`
      let lr ← consReadW ptr.toConsPtr
      let level := lr.1
      let run := lr.2
      requireLtW level (← k ladderLevels)
      requireLtW run (← k epochCap)
      let start ← shlLevelM run level
      requireEqW start pos
      let stop ← shlLevelM (← addKW run 1#64) level
      requireLeW stop epoch
      let blockRoot ← readD (← addKW ptr 2#64)
      neZeroD blockRoot z
      let closedPath ← readDgs (← addKW ptr 4#64) closedDepth
      let key ← orW (← shlW run 4) level
      let gotClosed ← climbM blockRoot key closedPath
      sameD gotClosed closedRoot
      -- Check non-membership of `nf0`
      let idx0 := (← consReadW (← addKW ptr 92#64).toConsPtr).1
      requireLtW idx0 (← k 65536)
      let lo0 ← readD (← addKW ptr 94#64)
      let hi0 ← readD (← addKW ptr 96#64)
      let sibs0 ← readDgs (← addKW ptr 98#64) gapDepth
      let r0 ← rnfM nf0 level run zero
      requireW (← ltDM lo0 r0)
      requireW (← ltDM r0 hi0)
      sameD (← climbM (← hashD lo0 hi0) idx0 sibs0) blockRoot
      -- Check non-membership of `nf1`
      let idx1 := (← consReadW (← addKW ptr 130#64).toConsPtr).1
      requireLtW idx1 (← k 65536)
      let lo1 ← readD (← addKW ptr 132#64)
      let hi1 ← readD (← addKW ptr 134#64)
      let sibs1 ← readDgs (← addKW ptr 136#64) gapDepth
      let r1 ← rnfM nf1 level run zero
      requireW (← ltDM lo1 r1)
      requireW (← ltDM r1 hi1)
      sameD (← climbM (← hashD lo1 hi1) idx1 sibs1) blockRoot
      let ptr' ← addKW ptr 168#64
      callW (← k coverId) zero zero
        ([stop, epoch, ptr', zero] ++ closedRoot.wires ++ nf0.wires ++ nf1.wires))

/-- Region `12`: Insert routed nullifiers of `nf` into all 9 open blocks `l = 0..8` at `epoch`.
Carry (12 words): `[l, epoch, ptr, pad, openRoot(4), nf(4)]`. Returns `allocD openRoot'`. -/
def insertProg : SemM Wire := do
  let zero ← k 0
  let z : DW := ⟨zero, zero, zero, zero⟩
  let l := (dwAt 2).a
  let epoch := (dwAt 2).b
  let ptr := (dwAt 2).c
  let openRoot := dwAt 6
  let nf := dwAt 10
  let done ← eqW l (← k ladderLevels)
  ifW done
    (do return (← allocD openRoot).fromHashPtr)
    (do
      requireLtW l (← k ladderLevels)
      -- Record at even `ptr` (80 cells total, every `readD` address even):
      -- cell 0: `(slot, next)`
      -- cells 2..3: `root` (DW)
      -- cells 4..5: `lo` (DW), cells 6..7: `hi` (DW)
      -- cells 8..39: `cutSibs[16]` (16 DWs)
      -- cells 40..71: `appSibs[16]` (16 DWs)
      -- cells 72..79: `openPath[4]` (4 DWs)
      let sn ← consReadW ptr.toConsPtr
      let slot := sn.1
      let next := sn.2
      requireLtW slot next
      requireLtW next (← k 65536)
      let root ← readD (← addKW ptr 2#64)
      let lo ← readD (← addKW ptr 4#64)
      let hi ← readD (← addKW ptr 6#64)
      let cutSibs ← readDgs (← addKW ptr 8#64) gapDepth
      let appSibs ← readDgs (← addKW ptr 40#64) gapDepth
      let openPath ← readDgs (← addKW ptr 72#64) openDepth
      let run ← shrLevelM epoch l
      let x ← rnfM nf l run zero
      requireW (← ltDM lo x)
      requireW (← ltDM x hi)
      let (r0, rMid) ← climbPairM (← hashD lo hi) (← hashD lo x) slot cutSibs
      sameD r0 root
      let (r1, rPost) ← climbPairM z (← hashD x hi) next appSibs
      sameD r1 rMid
      let oldOpenLeaf ← hashD ⟨l, run, next, zero⟩ root
      let newOpenLeaf ← hashD ⟨l, run, ← addKW next 1#64, zero⟩ rPost
      let (oPre, oPost) ← climbPairM oldOpenLeaf newOpenLeaf l openPath
      sameD oPre openRoot
      let l' ← addKW l 1#64
      let ptr' ← addKW ptr 80#64
      callW (← k insertId) zero zero
        ([l', epoch, ptr', zero] ++ oPost.wires ++ nf.wires))

/-! ## Region 9: `Pool5Spend` Entry (`StateAbi ⟨4, 17⟩`, `boundKey` head `23`) -/

/-- Fixed heap prefix of `Pool5Leg` (every `readD` address is even):
- cells `0..1`: `tx` (`DW`), cells `2..3`: `account` (`DW`), cells `4..5`: `inst` (`DW`)
- cell `6`: `(nonce, slot)`, cell `7`: `(opKind, payToken)`
- cell `8`: `(lamportsOrOut, fee)`, cell `9`: `(childBase, asset)`
- cells `10..11`: `recipient` (`DW`), cells `12..13`: `salt` (`DW`), cells `14..15`: `pool5Desc` (`DW`)
- cell `16`: `(epochSlots, bornEpoch)`, cell `17`: `(epoch, rem)`
- cell `18`: `(curEpoch, anchorHead)`, cell `19`: `(next, anchorIdx)`
- cells `20..21`: `anchorTree` (`DW`), cells `22..23`: `openRoot` (`DW`)
- cells `24..25`: `closedRoot` (`DW`), cells `26..27`: `escrows` (`DW`)
- cells `28..99`: `frontierLeft[12][3]` (36 `DW`s = 72 cells)
- cells `100..115`: `anchorReadPath[8]` (8 `DW`s = 16 cells)
- cells `116..117`: `oldAnchorSlot` (`DW`)
- cells `118..133`: `anchorWritePath[8]` (8 `DW`s = 16 cells)
- cell `134`: `(rolloverPtr, coverPtr)`
- cell `135`: `(insert0Ptr, insert1Ptr)` -/
def entryProg : SemM Wire := do
  let zero ← k 0
  let one ← k 1
  let two ← k 2
  let z : DW := ⟨zero, zero, zero, zero⟩
  let tx ← readD (← k 0)
  let account ← readD (← k 2)
  let inst ← readD (← k 4)
  let (nonce, slot) ← consReadW (← k 6).toConsPtr
  let (opKind, payToken) ← consReadW (← k 7).toConsPtr
  let (amt0, fee) ← consReadW (← k 8).toConsPtr
  let (childBase, asset) ← consReadW (← k 9).toConsPtr
  let recipient ← readD (← k 10)
  let salt ← readD (← k 12)
  let pool5Desc ← readD (← k 14)
  let (epochSlots, bornEpoch) ← consReadW (← k 16).toConsPtr
  let (epoch, rem) ← consReadW (← k 17).toConsPtr
  let (curEpoch, anchorHead) ← consReadW (← k 18).toConsPtr
  let (next, anchorIdx) ← consReadW (← k 19).toConsPtr
  let anchorTree ← readD (← k 20)
  let openRoot ← readD (← k 22)
  let closedRoot ← readD (← k 24)
  let escrows ← readD (← k 26)
  -- 1. Verify pinned `terms` (`dwAt 6`)
  requireLtW zero epochSlots
  requireLtW bornEpoch (← k epochCap)
  neZeroD pool5Desc z
  let terms ← chainM z [⟨← constW tagPool5Leg, asset, epochSlots, bornEpoch⟩, pool5Desc]
  sameD terms (dwAt 6)
  -- 2. Verify `slot = epoch * epochSlots + rem`, `rem < epochSlots`, `bornEpoch ≤ epoch`, `curEpoch ≤ epoch`
  requireLtW rem epochSlots
  requireLtW epoch (← k epochCap)
  requireLeW bornEpoch epoch
  requireLeW curEpoch epoch
  let (epLo, epHi) ← mulW epoch epochSlots
  requireEqW epHi zero
  let slotCalc ← epLo +w rem
  requireW (← ~w (← ltW slotCalc epLo))
  requireEqW slotCalc slot
  -- 3. Read depth-12 quad frontier & verify pre-state commitment (`dwAt 2`)
  let mut leftArr : Array (Array DW) := #[]
  for l in [0:pool5Depth] do
    let d0 ← readD (← k (28 + 6 * l))
    let d1 ← readD (← k (28 + 6 * l + 2))
    let d2 ← readD (← k (28 + 6 * l + 4))
    leftArr := leftArr.push #[d0, d1, d2]
  requireLeW (← addKW next 3#64) (← k pool5Cap)
  checkCanonicalFrontierM next leftArr z
  let preFrontier ← frontierCommitM next leftArr z
  let preAnchors ← hashD ⟨← constW tagAnchors, anchorHead, zero, zero⟩ anchorTree
  let preLadder ← chainM z [⟨← constW tagLadder, bornEpoch, curEpoch, zero⟩, openRoot, closedRoot]
  let preState ← chainM z [preFrontier, preAnchors, preLadder, escrows]
  sameD preState (dwAt 2)
  -- 4. Validate opKind ∈ {0=Renew, 1=Exit, 2=Pay}, transaction opening, gains, pub_asset, pub_out, scope, binding
  requireLtW opKind (← k 3)
  let isRenew ← eqW opKind zero
  let isExit ← eqW opKind one
  let isPay ← eqW opKind two
  requireLeW payToken one
  let isTokenPay ← andW isPay (← neZeroW payToken)
  whenW isTokenPay (requireLtW zero asset)
  let lim ← k amountLimit
  let outExit ← amt0 +w fee
  whenW isExit (do
    requireLtW amt0 lim
    requireLtW fee lim
    requireLtW zero outExit
    requireLtW outExit lim)
  whenW isPay (do
    requireLtW zero amt0
    requireLtW amt0 lim)
  whenW isRenew (do
    requireEqW amt0 zero
    requireEqW fee zero)
  let pubOut ← muxW isRenew zero (← muxW isExit outExit amt0)
  let pubAssetW0 ← muxW isTokenPay asset zero
  let pubAsset : DW := ⟨pubAssetW0, zero, zero, zero⟩
  -- Signed gains `(d0, d1)` for ClosingBook lane 18
  let negOut ← zero -w pubOut
  let d0 ← muxW isRenew zero (← muxW isTokenPay zero negOut)
  let d1 ← muxW isTokenPay negOut zero
  -- Recompute transaction digest for `Renew` (no exits, [account]) and `Exit` ([Crossing::value(recipient, amt0)], [account])
  let eight ← k 8
  let exitDue ← hashD recipient (← hashD z (← hashD ⟨eight, amt0, zero, zero⟩ z))
  let txDue ← muxD isExit exitDue z
  let expectedTx ← chainM z [← hashD salt txDue, account]
  whenW (← orW isRenew isExit) (sameD expectedTx tx)
  -- Exact `scope(inst, account)` & `binding` matching `shielded_note.rs` and `wallet.wasm`
  let scope ← hash32FramedM "solana-squared.shielded-scope/v1" [(32, inst.wires), (32, account.wires)]
  let bRenew ← hash32FramedM "solana-squared.shielded-renew/v1" [(32, scope.wires)]
  let bExit ← hash32FramedM "solana-squared.shielded-exit/v1"
    [(32, scope.wires), (32, recipient.wires), (8, [amt0]), (8, [fee])]
  let bPay ← hash32FramedM "solana-squared.shielded-pay/v1"
    [(32, scope.wires), (32, tx.wires), (8, [amt0])]
  let binding ← muxD isRenew bRenew (← muxD isExit bExit bPay)
  -- 5. Invoke `TransparentMachine` region `0` on `childBase` (`pool5/verifier.desc`)
  requireLtW zero childBase
  let out ← childM childBase
  sameD pool5Desc (← fourM (fun i => wordM out (0 + i)) 0)
  -- Read & bind all 37 public words + 4 context words of `Pool5Spend`
  let anchor ← fourM (fun i => wordM out (nameWords + i)) 0
  sameD scope (← fourM (fun i => wordM out (nameWords + i)) 4)
  let nf0 ← fourM (fun i => wordM out (nameWords + i)) 8
  let nf1 ← fourM (fun i => wordM out (nameWords + i)) 12
  let cm0 ← fourM (fun i => wordM out (nameWords + i)) 16
  let cm1 ← fourM (fun i => wordM out (nameWords + i)) 20
  let cm2 ← fourM (fun i => wordM out (nameWords + i)) 24
  sameD pubAsset (← fourM (fun i => wordM out (nameWords + i)) 28)
  requireEqW pubOut (← wordM out (nameWords + 32))
  sameD binding (← fourM (fun i => wordM out (nameWords + i)) 33)
  sameD binding (← fourM (fun i => wordM out (nameWords + i)) 37)
  -- Enforce distinct nonzero nullifiers
  neZeroD nf0 z
  neZeroD nf1 z
  requireW (← ~w (← eqDM' nf0 nf1))
  -- 6. Verify `anchor` ∈ `anchors` (depth-8 ring buffer)
  neZeroD anchor z
  requireLtW anchorIdx (← k 256)
  requireLtW anchorIdx anchorHead
  let anchorReadPath ← readDgs (← k 100) anchorDepth
  sameD (← climbM anchor anchorIdx anchorReadPath) anchorTree
  -- 7. Push `cm0, cm1, cm2` into depth-12 quad frontier and append new root to `anchors`
  let (next1, left1) ← frontierPushM next leftArr cm0 z
  let (next2, left2) ← frontierPushM next1 left1 cm1 z
  let (next3, left3) ← frontierPushM next2 left2 cm2 z
  let postFrontier ← frontierCommitM next3 left3 z
  let newRoot ← frontierRootM next3 left3 z
  let writeIdx ← andW anchorHead (← k 255)
  let oldSlot ← readD (← k 116)
  whenW (← ltW anchorHead (← k 256)) (sameD oldSlot z)
  let anchorWritePath ← readDgs (← k 118) anchorDepth
  let (aPre, aPost) ← climbPairM oldSlot newRoot writeIdx anchorWritePath
  sameD aPre anchorTree
  let postAnchors ← hashD ⟨← constW tagAnchors, ← addKW anchorHead 1#64, zero, zero⟩ aPost
  -- 8. Advance nullifier ladder: rollover `curEpoch → epoch`, cover `[bornEpoch, epoch)`, insert `nf0` and `nf1`
  let (rollPtr, covPtr) ← consReadW (← k 134).toConsPtr
  let (ins0Ptr, ins1Ptr) ← consReadW (← k 135).toConsPtr
  let rollRet ← callW (← k rolloverId) zero zero
    ([curEpoch, epoch, zero, rollPtr] ++ openRoot.wires ++ closedRoot.wires)
  let (pOpen, pClosed) ← consReadW rollRet.toConsPtr
  let openAfterRoll ← readD pOpen
  let closedAfterRoll ← readD pClosed
  let _ ← callW (← k coverId) zero zero
    ([bornEpoch, epoch, covPtr, zero] ++ closedAfterRoll.wires ++ nf0.wires ++ nf1.wires)
  let pOpen1 ← callW (← k insertId) zero zero
    ([zero, epoch, ins0Ptr, zero] ++ openAfterRoll.wires ++ nf0.wires)
  let openAfter0 ← readD pOpen1
  let pOpen2 ← callW (← k insertId) zero zero
    ([zero, epoch, ins1Ptr, zero] ++ openAfter0.wires ++ nf1.wires)
  let openAfter1 ← readD pOpen2
  let postLadder ← chainM z [⟨← constW tagLadder, bornEpoch, epoch, zero⟩, openAfter1, closedAfterRoll]
  -- 9. Commit post-state (preserving `escrows`) and pack all 17 bound outputs (`StateAbi ⟨4, 17⟩`)
  let postState ← chainM z [postFrontier, postAnchors, postLadder, escrows]
  let rootPtr ← allocD postState
  let mut tail := zero
  for x in ([opKind, d0, d1] ++ tx.wires ++ [nonce, slot] ++ account.wires ++ inst.wires).reverse do
    tail := (← consAllocW x tail).fromConsPtr
  let ret ← consAllocW rootPtr.fromHashPtr tail
  return ret.fromConsPtr

/-- The complete 13-region `Pool5Spend` (`ShieldedLeg`) lane-18 `SemBook`. -/
def book : SemBook where
  name := "pool5_spend_leg"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := TransparentMachine.machineBook.srcs ++
    [ SemM.regionC entryId "pool5_entry" 1 8 entryProg,
      SemM.regionC rolloverId "pool5_rollover" 1 12 rolloverProg,
      SemM.regionC coverId "pool5_cover" 1 16 coverProg,
      SemM.regionC insertId "pool5_insert" 1 12 insertProg ]

def abi : StateAbi := ⟨4, 17⟩

/-- Emit `pool5_spend_leg.semstate` after validating all region costs, IDs, and port widths. -/
def emit (dest : String) : IO Unit := do
  unless checkBookCosts book && checkUniqueRegionIds book && (chainedRegions book).isEmpty &&
      book.srcs.any (fun src => src.regionId == entryId) &&
      book.regions.all (fun r => decide (SemVmLinks.RegionWF book r)) do
    throw (IO.userError "invalid pool5_spend_leg state book")
  IO.FS.writeBinFile dest (encodeStateBook book abi)

#assert_std_axioms quadNodeDg pool5Zero gapGenesisRoot dgLt PoolTerms.commit PoolState.commit
  ltDM hash32FramedM quadNodeM climbM climbPairM rnfM frontierCommitM frontierPushM frontierRootM
  rolloverProg coverProg insertProg entryProg book

end PanZk.Zkvm.SolanaSquared.Pool5Leg
