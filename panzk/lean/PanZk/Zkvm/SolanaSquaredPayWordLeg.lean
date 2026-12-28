-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5Leg
import PanZk.Zkvm.DirectoryIndex
import PanZk.Pool.GlobalNullifiers
import PanZk.Zkvm.SolanaSquaredFoldSound
import PanZk.Zkvm.TransparentHidingSound
import PanZk.Zkvm.SortedGapNftSlabEmit
import Dsig.Emit.TurboShake
import Dsig.Tooth

/-!
# Unified `DRGPOOL5` + `DRGPAYW/v1` PayWord Lane-18 `SemBook` (`StateAbi ⟨4, 17⟩`, `boundKey` head 23)

Operates **exclusively** on the live `shielded_amm::View` (`solana-squared.shielded/v3`) and
live 400-bit `GlobalNullifiers` (`DRG-GNF/v1` / `solana-squared.global-nullifiers/v1`, dynamic
depth `16..=40`) — zero parallel state or nullifier machine!

Supports both shielded PayWord lifecycle transitions on the **exact same account, `View`, and
`GlobalNullifiers` tree**:
- `opKind = 0` (`OpenTab` / `Renew`): verifies a `Pool5Spend` hiding child (`pool5/verifier.desc`,
  37 public words + 4 context words = `renew_binding(scope)`), pushes all 3 output notes
  (e.g. a `DRGPAYW/v1` channel note + shielded change) into `View.notes` (`solana-squared.shielded-notes/v1`),
  appends the new root to `View.anchors` (256-anchor window), and inserts both distinct nonzero
  nullifiers `nf0, nf1` sequentially into `View.nullifiers` (`DRG-GNF/v1`).
- `opKind = 3` (`PayWordSettle` / `PayWordRefund`): verifies a `Pool5PayWord` hiding child
  (`payword/verifier.desc`, 26 public words + 4 context words = `payword_binding(scope)`), enforces
  `settleMode ∈ {0, 1}`, enforces **`expirySlot ≤ Place.slot`** and `payeeCm = 0 ∧ refundCm ≠ 0`
  when `settleMode = 1` (unilateral refund) and `payeeCm ≠ 0` when `settleMode = 0` (merchant tick
  close), pushes each non-zero output note into the **exact same** `View.notes`, appends the new
  root to the **exact same** `View.anchors`, and inserts `nf` into the **exact same** 400-bit
  `View.nullifiers` (`DRG-GNF/v1`).

All 17 lane-18 outputs `[opKind, 0, 0, tx[0..4], nonce, slot, account[0..4], inst[0..4]]` are
returned to `ClosingBook` lane 18 (`boundProg`, `boundKey` head 23), binding `Place.slot` directly
to the batch's ledger slot.
-/

namespace PanZk.Zkvm.SolanaSquared.PayWordLeg

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.TransparentMachine
  (machineBook ids has_of IsMachine Child describes nameOf readBy IsProof returnedWords)
open PanZk.Zkvm.TransparentRun (Streams heapStream)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.TransparentHidingOpeningSpec (CircuitWf)
open PanZk.Zkvm.TransparentHidingSound
  (HidingChildOf OpeningShapeOk HidingVerified hiding_machine_sound)
open Dsig.Spine (BinPcsShape)
open PanZk.Zkvm.SolanaSquared.DirectoryIndex
open PanZk.Zkvm.SortedGapNft
open PanZk.Zkvm.SortedGapNftSlabEmit (upPath upPath_eq)
open PanZk.Pool.GlobalNullifiers

set_option autoImplicit false

abbrev Wire := W .u64

def tagPool5Leg : Word := 0x53535150354c4547#64
def entryId : Nat := 9
def pathId : Nat := 10
def startDepth : Nat := 16
def maxDepth : Nat := 40
def pool5Depth : Nat := 12
def pool5Cap : Nat := 4 ^ pool5Depth
def opOpenTab : Nat := 0
def opPayWordSettle : Nat := 3

/-- Unified account terms pinning the v5 `ShieldedKey` short digest plus both `pool5/verifier.desc`
and `payword/verifier.desc` on the same `ProvenKey::bound_vk()` account. -/
structure PoolPayWordTerms where
  asset : Word
  key : Dg
  pool5Desc : Dg
  paywordDesc : Dg

def PoolPayWordTerms.commit (H : Comp) (t : PoolPayWordTerms) : Dg :=
  chain H [⟨tagPool5Leg, t.asset, 16, 40⟩, t.key, t.pool5Desc, t.paywordDesc]

/-- `"DRGPQN1"` packed little-endian in bytes `0..7` (byte 7 = 0). -/
def poolNodeTagWord : Word := 0x00314e5150475244#64
/-- Domain byte `0x1F` XOR final padding `0x80` at byte 135 (byte 7 of word 16). -/
def poolNodePadWord : Word := 0x9f00000000000000#64

private def poolNodeTagBytes : List UInt8 := "DRGPQN1".toUTF8.toList

private def bytesOfWord (w : Word) : List UInt8 :=
  (List.range 8).map fun i => UInt8.ofNat ((w.toNat >>> (8 * i)) % 256)

private def wordOfBytes (bs : List UInt8) (off : Nat) : Word :=
  BitVec.ofNat 64 <| (List.range 8).foldl (fun acc i => acc + (bs.getD (off + i) 0).toNat * 256 ^ i) 0

/-- Pure `Dg` quad-node hash matching `dreggference_wire::pool_spend::quad_node_hash`. -/
def quadNodeDg (c0 c1 c2 c3 : Dg) : Dg :=
  let msg := poolNodeTagBytes ++ (c0.words ++ c1.words ++ c2.words ++ c3.words).flatMap bytesOfWord
  let out := Dsig.Emit.turboShake256List msg 0x1F 32
  ⟨wordOfBytes out 0, wordOfBytes out 8, wordOfBytes out 16, wordOfBytes out 24⟩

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

def pool5Zeros : Array Dg := (List.range (pool5Depth + 1)).toArray.map pool5Zero

def k (n : Nat) : SemM Wire := constW (BitVec.ofNat 64 n)

def constDg (d : Dg) : SemM DW := do
  return ⟨← constW d.a, ← constW d.b, ← constW d.c, ← constW d.d⟩

private def eqDM' (a b : DW) : SemM (W .mask) := do
  let ab ← (← eqW a.a b.a) &&w (← eqW a.b b.b)
  let cd ← (← eqW a.c b.c) &&w (← eqW a.d b.d)
  ab &&w cd

def neZeroD (a z : DW) : SemM Unit := do
  requireW (← ~w (← eqDM' a z))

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

def limbs (x : Node) : List Wire := x.lo.wires ++ [x.e, x.f, x.g]

private def take50 (st : List Wire) (z : Wire) : SemM Node := do
  let atW := fun i => st.getD i z
  return ⟨⟨atW 0, atW 1, atW 2, atW 3⟩, atW 4, atW 5, ← andW (atW 6) (← k 65535)⟩

private def framed (label : String) (parts : List Part) : SemM (List Part) := do
  let mut msg := #[]
  for p in (← literalPart label) :: parts do
    msg := (msg.push (8, [← k p.1])).push p
  return msg.toList

private def absorbM (parts : List Part) (len : Wire) : SemM Node := do
  let (size, packed) ← packParts parts
  let words := packed.toArray
  let z ← k 0
  let mut st := List.replicate 25 z
  let mut out ← take50 st z
  for i in [0:(size + 135) / 136] do
    let active ← ltW (← k (i * 136)) len
    let last ← leW len (← k ((i + 1) * 136))
    let mut block := #[]
    for j in [0:17] do
      let x := words[17 * i + j]?.getD z
      let w ← if j == 16 then xorW x (← muxW last (← constW 0x8000000000000000#64) z) else pure x
      block := block.push w
    st ← permW (← xorL block.toList st)
    out ← selectM active (← take50 st z) out
  return out

private def rawM (parts : List Part) : SemM Node := do
  let n := parts.foldl (fun i p => i + p.1) 1
  absorbM (parts ++ [(1, [← k 31])]) (← k n)

def hash32FramedM (label : String) (parts : List Part) : SemM DW := do
  return (← rawM (← framed label parts)).lo

private def chunksM (label : String) (parts : List Part) (base count : Wire)
    (capacity : Nat) (suffix : Option Node) : SemM Node := do
  let bytes ← shlW count 5
  let pre := (← framed label parts) ++ [(8, [bytes])]
  let rest ← match suffix with
    | none => pure []
    | some d => pure [(8, [← k 50]), (50, limbs d)]
  let (tailLen, tailWords) ← packParts (rest ++ [(1, [← k 31])])
  let n := pre.foldl (fun i p => i + p.1) tailLen
  let z ← k 0
  let mut body := #[]
  for i in [0:capacity + 2] do
    let pos ← k i
    let inside ← ltW pos count
    let first ← eqW pos count
    let second ← eqW pos (← addKW count 1#64)
    let d ← readD (← addKW base (BitVec.ofNat 64 (2 * i)))
    for (w, j) in d.wires.zipIdx do
      let t ← muxW first (tailWords.getD j z) (← muxW second (tailWords.getD (j + 4) z) z)
      body := body.push (← muxW inside w t)
  absorbM (pre ++ [(body.size * 8, body.toList)]) (← addKW bytes (BitVec.ofNat 64 n))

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

/-! ## Live 400-bit `GlobalNullifiers` (`DRG-GNF/v1` / `solana-squared.global-nullifiers/v1`) -/

def readNode (p : Wire) : SemM Node := do
  let lo ← readD p
  let hi ← readD (← addKW p 2#64)
  requireEqW hi.d (← k 0)
  let x : Node := ⟨lo, hi.a, hi.b, hi.c⟩
  checkCanonicalM x
  return x

def sameNode (a b : Node) : SemM Unit := do
  sameD a.lo b.lo
  requireEqW a.e b.e
  requireEqW a.f b.f
  requireEqW a.g b.g

def ltNode (a b : Node) : SemM (W .mask) := do
  let mut r ← ltW a.lo.a b.lo.a
  for (x, y) in (limbs a).tail.zip (limbs b).tail do
    r ← orW (← ltW x y) (← andW (← eqW x y) r)
  return r

/-- Exact `DRG-GNF/v1`, clamping byte 49 to `1 + byte % 254` (identical to `GlobalNullifiers` & `Pool5Leg`). -/
def keyM (nf : DW) : SemM Node := do
  let x ← rawM [← literalPart "DRG-GNF/v1", (32, nf.wires)]
  let top ← shrW x.g 8
  let wrap ← leW (← k 254) top
  let g ← addKW x.g 256#64
  return { x with g := ← muxW wrap (← g -w (← k (254 * 256))) g }

/-- Precomputed empty 50-byte GNF subtree roots at depths `0..=40`, starting at `hash_leaf(0^100)`. -/
def emptyTable : Array D50 := Id.run do
  let mut bs := Dsig.Emit.turboShake256List (List.replicate 100 0) 26 50
  let mut out := #[]
  for _ in [0:maxDepth + 1] do
    out := out.push ⟨wordOfBytes bs 0, wordOfBytes bs 8, wordOfBytes bs 16,
      wordOfBytes bs 24, wordOfBytes bs 32, wordOfBytes bs 40, wordOfBytes bs 48⟩
    bs := Dsig.Emit.turboShake256List (bs ++ bs) 27 50
  return out

def emptyM (i : Nat) : SemM Node := do
  let x := emptyTable[i]?.getD (headD50 [])
  return ⟨← constDg ⟨x.a, x.b, x.c, x.d⟩, ← constW x.e, ← constW x.f, ← constW x.g⟩

def nodeAt (i : Nat) : Node := ⟨dwAt i, ⟨i + 4⟩, ⟨i + 5⟩, ⟨i + 6⟩⟩

def ascendM (idx : Wire) (s x : Node) : SemM Node := do
  let side ← bit0W idx
  pairM 27 (← selectM side s x) (← selectM side x s)

/-- Shared old/new Merkle path updater (`pathId = 10`), identical to `Pool5Leg.pathProg`. -/
def pathProg : SemM Wire := do
  let p ← arg0W .u64
  let remaining ← arg1W .u64
  let idx : Wire := ⟨2⟩
  let old := nodeAt 3
  let fresh := nodeAt 10
  let want := nodeAt 17
  let z ← k 0
  let more ← neZeroW remaining
  let s ← readNode (← muxW more p (← k 20))
  let a ← ascendM idx s old
  let b ← ascendM idx s fresh
  let self ← k pathId
  let q ← addKW p 4#64
  let d ← remaining -w (← k 1)
  let j ← shrW idx 1
  let next ← withGuard more (callW self q d ([j] ++ limbs a ++ limbs b ++ limbs want))
  let last ← ~w more
  let e ← withGuard last (do
    requireEqW idx z
    sameNode old want
    let l ← allocD fresh.lo
    let r ← allocD ⟨fresh.e, fresh.f, fresh.g, z⟩
    consAllocW l.fromHashPtr r.fromHashPtr)
  muxW more next e.fromConsPtr

def updateM (p depth idx : Wire) (old fresh want : Node) : SemM Node := do
  let ptr ← callW (← k pathId) p depth ([idx] ++ limbs old ++ limbs fresh ++ limbs want)
  let (l, r) ← consReadW ptr.toConsPtr
  let lo ← readD l
  let hi ← readD r
  return ⟨lo, hi.a, hi.b, hi.c⟩

structure Tree where
  depth : Wire
  root : Node
  next : Wire

def growM (t : Tree) : SemM Tree := do
  requireLeW (← k startDepth) t.depth
  requireLeW t.depth (← k maxDepth)
  requireLtW (← k 0) t.next
  let mut cap ← k (2 ^ startDepth)
  let mut empty ← emptyM startDepth
  for i in [startDepth + 1:maxDepth + 1] do
    let hit ← eqW t.depth (← k i)
    cap ← muxW hit (← k (2 ^ i)) cap
    empty ← selectM hit (← emptyM i) empty
  requireLeW t.next cap
  let full ← eqW t.next cap
  whenW full (requireLtW t.depth (← k maxDepth))
  let depth ← muxW full (← addKW t.depth 1#64) t.depth
  let root ← selectM full (← pairM 27 t.root empty) t.root
  return ⟨depth, root, t.next⟩

def insertM (t : Tree) (nf : DW) (base : Nat) : SemM Tree := do
  let ready ← growM t
  let x ← keyM nf
  let idx := (← consReadW (← k base).toConsPtr).1
  requireLtW idx ready.next
  let lo ← readNode (← k (base + 2))
  let hi ← readNode (← k (base + 6))
  requireW (← ltNode lo x)
  requireW (← ltNode x hi)
  let mid ← updateM (← k (base + 10)) ready.depth idx (← pairM 26 lo hi) (← pairM 26 lo x) ready.root
  let root ← updateM (← k (base + 170)) ready.depth ready.next (← emptyM 0) (← pairM 26 x hi) mid
  return ⟨ready.depth, root, ← addKW ready.next 1#64⟩

def treeCommitM (t : Tree) : SemM Node :=
  do rawM (← framed "solana-squared.global-nullifiers/v1" [(8, [t.depth]), (50, limbs t.root), (8, [t.next])])

/-! ## Compact frontier & live `shielded_amm::View` (`solana-squared.shielded/v3`) -/

def frontierM (base next : Wire) (z : DW) : SemM (Array (Array DW) × Node) := do
  let mut cur := next
  let mut count := z.a
  let mut left := #[]
  for _ in [0:pool5Depth] do
    let digit ← andW cur (← k 3)
    let mut row := #[]
    let ptr ← base +w (← shlW count 1)
    for i in [0:3] do
      let cell ← readD (← addKW ptr (BitVec.ofNat 64 (2 * i)))
      row := row.push (← muxD (← ltW (← k i) digit) cell z)
    left := left.push row
    count ← count +w digit
    cur ← shrW cur 2
  let h ← chunksM "solana-squared.shielded-notes/v1" [(4, [next])] base count (3 * pool5Depth) none
  return (left, h)

def viewM (tree : Node) (t : Tree) (base n reserve0 reserve1 present : Wire)
    (pending : Node) : SemM DW := do
  let someReserve ← neZeroW (← orW reserve0 reserve1)
  let reserve ← rawM (← framed "solana-squared.flow-reserve/v1" [(50, limbs tree), (16, [reserve0, reserve1])])
  let b ← selectM someReserve reserve tree
  let escrows ← rawM (← framed "solana-squared.flow-pending/v2" [(50, limbs b), (50, limbs pending)])
  let growing ← selectM (← neZeroW present) escrows b
  let global ← treeCommitM t
  return (← chunksM "solana-squared.shielded/v3" [(50, limbs growing)] base n 256 (some global)).lo

/-- Push one non-zero note commitment `cm` into the depth-12 quad frontier (exact `next < pool5Cap`). -/
def frontierPushM (next : Wire) (left : Array (Array DW)) (cm z : DW) : SemM (Wire × Array (Array DW)) := do
  requireLtW next (← k pool5Cap)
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

/-- Push `cm` into the frontier when `cm ≠ 0`, leaving `(next, left)` untouched when `cm = 0`. -/
def frontierPushOptM (next : Wire) (left : Array (Array DW)) (cm z : DW) : SemM (Wire × Array (Array DW)) := do
  let isNz ← ~w (← eqDM' cm z)
  let (next', left') ← withGuard isNz (frontierPushM next left cm z)
  let outNext ← muxW isNz next' next
  let mut outLeft := #[]
  for (row', row) in left'.zip left do
    let mut r := #[]
    for (a, b) in row'.zip row do
      r := r.push (← muxD isNz a b)
    outLeft := outLeft.push r
  return (outNext, outLeft)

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

/-! ## Unified Entry Region (`entryId = 9`)

Arena layout (2-word cells, even cells for 4-word `DW` reads):
- `0..1`: `tx`
- `2..3`: `account`
- `4..5`: `inst`
- `6`: `(nonce, slot)`
- `7`: `(opKind, _)` (`0` = `OpenTab`/`Renew`, `3` = `PayWordSettle`/`PayWordRefund`)
- `8`: `(childBase, asset)`
- `12..13`: `salt`
- `14..15`: `pool5Desc`
- `16`: `(next, n)`
- `17`: `(depth, nfNext)`
- `18`: `(anchorIdx, present)`
- `19`: `(reserve0, reserve1)`
- `20..23`: `root` (canonical 50-byte `GlobalNullifiers` root)
- `24..27`: `pending` (canonical 50-byte pending escrow root)
- `28..29`: `vk` (v5 `ShieldedKey` short digest)
- `30..31`: `paywordDesc`
- `32..103`: pre-frontier packed nodes (`frontAt = 32`)
- `104..175`: post-frontier packed nodes (`postAt = 104`)
- `176..689`: 257 anchor slots (`anchorsAt = 176`, old anchors `0..n-1` + new anchor at `n`)
- `690..1349`: up to 2 `GlobalNullifiers` insertion runs (`proofAt = 690`, stride `330`)
- `>= 1350`: `TransparentMachine` hiding child block (`pool5/verifier.desc` or `payword/verifier.desc`)
-/

def frontAt : Nat := 32
def postAt : Nat := frontAt + 6 * pool5Depth
def anchorsAt : Nat := postAt + 6 * pool5Depth
def proofAt : Nat := anchorsAt + 2 * 257

def entryProg : SemM Wire := do
  let zero ← k 0
  let one ← k 1
  let z : DW := ⟨zero, zero, zero, zero⟩
  let tx ← readD (← k 0)
  let account ← readD (← k 2)
  let inst ← readD (← k 4)
  let (nonce, slot) ← consReadW (← k 6).toConsPtr
  let (opKind, _) ← consReadW (← k 7).toConsPtr
  let (childBase, asset) ← consReadW (← k 8).toConsPtr
  let salt ← readD (← k 12)
  let pool5Desc ← readD (← k 14)
  let (next, n) ← consReadW (← k 16).toConsPtr
  let (depth, nfNext) ← consReadW (← k 17).toConsPtr
  let (anchorIdx, present) ← consReadW (← k 18).toConsPtr
  let (reserve0, reserve1) ← consReadW (← k 19).toConsPtr
  let root ← readNode (← k 20)
  let pending ← readNode (← k 24)
  let vk ← readD (← k 28)
  let paywordDesc ← readD (← k 30)

  -- Pin unified account terms (including v5 ShieldedKey + both descriptors)
  neZeroD pool5Desc z
  neZeroD paywordDesc z
  let terms ← chainM z [⟨← constW tagPool5Leg, asset, ← k startDepth, ← k maxDepth⟩, vk, pool5Desc, paywordDesc]
  sameD terms (dwAt 6)

  -- Validate opKind ∈ {0 = OpenTab/Renew, 3 = PayWordSettle/Refund}
  let isOpen ← eqW opKind (← k opOpenTab)
  let isPayWord ← eqW opKind (← k opPayWordSettle)
  requireW (← orW isOpen isPayWord)

  -- Check live pre-View commitment (`solana-squared.shielded/v3`)
  requireLeW present one
  requireLeW n (← k 256)
  requireLtW anchorIdx n
  let t : Tree := ⟨depth, root, nfNext⟩
  let (leftArr, preTree) ← frontierM (← k frontAt) next z
  let base ← k anchorsAt
  sameD (← viewM preTree t base n reserve0 reserve1 present pending) (dwAt 2)

  -- Bind tx = tx_of(salt, [], [account])
  let expectedTx ← chainM z [← hashD salt z, account]
  sameD expectedTx tx

  -- Exact `scope(inst, account)` and mode-specific bindings matching `shielded_note.rs` & `shielded_payword.rs`
  let scope ← hash32FramedM "solana-squared.shielded-scope/v1" [(32, inst.wires), (32, account.wires)]
  let bRenew ← hash32FramedM "solana-squared.shielded-renew/v1" [(32, scope.wires)]
  let bPayWord ← hash32FramedM "solana-squared.shielded-payword/v1" [(32, scope.wires)]

  -- Invoke `TransparentMachine` region `0` on `childBase`
  requireLtW zero childBase
  let out ← childM childBase
  let expectedDesc ← muxD isOpen pool5Desc paywordDesc
  sameD expectedDesc (← fourM (fun i => wordM out (0 + i)) 0)

  -- Common prefix words of BOTH `Pool5Spend` and `Pool5PayWord`:
  -- words 0..4 = anchor, 4..8 = scope, 8..12 = nf0
  let anchor ← fourM (fun i => wordM out (nameWords + i)) 0
  sameD scope (← fourM (fun i => wordM out (nameWords + i)) 4)
  let nf0 ← fourM (fun i => wordM out (nameWords + i)) 8
  neZeroD nf0 z
  sameD anchor (← readD (← base +w (← shlW anchorIdx 1)))

  -- Mode 0 (`OpenTab`/`Renew` via `Pool5Spend` 37 pub words + 4 ctx words):
  let p5Nf1 ← fourM (fun i => wordM out (nameWords + i)) 12
  let p5Cm0 ← fourM (fun i => wordM out (nameWords + i)) 16
  let p5Cm1 ← fourM (fun i => wordM out (nameWords + i)) 20
  let p5Cm2 ← fourM (fun i => wordM out (nameWords + i)) 24
  let p5PubAsset ← fourM (fun i => wordM out (nameWords + i)) 28
  let p5PubOut ← wordM out (nameWords + 32)
  let p5Binding ← fourM (fun i => wordM out (nameWords + i)) 33
  let p5Ctx ← fourM (fun i => wordM out (nameWords + i)) 37
  whenW isOpen (do
    sameD p5PubAsset z
    requireEqW p5PubOut zero
    sameD bRenew p5Binding
    sameD bRenew p5Ctx
    neZeroD p5Nf1 z
    requireW (← ~w (← eqDM' nf0 p5Nf1)))

  -- Mode 3 (`PayWordSettle`/`PayWordRefund` via `Pool5PayWord` 26 pub words + 4 ctx words):
  let pwPayeeCm ← fourM (fun i => wordM out (nameWords + i)) 12
  let pwRefundCm ← fourM (fun i => wordM out (nameWords + i)) 16
  let pwExpirySlot ← wordM out (nameWords + 20)
  let pwSettleMode ← wordM out (nameWords + 21)
  let pwBinding ← fourM (fun i => wordM out (nameWords + i)) 22
  let pwCtx ← fourM (fun i => wordM out (nameWords + i)) 26
  whenW isPayWord (do
    sameD bPayWord pwBinding
    sameD bPayWord pwCtx
    requireLeW pwSettleMode one
    let isRefund ← eqW pwSettleMode one
    let isTicks ← eqW pwSettleMode zero
    -- PW-2: unilateral refund strictly gated by `expirySlot ≤ Place.slot` (bound to batch slot!)
    whenW isRefund (do
      requireLeW pwExpirySlot slot
      sameD pwPayeeCm z
      neZeroD pwRefundCm z)
    whenW isTicks (neZeroD pwPayeeCm z))

  -- Push new commitments into the unified depth-12 quad frontier (exact overflow-safe capacity):
  -- OpenTab pushes 3 non-zero commitments (p5Cm0, p5Cm1, p5Cm2);
  -- PayWordSettle pushes up to 2 optional commitments (pwPayeeCm, pwRefundCm).
  let outCm0 ← muxD isOpen p5Cm0 pwPayeeCm
  let outCm1 ← muxD isOpen p5Cm1 pwRefundCm
  let outCm2 ← muxD isOpen p5Cm2 z
  whenW isOpen (do
    neZeroD outCm0 z
    neZeroD outCm1 z
    neZeroD outCm2 z)
  let (next1, left1) ← frontierPushOptM next leftArr outCm0 z
  let (next2, left2) ← frontierPushOptM next1 left1 outCm1 z
  let (next3, left3) ← frontierPushOptM next2 left2 outCm2 z

  let (claimed, postTree) ← frontierM (← k postAt) next3 z
  for (a, b) in left3.zip claimed do
    for (x, y) in a.zip b do sameD x y
  let newRoot ← frontierRootM next3 left3 z
  sameD newRoot (← readD (← base +w (← shlW n 1)))
  let full ← eqW n (← k 256)
  let newBase ← muxW full (← addKW base 2#64) base
  let count ← muxW full n (← addKW n 1#64)

  -- Insert nullifier(s) into the unified 400-bit `GlobalNullifiers` tree (`DRG-GNF/v1`):
  -- 1 insert for PayWordSettle (`nf0`); 2 sequential inserts for OpenTab (`nf0`, then `p5Nf1`).
  let after1 ← insertM t nf0 proofAt
  let after2 ← withGuard isOpen (insertM after1 p5Nf1 (proofAt + 330))
  let postGnf : Tree :=
    ⟨← muxW isOpen after2.depth after1.depth,
     ← selectM isOpen after2.root after1.root,
     ← muxW isOpen after2.next after1.next⟩

  let postState ← viewM postTree postGnf newBase count reserve0 reserve1 present pending
  let rootPtr ← allocD postState
  let mut tail := zero
  for x in ([opKind, zero, zero] ++ tx.wires ++ [nonce, slot] ++ account.wires ++ inst.wires).reverse do
    tail := (← consAllocW x tail).fromConsPtr
  let ret ← consAllocW rootPtr.fromHashPtr tail
  return ret.fromConsPtr

def book : SemBook where
  name := "pool5_payword_leg"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := TransparentMachine.machineBook.srcs ++
    [SemM.regionC entryId "payword_entry" 1 8 entryProg,
     SemM.regionC pathId "payword_path" 1 22 pathProg]

def abi : StateAbi := ⟨4, 17⟩

/-- Emit `pool5_payword_leg.semstate` after validating all region costs, IDs, and port widths. -/
def emit (dest : String) : IO Unit := do
  unless checkBookCosts book && checkUniqueRegionIds book && (chainedRegions book).isEmpty &&
      book.srcs.any (fun src => src.regionId == entryId) &&
      book.regions.all (fun r => decide (SemVmLinks.RegionWF book r)) do
    throw (IO.userError "invalid pool5_payword_leg state book")
  IO.FS.writeBinFile dest (encodeStateBook book abi)

/-! ## Mechanized Soundness & Adversarial Teeth (0 `sorry`, `#assert_std_axioms`) -/

theorem book_ids : book.srcs.map (·.regionId) = List.range 11 := by
  show (machineBook.srcs ++ _).map (·.regionId) = _
  rw [List.map_append, ids]
  obtain ⟨e9, _, _, _⟩ := semRegionC_no_slots entryId "payword_entry" 1 8 entryProg
  obtain ⟨e10, _, _, _⟩ := semRegionC_no_slots pathId "payword_path" 1 22 pathProg
  simp only [List.map_cons, List.map_nil, e9, e10]
  rfl

theorem installed : IsMachine book := by
  have h := has_of book 11 (by decide) book_ids
  exact ⟨h 0 _ rfl, h 1 _ rfl, h 2 _ rfl, h 3 _ rfl, h 4 _ rfl, h 5 _ rfl, h 6 _ rfl, h 7 _ rfl, h 8 _ rfl⟩

theorem terms_inj {H : Comp} {Q : Asked} (nb : ¬ Book.Broken H Q) {a b : PoolPayWordTerms}
    (ha : ChainIn H Q Dg.zero [⟨tagPool5Leg, a.asset, 16, 40⟩, a.key, a.pool5Desc, a.paywordDesc])
    (hb : ChainIn H Q Dg.zero [⟨tagPool5Leg, b.asset, 16, 40⟩, b.key, b.pool5Desc, b.paywordDesc])
    (e : a.commit H = b.commit H) : a = b := by
  have h := chain_eq nb ha hb e
  cases a; cases b
  simp only [List.cons.injEq, Dg.mk.injEq, and_true, true_and] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

section Region
variable {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
  {g : W .mask} {n : Nat} {es : ESt} {P : Permutation}

theorem readNode_bwp {p : Wire} (hp : p.id < n) :
    SemBWP mem sponge C V g true n es (readNode p) (fun x m _ =>
      n ≤ m ∧ x.Lt m ∧ Canonical (x.val V)) := by
  unfold readNode k
  bfrag readD_bwp hp with lo hlo
  bstep q hq
  refine (readD_bwp (by omega)).step ?_
  intro hi _ _ _ ⟨_, ⟨_, _, _, _⟩, _⟩
  bstep z hz
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ m _ _ ⟨_, _, _⟩
  have lt : Node.Lt ⟨lo, hi.a, hi.b, hi.c⟩ m :=
    ⟨by dlt, by olt, by olt, by olt⟩
  refine (checkCanonicalM_bwp lt).step ?_
  intro _ _ _ _ ⟨_, hc⟩
  exact .pure fun _ _ _ => ⟨by omega, lt.mono (by omega), hc⟩

def up (P : Permutation) (i : Word) (s x : D50) :=
  pair P 27 (if i.getLsbD 0 then s else x) (if i.getLsbD 0 then x else s)

theorem ascendM_bwp (hp : IsPerm P sponge) {i : Wire} {s x : Node}
    (hi : i.id < n) (hs : s.Lt n) (hx : x.Lt n) :
    SemBWP mem sponge C V g true n es (ascendM i s x) (fun o m _ =>
      n ≤ m ∧ o.Lt m ∧ o.val V = up P (V i.id) (s.val V) (x.val V)) := by
  unfold ascendM
  bstep side hside
  refine (selectM_bwp (by omega) (hs.mono (by omega)) (hx.mono (by omega))).step ?_
  intro a _ _ _ ⟨_, ba, ha⟩
  refine (selectM_bwp (by omega) (hx.mono (by omega)) (hs.mono (by omega))).step ?_
  intro b _ _ _ ⟨_, bb, hb⟩
  refine (pairM_bwp hp _ (ba.mono (by omega)) bb).weaken ?_
  intro o _ _ _ ⟨_, bo, eo, _⟩
  rw [hside, maskOf_getLsbD_zero] at ha hb
  exact ⟨by omega, bo, by rw [eo, ha, hb]; rfl⟩

theorem sameNode_bwp {a b : Node} {gv : Bool} (ha : a.Lt n) (hb : b.Lt n) :
    SemBWP mem sponge C V g gv n es (sameNode a b) (fun _ m _ =>
      n ≤ m ∧ (gv = true → a.val V = b.val V)) := by
  unfold sameNode
  obtain ⟨la, _, _, _⟩ := ha
  obtain ⟨lb, _, _, _⟩ := hb
  refine (sameD_bwp la lb).step ?_
  intro _ _ _ _ ⟨_, hl⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, he⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hf⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, _, hg⟩
  refine ⟨by omega, fun t => ?_⟩
  have h := hl t
  simp only [DW.v, Dg.mk.injEq] at h
  simp only [Node.val, h.1, h.2.1, h.2.2.1, h.2.2.2, he t, hf t, hg t]

def carried (cs : List Word) (i : Nat) : D50 :=
  ⟨cs.getD i 0, cs.getD (i + 1) 0, cs.getD (i + 2) 0, cs.getD (i + 3) 0,
   cs.getD (i + 4) 0, cs.getD (i + 5) 0, cs.getD (i + 6) 0⟩

def returned (mem : Heap) (ret : Word) : D50 :=
  let a := recAt mem (mem ret).1
  let b := recAt mem (mem ret).2
  ⟨a.a, a.b, a.c, a.d, b.a, b.b, b.c⟩

def Edited (P : Permutation) (depth idx : Word) (old fresh want out : D50) : Prop :=
  ∃ ss : List D50, ss.length = depth.toNat ∧ (∀ s ∈ ss, Canonical s) ∧
    idx.toNat < 2 ^ ss.length ∧ path P ss idx old = want ∧ path P ss idx fresh = out

def Checked (P : Permutation) : RegionContract := fun mem _ d cs ret =>
  Edited P d (cs.getD 0 0#64) (carried cs 1) (carried cs 8) (carried cs 15) (returned mem ret)

def checks (P : Permutation) : BookContracts book :=
  fun r => if r = pathId then Checked P else fun _ _ _ _ _ => True

theorem edited_step {i d : Word} {s x y a b want out : D50} (hs : Canonical s)
    (ha : a = up P i s x) (hb : b = up P i s y) (hd : d ≠ 0#64)
    (h : Edited P (d - 1#64) (i >>> 1) a b want out) : Edited P d i x y want out := by
  obtain ⟨ss, len, can, lt, e, f⟩ := h
  obtain ⟨j, hj, hj'⟩ := step_down hd
  refine ⟨s :: ss, by simp only [List.length_cons, len, hj', hj], List.forall_mem_cons.mpr ⟨hs, can⟩, ?_, ?_, ?_⟩
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one] at lt
    rw [List.length_cons, Nat.pow_succ]
    omega
  · subst a; exact e
  · subst b; exact f

theorem carried_eq {cs : List Word} (hc : ∀ i < 22, V (2 + i) = cs.getD i 0#64) {i : Nat}
    (lt : i + 6 < 22) : (nodeAt (2 + i)).val V = carried cs i := by
  simp only [Node.val, nodeAt, dwAt, carried, Nat.add_assoc]
  simp only [hc _ (show i < 22 by omega), hc _ (show i + 1 < 22 by omega), hc _ (show i + 2 < 22 by omega),
    hc _ (show i + 3 < 22 by omega), hc _ (show i + 4 < 22 by omega), hc _ (show i + 5 < 22 by omega), hc _ lt]
  rfl

macro "pwNodeBound" : tactic =>
  `(tactic| (refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [nodeAt, dwAt] <;> first | omega | exact ⟨by olt, by olt, by olt, by olt⟩))

set_option maxHeartbeats 4000000 in
theorem path_region (hp : IsPerm P sponge) :
    RegionSatisfiesContract book sponge (checks P) (SemM.regionC pathId "payword_path" 1 22 pathProg) := by
  apply regionSatisfiesContract_of_bwp
  intro mem p d cs hcs V es₁ e0 e1 hc
  have ix := hc 0 (by decide)
  have old : (nodeAt 3).val V = carried cs 1 := carried_eq (i := 1) hc (by decide)
  have fresh : (nodeAt 10).val V = carried cs 8 := carried_eq (i := 8) hc (by decide)
  have want : (nodeAt 17).val V = carried cs 15 := carried_eq (i := 15) hc (by decide)
  clear hc hcs
  change V 2 = _ at ix
  have self : checks P pathId = Checked P := ite_eq_left rfl
  rw [self]
  unfold pathProg k
  bstep a₀ ha₀
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro a₁ _ _ _ ⟨_, _, _, _, ha₁⟩
  bstep z hz
  bstep more hm
  bstep fallback hfb
  bstep addr haddr
  refine (readNode_bwp (by omega)).step ?_
  intro s _ _ _ ⟨_, bs, hs⟩
  refine (ascendM_bwp hp (by olt) bs (by pwNodeBound)).step ?_
  intro a _ _ _ ⟨_, ba, ha⟩
  refine (ascendM_bwp hp (by olt) (bs.mono (by omega)) (by pwNodeBound)).step ?_
  intro b _ _ _ ⟨_, bb, hb⟩
  bstep callee hk
  bstep q hq
  bstep one ho
  bstep depth hd
  bstep j hj
  have ⟨⟨_, _, _, _⟩, _, _, _⟩ := ba
  have ⟨⟨_, _, _, _⟩, _, _, _⟩ := bb
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  refine (bwp_callW (by omega) (by omega) (by omega) ?_).weaken ?_
  · intro x hx
    simp only [limbs, nodeAt, dwAt, DW.wires, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> olt
  intro nxt _ _ _ ⟨_, _, call, _⟩
  bstep last hl
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (by olt) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, hi⟩
  refine (sameNode_bwp (by pwNodeBound) (by pwNodeBound)).step ?_
  intro _ _ _ _ ⟨_, he⟩
  refine (allocD_bwp (by dsimp only [nodeAt, dwAt]; dlt)).step ?_
  intro l _ _ _ ⟨_, _, el⟩
  refine (allocD_bwp (by dsimp only [nodeAt]; dlt)).step ?_
  intro r _ _ _ ⟨_, _, er⟩
  refine (bwp_consAllocW (by wlt) (by wlt)).weaken ?_
  intro e _ _ _ ⟨_, _, ee, _⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, eo⟩
  rw [ha₁, e1] at hm hd
  rw [hm, maskOf_getLsbD_zero] at eo
  unfold Checked
  rw [eo, ← ix, ← old, ← fresh, ← want]
  by_cases h : d = 0#64
  · have on : (true && (V last.id).getLsbD 0) = true := by
      rw [hl, hm, maskOf_not_eq, maskOf_getLsbD_zero]; simp [h]
    have zi : V 2 = 0#64 := (hi on).trans hz
    simp only [ne_eq, h, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    refine ⟨[], rfl, (fun _ hh => by cases hh), by simp [zi], he on, ?_⟩
    change _ = returned mem (V e.id)
    unfold returned
    rw [ee on]
    dsimp only [W.fromHashPtr]
    rw [el on, er on]
    rfl
  · have on : (true && (V more.id).getLsbD 0) = true := by rw [hm, maskOf_getLsbD_zero]; simp [h]
    have c := call on rfl
    dsimp only at c
    rw [hk, show (BitVec.ofNat 64 pathId).toNat = pathId from rfl, self] at c
    change Edited P (V depth.id) (V j.id) (a.val V) (b.val V) ((nodeAt 17).val V) (returned mem (V nxt.id)) at c
    rw [hd, ho, hj] at c
    simp only [ne_eq, h, not_false_eq_true, decide_true, ite_true]
    exact edited_step hs ha hb h c

theorem book_path {r : SRec} (hp : IsPerm P sponge) (run : BookSem book mem sponge r)
    (id : r.region = BitVec.ofNat 64 pathId) (ok : r.status = 0#64) :
    Checked P mem r.arg0 r.arg1 r.carry r.ret := by
  have bounded : ∀ src ∈ book.srcs, src.regionId < 2 ^ 64 := by
    intro src h
    have i := List.mem_map_of_mem (f := fun x : SemSrc => x.regionId) h
    rw [book_ids, List.mem_range] at i
    omega
  have all : ∀ src ∈ book.srcs, RegionSatisfiesContract book sponge (checks P) src := by
    intro src h
    by_cases eq : src.regionId = pathId
    · have inst := has_of book 11 (by decide) book_ids pathId (SemM.regionC pathId "payword_path" 1 22 pathProg) rfl
      rw [inst.3 src h (by rw [eq])]
      exact path_region hp
    · intro _ _ _ _ _ _ _ _ _
      rw [checks, ite_eq_right eq]
      trivial
  have h := prove_sembook_all_records book bounded sponge (checks P) all mem r run ok
  rw [id] at h
  exact h

end Region

section SharedGnf
variable {D : Type} [DecidableEq D] {leaf : GapLeaf → D} {node : D → D → D}

structure Split (leaf : GapLeaf → D) (node : D → D → D)
    (s : VState D) (nf slot : Nat) (gap : GapLeaf) (cut app : List D) (post : D) : Prop where
  live : slot < s.next
  room : s.next < 2 ^ s.depth
  upper : gap.hi ≤ MAX_400
  strict : gap.lo < nf ∧ nf < gap.hi
  headLen : cut.length = s.depth
  tailLen : app.length = s.depth
  head : merkleEvalPath node s.depth slot (leaf gap) cut = s.root
  middle : merkleEvalPath node s.depth s.next (leaf GapLeaf.empty) app =
    merkleEvalPath node s.depth slot (leaf ⟨gap.lo, nf⟩) cut
  result : merkleEvalPath node s.depth s.next (leaf ⟨nf, gap.hi⟩) app = post

theorem Split.accepts {s : VState D} {nf slot : Nat} {gap : GapLeaf} {cut app : List D} {post : D}
    (h : Split leaf node s nf slot gap cut app post) :
    verifyBatchInsert leaf node MAX_400 s.depth s.root post s.next (s.next + 1) [nf]
      [⟨slot, gap, [nf], cut, [app]⟩] = true := by
  have bd : s.next + 1 ≤ 2 ^ s.depth := h.room
  simp [verifyBatchInsert, verifyRunsAux, verifyTailAppends, splitGapTail, checkChainStrict,
    h.strict, h.live, h.room, h.upper, bd, h.headLen, h.tailLen, h.head, h.middle, h.result]

def Ready (leaf : GapLeaf → D) (node : D → D → D) (s t : VState D) : Prop :=
  (s.next < 2 ^ s.depth ∧ t = s) ∨
  (s.next = 2 ^ s.depth ∧ s.depth < maxDepth ∧
   t = ⟨s.depth + 1, node s.root (emptyRoot leaf node s.depth), s.next⟩)

def Inserted (leaf : GapLeaf → D) (node : D → D → D) (s : VState D) (nf : Nat) (u : VState D) : Prop :=
  ∃ t slot gap cut app, Ready leaf node s t ∧ Split leaf node t nf slot gap cut app u.root ∧
    u.depth = t.depth ∧ u.next = t.next + 1

theorem Inserted.step {s u : VState D} {nf : Nat} (h : Inserted leaf node s nf u) :
    ∃ w : InsertWitness D, w.nf = nf ∧ stepInsertOne leaf node MAX_400 maxDepth s w = some u := by
  obtain ⟨t, slot, gap, cut, app, ready, split, hd, hn⟩ := h
  let w : InsertWitness D := ⟨nf, u.root, t.next + 1, [⟨slot, gap, [nf], cut, [app]⟩]⟩
  refine ⟨w, rfl, ?_⟩
  have e : (if s.next == 2 ^ s.depth then stepGrow leaf node maxDepth s else some s) = some t := by
    rcases ready with ⟨lt, rfl⟩ | ⟨eq, lt, rfl⟩
    · simp [Nat.ne_of_lt lt]
    · simp [stepGrow, eq, lt]
  unfold stepInsertOne
  rw [e]
  simp only [w, split.accepts, ite_true]
  cases u
  simp_all only

/-- Single-nullifier `PayWordSettle` insertion soundness against the unified 400-bit `GlobalNullifiers`. -/
theorem single_sound_or_collision {hist : List Nat} {G : GState} {post : VState D} {x : Nat}
    (inv : Inv MAX_400 startDepth maxDepth hist G)
    (first : Inserted leaf node (G.toV leaf node) x post) :
    (∃ G' : GState, Inv MAX_400 startDepth maxDepth (hist ++ [x]) G' ∧ G'.toV leaf node = post)
      ∨ Nonempty (MerkleCollision leaf node) := by
  obtain ⟨a, ea, ha⟩ := first.step
  have ok : stepBatch leaf node MAX_400 maxDepth (G.toV leaf node) [a] = some post := by
    simp only [stepBatch, ha]
  match stepBatch_sound_or_collision leaf node MAX_400 [a] inv ok with
  | .inl ⟨G', i, e⟩ => exact .inl ⟨G', by simpa only [List.map_cons, List.map_nil, ea] using i, e⟩
  | .inr c => exact .inr ⟨c⟩

/-- **Cross-path double-spend refusal (`X1` / `PW-1`)**: inserting `nf` on one transition (e.g.
`PayWordSettle`) and attempting to insert the same `nf` on any subsequent transition (ordinary
`Pool5Spend` or replayed `PayWordSettle`) against the shared `GlobalNullifiers` state produces
a concrete `MerkleCollision`. -/
#tooth tooth_cross_path_double_spend :
    ∀ {hist : List Nat} {G : GState} {mid post : VState D} {nf : Nat},
      Inv MAX_400 startDepth maxDepth hist G →
      Inserted leaf node (G.toV leaf node) nf mid →
      Inserted leaf node mid nf post →
      Nonempty (MerkleCollision leaf node) := by
  intro _ G _ post _ inv h1 h2
  obtain ⟨a, ea, ha⟩ := h1.step
  obtain ⟨b, eb, hb⟩ := h2.step
  have ok : stepBatch leaf node MAX_400 maxDepth (G.toV leaf node) [a, b] = some post := by
    simp only [stepBatch, ha, hb]
  match stepBatch_sound_or_collision leaf node MAX_400 [a, b] inv ok with
  | .inl ⟨_, i, _⟩ =>
    have nd := i.fresh
    simp only [List.map_cons, List.map_nil, ea, eb] at nd
    rw [List.nodup_append] at nd
    exact False.elim ((List.nodup_cons.mp nd.2.1).1 List.mem_cons_self)
  | .inr c => exact ⟨c⟩

end SharedGnf

/-! The nullifier updates of the two legs use the same operations. The
leg-specific entry regions and child verifications stay distinct. -/

def Tree.pool (t : Tree) : Pool5Leg.Tree := ⟨t.depth, t.root, t.next⟩

private theorem lt_shared (a b : Node) : ltNode a b = Pool5Leg.ltNode a b := by
  unfold ltNode Pool5Leg.ltNode
  rfl

private theorem empty_shared (i : Nat) : emptyM i = Pool5Leg.emptyM i := by rfl

private theorem lookup_shared (depth : Wire) (ds : List Nat) (cap : Wire) (empty : Node) :
    (forIn ds (cap,empty) fun i s => do
      let hit ← eqW depth (← k i)
      let cap' ← muxW hit (← k (2 ^ i)) s.1
      let empty' ← selectM hit (← emptyM i) s.2
      return .yield (cap',empty')) = Pool5Leg.growLookupM depth ds cap empty := by
  induction ds generalizing cap empty with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.forIn_cons, bind_assoc, pure_bind, Pool5Leg.growLookupM, ih]
    rfl

private theorem grow_shared (t : Tree) :
    (do return (← growM t).pool : SemM Pool5Leg.Tree) = Pool5Leg.growM t.pool := by
  unfold growM Pool5Leg.growM
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', bind_assoc, pure_bind, lookup_shared]
  rfl

private theorem literal_shared : literalPart "DRG-GNF/v1" = Pool5Leg.literalPart "DRG-GNF/v1" := by
  unfold literalPart
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  rfl

private theorem part_shared (z : Wire) (xs : List Wire) (pos : Nat) (words : Array Wire) :
    (forIn xs (words,pos) fun x s => do
      let i := s.2 / 8
      let shift := (s.2 % 8) * 8
      let lo ← if shift == 0 then pure x else shlW x (UInt8.ofNat shift)
      let hi ← if shift == 0 then pure z else shrW x (UInt8.ofNat (64 - shift))
      let w ← xorW (s.1[i]?.getD z) lo
      return .yield (((s.1.set! i w).set! (i+1) hi), s.2 + 8)) =
    (do return (← Pool5Leg.packOnePartM z pos words xs, pos + 8 * xs.length) :
      SemM (Array Wire × Nat)) := by
  induction xs generalizing pos words with
  | nil => rfl
  | cons x xs ih =>
    have step : pos + 8 * (x :: xs).length = pos + 8 + 8 * xs.length := by
      rw [List.length_cons]; omega
    simp only [pure_bind] at ih
    by_cases h : ((pos % 8) * 8 == 0) = true <;>
      simp only [List.forIn_cons, Pool5Leg.packOnePartM, h, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind,
        ih, step]

private theorem parts_shared (z : Wire) (parts : List Part) (len : Nat) (words : Array Wire) :
    (forIn parts (words,len) fun p s => do
      let ws ← Pool5Leg.packOnePartM z s.2 s.1 p.2
      return .yield (ws,s.2+p.1)) =
    (do return (← Pool5Leg.packPartsLoop z len words parts).swap : SemM (Array Wire × Nat)) := by
  induction parts generalizing len words with
  | nil => rfl
  | cons p parts ih =>
    cases p
    simp only [List.forIn_cons, Pool5Leg.packPartsLoop, bind_assoc, pure_bind, ih]

private theorem pack_shared (parts : List Part) : packParts parts = Pool5Leg.packParts parts := by
  unfold packParts Pool5Leg.packParts
  have one := part_shared
  simp only [pure_bind] at one
  simp only [one, parts_shared, bind_assoc, pure_bind]
  rfl

private theorem xor_shared (xs ys : List Wire) : xorL xs ys = Pool5Leg.xorL xs ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => simp only [xorL,Pool5Leg.xorL,ih]

private theorem block_shared (words : Array Wire) (z : Wire) (i : Nat) (last : W .mask) :
    (forIn (List.range 17) #[] fun j (blk : Array Wire) => do
      let x := words[17 * i + j]?.getD z
      let w ← if j == 16 then xorW x (← muxW last (← constW 0x8000000000000000#64) z) else pure x
      return .yield (blk.push w)) =
    Pool5Leg.absorbBlockM words z i last (List.range 17) #[] := by
  rfl

private theorem loop_shared (words : Array Wire) (z len : Wire) (ds : List Nat)
    (st : List Wire) (out : Node) :
    (do
      let r ← forIn ds (st,out) fun i s => do
        let active ← ltW (← k (i * 136)) len
        let last ← leW len (← k ((i + 1) * 136))
        let block ← Pool5Leg.absorbBlockM words z i last (List.range 17) #[]
        let st' ← permW (← xorL block.toList s.1)
        let out' ← selectM active (← take50 st' z) s.2
        return .yield (st',out')
      return r.2 : SemM Node) = Pool5Leg.absorbLoop words z len ds st out := by
  induction ds generalizing st out with
  | nil => rfl
  | cons i ds ih =>
    simp only [List.forIn_cons, bind_assoc, pure_bind, Pool5Leg.absorbLoop, ih]
    simp only [xor_shared]
    rfl

private theorem raw_shared (parts : List Part) : rawM parts = Pool5Leg.rawM parts := by
  unfold rawM Pool5Leg.rawM absorbM Pool5Leg.absorbM
  have range (n : Nat) : List.range' ([:n] : Std.Legacy.Range).start
      ([:n] : Std.Legacy.Range).size ([:n] : Std.Legacy.Range).step = List.range n := by
    simp [Std.Legacy.Range.size, List.range_eq_range']
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', range, block_shared, loop_shared, pack_shared]
  rfl

private theorem key_shared (nf : DW) : keyM nf = Pool5Leg.keyM nf := by
  unfold keyM Pool5Leg.keyM
  simp only [literal_shared,raw_shared]
  rfl

theorem insert_shared (t : Tree) (nf : DW) (base : Nat) :
    (do return (← insertM t nf base).pool : SemM Pool5Leg.Tree) =
      Pool5Leg.insertM t.pool nf base := by
  unfold insertM Pool5Leg.insertM
  have rd : readNode = Pool5Leg.readNode := rfl
  have upd : updateM = Pool5Leg.updateM := rfl
  have const : k = Pool5Leg.k := rfl
  rw [← grow_shared]
  simp only [lt_shared, key_shared, bind_assoc, pure_bind, rd, upd, const, empty_shared, Tree.pool]

/-- Predicate matching the in-circuit `PayWordSettle` mode, slot-expiry, and output-shape rules. -/
def PayWordSlotAndOutputOk (settleMode expirySlot slot : Word) (payeeCm refundCm : Dg) : Prop :=
  (settleMode = 0#64 ∧ payeeCm ≠ Dg.zero) ∨
  (settleMode = 1#64 ∧ expirySlot.toNat ≤ slot.toNat ∧ payeeCm = Dg.zero ∧ refundCm ≠ Dg.zero)

#tooth tooth_premature_refund_refused :
    ∀ (expirySlot slot : Word) (payeeCm refundCm : Dg),
      slot.toNat < expirySlot.toNat →
      ¬ PayWordSlotAndOutputOk 1#64 expirySlot slot payeeCm refundCm := by
  intro expirySlot slot payeeCm refundCm hlt h
  rcases h with ⟨h0, _⟩ | ⟨_, hle, _, _⟩
  · exact absurd h0 (by decide)
  · omega

#tooth tooth_ticks_zero_payee_refused :
    ∀ (expirySlot slot : Word) (refundCm : Dg),
      ¬ PayWordSlotAndOutputOk 0#64 expirySlot slot Dg.zero refundCm := by
  intro expirySlot slot refundCm h
  rcases h with ⟨_, hne⟩ | ⟨h1, _⟩
  · exact hne rfl
  · exact absurd h1 (by decide)

#tooth tooth_refund_nonzero_payee_refused :
    ∀ (expirySlot slot : Word) (payeeCm refundCm : Dg),
      payeeCm ≠ Dg.zero →
      ¬ PayWordSlotAndOutputOk 1#64 expirySlot slot payeeCm refundCm := by
  intro expirySlot slot payeeCm refundCm hne h
  rcases h with ⟨h0, _⟩ | ⟨_, _, heq, _⟩
  · exact absurd h0 (by decide)
  · exact hne heq

/-- Hiding child soundness for both `pool5/verifier.desc` (`OpenTab`) and `payword/verifier.desc`
(`PayWordSettle`/`PayWordRefund`) verified inside `BookSem PayWordLeg.book`. -/
theorem hiding_child_sound {mem : Heap} {dom : UInt8} {base out : Word}
    {D : List Word} {c : TransparentHiding.Circuit} {p : BinPcsShape} {child : Child}
    (heven : base.getLsbD 0 = false) (hlow : base.toNat < 2 ^ 32)
    (hcall : ∃ f f', BookSem book mem (realSponge 12 dom) ⟨0#64, 0#64, base, f, out, f', 0#64, []⟩)
    (hname : dgS (heapStream mem (base + out)) 0 = dgS (fun j => (nameOf 12 D).getD j 0#64) 0)
    (hD : describes D child = true) (hc : HidingChildOf c child) (hwf : CircuitWf c) (hsh : OpeningShapeOk c.sh p) :
    (readBy mem base.toNat ≠ D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 D) ∨
      ∃ S : Streams, IsProof child S ∧
        HidingVerified c p ((List.range child.stated.length).map fun j => (heapStream mem (base + out) (nameWords + j)).toNat) S := by
  rcases called_proof installed heven hlow hcall hname child hD with coll | ⟨S, hp, hout⟩
  · exact .inl coll
  have hstmt : ((List.range child.stated.length).map fun j => (heapStream mem (base + out) (nameWords + j)).toNat) =
      TransparentMachine.statedWords child S := by
    unfold TransparentMachine.statedWords
    apply List.ext_getElem (by simp)
    intro i _ hi
    have hi' : i < child.stated.length := by simpa using hi
    rw [List.getElem_map, List.getElem_range, List.getElem_map, hout i _ (List.getElem?_eq_getElem hi')]
  exact .inr ⟨S, hp, hstmt ▸ TransparentHidingSound.hiding_isProof_verified c p child hc hwf hsh S hp⟩

#assert_std_axioms quadNodeDg pool5Zero PoolPayWordTerms.commit hash32FramedM quadNodeM
  keyM growM pathProg insertM treeCommitM frontierM viewM frontierPushM frontierPushOptM
  frontierRootM entryProg book book_ids installed terms_inj path_region book_path
  Split.accepts Inserted.step single_sound_or_collision tooth_cross_path_double_spend
  tooth_premature_refund_refused tooth_ticks_zero_payee_refused
  tooth_refund_nonzero_payee_refused hiding_child_sound

end PanZk.Zkvm.SolanaSquared.PayWordLeg
