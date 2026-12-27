-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryIndex
import PanZk.Zkvm.SolanaSquaredFold
import Dsig.Emit.TurboShake

/-!
# `Pool5FlowCollect` (`FlowSelfSettle`) Lane-18 `SemBook` (`StateAbi ⟨4, 17⟩`, `boundKey` head `23`)

Verifies an owner-only deferred flow settlement (`PanZk.Pool.FlowSelfSettle`, zero keeper!) as a
bound child of `ClosingBook` lane `18` (`boundProg`, `boundKey` head `23`), advancing the exact
live `shielded_amm::View` commitment (`solana-squared.shielded/v3` + `flow-pending/v2` +
`flow-reserve/v1` + `shielded-notes/v1` + `global-nullifiers/v1`):

1. **Hiding-slab child (`flow_self_settle.slbc`)**: verifies one `FlowSelfSettle.selfKey` proof
   through `TransparentMachine` (regions `0..8`) against the pinned `selfSettleDesc`, binding all
   29 public words (`venue[4]`, `money[4] = note_asset(NATIVE)`, `goods[4] = note_asset(asset)`,
   `tick < 128`, `price > 0`, `size > 0`, `kBuy ≤ 256`, `kSell ≤ 256`, nonzero `escrowCm`,
   `moneyCm`, `goodsCm`) and 4 context words `flow_self_settle_binding(scope(inst, account))`.
2. **Exact packed `Pending.take` on the depth-24 `flow-pending/v2` tree**:
   - Computes `leafOld = digest50("solana-squared.flow-waiting/v1", [escrowCm, clear.to_bytes()])`.
   - Starts from a shared canonical depth-24 binary Merkle frontier `preFp0` at `idx`.
   - Pushes `leafOld` onto the pre-branch (`preFp0 → preFp1`) while leaving the post-branch at
     `preFp0` (region `11`, `pendingPushProg`).
   - Walks every suffix leaf `L_{idx+1}, ..., L_{len-1}` in lockstep (region `10`,
     `pendingSuffixProg`), pushing each `L_j` into both pre- and post-frontiers.
   - Finalizes both canonical depth-24 frontiers via `DirectoryIndex.pairM 27` (region `12`,
     `pendingFinalizeProg`), asserting `finalizedPre == prePending` and updating `presentPost` to
     `0` iff the very last pending escrow was collected (`idx + suffixLen = 0`).
3. **Dynamic-depth (12/20) 4-ary `DRGPOOL5` note tree & rolling anchor window**:
   - Appends `[moneyCm, goodsCm]` into the compact quad frontier (`next → next + 2`,
     `next ≤ 4^20 - 2`), recomputes the exact `DRGPOOL5` root via `quadNodeM` and `pool5Zeros`,
     and appends it to the 256-slot rolling `anchors` window.
   - Preserves `globalNullifiers` and `reserve` identically untouched (`d0 = 0`, `d1 = 0`).
4. **Bound lane-18 publication (`StateAbi ⟨4, 17⟩`)**:
   - Verifies `tx = chain [hash salt zero, account]` (empty exits, single account) and publishes
     all 17 outputs `[opKind = 3, 0, 0] ++ tx ++ [nonce, slot] ++ account ++ inst`.
-/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowCollect

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.DirectoryIndex (Node checkCanonicalM pairM selectM)

set_option autoImplicit false

abbrev Wire := W .u64

/-! ## Constants & Domain Tags -/

/-- `"SSQP5FC1"` domain tag for `FlowCollectTerms`. -/
def tagPool5FlowCollect : Word := 0x5353515035464331#64

/-- Operation kind published in output slot 0 (distinct from `Pool5Spend` ops `0, 1, 2`). -/
def opKindFlowSelfSettle : Nat := 3

def entryId : Nat := 9
def pendingSuffixId : Nat := 10
def pendingPushId : Nat := 11
def pendingFinalizeId : Nat := 12

def startDepth : Nat := 16
def maxDepth : Nat := 40
def initialDepth : Nat := 12
def pool5Depth : Nat := 20
def frontierRows : Nat := pool5Depth + 1
def pool5Cap : Nat := 4 ^ pool5Depth
def pendingDepth : Nat := 24
def pendingCap : Nat := 2 ^ pendingDepth

/-- `"DRGPQN1"` packed little-endian in bytes `0..7` (byte 7 = 0). -/
def poolNodeTagWord : Word := 0x00314e5150475244#64
/-- Domain byte `0x1F` XOR final padding `0x80` at byte 135 (byte 7 of word 16). -/
def poolNodePadWord : Word := 0x9f00000000000000#64

/-- Account terms committed under `ClosingBook` lane 18 (`boundKey` head `23`). -/
structure FlowCollectTerms where
  asset : Word
  key : Dg
  venue : Dg
  selfSettleDesc : Dg

def FlowCollectTerms.commit (H : Comp) (t : FlowCollectTerms) : Dg :=
  chain H [⟨tagPool5FlowCollect, t.asset, BitVec.ofNat 64 startDepth, BitVec.ofNat 64 maxDepth⟩,
    t.key, t.venue, t.selfSettleDesc]

/-- Pure 5-word packing of `FlowClear::to_bytes()` (`33` LE bytes: `[tick: u8, price, size, kBuy, kSell]`). -/
def packClearWords (tick price size kBuy kSell : Word) : List Word :=
  [ tick ||| (price <<< 8),
    (price >>> 56) ||| (size <<< 8),
    (size >>> 56) ||| (kBuy <<< 8),
    (kBuy >>> 56) ||| (kSell <<< 8),
    kSell >>> 56 ]

/-! ## Pure `DRGPOOL5` Quad-Node & Empty Subtree Table -/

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

def pool5Zero : Nat → Dg
  | 0 => Dg.zero
  | l + 1 =>
    let z := pool5Zero l
    quadNodeDg z z z z

def pool5Zeros : Array Dg := (List.range (pool5Depth + 1)).toArray.map pool5Zero

/-! ## `SemM` Framing, TurboSHAKE256, and Quad-Node Primitives -/

def k (n : Nat) : SemM Wire := constW (BitVec.ofNat 64 n)

def constDg (d : Dg) : SemM DW := do
  return ⟨← constW d.a, ← constW d.b, ← constW d.c, ← constW d.d⟩

def eqDM' (a b : DW) : SemM (W .mask) := do
  let ab ← (← eqW a.a b.a) &&w (← eqW a.b b.b)
  let cd ← (← eqW a.c b.c) &&w (← eqW a.d b.d)
  ab &&w cd

def neZeroD (a z : DW) : SemM Unit := do
  requireW (← ~w (← eqDM' a z))

def xorL : List Wire → List Wire → SemM (List Wire)
  | x :: xs, y :: ys => do
    let z ← x ^w y
    let r ← xorL xs ys
    pure (z :: r)
  | _, ys => pure ys

abbrev Part := Nat × List Wire

def literalWords (s : String) : List Nat :=
  let bytes := s.toUTF8.data
  (List.range ((bytes.size + 7) / 8)).map fun i =>
    (List.range 8).foldl (fun n j => n + (bytes[8 * i + j]?.getD 0).toNat * 256 ^ j) 0

def constWordsM : List Nat → SemM (List Wire)
  | [] => pure []
  | w :: ws => do
    let x ← k w
    let xs ← constWordsM ws
    return x :: xs

def literalPart (s : String) : SemM Part := do
  let ws ← constWordsM (literalWords s)
  return (s.toUTF8.data.size, ws)

def packOnePartM (z : Wire) : Nat → Array Wire → List Wire → SemM (Array Wire)
  | _, words, [] => pure words
  | atByte, words, x :: xs => do
    let i := atByte / 8
    let shift := (atByte % 8) * 8
    let lo ← if shift == 0 then pure x else shlW x (UInt8.ofNat shift)
    let hi ← if shift == 0 then pure z else shrW x (UInt8.ofNat (64 - shift))
    let xored ← xorW (words[i]?.getD z) lo
    packOnePartM z (atByte + 8) ((words.set! i xored).set! (i + 1) hi) xs

def packPartsLoop (z : Wire) : Nat → Array Wire → List Part → SemM (Nat × Array Wire)
  | len, words, [] => pure (len, words)
  | len, words, (n, xs) :: rest => do
    let words' ← packOnePartM z len words xs
    packPartsLoop z (len + n) words' rest

def packParts (parts : List Part) : SemM Part := do
  let z ← k 0
  let size := parts.foldl (fun n p => n + p.1) 0
  let (len, words) ← packPartsLoop z 0 (Array.replicate ((size + 7) / 8 + 1) z) parts
  return (len, words.toList.take ((len + 7) / 8))

def limbs (x : Node) : List Wire := x.lo.wires ++ [x.e, x.f, x.g]

def nodeAt (i : Nat) : Node := ⟨dwAt i, ⟨i + 4⟩, ⟨i + 5⟩, ⟨i + 6⟩⟩

def zeroNodeM : SemM Node := do
  let z ← k 0
  return ⟨⟨z, z, z, z⟩, z, z, z⟩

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

def take50 (st : List Wire) (z : Wire) : SemM Node := do
  let atW := fun i => st.getD i z
  return ⟨⟨atW 0, atW 1, atW 2, atW 3⟩, atW 4, atW 5, ← andW (atW 6) (← k 65535)⟩

def framedLoop : List Part → SemM (List Part)
  | [] => pure []
  | p :: ps => do
    let lenW ← k p.1
    let rest ← framedLoop ps
    return (8, [lenW]) :: p :: rest

def framed (label : String) (parts : List Part) : SemM (List Part) := do
  let lp ← literalPart label
  framedLoop (lp :: parts)

def absorbBlockM (words : Array Wire) (z : Wire) (i : Nat) (last : W .mask) :
    List Nat → Array Wire → SemM (Array Wire)
  | [], blk => pure blk
  | j :: rest, blk => do
    let x := words[17 * i + j]?.getD z
    let w ← if j == 16 then xorW x (← muxW last (← constW 0x8000000000000000#64) z) else pure x
    absorbBlockM words z i last rest (blk.push w)

def absorbLoop (words : Array Wire) (z len : Wire) :
    List Nat → List Wire → Node → SemM Node
  | [], _, out => pure out
  | i :: rest, st, out => do
    let active ← ltW (← k (i * 136)) len
    let last ← leW len (← k ((i + 1) * 136))
    let blk ← absorbBlockM words z i last (List.range 17) #[]
    let st' ← permW (← xorL blk.toList st)
    let out' ← selectM active (← take50 st' z) out
    absorbLoop words z len rest st' out'

def absorbM (parts : List Part) (len : Wire) : SemM Node := do
  let (size, packed) ← packParts parts
  let words := packed.toArray
  let z ← k 0
  let st := List.replicate 25 z
  let out ← take50 st z
  absorbLoop words z len (List.range ((size + 135) / 136)) st out

def rawM (parts : List Part) : SemM Node := do
  let n := parts.foldl (fun i p => i + p.1) 1
  absorbM (parts ++ [(1, [← k 31])]) (← k n)

def hash32FramedM (label : String) (parts : List Part) : SemM DW := do
  return (← rawM (← framed label parts)).lo

def chunksWordLoop (tailWords : List Wire) (z : Wire) (inside first second : W .mask) :
    Nat → List Wire → Array Wire → SemM (Array Wire)
  | _, [], acc => pure acc
  | j, w :: ws, acc => do
    let t2 ← muxW second (tailWords.getD (j + 4) z) z
    let t ← muxW first (tailWords.getD j z) t2
    let v ← muxW inside w t
    chunksWordLoop tailWords z inside first second (j + 1) ws (acc.push v)

def chunksLoop (base count : Wire) (capacity : Nat) (tailWords : List Wire) (z : Wire) :
    List Nat → Array Wire → SemM (Array Wire)
  | [], body => pure body
  | i :: rest, body => do
    let pos ← k i
    let inside ← ltW pos count
    let first ← eqW pos count
    let second ← eqW pos (← addKW count 1#64)
    let d ← if i < capacity then readD (← addKW base (BitVec.ofNat 64 (2 * i)))
      else pure (⟨z, z, z, z⟩ : DW)
    let body' ← chunksWordLoop tailWords z inside first second 0 d.wires body
    chunksLoop base count capacity tailWords z rest body'

def chunksM (label : String) (parts : List Part) (base count : Wire)
    (capacity : Nat) (suffix : Option Node) : SemM Node := do
  let bytes ← shlW count 5
  let pre := (← framed label parts) ++ [(8, [bytes])]
  let rest ← match suffix with
    | none => pure []
    | some d => pure [(8, [← k 50]), (50, limbs d)]
  let (tailLen, tailWords) ← packParts (rest ++ [(1, [← k 31])])
  let n := pre.foldl (fun i p => i + p.1) tailLen
  let z ← k 0
  let body ← chunksLoop base count capacity tailWords z (List.range (capacity + 2)) #[]
  absorbM (pre ++ [(body.size * 8, body.toList)]) (← addKW bytes (BitVec.ofNat 64 n))

def quadBlkLoop (ws : Array Wire) (z : Wire) : List Nat → Array Wire → SemM (Array Wire)
  | [], blk => pure blk
  | i :: rest, blk => do
    let prev ← shrW (ws[i - 1]?.getD z) 8
    let cur ← shlW (ws[i]?.getD z) 56
    let w ← xorW prev cur
    quadBlkLoop ws z rest (blk.push w)

/-- Exact `quad_node_hash([c0, c1, c2, c3])` in one `permW` call (`"DRGPQN1" || 128 B || 0x1F ^ 0x80`). -/
def quadNodeM (c0 c1 c2 c3 : DW) : SemM DW := do
  let z ← k 0
  let ws : Array Wire := #[c0.a, c0.b, c0.c, c0.d, c1.a, c1.b, c1.c, c1.d,
                           c2.a, c2.b, c2.c, c2.d, c3.a, c3.b, c3.c, c3.d]
  let tag ← constW poolNodeTagWord
  let w0 ← xorW tag (← shlW (ws[0]?.getD z) 56)
  let blk ← quadBlkLoop ws z (List.range' 1 15) #[w0]
  let pad ← constW poolNodePadWord
  let w16 ← xorW (← shrW (ws[15]?.getD z) 8) pad
  let st ← permW ((blk.push w16).toList ++ List.replicate 8 z)
  return ⟨st.getD 0 z, st.getD 1 z, st.getD 2 z, st.getD 3 z⟩

/-! ## `FlowClear` Leaf Encoding & Depth-24 Packed `Pending.take` Regions -/

/-- Exact `digest50("solana-squared.flow-waiting/v1", [escrow (32 B), clear.to_bytes() (33 B)])`. -/
def pendingLeafM (escrow : DW) (tick price size kBuy kSell : Wire) : SemM Node := do
  let w0 ← orW tick (← shlW price 8)
  let w1 ← orW (← shrW price 56) (← shlW size 8)
  let w2 ← orW (← shrW size 56) (← shlW kBuy 8)
  let w3 ← orW (← shrW kBuy 56) (← shlW kSell 8)
  let w4 ← shrW kSell 56
  rawM (← framed "solana-squared.flow-waiting/v1" [(32, escrow.wires), (33, [w0, w1, w2, w3, w4])])

/-- Region 11 (`ncarry = 10`): verifies one canonical depth-24 binary Merkle frontier append
`oldFp (at idx) + carry -> newFp (at idx + 1)` using `DirectoryIndex.pairM 27` (`DOMAIN_NODE = 0x1B`).
Enforces `oldSlot = 0^50` wherever bit `l` of `idx` is `0`, and `active = 0 ∧ idx = 0` at `rem = 0`. -/
def pendingPushProg : SemM Wire := do
  let oldFp ← arg0W .u64
  let newFp ← arg1W .u64
  let rem : Wire := ⟨2⟩
  let idx : Wire := ⟨3⟩
  let active : Wire := ⟨4⟩
  let carry := nodeAt 5
  let zero ← k 0
  let one ← k 1
  let zNode ← zeroNodeM
  let more ← neZeroW rem
  let last ← ~w more
  let oldSlot ← readNode (← muxW more oldFp (← k 20))
  let newSlot ← readNode (← muxW more newFp (← k 20))
  let actMask ← neZeroW active
  let bit ← bit0W idx
  let zeroBit ← ~w bit
  whenW (← andW more zeroBit) (sameNode oldSlot zNode)
  let carryBit ← andW actMask bit
  let storeHere ← andW actMask zeroBit
  let wantNew ← selectM carryBit zNode (← selectM storeHere carry oldSlot)
  whenW more (sameNode newSlot wantNew)
  let merged ← pairM 27 oldSlot carry
  let nextCarry ← selectM carryBit merged carry
  let nextActive ← muxW carryBit one zero
  let rem' ← rem -w one
  let idx' ← shrW idx 1
  let oldFp' ← addKW oldFp 4#64
  let newFp' ← addKW newFp 4#64
  let _ ← withGuard more
    (callW (← k pendingPushId) oldFp' newFp' ([rem', idx', nextActive] ++ limbs nextCarry))
  whenW last (do
    requireEqW active zero
    requireEqW idx zero)
  return zero

/-- Region 12 (`ncarry = 15`): verifies canonical binary frontier `fp` at `idx < 2^24` and
computes its exact depth-24 root (`pending_climb`), returning a cons pointer to `(loPtr, hiPtr)`. -/
def pendingFinalizeProg : SemM Wire := do
  let fp ← arg0W .u64
  let rem ← arg1W .u64
  let idx : Wire := ⟨2⟩
  let acc := nodeAt 3
  let emp := nodeAt 10
  let zero ← k 0
  let one ← k 1
  let zNode ← zeroNodeM
  let more ← neZeroW rem
  let last ← ~w more
  let slot ← readNode (← muxW more fp (← k 20))
  let bit ← bit0W idx
  whenW (← andW more (← ~w bit)) (sameNode slot zNode)
  let pLeft ← pairM 27 slot acc
  let pRight ← pairM 27 acc emp
  let acc' ← selectM bit pLeft pRight
  let emp' ← pairM 27 emp emp
  let fp' ← addKW fp 4#64
  let rem' ← rem -w one
  let idx' ← shrW idx 1
  let next ← withGuard more
    (callW (← k pendingFinalizeId) fp' rem' ([idx'] ++ limbs acc' ++ limbs emp'))
  let done ← withGuard last (do
    requireEqW idx zero
    let l ← allocD acc.lo
    let r ← allocD ⟨acc.e, acc.f, acc.g, zero⟩
    consAllocW l.fromHashPtr r.fromHashPtr)
  muxW more next done.fromConsPtr

/-- Region 10 (`ncarry = 3`): walks `suffixRem` remaining pending leaves `[L_{idx+1}, ..., L_{len-1}]`,
pushing each leaf identically onto both `preFp` (at `idxPre`) and `postFp` (at `idxPre - 1`).
Each arena record spans 6 cells (even alignment): `cells 0..3 = leaf : Node`, `cell 4 = (nextPreFp, nextPostFp)`. -/
def pendingSuffixProg : SemM Wire := do
  let recPtr ← arg0W .u64
  let suffixRem ← arg1W .u64
  let idxPre : Wire := ⟨2⟩
  let preFp : Wire := ⟨3⟩
  let postFp : Wire := ⟨4⟩
  let zero ← k 0
  let one ← k 1
  let more ← neZeroW suffixRem
  let last ← ~w more
  let leaf ← readNode (← muxW more recPtr (← k 20))
  let nextFps ← consReadW (← muxW more (← addKW recPtr 4#64) (← k 30)).toConsPtr
  let nextPreFp := nextFps.1
  let nextPostFp := nextFps.2
  let next ← withGuard more (do
    requireLtW zero idxPre
    requireLtW idxPre (← k pendingCap)
    let idxPost ← idxPre -w one
    let _ ← callW (← k pendingPushId) preFp nextPreFp ([← k pendingDepth, idxPre, one] ++ limbs leaf)
    let _ ← callW (← k pendingPushId) postFp nextPostFp ([← k pendingDepth, idxPost, one] ++ limbs leaf)
    callW (← k pendingSuffixId) (← addKW recPtr 6#64) (← suffixRem -w one)
      [← addKW idxPre 1#64, nextPreFp, nextPostFp])
  let done ← withGuard last (consAllocW preFp postFp)
  muxW more next done.fromConsPtr

def finalizeFrontierM (fp count : Wire) : SemM Node := do
  let zNode ← zeroNodeM
  let ptr ← callW (← k pendingFinalizeId) fp (← k pendingDepth)
    ([count] ++ limbs zNode ++ limbs zNode)
  let (l, r) ← consReadW ptr.toConsPtr
  let lo ← readD l
  let hi ← readD r
  return ⟨lo, hi.a, hi.b, hi.c⟩

/-! ## Compact Dynamic-Depth (12/20) Note Frontier & Live `View` Commitment -/

structure Tree where
  depth : Wire
  root : Node
  next : Wire

def treeCommitM (t : Tree) : SemM Node := do
  rawM (← framed "solana-squared.global-nullifiers/v1" [(8, [t.depth]), (50, limbs t.root), (8, [t.next])])

def frontierRowReadM (ptr digit : Wire) (z : DW) : List Nat → Array DW → SemM (Array DW)
  | [], row => pure row
  | i :: rest, row => do
    let cell ← readD (← addKW ptr (BitVec.ofNat 64 (2 * i)))
    let w ← muxD (← ltW (← k i) digit) cell z
    frontierRowReadM ptr digit z rest (row.push w)

def frontierRowsM (base : Wire) (z : DW) : Nat → Wire → Wire → Array (Array DW) → SemM (Wire × Array (Array DW))
  | 0, _, count, left => pure (count, left)
  | rem + 1, cur, count, left => do
    let digit ← andW cur (← k 3)
    let ptr ← base +w (← shlW count 1)
    let row ← frontierRowReadM ptr digit z [0, 1, 2] #[]
    let count' ← count +w digit
    let cur' ← shrW cur 2
    frontierRowsM base z rem cur' count' (left.push row)

def frontierM (base next : Wire) (z : DW) : SemM (Array (Array DW) × Node) := do
  let (count, left) ← frontierRowsM base z frontierRows next z.a #[]
  let small ← ltW next (← k (4 ^ initialDepth))
  let h ← chunksM "solana-squared.shielded-notes/v1" [(4, [next])] base count (3 * initialDepth) none
  let wide ← chunksM "solana-squared.shielded-notes/v1" [(8, [next])] base count (3 * frontierRows) none
  return (left, ← selectM small h wide)

def viewM (tree : Node) (t : Tree) (base n reserve0 reserve1 present : Wire)
    (pending : Node) : SemM DW := do
  let someReserve ← neZeroW (← orW reserve0 reserve1)
  let reserve ← rawM (← framed "solana-squared.flow-reserve/v1" [(50, limbs tree), (16, [reserve0, reserve1])])
  let b ← selectM someReserve reserve tree
  let escrows ← rawM (← framed "solana-squared.flow-pending/v2" [(50, limbs b), (50, limbs pending)])
  let growing ← selectM (← neZeroW present) escrows b
  let global ← treeCommitM t
  return (← chunksM "solana-squared.shielded/v3" [(50, limbs growing)] base n 256 (some global)).lo

def frontierPushLoop (z : DW) (three : Wire) :
    List Nat → DW → W .mask → Wire → Array (Array DW) → SemM (DW × W .mask × Array (Array DW))
  | [], carry, active, _, out => pure (carry, active, out)
  | l :: rest, carry, active, curNext, out => do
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
    let out' := out.set! l #[n0, n1, n2]
    let carry' ← muxD is3 parent carry
    let curNext' ← shrW curNext 2
    frontierPushLoop z three rest carry' is3 curNext' out'

def frontierPushM (next : Wire) (left : Array (Array DW)) (cm z : DW) : SemM (Wire × Array (Array DW)) := do
  neZeroD cm z
  let active ← neZeroW (← k 1)
  let three ← k 3
  let (carry, activeEnd, out0) ← frontierPushLoop z three (List.range pool5Depth) cm active next left
  let out := out0.set! pool5Depth #[← muxD activeEnd carry z, z, z]
  let next' ← addKW next 1#64
  return (next', out)

def frontierRootLoop (left : Array (Array DW)) (z : DW) (three : Wire) :
    List Nat → DW → DW → Wire → SemM (DW × DW)
  | [], acc, early, _ => pure (acc, early)
  | l :: rest, acc, early, cur => do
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
    let acc' ← quadNodeM c0 c1 c2 c3
    let early' := if l + 1 == initialDepth then acc' else early
    let cur' ← shrW cur 2
    frontierRootLoop left z three rest acc' early' cur'

def frontierRootM (next : Wire) (left : Array (Array DW)) (z : DW) : SemM DW := do
  let three ← k 3
  let (acc, early) ← frontierRootLoop left z three (List.range pool5Depth) z z next
  let full := (left[pool5Depth]?.getD #[z, z, z])[0]?.getD z
  let wide ← muxD (← eqW next (← k pool5Cap)) full acc
  muxD (← ltW next (← k (4 ^ initialDepth))) early wide

def sameRowM : List (DW × DW) → SemM Unit
  | [] => pure ()
  | (x, y) :: rest => do
    sameD x y
    sameRowM rest

def sameGridM : List (Array DW × Array DW) → SemM Unit
  | [] => pure ()
  | (a, b) :: rest => do
    sameRowM (a.toList.zip b.toList)
    sameGridM rest

/-! ## Region 9: `FlowSelfSettle` Entry (`StateAbi ⟨4, 17⟩`, `boundKey` head `23`) -/

def frontAt : Nat := 32
def postAt : Nat := frontAt + 6 * frontierRows
def anchorsAt : Nat := postAt + 6 * frontierRows

/-- Verify `FlowCollectTerms`, `tx`, `FlowSelfSettle.selfKey` child proof, packed `Pending.take`,
note-tree push of `[moneyCm, goodsCm]`, anchor window update, and live `View` transition. -/
def transitionM (tx account inst post : DW) : SemM Unit := do
  let zero ← k 0
  let one ← k 1
  let z : DW := ⟨zero, zero, zero, zero⟩
  let (childBase, asset) ← consReadW (← k 7).toConsPtr
  let salt ← readD (← k 8)
  let vk ← readD (← k 10)
  let venue ← readD (← k 12)
  let selfSettleDesc ← readD (← k 14)
  let (next, n) ← consReadW (← k 16).toConsPtr
  let (depth, nfNext) ← consReadW (← k 17).toConsPtr
  let (idx, suffixLen) ← consReadW (← k 18).toConsPtr
  let (reserve0, reserve1) ← consReadW (← k 19).toConsPtr
  let nfRoot ← readNode (← k 20)
  let prePending ← readNode (← k 24)
  let (preFp0, preFp1) ← consReadW (← k 30).toConsPtr
  let (suffixPtr, _) ← consReadW (← k 31).toConsPtr
  -- 1. Verify pinned `FlowCollectTerms` (`dwAt 6`)
  requireLtW zero asset
  neZeroD vk z
  neZeroD venue z
  neZeroD selfSettleDesc z
  let terms ← chainM z [⟨← constW tagPool5FlowCollect, asset, ← k startDepth, ← k maxDepth⟩,
    vk, venue, selfSettleDesc]
  sameD terms (dwAt 6)
  -- 2. Verify transaction opening: `Opening { exits: [], keys: [account] }`
  let expectedTx ← chainM z [← hashD salt z, account]
  sameD expectedTx tx
  -- 3. Verify bounds & open pre-state `View` (`present = 1` required)
  requireLeW (← k startDepth) depth
  requireLeW depth (← k maxDepth)
  requireLtW zero nfNext
  requireLeW n (← k 256)
  requireLeW next (← k (pool5Cap - 2))
  requireLtW idx (← k pendingCap)
  requireLtW suffixLen (← k pendingCap)
  let postLen ← idx +w suffixLen
  let preLen ← addKW postLen 1#64
  requireLtW preLen (← k pendingCap)
  let t : Tree := ⟨depth, nfRoot, nfNext⟩
  let (leftArr, preTree) ← frontierM (← k frontAt) next z
  let base ← k anchorsAt
  sameD (← viewM preTree t base n reserve0 reserve1 one prePending) (dwAt 2)
  -- 4. Compute exact `scope(inst, account)` and `flow_self_settle_binding(scope)`
  let scope ← hash32FramedM "solana-squared.shielded-scope/v1" [(32, inst.wires), (32, account.wires)]
  let binding ← hash32FramedM "solana-squared.flow-self-settle/v1" [(32, scope.wires)]
  -- 5. Invoke `TransparentMachine` region `0` on `childBase` (`flow_self_settle/verifier.desc`)
  requireLtW zero childBase
  let out ← childM childBase
  sameD selfSettleDesc (← fourM (fun i => wordM out (0 + i)) 0)
  -- Bind all 29 public words of `FlowSelfSettle.selfPublics` + 4 context words (`binding`)
  sameD venue (← fourM (fun i => wordM out (nameWords + i)) 0)
  sameD z (← fourM (fun i => wordM out (nameWords + i)) 4)
  sameD ⟨asset, zero, zero, zero⟩ (← fourM (fun i => wordM out (nameWords + i)) 8)
  let tick ← wordM out (nameWords + 12)
  let price ← wordM out (nameWords + 13)
  let size ← wordM out (nameWords + 14)
  let kBuy ← wordM out (nameWords + 15)
  let kSell ← wordM out (nameWords + 16)
  requireLtW tick (← k 128)
  requireLtW zero price
  requireLtW zero size
  requireLeW kBuy (← k 256)
  requireLeW kSell (← k 256)
  let escrowCm ← fourM (fun i => wordM out (nameWords + i)) 17
  let moneyCm ← fourM (fun i => wordM out (nameWords + i)) 21
  let goodsCm ← fourM (fun i => wordM out (nameWords + i)) 25
  neZeroD escrowCm z
  neZeroD moneyCm z
  neZeroD goodsCm z
  sameD binding (← fourM (fun i => wordM out (nameWords + i)) 29)
  -- 6. Exact packed `Pending.take` on depth-24 `flow-pending/v2` tree
  let leafOld ← pendingLeafM escrowCm tick price size kBuy kSell
  let _ ← callW (← k pendingPushId) preFp0 preFp1 ([← k pendingDepth, idx, one] ++ limbs leafOld)
  let idxAfter ← addKW idx 1#64
  let finalPtr ← callW (← k pendingSuffixId) suffixPtr suffixLen [idxAfter, preFp1, preFp0]
  let (finalPreFp, finalPostFp) ← consReadW finalPtr.toConsPtr
  let finalizedPre ← finalizeFrontierM finalPreFp preLen
  sameNode finalizedPre prePending
  let postPending ← finalizeFrontierM finalPostFp postLen
  let presentPost ← muxW (← neZeroW postLen) one zero
  -- 7. Push `[moneyCm, goodsCm]` into dynamic-depth quad frontier & append new anchor
  let (next1, left1) ← frontierPushM next leftArr moneyCm z
  let (next2, left2) ← frontierPushM next1 left1 goodsCm z
  let (claimed, postTree) ← frontierM (← k postAt) next2 z
  sameGridM (left2.toList.zip claimed.toList)
  let newRoot ← frontierRootM next2 left2 z
  sameD newRoot (← readD (← base +w (← shlW n 1)))
  let full ← eqW n (← k 256)
  let newBase ← muxW full (← addKW base 2#64) base
  let count ← muxW full n (← addKW n 1#64)
  -- 8. Commit post-state `View` (preserving `t` and `reserve`)
  let postState ← viewM postTree t newBase count reserve0 reserve1 presentPost postPending
  sameD postState post

def publishM (t : Wire) : List Wire → SemM Wire
  | [] => pure t
  | x :: xs => do
    let tail ← publishM t xs
    return (← consAllocW x tail).fromConsPtr

/-- Region 9 entry (`StateAbi ⟨4, 17⟩`, `boundKey` head `23`): publishes zero net public movement
`(d0 = 0, d1 = 0)` and binds `(opKind = 3, tx, nonce, slot, account, inst)`. -/
def entryProg : SemM Wire := do
  let zero ← k 0
  let tx ← readD (← k 0)
  let account ← readD (← k 2)
  let inst ← readD (← k 4)
  let (nonce, slot) ← consReadW (← k 6).toConsPtr
  let post ← readD (← k 28)
  transitionM tx account inst post
  let rootPtr ← allocD post
  let tail ← publishM zero ([← k opKindFlowSelfSettle, zero, zero] ++ tx.wires ++ [nonce, slot] ++ account.wires ++ inst.wires)
  let ret ← consAllocW rootPtr.fromHashPtr tail
  return ret.fromConsPtr

/-- Complete 13-region `Pool5FlowCollect` (`FlowSelfSettle`) lane-18 `SemBook`. -/
def book : SemBook where
  name := "pool5_flow_collect_leg"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := TransparentMachine.machineBook.srcs ++
    [ SemM.regionC entryId "flow_collect_entry" 1 8 entryProg,
      SemM.regionC pendingSuffixId "flow_collect_suffix" 1 3 pendingSuffixProg,
      SemM.regionC pendingPushId "flow_collect_push" 1 10 pendingPushProg,
      SemM.regionC pendingFinalizeId "flow_collect_finalize" 1 15 pendingFinalizeProg ]

def abi : StateAbi := ⟨4, 17⟩

/-- Emit `pool5_flow_collect_leg.semstate` after checking all region costs, IDs, and port widths. -/
def emit (dest : String) : IO Unit := do
  unless checkBookCosts book && checkUniqueRegionIds book && (chainedRegions book).isEmpty &&
      book.srcs.any (fun src => src.regionId == entryId) &&
      book.regions.all (fun r => decide (SemVmLinks.RegionWF book r)) do
    throw (IO.userError "invalid pool5_flow_collect_leg state book")
  IO.FS.writeBinFile dest (encodeStateBook book abi)

#assert_std_axioms FlowCollectTerms.commit packClearWords quadNodeDg pool5Zero
  pendingLeafM pendingPushProg pendingFinalizeProg pendingSuffixProg finalizeFrontierM
  viewM frontierPushM frontierRootM transitionM entryProg book

end PanZk.Zkvm.SolanaSquared.Pool5FlowCollect
