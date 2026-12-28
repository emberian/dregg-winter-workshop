-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryIndex
import PanZk.Pool.GlobalNullifiers
import PanZk.Zkvm.SolanaSquaredBook.SignedRights
import Dsig.Emit.TurboShake

/-!
# Unified Multi-Asset Shielded Pool (MASP) Bound Child of `ClosingBook`

Lane-18 (`boundProg`, `boundHead 0#64`) + Lane-19 (`rightsProg`, `rightsMark`) `SemBook`
(`StateAbi ⟨4, 17⟩`) for a unified Multi-Asset Shielded Pool (`ShieldedKey::masp`,
`solana-squared.vk.shielded-masp/v1`, `asset = 0`):

- **Disjoint from legacy single-token `Pool5Leg`**: `MaspTerms` uses domain tag
  `tagMaspLeg = 0x5353514d41535031#64` (`"SSQMASP1"`) and `boundKey` with `asset = 0#64`
  (which legacy `Pool5Leg` rejects via `requireLtW zero asset`), ending its shape list with
  `SignedRights.rightsMark` (`⟨27, 0, 0, 0⟩`) so BOTH `ClosingBook` lane 18 (`boundProg`)
  and lane 19 (`rightsProg`) accept it without modifying `ClosingBook` or `Step`.
- **Four operations (`opKind ∈ {0, 1, 2, 3}`):**
  - `0` (`Renew`): Private transfer/merge of **any** asset in the MASP (`pubAsset = 0`,
    `pubOut = 0`, `d0 = 0`, `d1 = 0`, `tx = tx_of(salt, [], [account])`).
  - `1` (`Exit`): Native SOL exit to L1 (`pubAsset = 0`, `pubOut = amt0 + fee`,
    `d0 = -(amt0 + fee)`, `d1 = 0`).
  - `2` (`SolPay`): Native SOL payment in any `Step` transaction (`pubAsset = 0`,
    `pubOut = amt0`, `d0 = -amt0`, `d1 = 0`).
  - `3` (`RightPay`): **Arbitrary non-native multi-asset payment** for ANY `(home, kind)`
    bearer right / multi-asset issuer (`DRGRIGHT/v1`, bit 63 set): computes
    `rightAsset = (rightVkM home kind 0).a` in-circuit, binds `pubAsset = ⟨rightAsset, 0, 0, 0⟩`
    and `pubOut = amt0` into the `Pool5Spend` child proof, verifies that `tx` is a genuine
    `RightsTx` ending with `SignedRights.rightsHome` whose `saltBlocks` record commits
    `(account, chain [home, ⟨kind, -amt0, 0, 0⟩])`, and emits `d0 = 0, d1 = 0` so
    `ClosingBook` lane 18 (`boundProg`) and lane 19 (`rightsProg`) atomically close and
    conserve unboundedly many distinct assets on ONE unified MASP account.
-/

namespace PanZk.Zkvm.SolanaSquared.MaspLeg

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.DirectoryIndex (Node checkCanonicalM pairM selectM)

set_option autoImplicit false

abbrev Wire := W .u64

def tagMaspLeg : Word := 0x5353514d41535031#64  -- "SSQMASP1"
def entryId : Nat := 9
def pathId : Nat := 10
def txChainId : Nat := 11
def startDepth : Nat := 16
def maxDepth : Nat := 40
def initialDepth : Nat := 12
def pool5Depth : Nat := 20
def frontierRows : Nat := pool5Depth + 1
def pool5Cap : Nat := 4 ^ pool5Depth
def amountLimit : Nat := 2 ^ 62
def maxRightsOwners : Nat := 4
def maxRightsNames : Nat := 37 -- 4 owners + 32 cells + 1 rightsHome

/-- Terms committed under `markedKey H shapes terms 0#64` (`boundHead 0#64`, trailing `rightsMark`). -/
structure MaspTerms where
  maspKey : Dg
  pool5Desc : Dg
  wideDesc : Dg

def MaspTerms.commit (H : Comp) (t : MaspTerms) : Dg :=
  chain H [⟨tagMaspLeg, 0#64, BitVec.ofNat 64 startDepth, BitVec.ofNat 64 maxDepth⟩,
    t.maspKey, t.pool5Desc, t.wideDesc]

/-- `"DRGPQN1"` packed little-endian in bytes `0..7` (byte 7 = 0). -/
def poolNodeTagWord : Word := 0x00314e5150475244#64
/-- Domain byte `0x1F` XOR final padding `0x80` at byte 135 (byte 7 of word 16). -/
def poolNodePadWord : Word := 0x9f00000000000000#64

private def poolNodeTagBytes : List UInt8 := "DRGPQN1".toUTF8.toList

private def bytesOfWord (w : Word) : List UInt8 :=
  (List.range 8).map fun i => UInt8.ofNat ((w.toNat >>> (8 * i)) % 256)

private def wordOfBytes (bs : List UInt8) (off : Nat) : Word :=
  BitVec.ofNat 64 <| (List.range 8).foldl (fun acc i => acc + (bs.getD (off + i) 0).toNat * 256 ^ i) 0

/-- Pure `Dg` quad-node hash matching `dreggference_wire::pool5::quad_node_hash`. -/
def quadNodeDg (c0 c1 c2 c3 : Dg) : Dg :=
  let msg := poolNodeTagBytes ++ (c0.words ++ c1.words ++ c2.words ++ c3.words).flatMap bytesOfWord
  let out := Dsig.Emit.turboShake256List msg 0x1F 32
  ⟨wordOfBytes out 0, wordOfBytes out 8, wordOfBytes out 16, wordOfBytes out 24⟩

def xorL : List Wire → List Wire → SemM (List Wire)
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

def eqDM' (a b : DW) : SemM (W .mask) := do
  let ab ← (← eqW a.a b.a) &&w (← eqW a.b b.b)
  let cd ← (← eqW a.c b.c) &&w (← eqW a.d b.d)
  ab &&w cd

def neZeroD (a z : DW) : SemM Unit := do
  requireW (← ~w (← eqDM' a z))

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

/-! ## Global nullifier sorted-gap tree (depth `16..40`, auto-doubling) -/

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

def ltLimbsM : List (Wire × Wire) → W .mask → SemM (W .mask)
  | [], r => pure r
  | (x, y) :: rest, r => do
    let r' ← orW (← ltW x y) (← andW (← eqW x y) r)
    ltLimbsM rest r'

def ltNode (a b : Node) : SemM (W .mask) := do
  let r0 ← ltW a.lo.a b.lo.a
  ltLimbsM ((limbs a).tail.zip (limbs b).tail) r0

def keyM (nf : DW) : SemM Node := do
  let x ← rawM [← literalPart "DRG-GNF/v1", (32, nf.wires)]
  let top ← shrW x.g 8
  let wrap ← leW (← k 254) top
  let g ← addKW x.g 256#64
  return { x with g := ← muxW wrap (← g -w (← k (254 * 256))) g }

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

/-- Region `10`: shared-sibling canonical `D50` Merkle update path for `GlobalNullifiers`. -/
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

def growLookupM (depth : Wire) : List Nat → Wire → Node → SemM (Wire × Node)
  | [], cap, empty => pure (cap, empty)
  | i :: rest, cap, empty => do
    let hit ← eqW depth (← k i)
    let cap' ← muxW hit (← k (2 ^ i)) cap
    let empty' ← selectM hit (← emptyM i) empty
    growLookupM depth rest cap' empty'

def growM (t : Tree) : SemM Tree := do
  requireLeW (← k startDepth) t.depth
  requireLeW t.depth (← k maxDepth)
  requireLtW (← k 0) t.next
  let cap0 ← k (2 ^ startDepth)
  let empty0 ← emptyM startDepth
  let (cap, empty) ← growLookupM t.depth (List.range' (startDepth + 1) (maxDepth - startDepth)) cap0 empty0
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

/-! ## Compact dynamic frontier (`4^12 .. 4^20`) & 256-anchor window -/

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

/-! ## Region `11`: `RightsTx` account-list chain ending at `rightsHome` -/

/-- Region `11`: verifies that `rem ≥ 1` account digests at `p` chain from `acc` to `wantTx`,
and that the final account digest equals `wantLast` (`SignedRights.rightsHome`). -/
def txChainProg : SemM Wire := do
  let p ← arg0W .u64
  let rem ← arg1W .u64
  let acc : DW := dwAt 2
  let wantLast : DW := dwAt 6
  let wantTx : DW := dwAt 10
  let zero ← k 0
  let one ← k 1
  requireLtW zero rem
  let cur ← readD p
  let acc' ← hashD acc cur
  let rem' ← rem -w one
  let more ← neZeroW rem'
  let self ← k txChainId
  let q ← addKW p 2#64
  let _ ← withGuard more (callW self q rem' (acc'.wires ++ wantLast.wires ++ wantTx.wires))
  let last ← ~w more
  let _ ← withGuard last (do
    sameD cur wantLast
    sameD acc' wantTx
    pure zero)
  pure zero

/-! ## Arena Layout & Multi-Asset `RightPay` Witness Checking -/

def frontAt : Nat := 34
def postAt : Nat := frontAt + 6 * frontierRows
def anchorsAt : Nat := postAt + 6 * frontierRows
def proofAt : Nat := anchorsAt + 2 * 257
def runCells : Nat := 10 + 8 * maxDepth
def rightsAt : Nat := proofAt + 2 * runCells          -- 1460 (even)
def rightsPairsAt : Nat := rightsAt + 6               -- 1466 (even), 4 owners * 4 cells = 16 cells
def rightsNamesAt : Nat := rightsPairsAt + 16         -- 1482 (even), up to 37 names * 2 cells

/-- Pure `rightsHome` computation matching `SignedRights.rightsHome H` (`homeOf false ⟨28,0,0,0⟩ 0 0 0`). -/
def rightsHomeM (z : DW) : SemM DW := do
  let rk ← k 28
  let tp ← k 5
  chainM z [⟨rk, z.a, z.a, z.a⟩, z, z, ⟨tp, z.a, z.a, z.a⟩]

/-- Fold the bounded `RightsTx` owner-record (`1 ≤ numOwners ≤ 4`) into `rightsSalt` and enforce
that slot `maspOwnerIdx` binds `(account, myRights)`. -/
def rightsSaltLoop (account myRights : DW) (numOwners maspOwnerIdx : Wire) (isRightPay : W .mask) :
    List Nat → DW → SemM DW
  | [], acc => pure acc
  | j :: rest, acc => do
    let ownerJ ← readD (← k (rightsPairsAt + 4 * j))
    let digestJ ← readD (← k (rightsPairsAt + 4 * j + 2))
    let jW ← k j
    let active ← ltW jW numOwners
    let step1 ← hashD acc ownerJ
    let step2 ← hashD step1 digestJ
    let acc' ← muxD active step2 acc
    let isMe ← andW isRightPay (← eqW jW maspOwnerIdx)
    whenW isMe (do
      sameD ownerJ account
      sameD digestJ myRights)
    rightsSaltLoop account myRights numOwners maspOwnerIdx isRightPay rest acc'

/-- Core transition check for all 4 MASP operations (`Renew`, `Exit`, `SolPay`, `RightPay`). -/
def transitionM (tx account inst post : DW) (opKind amt0 fee outExit pubOut : Wire)
    (isRenew isExit isSolPay isRightPay : W .mask) : SemM Unit := do
  let zero ← k 0
  let one ← k 1
  let z : DW := ⟨zero, zero, zero, zero⟩
  let (childBase, sentinel) ← consReadW (← k 9).toConsPtr
  let recipient ← readD (← k 10)
  let salt ← readD (← k 12)
  let smallDesc ← readD (← k 14)
  let wideDesc ← readD (← k 30)
  let (next, n) ← consReadW (← k 16).toConsPtr
  let (depth, nfNext) ← consReadW (← k 17).toConsPtr
  let (anchorIdx, present) ← consReadW (← k 18).toConsPtr
  let (reserve0, reserve1) ← consReadW (← k 19).toConsPtr
  let root ← readNode (← k 20)
  let pending ← readNode (← k 24)
  let maspVk ← readD (← k 28)
  -- MASP terms pin `sentinel = 0` (`MASP_ASSET`), domain-separated from legacy v5 (`asset > 0`).
  requireEqW sentinel zero
  neZeroD smallDesc z
  neZeroD wideDesc z
  let terms ← chainM z [⟨← constW tagMaspLeg, zero, ← k startDepth, ← k maxDepth⟩, maspVk, smallDesc, wideDesc]
  sameD terms (dwAt 6)
  requireLeW present one
  requireLeW n (← k 256)
  requireLtW anchorIdx n
  requireLeW next (← k (pool5Cap - 3))
  let t : Tree := ⟨depth, root, nfNext⟩
  let (leftArr, preTree) ← frontierM (← k frontAt) next z
  let base ← k anchorsAt
  sameD (← viewM preTree t base n reserve0 reserve1 present pending) (dwAt 2)
  -- Validate `opKind ∈ {0=Renew, 1=Exit, 2=SolPay, 3=RightPay}` & amounts
  requireLtW opKind (← k 4)
  let lim ← k amountLimit
  whenW isRenew (do
    requireEqW amt0 zero
    requireEqW fee zero)
  whenW isExit (do
    requireLtW amt0 lim
    requireLtW fee lim
    requireLtW zero outExit
    requireLtW outExit lim)
  whenW (← orW isSolPay isRightPay) (do
    requireLtW zero amt0
    requireLtW amt0 lim
    requireEqW fee zero)
  -- Recompute transaction digest for `Renew` and `Exit`
  let eight ← k 8
  let exitDue ← hashD recipient (← hashD z (← hashD ⟨eight, amt0, zero, zero⟩ z))
  let txDue ← muxD isExit exitDue z
  let expectedTx ← chainM z [← hashD salt txDue, account]
  whenW (← orW isRenew isExit) (sameD expectedTx tx)
  -- Multi-asset `RightPay` (`opKind = 3`): compute `DRGRIGHT/v1` asset ID & bind `RightsTx`!
  let rightHome ← readD (← k rightsAt)
  let (rightKind, rightsNumber) ← consReadW (← k (rightsAt + 2)).toConsPtr
  let (numOwners, maspOwnerIdx) ← consReadW (← k (rightsAt + 3)).toConsPtr
  let (numNames, _) ← consReadW (← k (rightsAt + 4)).toConsPtr
  let rVk ← rightVkM rightHome rightKind zero
  let pubAssetW0 ← muxW isRightPay rVk.a zero
  let pubAsset : DW := ⟨pubAssetW0, zero, zero, zero⟩
  let negAmt ← zero -w amt0
  let myRights ← chainM z [rightHome, ⟨rightKind, negAmt, zero, zero⟩]
  let saltHead ← hashD z ⟨← k 26, rightsNumber, zero, zero⟩
  let rightsSalt ← rightsSaltLoop account myRights numOwners maspOwnerIdx isRightPay
    (List.range maxRightsOwners) saltHead
  let rHome ← rightsHomeM z
  -- A transaction folds the salt and empty exits block into zero before its account names.
  let rightsTx0 ← chainM z [← hashD rightsSalt z]
  whenW isRightPay (do
    requireLtW zero numOwners
    requireLeW numOwners (← k maxRightsOwners)
    requireLtW maspOwnerIdx numOwners
    requireLtW zero numNames
    requireLeW numNames (← k maxRightsNames)
    let _ ← callW (← k txChainId) (← k rightsNamesAt) numNames (rightsTx0.wires ++ rHome.wires ++ tx.wires)
    pure ())
  -- Exact `scope(inst, account)` & `binding` matching `shielded_note.rs` and `wallet.wasm`
  let scope ← hash32FramedM "solana-squared.shielded-scope/v1" [(32, inst.wires), (32, account.wires)]
  let bRenew ← hash32FramedM "solana-squared.shielded-renew/v1" [(32, scope.wires)]
  let bExit ← hash32FramedM "solana-squared.shielded-exit/v1"
    [(32, scope.wires), (32, recipient.wires), (8, [amt0]), (8, [fee])]
  let bPay ← hash32FramedM "solana-squared.shielded-pay/v1"
    [(32, scope.wires), (32, tx.wires), (8, [amt0])]
  let binding ← muxD isRenew bRenew (← muxD isExit bExit bPay)
  -- Invoke `TransparentMachine` region `0` on `childBase` (`pool5` depth 12 or `pool5_wide` depth 20)
  requireLtW zero childBase
  let out ← childM childBase
  let pool5Desc ← fourM (fun i => wordM out (0 + i)) 0
  let wide ← eqDM' wideDesc pool5Desc
  requireW (← orW wide (← eqDM' smallDesc pool5Desc))
  whenW wide (requireLeW (← k (4 ^ initialDepth)) next)
  -- Bind all 37 public words + 4 context words of `Pool5Spend`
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
  -- Distinct nonzero nullifiers & dynamic frontier + anchor ring + sequential GlobalNullifiers
  neZeroD nf0 z
  neZeroD nf1 z
  requireW (← ~w (← eqDM' nf0 nf1))
  sameD anchor (← readD (← base +w (← shlW anchorIdx 1)))
  let (next1, left1) ← frontierPushM next leftArr cm0 z
  let (next2, left2) ← frontierPushM next1 left1 cm1 z
  let (next3, left3) ← frontierPushM next2 left2 cm2 z
  let (claimed, postTree) ← frontierM (← k postAt) next3 z
  sameGridM (left3.toList.zip claimed.toList)
  let newRoot ← frontierRootM next3 left3 z
  sameD newRoot (← readD (← base +w (← shlW n 1)))
  let full ← eqW n (← k 256)
  let newBase ← muxW full (← addKW base 2#64) base
  let count ← muxW full n (← addKW n 1#64)
  let first ← insertM t nf0 proofAt
  let last ← insertM first nf1 (proofAt + runCells)
  let postState ← viewM postTree last newBase count reserve0 reserve1 present pending
  sameD postState post

def publishM (t : Wire) : List Wire → SemM Wire
  | [] => pure t
  | x :: xs => do
    let tail ← publishM t xs
    return (← consAllocW x tail).fromConsPtr

/-- Region `9`: MASP bound entry publishing all 17 outputs checked by `ClosingBook` lane 18 (`boundProg`).
For `Renew` and `RightPay`, `d0 = 0, d1 = 0` (value in `RightPay` moves via `RightsTx` cells checked
by `ClosingBook` lane 19 `rightsProg`); for `Exit` and `SolPay`, `d0 = -pubOut, d1 = 0`. -/
def entryProg : SemM Wire := do
  let zero ← k 0
  let one ← k 1
  let tx ← readD (← k 0)
  let account ← readD (← k 2)
  let inst ← readD (← k 4)
  let (nonce, slot) ← consReadW (← k 6).toConsPtr
  let (opKind, _) ← consReadW (← k 7).toConsPtr
  let (amt0, fee) ← consReadW (← k 8).toConsPtr
  let post ← readD (← k 32)
  let isRenew ← eqW opKind zero
  let isExit ← eqW opKind one
  let isSolPay ← eqW opKind (← k 2)
  let isRightPay ← eqW opKind (← k 3)
  let outExit ← amt0 +w fee
  let pubOut ← muxW isRenew zero (← muxW isExit outExit amt0)
  let negOut ← zero -w pubOut
  let solMoves ← orW isExit isSolPay
  let d0 ← muxW solMoves negOut zero
  let d1 := zero
  transitionM tx account inst post opKind amt0 fee outExit pubOut isRenew isExit isSolPay isRightPay
  let rootPtr ← allocD post
  let tail ← publishM zero ([opKind, d0, d1] ++ tx.wires ++ [nonce, slot] ++ account.wires ++ inst.wires)
  let ret ← consAllocW rootPtr.fromHashPtr tail
  return ret.fromConsPtr

def book : SemBook where
  name := "masp_spend_leg"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := TransparentMachine.machineBook.srcs ++
    [SemM.regionC entryId "masp_entry" 1 8 entryProg,
     SemM.regionC pathId "masp_path" 1 22 pathProg,
     SemM.regionC txChainId "masp_tx_chain" 1 12 txChainProg]

def abi : StateAbi := ⟨4, 17⟩

def emit (dest : String) : IO Unit := do
  unless checkBookCosts book && checkUniqueRegionIds book && (chainedRegions book).isEmpty &&
      book.srcs.any (fun src => src.regionId == entryId) &&
      book.regions.all (fun r => decide (SemVmLinks.RegionWF book r)) do
    throw (IO.userError "invalid masp_spend_leg state book")
  IO.FS.writeBinFile dest (encodeStateBook book abi)

#assert_std_axioms quadNodeDg pool5Zero MaspTerms.commit hash32FramedM quadNodeM
  keyM growM pathProg insertM treeCommitM frontierPushM frontierRootM
  txChainProg rightsHomeM rightsSaltLoop transitionM entryProg book

end PanZk.Zkvm.SolanaSquared.MaspLeg
