-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryIndex
import PanZk.Pool.GlobalNullifiers
import Dsig.Emit.TurboShake

/-!
# A Pool5 spend as a bound child of ClosingBook

The four arguments name the account terms, including its v5 key and the
Common128 descriptors (depths 12 and 20). The pre/post roots are
`shielded_amm::View` commitments. The child opens 37 public words and
the four context words. Its nullifiers split two gaps in order, so the
second insertion sees the first one's tree. The path region is
independent of slot and of the age of the notes.
-/

namespace PanZk.Zkvm.SolanaSquared.Pool5Leg

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold

set_option autoImplicit false

abbrev Wire := W .u64

open PanZk.Zkvm.SolanaSquared.DirectoryIndex (Node checkCanonicalM pairM selectM)

def tagPool5Leg : Word := 0x53535150354c4547#64
def entryId : Nat := 9
def pathId : Nat := 10
def startDepth : Nat := 16
def maxDepth : Nat := 40
def initialDepth : Nat := 12
def pool5Depth : Nat := 20
def frontierRows : Nat := pool5Depth + 1
def pool5Cap : Nat := 4 ^ pool5Depth
def amountLimit : Nat := 2 ^ 62

structure PoolTerms where
  asset : Word
  key : Dg
  pool5Desc : Dg
  wideDesc : Dg
  /-- What the orders of its flow curve are bound to, and the proof by which an owner settles one that waits (`Pool5FlowCollect`). -/
  venue : Dg
  selfDesc : Dg

def PoolTerms.commit (H : Comp) (t : PoolTerms) : Dg :=
  chain H [⟨tagPool5Leg, t.asset, 16, 40⟩, t.key, t.pool5Desc, t.wideDesc, t.venue, t.selfDesc]

/-- `"DRGPQN1"` packed little-endian in bytes `0..7` (byte 7 = 0). -/
def poolNodeTagWord : Word := 0x00314e5150475244#64
/-- Domain byte `0x1F` XOR final padding `0x80` at byte 135 (byte 7 of word 16). -/
def poolNodePadWord : Word := 0x9f00000000000000#64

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

/-- Precomputed empty subtree roots for levels `0..20`. -/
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

/-- Absorb the exact length in bytes, including the domain byte. Only the
last block gets the final pad bit. A variable tail is zero beyond that block. -/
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

/-- The final variable part is a compact array of 32-byte values, followed
by either nothing or a length-framed 50-byte digest. Put its suffix and the
domain immediately after the live prefix, even at a rate boundary. -/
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

/-- Exact `quad_node_hash([c0, c1, c2, c3])` in ONE `permW` call (`"DRGPQN1" || 128 B || 0x1F ^ 0x80`). -/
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


/-! ## The global nullifier tree -/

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

/-- DRG-GNF/v1, clamping byte 49 to 1 + byte % 254. -/
def keyM (nf : DW) : SemM Node := do
  let x ← rawM [← literalPart "DRG-GNF/v1", (32, nf.wires)]
  let top ← shrW x.g 8
  let wrap ← leW (← k 254) top
  let g ← addKW x.g 256#64
  return { x with g := ← muxW wrap (← g -w (← k (254 * 256))) g }

/-- Computed at emission, beginning at hash_leaf(0^100). -/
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

/-- One old/new path with shared siblings. The last row checks both the
remaining index and the expected old root before exposing the new root. -/
def pathProg : SemM Wire := do
  let p ← arg0W .u64
  let remaining ← arg1W .u64
  let idx : Wire := ⟨2⟩
  let old := nodeAt 3
  let fresh := nodeAt 10
  let want := nodeAt 17
  let z ← k 0
  let more ← neZeroW remaining
  -- At the terminal row use the canonical pre-root as a dummy sibling.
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

/-- slot (two cells), lo and hi (four cells each), then two paths of up
to 40 canonical seven-limb digests. The next slot opens against the cut. -/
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

/-! ## Compact frontier and the ordered anchor window -/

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

/-- Push one non-zero note commitment `cm` into the quad frontier. -/
def frontierPushM (next : Wire) (left : Array (Array DW)) (cm z : DW) : SemM (Wire × Array (Array DW)) := do
  neZeroD cm z
  let active ← neZeroW (← k 1)
  let three ← k 3
  let (carry, activeEnd, out0) ← frontierPushLoop z three (List.range pool5Depth) cm active next left
  -- At exactly 4^20 the final carry is the root, never a zero frontier.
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

/-- Compute the current `DRGPOOL5` Merkle root from `(next, left[21][3])` using exact `pool5Zeros`. -/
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


def frontAt : Nat := 38
def postAt : Nat := frontAt + 6 * frontierRows
def anchorsAt : Nat := postAt + 6 * frontierRows
def proofAt : Nat := anchorsAt + 2 * 257

/-- Check both roots, proof, binding and operation before publishing the result. -/
def transitionM (tx account inst post : DW) (opKind payToken amt0 fee outExit pubOut : Wire)
    (isRenew isExit isTokenPay : W .mask) : SemM Unit := do
  let zero ← k 0
  let one ← k 1
  let z : DW := ⟨zero, zero, zero, zero⟩
  let (childBase, asset) ← consReadW (← k 9).toConsPtr
  let recipient ← readD (← k 10)
  let salt ← readD (← k 12)
  let smallDesc ← readD (← k 14)
  let wideDesc ← readD (← k 30)
  let venue ← readD (← k 34)
  let selfDesc ← readD (← k 36)
  let (next, n) ← consReadW (← k 16).toConsPtr
  let (depth, nfNext) ← consReadW (← k 17).toConsPtr
  let (anchorIdx, present) ← consReadW (← k 18).toConsPtr
  let (reserve0, reserve1) ← consReadW (← k 19).toConsPtr
  let root ← readNode (← k 20)
  let pending ← readNode (← k 24)
  let vk ← readD (← k 28)
  requireLtW zero asset
  neZeroD smallDesc z
  -- A zero `wideDesc` says the account has no depth-20 circuit: what its way out names reads depth 12. Three notes are added,
  -- so its tree ends below `4^12`, and no child can be the wide one (`whenW wide` below asks `4^12 ≤ next`).
  let noWide ← eqDM' wideDesc z
  whenW noWide (requireLeW next (← k (4 ^ initialDepth - 4)))
  let terms ← chainM z [⟨← constW tagPool5Leg, asset, ← k startDepth, ← k maxDepth⟩, vk, smallDesc, wideDesc, venue, selfDesc]
  sameD terms (dwAt 6)
  requireLeW present one
  requireLeW n (← k 256)
  requireLtW anchorIdx n
  requireLeW next (← k (pool5Cap - 3))
  let t : Tree := ⟨depth, root, nfNext⟩
  let (leftArr, preTree) ← frontierM (← k frontAt) next z
  let base ← k anchorsAt
  sameD (← viewM preTree t base n reserve0 reserve1 present pending) (dwAt 2)
  -- 4. Validate opKind ∈ {0=Renew, 1=Exit, 2=Pay}, transaction opening, gains, pub_asset, pub_out, scope, binding
  requireLtW opKind (← k 3)
  let isPay ← eqW opKind (← k 2)
  requireLeW payToken one
  whenW (← ~w isPay) (requireEqW payToken zero)
  let lim ← k amountLimit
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
  let pubAssetW0 ← muxW isTokenPay asset zero
  let pubAsset : DW := ⟨pubAssetW0, zero, zero, zero⟩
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
  -- 5. Invoke `TransparentMachine` region `0` on `childBase` (`pool5/verifier.desc` or `pool5_wide/verifier.desc`)
  requireLtW zero childBase
  let out ← childM childBase
  let pool5Desc ← fourM (fun i => wordM out (0 + i)) 0
  let wide ← eqDM' wideDesc pool5Desc
  requireW (← orW wide (← eqDM' smallDesc pool5Desc))
  whenW wide (requireLeW (← k (4 ^ initialDepth)) next)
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
  let last ← insertM first nf1 (proofAt + 330)
  let postState ← viewM postTree last newBase count reserve0 reserve1 present pending
  sameD postState post

def publishM (t : Wire) : List Wire → SemM Wire
  | [] => pure t
  | x :: xs => do
    let tail ← publishM t xs
    return (← consAllocW x tail).fromConsPtr

/-- Cells 0..15 carry the transaction, place, operation and descriptor.
16..19 are (notes, anchors), (depth, next), (anchor slot, pending flag),
and reserves. 20..27 hold the global and pending roots. 28..29 pin the
v5 key. Cells 30..31 pin the second circuit. Cells 32..33 hold the checked post-state, 34..37 the
venue and the settlement proof of the terms. Compact frontiers and the ordered anchor window follow. -/
def entryProg : SemM Wire := do
  let zero ← k 0
  let one ← k 1
  let tx ← readD (← k 0)
  let account ← readD (← k 2)
  let inst ← readD (← k 4)
  let (nonce, slot) ← consReadW (← k 6).toConsPtr
  let (opKind, payToken) ← consReadW (← k 7).toConsPtr
  let (amt0, fee) ← consReadW (← k 8).toConsPtr
  let post ← readD (← k 32)
  let isRenew ← eqW opKind zero
  let isExit ← eqW opKind one
  let isTokenPay ← neZeroW payToken
  let outExit ← amt0 +w fee
  let pubOut ← muxW isRenew zero (← muxW isExit outExit amt0)
  let negOut ← zero -w pubOut
  let d0 ← muxW isTokenPay zero negOut
  let d1 ← muxW isTokenPay negOut zero
  transitionM tx account inst post opKind payToken amt0 fee outExit pubOut isRenew isExit isTokenPay
  let rootPtr ← allocD post
  let tail ← publishM zero ([opKind, d0, d1] ++ tx.wires ++ [nonce, slot] ++ account.wires ++ inst.wires)
  let ret ← consAllocW rootPtr.fromHashPtr tail
  return ret.fromConsPtr

def book : SemBook where
  name := "pool5_spend_leg"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := TransparentMachine.machineBook.srcs ++
    [SemM.regionC entryId "pool5_entry" 1 8 entryProg,
     SemM.regionC pathId "pool5_path" 1 22 pathProg]

def abi : StateAbi := ⟨4, 17⟩

/-- Emit `pool5_spend_leg.semstate` after validating all region costs, IDs, and port widths. -/
def emit (dest : String) : IO Unit := do
  unless checkBookCosts book && checkUniqueRegionIds book && (chainedRegions book).isEmpty &&
      book.srcs.any (fun src => src.regionId == entryId) &&
      book.regions.all (fun r => decide (SemVmLinks.RegionWF book r)) do
    throw (IO.userError "invalid pool5_spend_leg state book")
  IO.FS.writeBinFile dest (encodeStateBook book abi)

#assert_std_axioms quadNodeDg pool5Zero PoolTerms.commit hash32FramedM quadNodeM
  keyM growM pathProg insertM treeCommitM frontierPushM frontierRootM transitionM entryProg book

end PanZk.Zkvm.SolanaSquared.Pool5Leg
