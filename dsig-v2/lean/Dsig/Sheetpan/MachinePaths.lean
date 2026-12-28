-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Sheetpan.Gen
import Dsig.Spine.BinPcsVerify

/-!
# D12 Machine Common128 Chain opening at Cycle Base

Segment 0 is leafrows, segment 1 the stacked Keccak table. Parameter 0 is
the log number of 32-word lanes in that table, split equally between inputs
and outputs. The 45 consecutive draws have separate lanes even on repeats.
The two 64-entry canopies occupy one shared lane. The transcript and Keccak
calls are registered by the enclosing Base program.
-/

namespace Dsig.Sheetpan.MachinePaths

open Gen
open Dsig.Spine.BinPcsVerify (twBases twiddle point)

set_option autoImplicit false

-- Balance fixed lists so large regions stay within the SPG decoder depth.
private def many {α : Type} (xs : Array α) : Many α := Id.run do
  let mut level := xs.map Many.one
  for _ in [:xs.size] do
    if level.size ≤ 1 then break
    let mut pairs := #[]
    for i in [:((level.size + 1) / 2)] do
      pairs := pairs.push (Many.app (level.getD (2*i) .nil) (level.getD (2*i+1) .nil))
    level := pairs
  return level.getD 0 .nil

private def first := 4
private def draws := 45
private def shared := first + draws
private def height (s : Nat) := 8 - 2*s
private def bitSlot := 256
private def outSlot := 270
private def sibling := 273
private def node := 287
private def children := 303
private def mux := 331
private def indexSlot := 457
private def leafAddr := 471
private def raw := 473
private def delim := 474
private def topBit := 476
private def ordinal := 477
private def num := 480

private def draw (block j : Nat) := 8192 + 17*block + j
private def packed (i : Nat) := 8*(i/5) + i%5

/-! ## Query bits, addresses, domain separation and digest padding -/

private def extractBits (dst shift mask tag : Nat) : TWRow :=
  let op := if shift == 0 then 0 else 2 + 256*shift -- ShiftOp::Srl
  { start := .lit first, count := .lit draws,
    a := { terms := .one { word := .lit (8*raw), op := .lit op } },
    b := { const := .lit mask },
    c := { terms := .one { word := .lit (8*dst) }, const := .lit tag } }

private def pin (start count w v : Nat) : TWRow :=
  { start := .lit start, count := .lit count,
    c := { terms := .one { word := .lit w }, const := .lit v } }

private def route : TWRegion := Id.run do
  let mut rows := #[]
  for i in [:14] do
    rows := rows.push (extractBits (bitSlot+i) i 1 0)
  for s in [:2] do
    let skip := 2*s
    rows := rows.push (extractBits (leafAddr+s) skip (2^(14-skip)-1) (s*2^56))
    for j in [:height s] do
      let shift := skip+j+1
      rows := rows.push (extractBits (indexSlot+8*s+j) shift (2^(14-shift)-1) 0)
  for j in [:15] do
    rows := rows.push (pin first draws (8*(num+j)) j)
  for (slot, v) in [(delim, 0x1a), (delim+1, 0x1b), (topBit, 2^63)] do
    rows := rows.push (pin first draws (8*slot) v)
  for i in [:32] do
    rows := rows.push (pin (first+i) 1 (8*ordinal) i)
  -- The high limb of each four-word digest used as a quintic must vanish.
  for i in [sibling:children] do
    rows := rows.push (pin first draws (8*i+4) 0)
  for i in [:128] do
    rows := rows.push (pin shared 1 (8*i+4) 0)
  return { seg := 0, laneVars := 8, wordVars := 12, rows := many rows }

/-! ## Two fiber folds and the elided symbol -/

private def slot (i : Nat) : TLin := { terms := [{ slot := .lit i }] }
private def bit (i : Nat) := slot (bitSlot+i)
private def limb (w : Nat) : TLin :=
  { terms := [{ slot := .lit (w/8), gf := some (.lit (w%8)) }] }
private def coin (step j : Nat) : TLin :=
  let w := draw (95+step) j
  { terms := [{ slot := .lit (w/8%512), lane := .fixed (.lit (w/4096)), gf := some (.lit (w%8)) }] }
private def scalarConst (v : Nat) : TLin := { const := { c0 := v.toUInt64 } }
private def plus (a b : TLin) : TLin :=
  { terms := a.terms ++ b.terms, const := { c0 := a.const.c0 ^^^ b.const.c0 }, sort := true }

private abbrev Rows := StateM (Array TRow)
private abbrev Triple := Array TLin

private def equation (a b c : TLin) : Rows Unit :=
  modify fun rs => rs.push { start := .lit first, count := .lit draws, a, b, c }

-- The first 14 rows bind the bit slots. After the 64 + 3*3 supplied
-- limbs, each scalar equation allocates exactly one new packed GF64 limb.
private def scalar (a b c : TLin) : Rows TLin := do
  let dst := limb (packed (73 + ((← get).size - 14)))
  equation a b (plus c dst)
  return dst

-- At pair u, j = (stage_index << k) + u. The twiddle and point are
-- affine in its bits, including the shift of the canonical coset.
private def coordinate (skip k : Nat) (f : Nat → Nat) : Rows TLin := do
  let mut x := scalarConst (f 0)
  for i in [skip:14] do
    x ← scalar (bit i) (scalarConst (f (2^(i-skip+k)) ^^^ f 0)) x
  return x

private def sumPair (v : Triple) (i j : Nat) : TLin :=
  if i == j then v[i]! else plus v[i]! v[j]!

-- lo + (lo + hi) * r modulo X³ + X + 1. Only the very first layer
-- starts with base-field inputs.
private def foldPair (step : Nat) (lo hi r : Triple) : Rows Triple := do
  let d := (Array.range 3).map fun j => plus lo[j]! hi[j]!
  if step == 0 then
    return ← (Array.range 3).mapM fun i => scalar d[0]! r[i]! lo[i]!
  let prod := fun i j => scalar (sumPair d i j) (sumPair r i j) {}
  let a ← prod 0 0
  let b ← prod 1 1
  let c ← prod 2 2
  let ab ← prod 0 1
  let ac ← prod 0 2
  let bc ← prod 1 2
  let v := #[[a,b,c,bc].foldl plus lo[0]!, [a,ab,bc].foldl plus lo[1]!,
             [a,b,ac].foldl plus lo[2]!]
  v.mapM (scalar {} {})

private def fold (stage : Nat) (inputs : Array Triple) : Rows Triple := do
  let sub := twBases 20 16
  let depth := if stage == 0 then 6 else 2
  let mut values := inputs
  for layer in [:depth] do
    let step := 6*stage + layer
    let k := depth - 1 - layer
    let tx := fun j => (twiddle sub step j).val
    let ty := fun j => (point sub (step+1) j).val
    let x ← coordinate (2*stage) k tx
    let y ← coordinate (2*stage) k ty
    let mut next := #[]
    for u in [:(2^k)] do
      let xx := plus x (scalarConst (tx u ^^^ tx 0))
      let yy := plus y (scalarConst (ty u ^^^ ty 0))
      let r ← (Array.range 3).mapM fun j =>
        scalar (coin step (j+3)) yy (if j == 0 then plus (coin step j) xx else coin step j)
      next := next.push (← foldPair step values[2*u]! values[2*u+1]! r)
    values := next
  return values[0]!

-- The first fold uses 6*28 coordinate rows, 32*6 base-pair rows and
-- 31*12 cubic-pair rows. Each inserted limb uses two swaps and four
-- selections. The extension leaf hashes these same outputs in symbol order.
private def insertStart := 73 + 6*28 + 32*6 + 31*12
private def payload (i : Nat) := packed (insertStart + 6*(i%3) + 2 + i/3)

private def swap (f other : TLin) : Rows (TLin × TLin) := do
  let l ← scalar (bit 0) (plus f other) f
  return (l, plus (plus l other) f)

private def insertFold (f : Triple) : Rows (Array Triple) := do
  let mut ext : Array Triple := #[#[], #[], #[], #[]]
  for j in [:3] do
    let sent := fun i => limb (packed (64+3*i+j))
    let (l,r) ← swap f[j]! (sent 0)
    let (s,t) ← swap f[j]! (sent 2)
    for ((x,y),i) in [(l,sent 0), (r,sent 1), (sent 1,s), (sent 2,t)].zipIdx do
      let v ← scalar (bit 1) (plus x y) x
      ext := ext.set! i (ext[i]!.push v)
  return ext

/-! ## Ordered children and selection from the shared canopy -/

private def path (stage : Nat) : Rows Unit := do
  for level in [:height stage] do
    let i := 8*stage + level
    let a := slot (node+9*stage+level)
    let d := plus a (slot (sibling+i))
    let l := children+2*i
    equation (bit (2*stage+level)) d (plus a (slot l))
    equation {} {} (plus (plus d (slot l)) (slot (l+1)))
  let mut v : Array TLin := (Array.range 64).map fun j =>
    { terms := [{ slot := .lit (64*stage+j), lane := .fixed (.lit shared) }] }
  let mut dst := mux+63*stage
  for level in [:6] do
    let mut next := #[]
    for j in [:(32 >>> level)] do
      let a := v[2*j]!
      equation (bit (8+level)) (plus a v[2*j+1]!) (plus a (slot dst))
      next := next.push (slot dst)
      dst := dst+1
    v := next
  equation {} {} (plus v[0]! (slot (node+9*stage+height stage)))

private def arithmetic : Rows Unit := do
  for i in [:14] do
    equation {} {} (plus (bit i) (limb (8*(bitSlot+i))))
  let base : Array Triple := (Array.range 64).map fun i => #[limb (packed i), {}, {}]
  let ext ← insertFold (← fold 0 base)
  let folded ← fold 1 ext
  for j in [:3] do
    equation {} {} (plus folded[j]! (slot (outSlot+j)))
  path 0
  path 1

private def extensionRows : TRegion :=
  { seg := 0, laneVars := 8, slotVars := 9, tailStart := .lit first,
    tailEnd := some (.lit (shared+1)), rows := many (arithmetic.run #[]).2 }

/-! ## Stacked TurboSHAKE12 input and output wiring -/

private def treeLanes : Ex := .param 0
private def instances : Ex := .shl 1 (treeLanes-1)
private def base := 4096*first

private def link (src : Nat) (srcBase : Ex) (srcStride dst : Nat)
    (dstBase : Ex) (dstStride count : Nat) (pairs : Array (Nat × Nat)) : TItem :=
  .link
  { srcSeg := .lit src, srcBase, srcStride := .lit srcStride, dstSeg := .lit dst,
    dstBase, dstStride := .lit dstStride, count := .lit count, copy := false,
    pairs := many (pairs.map fun (i,j) => (.lit i, .lit j)) }

-- On a continuation block, each tree input word is the previous
-- output XOR the corresponding leafrows word. An all-ones mask copies the
-- cross-segment operand. These regions admit exact lowering to XOR links.
private def continued (row : Nat) (src : Array Nat) : TItem :=
  let rows : Array TWRow := (Array.range 25).map fun j =>
    { start := .lit row, count := .lit draws,
      a := { const := .lit (2^64-1) },
      cross := some { seg := 0, word := .lit src[j]!, wordVars := 12,
                      laneVars := 8, laneBase := .lit first },
      c := { terms := .app (.one { word := .lit j })
              (.one { word := .lit j, lane := .shift instances (.lit draws) }) } }
  .word { seg := 1, wordVars := 5, laneVars := treeLanes, rows := many rows }

structure Schedule where
  row : Nat := 158
  items : Array TItem := #[]

private abbrev Wiring := StateM Schedule

private def emitItem (item : TItem) : Wiring Unit :=
  modify fun s => { s with items := s.items.push item }

-- Each block covers all 25 words, including the capacity and padding.
private def block (src : Array Nat) (count : Nat) (prev : Option Nat)
    (more : Bool) (dst : Option (Nat × Nat)) : Wiring Unit := do
  let row := (← get).row
  let input := Ex.lit (32*row)
  if more then
    emitItem (continued row src)
  else
    if let some c := prev then
      emitItem (link 0 (.lit c) 4 1 input 5 count
        ((Array.range 8).map fun j => (8*(j/4)+j%4, j)))
    let start := if prev.isSome then 8 else 0
    emitItem (link 0 (.lit base) 12 1 input 5 count
      (((Array.range 25).extract start 25).map fun j => (src[j]!, j)))
  if let some (d,stride) := dst then
    emitItem (link 1 (input+32*instances) 5 0 (.lit d) stride count
      ((Array.range 4).map fun j => (j,j)))
  modify fun s => { s with row := row+count }

private def leaf (stage : Nat) : Wiring Unit := do
  let len := if stage == 0 then 64 else 12
  let blocks := (len+16)/17
  for i in [:blocks] do
    let n := min 17 (len-17*i)
    let mut src := Array.replicate 25 (8*num)
    for j in [:n] do
      src := src.set! j (if stage == 0 then packed (17*i+j) else payload j)
    let last := i+1 == blocks
    if last then
      src := src.set! n (8*(leafAddr+stage))
      src := src.set! (n+1) (8*delim)
      src := src.set! 16 (8*topBit)
    block src draws none (i != 0) (if last then some (base+8*(node+9*stage),12) else none)

private def nodeWords (stage level addr : Nat) : Array Nat :=
  let src := Array.replicate 25 (8*num)
  let src := (src.set! 8 (8*(num+stage))).set! 9 (8*(num+level))
  let src := (src.set! 10 (8*addr)).set! 11 (8*(delim+1))
  src.set! 16 (8*topBit)

private def climb (stage : Nat) : Wiring Unit := do
  for level in [:height stage] do
    let i := 8*stage+level
    let mut src := nodeWords stage (level+1) (indexSlot+i)
    for j in [:8] do
      src := src.set! j (8*(children+2*i+j/4)+j%4)
    block src draws none false (some (base+8*(node+9*stage+level+1),12))

private def canopy (stage : Nat) : Wiring Unit := do
  let mut prev := 4096*shared + 8*64*stage
  let mut next := 4096*shared + 8*(128+63*stage)
  for i in [:6] do
    let n := 32 >>> i
    block (nodeWords stage (height stage+i+1) ordinal) n (some prev) false (some (next,3))
    prev := next
    next := next + 8*n
  -- These two roots occupy ordinary five-limb message slots. Either
  -- four-word digest may cross a packing boundary.
  let root := if stage == 0 then 98 else 738+64*3+6*12
  emitItem (link 0 (.lit prev) 0 0 0 0 1
    ((Array.range 4).map fun j => (j, 5120+packed (root+j))))

private def wiring : Wiring Unit := do
  emitItem (link 0 (.lit (draw 110 1)) 0 0 (.lit (base+8*raw)) 12 draws #[(0,0)])
  emitItem (.word route)
  emitItem (.region extensionRows)
  leaf 0
  leaf 1
  for s in [:2] do
    climb s
    canopy s

/-- All D12 query and authentication equations, in registration order. -/
def template : Gen.Tmpl := many (wiring.run {}).2.items

end Dsig.Sheetpan.MachinePaths
