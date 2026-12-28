import Dsig.Sheetpan.Paths

/-!
# `Dsig.Sheetpan.Leaves`: the addressed leaf hashes of an opening

Every draw hashes its fiber in every tree of its slot, one Keccak instance a
block of 17 words. The message is the fiber's words and the address
`(stage << 56) ^ place`, then the domain byte and the padding bit
(`BinPcsVerify.hashLeaf`). A stage's blocks are stored block by block, each a
run of rows, a row a draw.

Segments: `0` the route, `1` the fibers, `2` the Keccak segment. Parameters:
`0` the number of draws, `1` the Keccak instances, `2` the first leaf row,
`3` the word variables of a fiber lane, `4` the schedule. `leaves t` is the
piece of a slot that authenticates `t` trees. The route's words `22 + st`
hold the addresses, `25` the domain byte, `26` the padding bit and `27`
zero. `PanZk.Zkvm.CycleLeaves` states what a satisfying table holds.
-/

namespace Dsig.Sheetpan.Leaves

open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Fibers
open Dsig.Sheetpan.Forest (P)
open Dsig.Sheetpan.Paths (lits)

set_option autoImplicit false

/-- Words that TurboSHAKE256 absorbs a block. -/
def rate : Nat := 17
def addressAt (st : Nat) : Nat := 22 + st
def domainAt : Nat := 25
def topAt : Nat := 26
def zeroAt : Nat := 27

variable (s : Sched)

/-- Words of a stage's fiber. -/
def width (st : Nat) : Nat := if st = 0 then 2 ^ s.depth 0 else 5 * 2 ^ s.depth st
/-- Blocks of a stage's message. -/
def blocks (st : Nat) : Nat := width s st / rate + 1
def blocksBefore (st : Nat) : Nat := ((List.range st).map (blocks s)).sum
/-- Where word `i` of a stage's fiber is in a lane: packed base words, then
    five words of each eight-word slot. -/
def payload (st i : Nat) : Nat := if st = 0 then i else (fiberAt st + i / 5) * 8 + i % 5

/-- The first row of block `c` of stage `st`. -/
def blockAt (st c : Nat) : Ex := P 2 + .lit (blocksBefore s st + c) * P 0

def constRow (w c : Nat) : TWRow :=
  { start := 0, count := P 0, a := wlin [], b := wlin [], c := wlin [wt w] c, dst := some 0 }
def addressRow (st : Nat) : TWRow :=
  { start := 0, count := P 0, a := wlin [], b := wlin [], c := wlin [wt (1 + st), wt (addressAt st)] (st * 2 ^ 56),
    dst := some 1 }
def padRows (t : Nat) : List TWRow :=
  [constRow domainAt 0x1a, constRow topAt (2 ^ 63), constRow zeroAt 0] ++ (List.range t).map addressRow

/-- Block 0 is the fiber's first words over zero capacity. -/
def firstLink (st : Nat) : TLink :=
  { srcSeg := 1, srcStride := P 3, dstSeg := 2, dstBase := 32 * blockAt s st 0, dstStride := 5, count := P 0,
    pairs := lits ((List.range rate).map fun w => (payload st w, w)), copy := false }
def zeroLink (st : Nat) : TLink :=
  { srcSeg := 0, srcStride := 5, dstSeg := 2, dstBase := 32 * blockAt s st 0, dstStride := 5, count := P 0,
    pairs := lits ((List.range 8).map fun w => (zeroAt, rate + w)), copy := false }
/-- A later block has the capacity of the block before. -/
def capacityLink (st : Nat) : TLink :=
  { srcSeg := 2, srcBase := 32 * (P 1 + blockAt s st 0), srcStride := 5, dstSeg := 2, dstBase := 32 * blockAt s st 1,
    dstStride := 5, count := .lit (blocks s st - 1) * P 0,
    pairs := lits ((List.range 8).map fun w => (rate + w, rate + w)), copy := false }

def lits3 (xs : List (Nat × Nat × Nat)) : Many (Ex × Ex × Ex) := ofList (xs.map fun p => (.lit p.1, .lit p.2.1, .lit p.2.2))

/-- Block `c + 1` absorbs the fiber's next words. -/
def absorb (st c : Nat) : TXorLink :=
  { aSeg := 2, aBase := 32 * (P 1 + blockAt s st c), aStride := 5, bSeg := 1, bStride := P 3,
    cSeg := 2, cBase := 32 * blockAt s st (c + 1), cStride := 5, count := P 0,
    words := lits3 ((List.range (min rate (width s st - rate * (c + 1)))).map fun w => (w, payload st (rate * (c + 1) + w), w)) }

/-- What the route adds to word `w` of the last block. -/
def padAt (st w : Nat) : Nat :=
  if w = width s st % rate then addressAt st else if w = width s st % rate + 1 then domainAt
  else if w + 1 = rate then topAt else zeroAt
/-- The last block absorbs the address and the padding. -/
def finish (st : Nat) : TXorLink :=
  { aSeg := 2, aBase := 32 * (P 1 + blockAt s st (blocks s st - 2)), aStride := 5, bSeg := 0, bStride := 5,
    cSeg := 2, cBase := 32 * blockAt s st (blocks s st - 1), cStride := 5, count := P 0,
    words := lits3 ((List.range (rate - width s st % rate)).map fun i =>
      (width s st % rate + i, padAt s st (width s st % rate + i), width s st % rate + i)) }

def stageItems (st : Nat) : List TItem :=
  [.link (firstLink s st), .link (zeroLink s st), .link (capacityLink s st)] ++
    (List.range (blocks s st - 1)).map (fun c => .triple (absorb s st c)) ++ [.triple (finish s st)]

def leafItems (t : Nat) : List TItem :=
  (List.range t).flatMap (stageItems s) ++
    [.word { seg := 0, laneVars := 7, wordVars := 5, rows := ofList (padRows t) }]

/-- The leaf hashes of a slot that authenticates the first `t` trees. -/
def leaves (t : Nat) : Tmpl := bySched (P 4) fun s => ofList (leafItems s t)

end Dsig.Sheetpan.Leaves
