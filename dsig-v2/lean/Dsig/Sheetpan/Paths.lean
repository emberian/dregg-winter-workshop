import Dsig.Sheetpan.Route

/-!
# `Dsig.Sheetpan.Paths`: each draw's path from its leaf to a tree's root

Every draw climbs every tree of its slot alone, one Keccak instance a level.
Nothing in the rows depends on which draws meet. The instance of draw `q` at
level `l` of stage `st` is row `rowAt` of the Keccak segment, whose input is
`BinPcsVerify.hashNode`'s block: two six-word digests, the tree, the level,
the parent's index, the domain byte, the last padding bit and zeros.

Segments: `0` the route (`Dsig.Sheetpan.Route`), `1` the branches, `2` the
Keccak segment, input rows of 32 words and `P 1` rows later their outputs.
In the branches, lane `q` of 32 words holds the constants `0, .., 21`, the
domain byte and the padding bit, and from pair `pairs` on every instance has
two words: the parent's index, and in the top bit which child is below.

Parameters: `0` the number of draws; `1` the Keccak instances; `2` the first
path row; `3`, `4`, `5` the first row of the last leaf block of each stage;
`6`, `7` the variables of segments 1 and 2; `8` the schedule. `paths t` is
the piece of a slot that authenticates `t` trees, the last tree's paths
first. The key's Keccak coprocessor runs over the whole of segment 2.
`PanZk.Zkvm.CyclePaths` states what a satisfying table holds.
-/

namespace Dsig.Sheetpan.Paths

open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Fibers
open Dsig.Sheetpan.Forest (P)
open Dsig.Sheetpan.Route (height)

set_option autoImplicit false

/-- The first pair of the branches that belongs to a path row. -/
def pairs : Nat := 2048
/-- The columns of the domain byte and of the last padding bit. -/
def domainAt : Nat := 22
def topAt : Nat := 23
def constant (c : Nat) : Nat := if c = domainAt then 0x1b else if c = topAt then 2 ^ 63 else c

variable (s : Sched) (t : Nat)

/-- Levels of paths before stage `st`'s, in a slot of `t` trees. -/
def before (st : Nat) : Nat := ((List.range (t - (st + 1))).map fun u => height s (st + 1 + u)).sum
/-- The first path row, counted from `P 2`, of level `l` of stage `st`. -/
def level (st l : Nat) : Ex := .lit (before s t st + l) * P 0
def rowAt (st l : Nat) : Ex := P 2 + level s t st l
/-- The first row of the leaf blocks whose outputs are stage `st`'s leaves. -/
def leafAt (st : Nat) : Ex := .param (.lit (3 + st))

def fixedRow (c : Nat) : TWRow :=
  { start := 0, count := P 0, a := wlin [], b := wlin [], c := wlin [wt c] (constant c), dst := some 0 }

/-! ## The indices -/

/-- Word `c` of the pairs of level 0, from the draw's place on the route. -/
def routeRow (st c op : Nat) : TWRow :=
  { start := .lit pairs + level s t st 0, count := P 0, a := wlin [] (2 ^ 64 - 1), b := wlin [],
    cross := some { seg := 0, word := .lit (1 + st), wordVars := 5, laneVars := 7, op := .lit op }, c := wlin [wt c] }
/-- And of the pairs above, from the parent's index a level below. -/
def aboveRow (st c op : Nat) : TWRow :=
  let below : TWTerm := { word := 0, op := .lit op, lane := .shift 0 (P 0) }
  { start := .lit pairs + level s t st 1, count := .lit (height s st - 1) * P 0, a := wlin [], b := wlin [],
    c := wlin (if c = 0 then [wt 0, below] else [below, wt c]) }
/-- The top node has index 0. -/
def topRow (st : Nat) : TWRow :=
  { start := .lit pairs + level s t st (height s st - 1), count := P 0, a := wlin [], b := wlin [], c := wlin [wt 0] }

def pairRows (st : Nat) : List TWRow :=
  [routeRow s t st 0 (srl 1), aboveRow s t st 0 (srl 1), routeRow s t st 1 (sll 63), aboveRow s t st 1 (sll 63), topRow s t st]

/-! ## The child below -/

/-- Word `w` of the digest below, at `n` levels from row `row` whose child
    outputs start at row `child`: the left half where the pair's bit is
    clear and the right half where it is set. -/
def childRow (row n child : Ex) (w : Nat) : TWRow :=
  { start := row, count := n * P 0, a := wlin [wt w, wt (w + 6)], b := wlin [],
    cross := some { seg := 1, word := 1, wordVars := 1, laneVars := P 6 - 7, laneBase := .lit pairs + row - P 2, op := .lit (sar 63) },
    c := wlin [wt w, { word := .lit w, lane := .shift (P 1 + child) row }] }

def childRows (st : Nat) : List TWRow :=
  if st + 1 = t then (List.range 6).map (childRow (rowAt s t st 0) (.lit (height s st)) (leafAt st))
  else (List.range 6).map (childRow (rowAt s t st 0) 1 (leafAt st)) ++
    (List.range 6).map (childRow (rowAt s t st 1) (.lit (height s st - 1)) (rowAt s t st 0))

/-! ## Links -/

/-- Constant words of a node's block: the tree, the level, the domain byte,
    the padding bit and the capacity. -/
def blockPairs (st l : Nat) : List (Nat × Nat) :=
  [(st, 12), (l + 1, 13), (domainAt, 15), (topAt, 16)] ++ (List.range 8).map fun i => (0, 17 + i)

def lits (xs : List (Nat × Nat)) : Many (Ex × Ex) := ofList (xs.map fun p => (.lit p.1, .lit p.2))

/-- Word 14 of every path row is the parent's index. -/
def indexLink : TLink :=
  { srcSeg := 1, srcBase := .lit (2 * pairs), srcStride := 1, dstSeg := 2, dstBase := 32 * P 2, dstStride := 5,
    count := .lit (before s t 0 + height s 0) * P 0, pairs := lits [(0, 14)], copy := false }
def blockLink (st l : Nat) : TLink :=
  { srcSeg := 1, srcStride := 5, dstSeg := 2, dstBase := 32 * rowAt s t st l, dstStride := 5, count := P 0,
    pairs := lits (blockPairs st l), copy := false }
/-- The last output is the root in the draw's lane. -/
def rootLink (st : Nat) : TLink :=
  { srcSeg := 2, srcBase := 32 * (P 1 + rowAt s t st (height s st - 1)), srcStride := 5, dstSeg := 0,
    dstBase := .lit (4 + 6 * st), dstStride := 5, count := P 0,
    pairs := lits ((List.range 6).map fun w => (w, w)), copy := false }

/-- The trees of a slot, the last first. -/
def order : List Nat := (List.range t).reverse

def pathLinks : List TLink :=
  indexLink s t :: (order t).flatMap fun st => (List.range (height s st)).map (blockLink s t st) ++ [rootLink s t st]

def pathItems : List TItem :=
  (pathLinks s t).map .link ++
  [.word { seg := 1, laneVars := P 6 - 11, wordVars := 5, rows := ofList ((List.range 24).map fixedRow) },
   .word { seg := 1, laneVars := P 6 - 7, wordVars := 1, rows := ofList ((order t).flatMap (pairRows s t)) },
   .word { seg := 2, laneVars := P 7 - 11, wordVars := 5, rows := ofList ((order t).flatMap (childRows s t)) }]

/-- The paths of a slot that authenticates the first `t` trees. -/
def paths : Tmpl := bySched (P 8) fun s => ofList (pathItems s t)

end Dsig.Sheetpan.Paths
