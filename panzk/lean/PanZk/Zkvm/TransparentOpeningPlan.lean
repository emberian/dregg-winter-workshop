-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentOpeningWhole

/-!
# The data of an opening's queries, from its shape and where its words are

`TransparentOpeningQueries` and `TransparentOpeningBits` take the places of the words and the constants of the code as data. Here that data is made
from two things: the opening's `Shape` (its folds, the last polynomial's variables, the rate, the queries, the grinding bits, the canopy's depth and
a digest's values), and a `Layout`, which says where each word is. The constants are read from the code's table `BinPcsVerify.twBases`:

* a fold's constant is `gNext` of its step, and pair `u`'s factor adds `twOff u + β g (twOff u)^2 + twOff u)` to the first pair's
  (`TransparentOpeningPoints.twiddle_add`, `point_succ`);
* the first stage's first point is the table's offset plus the place's index times the basis element of the stage's last fold; a later stage's is
  the point the stage before ends at, plus the low bit of its place in the fiber and the other bits times the basis elements of its first step;
* a tree's levels are the bits of the fiber's index from the low one, up to the canopy, whose node the top bits choose.

The constants are the same for every query: `constsOf` reads the table once.

`Layout` is the one definition that changes with the encoding of the trees' blocks and with where a table puts the given values.
-/

namespace PanZk.Zkvm.TransparentOpeningPlan

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm
open PanZk.Zkvm.TransparentOpeningRounds PanZk.Zkvm.TransparentOpeningPoints PanZk.Zkvm.TransparentOpeningBits
open PanZk.Zkvm.TransparentOpeningQueries PanZk.Zkvm.TransparentOpeningWhole
open Dsig.BinField Dsig.Piop
open Dsig.Spine.BinPcsVerify (Subspaces twBases)

set_option autoImplicit false

/-- The parameters of an opening's queries. -/
structure Shape where
  /-- The folds of each stage. -/
  folds : List Nat
  /-- The variables of the last polynomial. -/
  final : Nat
  /-- The logarithm of the code's inverse rate. -/
  rate : Nat
  queries : Nat
  /-- The low bits of the grinding word that are zero. -/
  grind : Nat
  /-- The depth of the canopy: a tree's way up ends `canopy` levels below its root, at one of `2^canopy` digests. -/
  canopy : Nat
  /-- The values of a digest. -/
  dig : Nat
  deriving Repr

namespace Shape

variable (sh : Shape)

/-- The variables of the code's first domain. -/
def d0 : Nat := sh.folds.sum + sh.final + sh.rate

/-- The code's table: a step a fold, the last polynomial's and one more. -/
def tws : Subspaces := twBases sh.d0 (sh.folds.sum + sh.final + 1)

/-- The bits of a place: of the index of a fiber of the first stage. -/
def placeBits : Nat := sh.d0 - sh.folds.headD 0

/-- The bits of a place below the index of a fiber of stage `s`. -/
def shift (s : Nat) : Nat := ((sh.folds.drop 1).take s).sum

/-- The first step of stage `s`. -/
def firstStep (s : Nat) : Nat := (sh.folds.take s).sum

/-- The height of stage `s`'s tree. -/
def height (s : Nat) : Nat := sh.placeBits - sh.shift s

end Shape

/-- Where the words of an opening's queries are. A drawn word is numbered from the grinding word, `0`; query `i`'s is `i + 1`. -/
structure Layout (F : ChallengeField) where
  /-- The word of the drawn stream the grinding word is at; the queries' words follow it. -/
  drawn : Nat
  /-- The word of the drawn stream a step's first coin starts at; the second is `F.words` on. -/
  coin : Nat → Nat
  /-- The value of bit `p` of drawn word `i`. -/
  bit : Nat → Nat → At
  /-- The value of the bits at position `p` of the words of drawn value `j`. -/
  high : Nat → Nat → At
  /-- Symbol `u` of query `q`'s fiber of stage `s`, as a value. -/
  sym : Nat → Nat → Nat → At
  /-- Value `v` of the digest of that fiber. -/
  leaf : Nat → Nat → Nat → At
  /-- The address values of the fiber's block, each a place with the constants `c`, `k` of `c + k idx`. -/
  leafAddr : Nat → Nat → List (At × F.E × F.E)
  /-- Value `v` of the left half of the block at level `l` of stage `s` on query `q`'s way up, of the right half, and of the block's digest. -/
  left : Nat → Nat → Nat → Nat → At
  right : Nat → Nat → Nat → Nat → At
  dig : Nat → Nat → Nat → Nat → At
  /-- The address values of that block. -/
  nodeAddr : Nat → Nat → Nat → List (At × F.E × F.E)
  /-- Value `v` of digest `n` of those stage `s`'s tree ends at. -/
  top : Nat → Nat → Nat → At
  /-- The values of a digest in which a stage compares the top of its way up with those digests. -/
  topVals : Nat

variable {F : ChallengeField}

/-- An element of the base field as a constant of the challenge field. -/
def emb (c : G) : F.E := F.base c.val

/-- The fold at step `t` with `2^m` pairs, for the code's table `tws`. -/
def levelAt (tws : Subspaces) (L : Layout F) (t m : Nat) : LevelAt F where
  g := emb (gNext tws t)
  a := L.coin t
  b := L.coin t + F.words
  δ := (List.range (2 ^ m - 1)).map fun u =>
    (emb (twOff tws t (u + 1)), emb (CommRingOps.mul (sqAdd (twOff tws t (u + 1))) (gNext tws t)))

def addrOf (i : Nat) (a : At × F.E × F.E) : AddrAt F := ⟨a.1, a.2.1, a.2.2, i⟩

/-- What stage `s` has that no query changes: its folds, and the constant and the coefficients of its first point. -/
structure StageConst (F : ChallengeField) where
  levels : List (LevelAt F)
  startC : F.E
  startCoef : List F.E

def stageConst (sh : Shape) (tws : Subspaces) (L : Layout F) (s : Nat) : StageConst F :=
  let k := sh.folds.getD s 0
  let t0 := sh.firstStep s
  let tw := (entry tws t0).2
  { levels := (List.range k).map fun loc => levelAt tws L (t0 + loc) (k - 1 - loc)
    startC := if s = 0 then emb (entry tws 0).1 else 0
    startCoef := if s = 0 then [emb (tw.getD (k - 1) CommRingOps.zero)]
      else 1 :: 1 :: (List.range (k - 1)).map fun i => emb (tw.getD i CommRingOps.zero) }

/-- Stage `s` of query `q`, with the stage's constants `c`. -/
def stageAt (sh : Shape) (L : Layout F) (c : StageConst F) (q s : Nat) : StageAt F :=
  let k := sh.folds.getD s 0
  let below := (List.range k).map fun i => L.bit (q + 1) (sh.shift (s - 1) + i)
  { levels := c.levels
    startC := c.startC
    startCoef := c.startCoef
    startBits := if s = 0 then [] else below
    syms := (List.range (2 ^ k)).map (L.sym q s)
    mux := if s = 0 then [] else below
    leaf := (List.range sh.dig).map (L.leaf q s)
    leafAddr := (L.leafAddr q s).map (addrOf (sh.shift s))
    path := (List.range (sh.height s - sh.canopy)).map fun l =>
      { bit := L.bit (q + 1) (sh.shift s + l)
        left := (List.range sh.dig).map (L.left q s l)
        right := (List.range sh.dig).map (L.right q s l)
        dig := (List.range sh.dig).map (L.dig q s l)
        addr := (L.nodeAddr q s l).map (addrOf (sh.shift s + l + 1)) }
    canopy := (List.range L.topVals).map fun v => (List.range (2 ^ sh.canopy)).map fun n => L.top s n v
    canopyBits := (List.range sh.canopy).map fun i => L.bit (q + 1) (sh.shift s + sh.height s - sh.canopy + i) }

/-- What the queries of a shape share: each stage's constants, and the constants of the last polynomial's points. -/
structure Consts (F : ChallengeField) where
  stages : List (StageConst F)
  gs : List F.E

/-- **The constants of a shape's queries**, read from the code's table once. -/
def constsOf (sh : Shape) (L : Layout F) : Consts F :=
  let tws := sh.tws
  { stages := (List.range sh.folds.length).map (stageConst sh tws L)
    gs := (List.range sh.final).map fun t => emb (gNext tws (sh.folds.sum + t)) }

/-- Query `q`. -/
def queryAt (sh : Shape) (L : Layout F) (c : Consts F) (q : Nat) : QueryAt F where
  bits := (List.range sh.placeBits).map (L.bit (q + 1))
  xc := F.base 2
  first := stageAt sh L (c.stages.getD 0 ⟨[], 0, []⟩) q 0
  rest := (List.range (sh.folds.length - 1)).map fun s => stageAt sh L (c.stages.getD (s + 1) ⟨[], 0, []⟩) q (s + 1)
  gs := c.gs

/-- The low positions of drawn word `i` that are said to be zero: the grinding word's. A word after the queries', which fills the last value,
is taken apart as theirs are, and nothing is said of its bits. -/
def skipOf (sh : Shape) (i : Nat) : Nat := if i = 0 then min sh.grind sh.placeBits else 0

/-- Drawn value `j`: the words `F.words j` to `F.words (j + 1) - 1` after the grinding word. -/
def bitsAt (sh : Shape) (L : Layout F) (j : Nat) : BitsAt F where
  word := L.drawn + F.words * j
  low := (List.range F.words).map fun l =>
    (List.range (sh.placeBits - skipOf sh (F.words * j + l))).map fun p => L.bit (F.words * j + l) (skipOf sh (F.words * j + l) + p)
  slot := (List.range F.words).map fun l => F.limb l (2 ^ skipOf sh (F.words * j + l))
  high := (List.range (64 - sh.placeBits)).map fun p => L.high j (sh.placeBits + p)
  xc := F.base 2
  top := F.base (2 ^ sh.placeBits)

/-- **The data of an opening's queries**: the weight's constants `tc` and where the column words are, with the drawn values and the queries of the
shape at the layout. -/
def rest (sh : Shape) (L : Layout F) (tc : List (List F.E)) (colS colAt : Nat) : Rest F where
  tc := tc
  colS := colS
  colAt := colAt
  queries := sh.queries
  bits := (List.range ((sh.queries + F.words) / F.words)).map (bitsAt sh L)
  qs := let c := constsOf sh L; (List.range sh.queries).map (queryAt sh L c)

end PanZk.Zkvm.TransparentOpeningPlan
