import Dsig.Sheetpan.Forest
import Dsig.Sheetpan.OfList
import Dsig.Spine.BinPcsVerify

/-!
# `Dsig.Sheetpan.Fibers`: the fibers of an opening a cycle key verifies

An opening's verifier folds, for each draw, the opened fiber of every stage
to one symbol (`BinPcsVerify.foldFiber`) and checks that symbol against the
next stage's fiber. The rows are three pieces over the lanes of the draws,
one lane a draw, in every child slot of a key:

* `points`: the coordinates of each fold on the code's coset, from the raw
  draw. Word `i` of a draw's lane is the twiddle of fold step `i` at the
  first pair of its layer, and word `steps + st` the point to which stage
  `st` folds its fiber.
* `folds`: every pair of every layer folded by `BinPcsVerify.foldPair`.
* `select`: the symbol of the next stage's fiber that the draw addresses is
  the previous stage's fold (or, in one opening of several tables, the
  combination of their folds).

`Dsig.Sheetpan.FibersSound` states what a table satisfying them holds. The
two registered schedules are `Sched.of 0` (27 variables) and `Sched.of 1`
(28); a parameter word selects one.
-/

namespace Dsig.Sheetpan.Fibers

open Dsig.Piop (CommRingOps)
open Dsig.BinField (GF2_64)
open Dsig.Spine.BinPcsVerify (Subspaces twBases twiddle)
open Dsig.Sheetpan Dsig.Sheetpan.Gen
open Dsig.Sheetpan.Forest (P lin)

set_option autoImplicit false

/-! ## Schedules -/

/-- The fold depths of the three stages. -/
structure Sched where
  k0 : Nat
  k1 : Nat
  k2 : Nat
  deriving DecidableEq, Repr

namespace Sched

/-- The schedule of a 27-variable table and of a 28-variable one
    (`transition::wrap::compact_params`). -/
def of : Nat → Sched
  | 0 => ⟨6, 3, 3⟩
  | _ => ⟨6, 4, 3⟩

variable (s : Sched)

/-- Folds of stage `st`. -/
def depth : Nat → Nat
  | 0 => s.k0
  | 1 => s.k1
  | _ => s.k2

/-- The first fold step of stage `st`; `start 3` is the number of folds. -/
def start : Nat → Nat
  | 0 => 0
  | 1 => s.k0
  | 2 => s.k0 + s.k1
  | _ => s.k0 + s.k1 + s.k2

def steps : Nat := s.start 3

/-- Variables of the code's domain: the final codeword has 13. -/
def dom : Nat := 13 + s.steps

/-- `Subspaces::coset(dom, steps + 1)`. -/
def tw : Subspaces := twBases s.dom (s.steps + 1)

/-- Basis element `b` of fold step `i`. -/
def basis (i b : Nat) : GF2_64 := (s.tw.getD i (CommRingOps.zero, [])).2.getD b CommRingOps.zero

/-- The twiddle of pair `u` of step `i` less that of pair 0. -/
def delta (i u : Nat) : GF2_64 := CommRingOps.add (twiddle s.tw i u) (twiddle s.tw i 0)

/-- `(t^2 + t) * scale i` is the point of step `i + 1` under a pair of step
    `i` with twiddle `t`. -/
def scale (i : Nat) : GF2_64 :=
  GF2_64.inv (CommRingOps.add (CommRingOps.mul (s.basis i 0) (s.basis i 0)) (s.basis i 0))

end Sched

/-! ## Forms -/

def word (g : GF2_64) : Limbs := { c0 := UInt64.ofNat g.val }

/-- Word `i` of a lane as a base-field element, after `frob` squarings. -/
def gf (i : Nat) (frob : Nat := 0) : TTerm :=
  { slot := .lit (i / 8), frob := .lit frob, gf := some (.lit (i % 8)) }

/-- `ShiftOp::pack` of the shifts used. -/
def sll (n : Nat) : Nat := 1 + 256 * n
def srl (n : Nat) : Nat := 2 + 256 * n
def sar (n : Nat) : Nat := 3 + 256 * n

def wt (w : Nat) (op : Nat := 0) : TWTerm := { word := .lit w, op := .lit op }
def wlin (ts : List TWTerm) (c : Nat := 0) : TWLin := { terms := ofList ts, const := .lit c }

/-- Rows of a schedule that a parameter word selects. -/
def bySched {α : Type} (sel : Ex) (f : Sched → Many α) : Many α :=
  .app (.when (.lt sel 1) (f (.of 0))) (.when sel (f (.of 1)))

/-! ## `points`

Segment 0 holds the draws' routes and segment 1 their coordinates, both in
lanes of 32 words. Parameters: `0` the number of draws, `1` the schedule. -/

section points
variable (s : Sched)

/-- The word of a stage's folded point. -/
def pointAt (st : Nat) : Nat := s.steps + st
/-- Address bits of the later stages past the first of each. -/
def spare : Nat := s.k1 - 1 + (s.k2 - 1)
/-- The place among them of bit `b` of stage `st + 1`. -/
def sparePos (st b : Nat) : Nat := s.start (st + 1) - s.k0 - st + b
def shiftAt (st b : Nat) : Nat := s.steps + 3 + sparePos s st b
def deltaAt (st b : Nat) : Nat := s.steps + 3 + spare s + sparePos s st b
/-- The word of the raw draw. -/
def rawAt : Nat := s.steps + 3 + 2 * spare s

/-- The draw's stage-0 leaf index, shifted to the first symbol of its fiber
    and moved to the coset. -/
def firstRow : TWRow :=
  { start := 0, count := P 0, a := wlin [wt (rawAt s) (sll s.k0)], b := wlin [] (2 ^ s.dom - 2 ^ s.k0),
    c := wlin [wt 0] (2 ^ s.dom), dst := some 0 }

/-- Bit `b + 1` of the draw's place in its fiber of stage `st + 1`, in the
    sign of a word, and that bit times its basis element. -/
def bitRow (st b : Nat) : TWRow :=
  { start := 0, count := P 0,
    c := wlin [wt (shiftAt s st b), wt (rawAt s) (sll (62 - (s.start (st + 1) - s.k0) - b))], dst := some 0 }
def basisRow (st b : Nat) : TWRow :=
  { start := 0, count := P 0, a := wlin [wt (shiftAt s st b) (sar 63)],
    b := wlin [] (s.basis (s.start (st + 1)) b).val, c := wlin [wt (deltaAt s st b)], dst := some 0 }

/-- The first pair of stage `st + 1`: the folded point less the draw's place
    in the fiber. -/
def nextRow (st : Nat) : TWRow :=
  { start := 0, count := P 0, a := wlin [wt (rawAt s) (srl (s.start (st + 1) - s.k0))], b := wlin [] 1,
    c := wlin ([wt (s.start (st + 1)), wt (pointAt s st)] ++
      (List.range (s.depth (st + 1) - 1)).map fun b => wt (deltaAt s st b)) }

def stageRows (st : Nat) : List TWRow :=
  ((List.range (s.depth (st + 1) - 1)).flatMap fun b => [bitRow s st b, basisRow s st b]) ++ [nextRow s st]

def pointWords : List TWRow := firstRow s :: (stageRows s 0 ++ stageRows s 1)

/-- The image of a layer's first coordinate under the fold. -/
def imageRow (i out : Nat) : TRow :=
  { start := 0, count := P 0, a := lin [gf i, gf i 1], b := lin [] (word (s.scale i)), c := lin [gf out] }

def imageRows (st : Nat) : List TRow :=
  (List.range (s.depth st)).map fun loc =>
    imageRow s (s.start st + loc) (if loc + 1 = s.depth st then pointAt s st else s.start st + loc + 1)

def pointFields : List TRow := imageRows s 0 ++ imageRows s 1 ++ imageRows s 2

def pointItems : List TItem :=
  [.link { srcSeg := 0, srcStride := 5, dstSeg := 1, dstBase := .lit (rawAt s), dstStride := 5, count := P 0,
           pairs := .one (0, 0) },
   .word { seg := 1, laneVars := 7, wordVars := 5, rows := ofList (pointWords s) },
   .region { seg := 1, laneVars := 7, slotVars := 2, packed := 15, rows := ofList (pointFields s) }]

end points

def points : Tmpl := bySched (P 1) fun s => ofList (pointItems s)

/-! ## `folds`

Segment 0 holds the coordinates and segment 1 the fibers: a lane of
`2 ^ P 1` slots a draw, and lane 127 the fold coins. Parameters: `0` the
number of draws, `1` the slot variables of a lane, `2` the slot of the first
product of a coin and a coordinate, `3` the trees whose fibers the lanes
hold, `4` the schedule. -/

/-- Slot of the first symbol of stage `st`'s fiber (a packed word of the
    first stage's). -/
def fiberAt : Nat → Nat
  | 0 => 0
  | 1 => 16
  | _ => 32
/-- Slot of stage `st`'s fold. -/
def foldAt (st : Nat) : Nat := 110 + 15 * st
/-- Word of the first coordinate in a draw's lane. -/
def coordAt : Nat := 64
/-- The lane of the coins, its slots of the first and second coins, and of
    the products of coins with the code's basis. -/
def coins : Nat := 127
def alphaAt (i : Nat) : Nat := 16 + i
def betaAt (i : Nat) : Nat := 32 + i

section folds
variable (s : Sched)

/-- Symbol `u` of layer `loc` of stage `st`: the fiber, or the output of the
    layer before. -/
def layerAt (st loc u : Nat) : Nat := foldAt st + 2 - 2 ^ (s.depth st - loc + 1) + u
def symbol (st loc u : Nat) : TTerm :=
  if loc = 0 then (if st = 0 then gf u else { slot := .lit (fiberAt st + u) }) else { slot := .lit (layerAt s st loc u) }

/-- Bits of a pair's index above the lowest, in layer `loc` of stage `st`. -/
def highBits (st loc : Nat) : Nat := s.depth st - loc - 1 - 1
/-- Products of coins with the basis in the layers before. -/
def tableAt (st loc : Nat) : Nat :=
  48 + ((List.range st).flatMap fun t => (List.range (s.depth t)).map (highBits s t)).sum +
    ((List.range loc).map (highBits s st)).sum

def coin (slot : Nat) : TTerm := { slot := .lit slot, lane := .fixed (.lit coins) }
def coordinate (i : Nat) : TTerm := gf (coordAt + i)
/-- The point of the first pair of a layer. -/
def imageAt (st loc : Nat) : Nat := if loc + 1 = s.depth st then pointAt s st else s.start st + loc + 1

/-- `beta * y` at the first pair of the layer. -/
def productRow (st loc : Nat) : TRow :=
  { start := 0, count := P 0, a := lin [coin (betaAt (s.start st + loc))], b := lin [coordinate (imageAt s st loc)],
    c := lin [{ slot := P 2 + .lit (s.start st + loc) }], dst := some 0 }

/-- `beta` times basis element `b` of the next step. -/
def tableRow (st loc b : Nat) : TRow :=
  { start := .lit coins, count := 1, a := lin [coin (betaAt (s.start st + loc))],
    b := lin [] (word (s.delta (s.start st + loc + 1) (2 ^ b))),
    c := lin [{ slot := .lit (tableAt s st loc + b) }], dst := some 0 }

/-- `x + alpha + beta * y` at pair `u`. -/
def factor (st loc u : Nat) : TLin :=
  let i := s.start st + loc
  lin ([coin (alphaAt i), coordinate i, { slot := P 2 + .lit i }] ++ (if u.testBit 0 then [coin (betaAt i)] else []) ++
    ((List.range (highBits s st loc)).filter fun b => u.testBit (b + 1)).map fun b => coin (tableAt s st loc + b))
    (word (s.delta i u))

/-- `BinPcsVerify.foldPair` at pair `u`. -/
def pairRow (st loc u : Nat) : TRow :=
  { start := 0, count := P 0, a := factor s st loc u, b := lin [symbol s st loc (2 * u), symbol s st loc (2 * u + 1)],
    c := lin [symbol s st loc (2 * u), { slot := .lit (layerAt s st (loc + 1) u) }], dst := some 1 }

def layerRows (st loc : Nat) : List TRow :=
  productRow s st loc :: ((List.range (highBits s st loc)).map (tableRow s st loc) ++
    (List.range (2 ^ (s.depth st - loc - 1))).map (pairRow s st loc))

def foldRows (st : Nat) : List TRow := (List.range (s.depth st)).flatMap (layerRows s st)

def foldItems : List TItem :=
  [.link { srcSeg := 0, srcStride := 5, dstSeg := 1, dstBase := .lit coordAt, dstStride := P 1 + 3, count := P 0,
           pairs := ofList ((List.range (s.steps + 3)).map fun j => (.lit j, .lit j)) },
   .region { seg := 1, laneVars := 7, slotVars := P 1, packed := 2047,
             rows := .app (ofList (foldRows s 0))
               (.app (.when (.lt 1 (P 3)) (ofList (foldRows s 1))) (.when (.lt 2 (P 3)) (ofList (foldRows s 2)))) }]

end folds

def folds : Tmpl := bySched (P 4) fun s => ofList (foldItems s)

/-! ## `select`

Segment 0 holds the routes, whose word `1 + st` is the draw's place in the
tree of stage `st`, and segment 1 the fibers in lanes of 256 slots.
Parameters: `0` the number of draws, `1` the slot that the stage-1 fiber is
checked against, `2` the schedule. -/

section select
variable (s : Sched)

/-- The slot of the address bits of stage `st + 1`; the layers follow. -/
def bitsAt (st : Nat) : Nat := 192 + (2 ^ s.k1 - 1) * st
/-- Symbol `i` after `b` address bits. -/
def nodeAt (st b i : Nat) : Nat :=
  if b = 0 then fiberAt (st + 1) + i else bitsAt s st + 1 + 2 ^ s.depth (st + 1) - 2 ^ (s.depth (st + 1) - b + 1) + i

def addressRow (st b : Nat) : TWRow :=
  { start := 0, count := P 0, a := wlin [] 1,
    cross := some { seg := 0, word := .lit (1 + st), wordVars := 5, laneVars := 7, op := .lit (srl b) },
    c := wlin [wt (8 * bitsAt s st + b)], dst := some 0 }

def addressRows : List TWRow :=
  (List.range 2).flatMap fun st => (List.range (s.depth (st + 1))).map (addressRow s st)

/-- One of two symbols by address bit `b`: `dst` is a layer's, or the fold. -/
def chooseRow (st b i : Nat) : TRow :=
  let left : TTerm := { slot := .lit (nodeAt s st b (2 * i)) }
  let last := b + 1 = s.depth (st + 1)
  { start := 0, count := P 0, a := lin [gf (8 * bitsAt s st + b)],
    b := lin [left, { slot := .lit (nodeAt s st b (2 * i + 1)) }],
    c := lin [left, { slot := if last then (if st = 0 then P 1 else .lit (foldAt st)) else .lit (nodeAt s st (b + 1) i) }],
    dst := if last then none else some 1 }

def chooseRows : List TRow :=
  (List.range 2).flatMap fun st => (List.range (s.depth (st + 1))).flatMap fun b =>
    (List.range (2 ^ (s.depth (st + 1) - b - 1))).map (chooseRow s st b)

def selectItems : List TItem :=
  [.word { seg := 1, laneVars := 7, wordVars := 11, rows := ofList (addressRows s) },
   .region { seg := 1, laneVars := 7, slotVars := 8, tailEnd := some 0, rows := ofList (chooseRows s) }]

end select

def select : Tmpl := bySched (P 2) fun s => ofList (selectItems s)

end Dsig.Sheetpan.Fibers
