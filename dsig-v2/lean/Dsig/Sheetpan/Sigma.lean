import Dsig.Sheetpan.Weight

/-!
# `Dsig.Sheetpan.Sigma`: the claim of a table's lane evaluations at alpha

A table's claim starts from 64 lane evaluations. Bit `k` of all 64, packed
into a word, is coefficient `c_k`, and the claim is
`sigma = sum_(k < 320) alpha ^ k c_k` (`BinPcsVerify.sigmaOf`).

The transpose runs in a tape of 32-word lanes, seven groups of 64: group `g`
lane `i` word `j` is limb `j` of symbol `i` after `g` rounds, and each round
exchanges half words between lanes `i` and `i + 32` into lanes `2 i` and
`2 i + 1` of the next group. The last group is the packed words, and 65 lanes
of the data segment sum them: lane `b` holds `c_b, c_(64+b), .., c_(256+b)`,
their Horner sum at `alpha ^ 64` and the running total.

Segments: `0` the data, `1` the tape, `2` the one that holds alpha.
Parameters: `0` the lane variables of the data in eight-slot lanes; `1` the
word of the first lane evaluation; `2` the first of the 65 lanes; `3` the lane
from which every slot has a zero tail; `4` the word of alpha; `5` whether the
final coefficients lie in these data, with `6` the lane of the highest, which
is alone in its lane. `Dsig.Sheetpan.SigmaSound` states the claim.
-/

namespace Dsig.Sheetpan.Sigma

open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Fibers
open Dsig.Sheetpan.Forest (P lin)

set_option autoImplicit false

/-! ## The transpose -/

/-- Round `g`: the shift and the mask of the words exchanged. -/
def shift (g : Nat) : Nat := 32 / 2 ^ g
def mask (g : Nat) : Nat := (2 ^ 64 - 1) / (2 ^ shift g + 1)

def upper (j : Nat) : TWTerm := { word := .lit j, lane := .shift 32 0 }
def below (g j side : Nat) : TWTerm := { word := .lit j, lane := .child (.lit (64 * (g + 1) + side)) (.lit (2 * (64 * g))) }

def mixRow (g j : Nat) : TWRow :=
  { start := .lit (64 * g), count := 32, a := wlin [upper j, wt j (srl (shift g))],
    b := wlin [] (mask g), c := wlin [wt (j + 5)] }
def evenRow (g j : Nat) : TWRow :=
  { start := .lit (64 * g), count := 32, a := wlin [], b := wlin [],
    c := wlin [wt j, below g j 0, wt (j + 5) (sll (shift g))] }
def oddRow (g j : Nat) : TWRow :=
  { start := .lit (64 * g), count := 32, a := wlin [], b := wlin [], c := wlin [upper j, below g j 1, wt (j + 5)] }

def transposeRows : List TWRow :=
  (List.range 6).flatMap fun g => (List.range 5).flatMap fun j => [mixRow g j, evenRow g j, oddRow g j]

def five : Many (Ex × Ex) := ofList ((List.range 5).map fun i => (.lit i, .lit i))
def lanesIn : TLink := { srcSeg := 0, srcBase := P 1, srcStride := 3, dstSeg := 1, dstStride := 5, count := 64, pairs := five, copy := false }
/-- The packed words go to slot 7 of the 64 lanes. -/
def wordsOut : TLink :=
  { srcSeg := 1, srcBase := .lit (6 * 64 * 32), srcStride := 5, dstSeg := 0, dstBase := P 2 * 64 + 56, dstStride := 6,
    count := 64, pairs := five, copy := false }

/-! ## The sum -/

def alphaT : TTerm := { slot := 0, lane := .fixed (P 2 + 64) }
def alpha64 : TTerm := { slot := 1, lane := .fixed (P 2 + 64) }
def slot (i : Nat) : TTerm := { slot := .lit i }
def before (i : Nat) : TTerm := { slot := .lit i, lane := .shift 0 1 }
def packedT (d : Nat) : TTerm := { slot := 7, gf := some (.lit d) }

def each (a b c : List TTerm) (dst : Nat) : TRow :=
  { start := P 2, count := 64, a := lin a, b := lin b, c := lin c, dst := some (.lit dst) }
def firstLane (c : List TTerm) (k : Limbs) (dst : Nat) : TRow :=
  { start := P 2, count := 1, a := lin [], b := lin [], c := lin c k, dst := some (.lit dst) }
def laterLanes (a b c : List TTerm) (dst : Nat) : TRow :=
  { start := P 2 + 1, count := 63, a := lin a, b := lin b, c := lin c, dst := some (.lit dst) }

def sumRows : List TRow :=
  [{ start := P 2 + 64, count := 1, a := lin [], b := lin [], c := lin [slot 1, { slot := 0, frob := 6 }], dst := some 0 },
   firstLane [slot 0] Forest.one 0, laterLanes [before 0] [alphaT] [slot 0] 0,
   each [packedT 4] [alpha64] [slot 1, packedT 3] 0, each [slot 1] [alpha64] [slot 2, packedT 2] 0,
   each [slot 2] [alpha64] [slot 3, packedT 1] 0, each [slot 3] [alpha64] [slot 4, packedT 0] 0,
   each [slot 0] [slot 4] [slot 5] 0,
   firstLane [slot 5, slot 6] {} 1, laterLanes [] [] [slot 5, slot 6, before 6] 1]

def alphaIn : TLink :=
  { srcSeg := 2, srcBase := P 4, srcStride := 3, dstSeg := 0, dstBase := (P 2 + 64) * 64, dstStride := 3, count := 1, pairs := five }

/-- The final coefficients below the highest have zero tails, and the highest
    is the one live slot of its lane. -/
def coefficients : TRegion :=
  { seg := 0, laneVars := P 0, slotVars := 3, tailEnd := some (P 6 + 1),
    rows := .one { start := P 6, count := 1, a := lin [], b := lin [], c := lin [slot 1] } }

def sigma : Tmpl :=
  .app (ofList [.link lanesIn, .link wordsOut, .link alphaIn, .word { seg := 1, laneVars := 9, wordVars := 5, rows := ofList transposeRows }])
    (.app (.when (P 5) (.one (.region coefficients)))
      (.one (.region { seg := 0, laneVars := P 0, slotVars := 3, tailStart := P 3, rows := ofList sumRows })))

end Dsig.Sheetpan.Sigma
