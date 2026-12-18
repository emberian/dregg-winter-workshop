import Dsig.Sheetpan.Gen

/-!
# `Dsig.Sheetpan.Carry`: the carried claim of a verified leaf

A verified leaf (a cycle Base key whose table also carries a recorded verifier) registers
`Leaf.template` at line width 0, so the leaf piece publishes no carry word; this template writes
the 224 carry slots of the statement (`cycle.rs` `WIDTH`: 222 point coordinates, the mix, the
value) instead. Each carry slot is either an extension slot of the segment holding the recorded
receivers (a challenge slot for a point coordinate, the deferred weight's input slot for the
value) or one of two constants, zero and one (the coordinates the flat point does not use, the
selector bits of the flat map's index, the zero mix). It is installed over two piece-local
segments: `0` the receivers' segment, `1` a constant segment of one-word lanes.

* the constant segment's words `0 .. 4` are zero, word `8` is one and words `9 .. 12` are zero:
  its slot `0` holds the extension element zero and its slot `1` the extension element one (each
  slot five words of eight, as `LeafLay.limbs` reads a slot);
* the statement publishes, from position `carryAt`, five words per carry slot `i < 224`: those of
  the receivers' segment's slot `s - 2` when the slot's source word `s` is at least two, those of
  the constant segment's slot `s` otherwise.

Parameter words: `0` the constant segment's lane variables, `1` carryAt, `2` the position in the
parameter list of the 224 source words (`tab`), `tab + i` the source of carry slot `i`.
`Dsig.Sheetpan.CarrySound.carry_holds` states what a satisfying table publishes.
-/

namespace Dsig.Sheetpan.Carry

open Dsig.Sheetpan Dsig.Sheetpan.Gen

set_option autoImplicit false

def P (i : Nat) : Ex := .param (.lit i)

def constVars : Ex := P 0
def carryAt : Ex := P 1
def tab : Ex := P 2

/-- The carry slots: `cycle.rs` `WIDTH`. -/
def width : Nat := 224

/-- The source word of the carry slot bound `v` deep. -/
def src (v : Nat) : Ex := .param (tab + .var v)

/-- Lanes `start .. start + count` of the constant segment hold `k`. -/
def fixRow (start count k : Nat) : TWRow :=
  { start := .lit start, count := .lit count, c := { terms := .one { word := 0 }, const := .lit k } }

def constT : TWRegion :=
  { seg := 1, laneVars := constVars, wordVars := 0,
    rows := .app (.one (fixRow 0 5 0)) (.app (.one (fixRow 8 1 1)) (.one (fixRow 9 4 0))) }

/-- The carry slots whose source is a slot of the receivers' segment. -/
def mainPublishT : TPublish :=
  { seg := 0,
    pairs := .range (.lit width) (.when (.lt 1 (src 0))
      (.range 5 (.one (carryAt + 5 * .var 1 + .var 0, 8 * (src 1 - 2) + .var 0)))) }

/-- The carry slots whose source is a constant. -/
def constPublishT : TPublish :=
  { seg := 1,
    pairs := .range (.lit width) (.when (.lt (src 0) 2)
      (.range 5 (.one (carryAt + 5 * .var 1 + .var 0, 8 * src 1 + .var 0)))) }

def template : Tmpl :=
  .app (.one (.word constT)) (.app (.one (.publish mainPublishT)) (.one (.publish constPublishT)))

end Dsig.Sheetpan.Carry
