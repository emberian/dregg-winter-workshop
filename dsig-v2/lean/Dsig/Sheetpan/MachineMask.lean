import Dsig.Sheetpan.Gen

/-!
# D12 Machine public words at Cycle Base

The single `FixedWordSlice(0, 1, 37)` uses one lane per word of the
statement. The scalar piece binds each lane's input at slot 13 to both the
public word and the wiring message. This piece checks the bits in slots
0 through 12 and evaluates them at the six low wiring challenges.

Parameter 0 is the first allocated lane. Parameters 1 through 192 are
the absolute scalar slots of the 64 basis values, in bit then limb order.
Both regions use segment 0 (`leafrows`) with 256 eight-word slots per lane.
-/

namespace Dsig.Sheetpan.MachineMask

open Dsig.Sheetpan.Gen

set_option autoImplicit false

private def firstLane : Ex := .param 0
private def lanes : Ex := 37

/-- Extract bit `i` with the packed `Srl i` and the mask 1. The five
    field limbs of each slot hold five individual bit words. -/
private def extractBit (i : Ex) : TWRow :=
  { start := firstLane, count := lanes
    a := { terms := .one { word := 8 * 13, op := 2 + 256 * i } }
    b := { const := 1 }
    c := { terms := .one { word := 8 * (i / 5) + i % 5 } } }

private def products (i j : Ex) : TRow :=
  let s : Ex := .param (1 + 3 * i + j)
  { start := firstLane, count := lanes
    a := { terms := [{ slot := i / 5, gf := some (i % 5) }] }
    b := { terms := [{ slot := s % 256, lane := .fixed (s / 256) }] }
    c := { terms := [{ slot := 14 + 3 * i + j }] } }

/-- The 64 product triples start at 14. The result triple starts at
    206, so its limb is the last term of the same stride-three sum. -/
private def total (j : Ex) : TRow :=
  { start := firstLane, count := lanes
    c := { terms := (List.range 65).map fun i => { slot := Ex.lit (14 + 3 * i) + j } } }

def template : Gen.Tmpl :=
  .app (.one (.word {
      seg := 0, laneVars := 9, wordVars := 11
      rows := .range 64 (.one (extractBit (.var 0))) }))
    (.one (.region {
      seg := 0, laneVars := 9, slotVars := 8
      tailStart := firstLane, tailEnd := some (firstLane + lanes)
      rows := .app (.range 64 (.range 3 (.one (products (.var 1) (.var 0)))))
        (.range 3 (.one (total (.var 0)))) }))

end Dsig.Sheetpan.MachineMask
