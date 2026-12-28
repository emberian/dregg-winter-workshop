-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Sheetpan.Gen

/-! The first fold of the Machine opening at Cycle Base. Each of the 32
lanes holds two triples of GF64 words. The six products implement cubic
multiplication with the common challenge in lane 32. The challenges,
received values and carry are padded to five limbs in their field slots.
The expanded receiver also copies 37 public words into scalar slots. -/

namespace Dsig.Sheetpan.MachineRing

open Dsig.Sheetpan.Gen

set_option autoImplicit false

private def field (xs : List Nat) : TLin :=
  { terms := xs.map fun i => { slot := .lit i }, sort := true }

private def product (i : Nat) (js : List Nat) : TRow :=
  { start := 0, count := 32
    a := field (js ++ js.map (· + 3))
    b := { terms := js.map fun j => { slot := .lit j, lane := .fixed 32 } }
    c := field [6 + i] }

private def reduction (js : List Nat) : TRow :=
  { start := 0, count := 32, c := field js }

private def width : Ex := .param 0

private def ring : TRegion :=
  let products := [[0], [1], [2], [0, 1], [0, 2], [1, 2]].zipIdx.map fun (js, i) => product i js
  let sums := [[0, 6, 7, 8, 11, 12], [1, 6, 9, 11, 13], [2, 6, 7, 10, 14]].map reduction
  { seg := 0, laneVars := width - 13, slotVars := 4, tailEnd := some 39
    rows := (products ++ sums).foldr (fun r rs => .app (.one r) rs) .nil }

private def zero (start count word : Ex) : TWRow :=
  { start, count, c := { terms := .one { word } } }

private def pad (start count slots first : Ex) : Many TWRow :=
  .range slots (.range (5 - first) (.one (zero start count (8 * .var 1 + first + .var 0))))

/-- Draw 110 starts immediately after the 15 opening rounds. Its low
twenty bits must be zero. The rate is 17 words per squeeze. -/
private def grinding : TWRow :=
  let atWord := 8192 + 17 * 110
  { start := .lit (atWord / 128), count := 1
    a := { terms := .one { word := .lit (atWord % 128) } }
    b := { const := 1048575 } }

private def bits : TWRegion :=
  { seg := 0, laneVars := width - 13, wordVars := 7
    rows := .app (pad 0 32 6 1) (.app (pad 32 6 3 1) (.app (pad 38 1 1 3) (.one grinding))) }

/-- The source addresses are the registered step's state output ports.
The template takes the segment width followed by the 37 port indices. -/
private def expanded : Tmpl :=
  let copy := fun (base count : Ex) => TItem.link {
    srcSeg := 1, dstSeg := 0, dstBase := 8 * (1280 + base), copy := false
    pairs := .range count (.one (.param (1 + base + .var 0), 8 * .var 0)) }
  let upper : TWRegion := { seg := 0, laneVars := 17, wordVars := 3
                            rows := .range 4 (.one (zero 1280 37 (1 + .var 0))) }
  .app (.one (.word upper)) (.app (.one (copy 0 32)) (.one (copy 32 5)))

def template : Tmpl :=
  .app (.one (.region ring)) (.app (.one (.word bits)) (.when (.lt 20 width) expanded))

#guard (ring.inst [20] []).rows.length == 9
#guard (bits.inst [26] []).rows.length == 39
#guard (template.piece [20]).items.length == 2
#guard (template.piece (26 :: List.range 37)).items.length == 5

end Dsig.Sheetpan.MachineRing
