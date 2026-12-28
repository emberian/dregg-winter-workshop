import Dsig.Sheetpan.Fibers

/-!
# `Dsig.Sheetpan.FinalValue`: the final polynomial at the last coins

An opening ends in the 512 monomial coefficients of a polynomial in nine
variables, which the verifier evaluates at the last nine coins
(`BinPcsVerify.finalEvalOf`). The rows fold the coefficients one variable at a
time, the first coin first: symbol `n` after `k + 1` coins is symbol `2 n`
plus the coin times symbol `2 n + 1`.

One region over segment 0, in lanes of eight slots; the coefficients fill 64
lanes. Parameters: `0` the region's lane variables; `1` the first lane of the
coefficients; `2` the first lane of the folds, whose last lane holds the value
in slot 0 and whose next two lanes hold the coins; `3` the word of the first
coin, a coin every 64 words. `Dsig.Sheetpan.FinalValueSound` states the value.
-/

namespace Dsig.Sheetpan.FinalValue

open Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Fibers
open Dsig.Sheetpan.Forest (P lin)

set_option autoImplicit false

/-- Variables of the final polynomial. -/
def vars : Nat := 9
/-- Lanes of its coefficients; the folds and their last lane take as many. -/
def lanes : Nat := 64

/-- The first lane of the symbols after `k ≤ 6` coins. -/
def laneAt (k : Nat) : Ex := if k = 0 then P 1 else P 2 + .lit (lanes - 2 ^ (7 - k))
def coin (k : Nat) : TTerm := { slot := .lit (k % 8), lane := .fixed (P 2 + .lit (lanes + k / 8)) }

/-- Fold by coin `k < 6`: slot `4 side + pair` of a lane, from the two lanes below it. -/
def foldRow (k side pair : Nat) : TRow :=
  let below (slot : Nat) : TTerm := { slot := .lit slot, lane := .child (laneAt k + .lit side) (2 * laneAt (k + 1)) }
  { start := laneAt (k + 1), count := .lit (2 ^ (5 - k)), a := lin [below (2 * pair + 1)], b := lin [coin k],
    c := lin [below (2 * pair), { slot := .lit (4 * side + pair) }], dst := some 1 }

/-- The last three folds share the last lane: slots 4 to 7, then 2 and 3, then 0. -/
def lastRow (k from' to' : Nat) (above : Bool) : TRow :=
  let source (slot : Nat) : TTerm := { slot := .lit slot, lane := if above then .shift 0 1 else .same }
  { start := P 2 + .lit (lanes - 1), count := 1, a := lin [source (from' + 1)], b := lin [coin k],
    c := lin [source from', { slot := .lit to' }], dst := some 1 }

def rows : List TRow :=
  ((List.range 6).flatMap fun k => (List.range 4).flatMap fun pair => (List.range 2).map fun side => foldRow k side pair) ++
    (List.range 4).map (fun pair => lastRow 6 (2 * pair) (4 + pair) true) ++
    [lastRow 7 4 2 false, lastRow 7 6 3 false, lastRow 8 2 0 false]

def coins : TLink :=
  { srcSeg := 0, srcBase := P 3, srcStride := 6, dstSeg := 0, dstBase := 64 * (P 2 + .lit lanes), dstStride := 3,
    count := .lit vars, pairs := ofList ((List.range 5).map fun i => (.lit i, .lit i)) }

def value : Tmpl :=
  .app (.one (.link coins))
    (.one (.region { seg := 0, laneVars := P 0, slotVars := 3, tailStart := P 2,
                     tailEnd := some (P 2 + .lit (lanes + 2)), rows := ofList rows }))

end Dsig.Sheetpan.FinalValue
