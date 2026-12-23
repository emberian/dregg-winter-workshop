import Dsig.ConcreteSecurity.EverydayRows
import Dsig.ConcreteSecurity.HidingRows

/-! # `Aikwua.SecurityTiers`: the opening's rows at the two deployed tiers

An epoch's proof commits its trace in one hiding opening whose schedule is a row of a table: at
`Everyday80` (the default) `everydayHidingOffchainRows`, at `Standard128` (the reference) the rows of
`hidingRows` with the 128-bit target. Every row of either has the opening's soundness statement
`Row.OpeningSound` at its own target, and no default row meets the reference target.

Kept in its own module so that the emitter does not link the tables' initializers.
-/

namespace Aikwua.SecurityTiers

open Dsig.ConcreteSecurity
open Dsig.ConcreteSecurity.BinPcsPlan

set_option autoImplicit false

/-- The default tier's rows: `2^-80` against `2^40` quantum queries. -/
def everyday80Rows : List Row := everydayHidingOffchainRows

/-- The reference tier's rows: `2^-128` against `2^64` quantum queries. -/
def standard128Rows : List Row := hidingRows.filter fun r => r.target == .qrom128

theorem aikwua_everyday80_sound (r : Row) (hr : r ∈ everyday80Rows) : r.OpeningSound :=
  everydayHidingOffchainRows_opening r hr

theorem aikwua_standard128_sound (r : Row) (hr : r ∈ standard128Rows) :
    r.OpeningSound ∧ r.soundness ≤ Frac.twoNeg 128 :=
  hidingRows_opening r (List.mem_filter.1 hr).1

theorem aikwua_everyday80_target : everyday80Rows.all (fun r => r.target == .everyday80) = true := by decide +kernel

/-- No row of the default tier meets the reference tier's target. -/
theorem aikwua_tiers_distinct :
    everyday80Rows.all (fun r => !Row.meets { r with target := .qrom128 }) = true := by decide +kernel

end Aikwua.SecurityTiers
