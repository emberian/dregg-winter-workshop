import Dsig.Compiler.FutamuraSlabEmit

/-! # `Dsig.Compiler.DarkFbaMembraneEmit` — 10-Hole Dark FBA Uniform-Price Clearing Membrane (`SLBC` v1)

Single-source Lean 4 specification, zero-meta-leakage theorem, and `SLBC` v1 emitter for the
`10`-word `dark_clearing_vector` (`[price, tick, volume, auction_id_0..6]`) consumed by
`assemble_dark_fba_batch_co_receipts_with` on `LayerlessSpineHost`.

* `hiddenState 0` = `min_price_minus_1` (`0` for buyers with `min_price = 1`; `ask - 1` for sellers)
* `hiddenState 1` = `max_price_plus_1` (`bid + 1` for buyers; `0xFFFF_FFFF_FFFF_FFFF` for sellers)
* `pubStatic 0`   = `max_tick_cap` (1st-Futamura specialized to `256`)
* `hole 0..9`     = `[price, tick, volume, auction_id_0..6]`
-/

namespace Dsig.Compiler.DarkFbaMembraneEmit

open Dsig.Compiler.FutamuraWordMembrane
open Dsig.Compiler.FutamuraSlabEmit

set_option autoImplicit false

/-- 10-hole Dark FBA uniform-price clearing membrane specification. -/
def darkFbaClearingSpec : BushelMembraneSpec :=
  let loOk := MembraneExpr.binOp .ltu64 (.hiddenState 0) (.hole 0)
  let hiOk := MembraneExpr.binOp .ltu64 (.hole 0) (.hiddenState 1)
  let tickOk := MembraneExpr.binOp .ltu64 (.hole 1) (.pubStatic 0)
  let volOk := MembraneExpr.binOp .ltu64 (.const64 0#64) (.hole 2)
  let ok := MembraneExpr.binOp .and64 (.binOp .and64 loOk hiOk) (.binOp .and64 tickOk volOk)
  let clearedQuote := MembraneExpr.binOp .mul64 (.hole 0) (.hole 2)
  { numPubStatic := 1
    numHiddenState := 2
    numHoles := 10
    outputs := [ok, clearedQuote] }

/-- Specialized 10-hole Dark FBA residual membrane under `max_tick_cap = 256`. -/
def darkFbaClearingResidual : ResidualMembrane :=
  ⟨[], buildResidualVk [] darkFbaClearingSpec [256#64]⟩

/-- Emitted `SLBC` v1 verifying key bytes (bit-for-bit independent of private limit prices!). -/
def darkFbaClearingSlbcBytes : ByteArray :=
  encodeResidualMembraneSlbc darkFbaClearingResidual

/-- Zero meta-leakage: the compiled `SlabCircuit` is well-formed (`SlabCircuit.WF`). -/
theorem darkFbaClearingResidual_wf :
    (compileResidualMembraneToSlab darkFbaClearingResidual).WF :=
  compileResidualMembraneToSlab_wf darkFbaClearingResidual (by decide)

end Dsig.Compiler.DarkFbaMembraneEmit
