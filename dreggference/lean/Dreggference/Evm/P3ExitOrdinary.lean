-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3NativeOrdinary

/-!
Exit1 ordinary wiring. The input has 20 gate coordinates, 20 witness
coordinates and gamma, each a little-endian Poly192 value, followed by
the 168-byte public request. The tape evaluates the non-permutation
gates, including the initial sponge states, path selectors and public
root and nullifier equalities.
-/
namespace Dreggference.Evm.P3ExitOrdinary
set_option autoImplicit false
open Dreggference.Evm EvmDsl

def prog (book : Nat) (plan : P3NativeOrdinary.Plan) : EvmProg :=
  P3NativeOrdinary.progLayout book plan 984 1152

theorem prog_refines (book : Nat) (plan : P3NativeOrdinary.Plan) (code : ByteArray)
    (hc : (prog book plan).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code)
    (s : Jaune.Frame.State) (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((prog book plan).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty

#assert_std_axioms prog_refines
end Dreggference.Evm.P3ExitOrdinary
