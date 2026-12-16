-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3NativeRing

/-!
Ring closure for the dedicated one-note exit. The full call accepts the
value, 21 point coordinates, 192 tensor rows, 30 draws, and folded advice.
The caller authenticates the full point and all draws. The short
144-byte entry expands the six low coordinates for transcript replay.
-/
namespace Dreggference.Evm.P3ExitRing
open Dreggference.Evm EvmDsl

def prog : EvmProg := P3NativeRing.exit

theorem prog_refines (code : ByteArray) (hc : prog.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code)
    (s : Jaune.Frame.State) (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (prog.eval ctx s) :=
  evmCompile_sound_jaune_exit prog code hc ctx hCode s hEmpty

#assert_std_axioms prog_refines
end Dreggference.Evm.P3ExitRing
