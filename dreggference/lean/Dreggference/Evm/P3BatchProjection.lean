-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3Wide

/-!
Public arithmetic-input fingerprint diagnostic. Input is alpha, then one or
more coefficients, each a canonical 24-byte LE192 word. The caller must fix
and bind the coefficient count and all input bytes. A real batch protocol
must derive alpha AFTER commitment to the arithmetic trace and batch manifest,
then prove the identical evaluation of its committed input vector.
No challenge derivation, commitment or payment authorization is supplied here.
-/
namespace Dreggference.Evm.P3BatchProjection
set_option autoImplicit false
open Dreggference.Evm EvmDsl
private def c := pushNat
private def g (i : Nat) := eMload (c i)
private def put (i : Nat) := mstore (c i)

def prog : EvmProg := {
 fns:=P3Wide.fns
 main:=seqList [
  require (eAnd (eIsZero eCallvalue) (eAnd (eGe eCalldataSize (c 48))
    (eAnd (eLe eCalldataSize (c 131064)) (eIsZero (eMod eCalldataSize (c 24)))))) "InvalidProjection()",
  P3Wide.init 0x1000,
  put 0x400 (P3Wide.readF 0x1000 (c 0)),put 0x420 (P3Wide.readF 0x1000 (c 24)),
  put 0x440 (c 48),
  whileDo (eLt (g 0x440) eCalldataSize) (seqList [
    put 0x420 (eXor (P3Wide.times (g 0x420) (g 0x400)) (P3Wide.readF 0x1000 (g 0x440))),
    put 0x440 (eAdd (g 0x440) (c 24))]),
  returnWords [g 0x420]] }

theorem prog_refines (code : ByteArray) (hc : prog.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0,ctx,s⟩) (prog.eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty
#assert_std_axioms prog_refines
end Dreggference.Evm.P3BatchProjection
