-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.CompileSound
import Dsig.Tactics.StdAxioms

/-!
Loopback Osaka transport experiment. Each part supplies length, eight
ordered chunk digests, its index and its bytes. A log witnesses delivery
of this particular part only. No proof validity or settlement authority.
-/
namespace Dreggference.Evm.ReceiptParts
open Dreggference.Evm EvmDsl
set_option autoImplicit false
private def c := pushNat
private def cd (i : Nat) := eCalldataLoad (c i)
private def need (p : EvmStmt) := require p "InvalidPart()"
private def chunk := 98304
private def index := cd 288
private def size := eSub eCalldataSize (c 320)
private def offset := eMul index (c chunk)
private def rest := eSub (cd 0) offset
private def digest := eCalldataLoad (eAdd (c 32) (eShl index (c 5)))

def prog : EvmProg := {
  fns := #[]
  main := seqList [
    need (eEq eChainId (c 31337)),need (eIsZero eCallvalue),
    need (eGt eCalldataSize (c 320)),need (eLe (cd 0) (c (8*chunk))),
    need (eLt index (c 8)),need (eLt offset (cd 0)),
    need (eEq size (ifThenElse (eLt rest (c chunk)) rest (c chunk))),
    calldataCopy (c 0) (c 0) (c 288),
    calldataCopy (c 0x1000) (c 320) size,
    need (eEq digest (eKeccakMem (c 0x1000) size)),
    emitEvent "Part(bytes32,uint256,bytes32)" [eKeccakMem (c 0) (c 288),index] [digest],
    stopOk] }

theorem prog_refines (code : ByteArray) (hc : prog.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0,ctx,s⟩) (prog.eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty
#assert_std_axioms prog_refines
end Dreggference.Evm.ReceiptParts
