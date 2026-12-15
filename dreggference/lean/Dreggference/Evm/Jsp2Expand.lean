-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.CompileSound
import Dsig.Tactics.StdAxioms

/-!
Diagnostic adapter for the depth-16 Quarter fixture with 58 distinct
queries, 591 sibling digests and the first five words omitted per leaf.
Reads the proof followed by 58 records (big-endian u24 index, 40 bytes).
Only expands the wire. The consumer must check indices, pivots, tree and folds.
-/
namespace Dreggference.Evm.Jsp2Expand

set_option autoImplicit false
open Dreggference.Evm EvmDsl

private def atCd (i : Nat) := eCalldataLoad (pushNat i)
private def check (cond : EvmStmt) := require cond "InvalidExpansion()"
private def copyAt (dst src len : Nat) :=
  calldataCopy (pushNat (4096 + dst)) (pushNat (68 + src)) (pushNat len)

private def leaf (i : Nat) : EvmStmt :=
  let dst := 80 + i * 544
  let hint := 93656 + i * 43
  seqList [
    mstore (pushNat (4096 + dst)) (eShr (atCd (68 + hint)) (pushNat 232)),
    copyAt (dst + 32) (hint + 3) 40,
    copyAt (dst + 72) (37880 + i * 472) 472]

private def expandTree : EvmStmt :=
  let len := 93656 + 58 * 43
  seqList [
    check (eIsZero eCallvalue),
    check (eEq (atCd 4) (pushNat 32)),
    check (eEq (atCd 36) (pushNat len)),
    check (eLe (pushNat (68 + len)) eCalldataSize),
    check (eEq (eShr (atCd 68) (pushNat 192)) (pushNat 0x4a53505100000000)),
    copyAt 0 21688 48,
    mstore (pushNat (4096 + 48)) (pushNat 58),
    seqList ((List.range 58).map leaf),
    copyAt 31632 65272 28368,
    pushNat 60000, pushNat 4096, .halt .returnOp]

def prog : EvmProg := {
  fns := #[]
  main := selectorDispatch [("jsp2Expand(bytes)", expandTree)] (revertErr "InvalidExpansion()")
}

theorem prog_refines (code : ByteArray) (hComp : prog.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (prog.eval ctx s) :=
  evmCompile_sound_jaune_exit prog code hComp ctx hCode s hEmpty

#assert_std_axioms prog_refines

end Dreggference.Evm.Jsp2Expand
