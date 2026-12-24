-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Jsp2Statement
import Dsig.Tactics.StdAxioms

/-!
Diagnostic adapter for a depth-16 Quarter wire with 58 distinct queries and
the first five words omitted per leaf. Reads 58 records (big-endian u24 index,
40 bytes), then the proof, and returns the tree opening `KeccakTree48` checks.
Only expands the wire. The consumer must check indices, pivots, tree and folds.
-/
namespace Dreggference.Evm.Jsp2Expand

set_option autoImplicit false
open Dreggference.Evm EvmDsl

private def atCd (i : Nat) := eCalldataLoad (pushNat i)
private def check (cond : EvmStmt) := require cond "InvalidExpansion()"
private def queries := 58
private def hints := 68
private def proof := hints + queries * 43
private def opening := proof + Jsp2Statement.prefixBytes
private def fibers := opening + 16208
/-- After the fibers come two counts, then the siblings; the nonce and a count follow them. -/
private def siblings := fibers + queries * 472 + 16
private def fixedLen := queries * (43 + 472) + Jsp2Statement.prefixBytes + Jsp2Statement.openingBytes
private def copyAt (dst src len : Nat) :=
  calldataCopy (pushNat (4096 + dst)) (pushNat src) (pushNat len)

private def leaf (i : Nat) : EvmStmt :=
  let dst := 80 + i * 544
  seqList [
    mstore (pushNat (4096 + dst)) (eShr (atCd (hints + i * 43)) (pushNat 232)),
    copyAt (dst + 32) (hints + i * 43 + 3) 40,
    copyAt (dst + 72) (fibers + i * 472) 472]

private def expandTree : EvmStmt :=
  let len := atCd 36
  let paths := eSub len (pushNat fixedLen)
  let records := 80 + queries * 544
  seqList [
    check (eIsZero eCallvalue),
    check (eEq (atCd 4) (pushNat 32)),
    check (eGe len (pushNat fixedLen)),
    check (eLe paths (pushNat (644 * 48))),
    check (eLe (eAdd (pushNat 68) len) eCalldataSize),
    check (eEq (eShr (atCd proof) (pushNat 192)) (pushNat 0x4a53505100000000)),
    copyAt 0 (opening + 16) 48,
    mstore (pushNat (4096 + 48)) (pushNat queries),
    seqList ((List.range queries).map leaf),
    calldataCopy (pushNat (4096 + records)) (pushNat siblings) paths,
    eAdd (pushNat records) paths, pushNat 4096, .halt .returnOp]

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
