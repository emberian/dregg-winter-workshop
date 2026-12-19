-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.CompileSound
import Dreggference.Evm.DreggFiVault
import Dsig.Tactics.StdAxioms

/-!
Compute the 528-byte slab statement for JSP2 (66 little-endian words, Lean
`Dsig.Verifier.SlabStatement.statementWords`) from the vault's two digests
and a candidate envelope (11 ABI words followed by the pinned Quarter wire).
Each runtime pins a single wire tag and ZKU1 profile. Both consume the
same public relation. Transcript consumers must separately pin the domain.
Checks the pinned descriptor, amount/address widths and opening header.
This is a transcript input, with no proof acceptance or receipt selector.
-/
namespace Dreggference.Evm.Jsp2Statement

set_option autoImplicit false
open Dreggference.Evm EvmDsl

-- Keccak-256 of the uncompressed Lean JSP2 port descriptor including SLBC.
def vk : Nat := 0xa30f0a2d6298372e6d370c77b54678391a383165cd5671a3b1aad59a41bb0c4f
private def atCd (i : Nat) := eCalldataLoad (pushNat i)
private def check (cond : EvmStmt) := require cond "InvalidStatement()"
private def put (atByte n : Nat) := mstore (pushNat (4096 + atByte)) (pushNat n)

private def statement (everyday row : Bool) : EvmStmt :=
  let tag := if row then
      (if everyday then 0x4a53504552343200 else 0x4a53505152353600)
    else if everyday then 0x4a53504500000000 else 0x4a53505100000000
  -- BinZkProfile::id is 0 for Everyday80 and 1 for Standard128.
  let header := if everyday then 0x5a4b5531000000000000000000000000 else 0x5a4b5531000000000100000000000000
  let len := atCd 100
  let pub := 132
  let wire := pub + 352
  let opening := wire + 21672
  seqList [
    check (eIsZero eCallvalue),
    check (eEq (atCd 4) (pushNat vk)),
    check (eEq (atCd 68) (pushNat 96)),
    -- RowPrefix needs only the hidden messages and claim batch.
    check (eGe len (pushNat (352 + (if row then 23392 else 21672 + 16240)))),
    check (eLe len (pushNat (352 + 96200))),
    check (eIsZero (eMod len (pushNat 8))),
    check (eLe (eAdd (pushNat pub) len) eCalldataSize),
    check (eIsZero (eShr (atCd (pub + 256)) (pushNat 128))),
    check (eIsZero (eShr (atCd (pub + 288)) (pushNat 160))),
    check (eEq (atCd 36) (eSpendStatementsRoot (atCd pub) (pub + 32))),
    check (eEq (eShr (atCd wire) (pushNat 192)) (pushNat tag)),
    check (eEq (eShr (atCd opening) (pushNat 128)) (pushNat header)),
    -- The tag padded to 40 bytes, the 50-byte circuit digest padded to 56, le64(44).
    put 0 0x647369672d736c61622f736c61622d636972637569742f73746174656d656e74,
    put 32 0x2f76320000000000902c3046a3bf501b7671f768d46a853b00dcdae8fd59da6c,
    put 64 0x7d36ffce088d9a8cf46c11177505bf28dd78a73c64a5a4da6424000000000000,
    put 96 (44 * 2^248), -- le64(44)
    calldataCopy (pushNat (4096 + 104)) (pushNat pub) (pushNat 352),
    put 456 (64 * 2^248), -- le64(64), the context's byte count
    calldataCopy (pushNat (4096 + 464)) (pushNat 4) (pushNat 64),
    pushNat 528, pushNat 4096, .halt .returnOp]

private def forProfile (everyday : Bool) (row : Bool := false) : EvmProg := {
  fns := #[]
  main := selectorDispatch [("jsp2Statement(bytes32,bytes32,bytes)", statement everyday row)] (revertErr "InvalidStatement()")
}

def prog : EvmProg := forProfile false false
def everydayProg : EvmProg := forProfile true false
def rowProg (everyday : Bool) : EvmProg := forProfile everyday true

theorem prog_refines (code : ByteArray) (hComp : prog.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (prog.eval ctx s) :=
  evmCompile_sound_jaune_exit prog code hComp ctx hCode s hEmpty

#assert_std_axioms prog_refines

theorem everydayProg_refines (code : ByteArray) (hComp : everydayProg.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (everydayProg.eval ctx s) :=
  evmCompile_sound_jaune_exit everydayProg code hComp ctx hCode s hEmpty

#assert_std_axioms everydayProg_refines

theorem rowProg_refines (everyday : Bool) (code : ByteArray) (hComp : (rowProg everyday).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((rowProg everyday).eval ctx s) :=
  evmCompile_sound_jaune_exit (rowProg everyday) code hComp ctx hCode s hEmpty

#assert_std_axioms rowProg_refines

end Dreggference.Evm.Jsp2Statement
