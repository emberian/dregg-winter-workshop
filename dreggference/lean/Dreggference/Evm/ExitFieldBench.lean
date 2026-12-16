-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.WhirKeccakVerifier

/-! Arithmetic benchmark only. The caller supplies canonical Fp61 limbs. -/
namespace Dreggference.Evm.ExitFieldBench
set_option autoImplicit false
open Dreggference.Evm EvmDsl WhirKeccak

-- Low to high: a0 a1 a2 b0 b1 b2 plus e extra stack words.
private def product (i j e : Nat) := [dupN (6 - i + e), dupN (4 - j + e), opMul]

-- X³ = X + 2. Hold d3 and d4 on the stack and fold the convolution
-- to (d0+2d3, d1+d3+2d4, d2+d4). Canonical inputs give < 6 p².
def cubic : EvmFn := {
  name := "_exit_cubic"
  body := seqList (
    ((List.range 3).map fun i => ld (EA + 32*i)) ++
    ((List.range 3).map fun i => ld (EB + 32*i)) ++
    product 1 2 0 ++ product 2 1 1 ++ [opAdd] ++ product 2 2 1 ++
    product 0 0 2 ++ [dupN 3, c 2, opMul, opAdd] ++ reduceStore EC ++
    product 0 1 2 ++ product 1 0 3 ++ [opAdd, dupN 3, opAdd, dupN 2, c 2, opMul, opAdd] ++
    reduceStore (EC+32) ++ product 0 2 2 ++ product 1 1 3 ++ [opAdd] ++
    product 2 0 3 ++ [opAdd, dupN 2, opAdd] ++ reduceStore (EC+64) ++
    List.replicate 8 popS)
}

def prog (small : Bool) : EvmProg :=
  let size := if small then 96 else 160
  { fns := #[if small then cubic else fExtMul]
    main := seqList [
      require (eEq eCalldataSize (c (32+2*size))) "Size()",
      sv vI (eCalldataLoad (c 0)),
      calldataCopy (c EA) (c 32) (c size),
      calldataCopy (c EB) (c (32+size)) (c size),
      whileDo (gv vI) (seqList [
        .callFn 0, mcopy (c EA) (c EC) (c size), dec vI]),
      c size, c EA, .halt .returnOp] }

theorem prog_refines (small : Bool) (code : ByteArray)
    (hc : (prog small).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((prog small).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty

#assert_std_axioms prog_refines
end Dreggference.Evm.ExitFieldBench
