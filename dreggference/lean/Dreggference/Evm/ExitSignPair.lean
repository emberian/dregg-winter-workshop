-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.WhirKeccakVerifier

/-!
A cost probe for reducing one or two logical sign tables to one WHIR opening.
Input is the unpadded verifyReceipt call, one claimed uncompressed evaluation,
then n quartics (h0,h2,h3,h4). The WHIR verifier must be the dedicated
single-profile hiding verifier. This kernel verifies neither gates nor a spend.
-/
namespace Dreggference.Evm.ExitSignPair
set_option autoImplicit false
open Dreggference.Evm EvmDsl WhirKeccak

private def need (x : EvmStmt) := require x "InvalidPair()"
private def vectorBase := 0x8000
private def callBase := 0x9000

-- At round i, the claimed sum fixes h1 = sum - 2h0 - h2 - h3 - h4.
private def step := seqList [
  absorbCd "sign-round" (gv vCUR) (c 160),
  drawExt (c HP),
  loadExt (c VV) (eAdd (c 200) (eMul (gv vI) (c 40))),
  need (xEq (c HP) (c VV)),
  loadExt (c T1) (gv vCUR), loadExt (c T2) (eAdd (gv vCUR) (c 40)),
  loadExt (c T3) (eAdd (gv vCUR) (c 80)), loadExt (c T4) (eAdd (gv vCUR) (c 120)),
  xSub (c SIGMA) (c SIGMA) (c T1), xSub (c SIGMA) (c SIGMA) (c T1),
  xSub (c SIGMA) (c SIGMA) (c T2), xSub (c SIGMA) (c SIGMA) (c T3),
  xSub (c SIGMA) (c SIGMA) (c T4),
  xMul (c T4) (c T4) (c HP), xAdd (c T4) (c T4) (c T3),
  xMul (c T4) (c T4) (c HP), xAdd (c T4) (c T4) (c T2),
  xMul (c T4) (c T4) (c HP), xAdd (c T4) (c T4) (c SIGMA),
  xMul (c T4) (c T4) (c HP), xAdd (c SIGMA) (c T4) (c T1),
  -- Accumulate eq(v_high, point) = product (1-v-r+2vr).
  xCopy (c T1) (xAt (vectorBase+160) (gv vI)),
  xMul (c T2) (c T1) (c HP), xAdd (c T2) (c T2) (c T2),
  xAdd (c T2) (c T2) (c FF), xSub (c T2) (c T2) (c HP),
  xSub (c T2) (c T2) (c T1), xMul (c ACC) (c ACC) (c T2),
  inc vCUR 160, inc vI]

private def terminal (n : Nat) : EvmStmt := seqList [
  -- Decode at the opened value x, then interpolate along the pair bit.
  loadExt (c VV) (c (200+n*40)),
  xMul (c T1) (c VV) (c VV),
  xMulB (c T2) (c FF) (c 7), xSub (c T2) (c T2) (c T1),
  xMul (c T2) (c T2) (c VV), xMulB (c T2) (c T2) (c (invP 6)),
  xMulB (c T3) (c FF) (c 5), xSub (c T3) (c T3) (c T1),
  xSub (c T3) (c T3) (c T1), xMulB (c T3) (c T3) (c (invP 3)),
  xSub (c T3) (c T3) (c T2), xMul (c T3) (c T3) (c vectorBase),
  xAdd (c T3) (c T3) (c T2), xMul (c T3) (c T3) (c ACC),
  need (xEq (c SIGMA) (c T3))]

def prog (n target : Nat) : EvmProg := {
  fns := #[fExtMul, fDrawWord, fDrawFp, fDrawExt, fAbsorbCd, fAbsorbBuf, fLoadExt]
  main := seqList [
    need (c (if n == 19 || n == 20 then 1 else 0)),
    need (eIsZero eCallvalue),
    need (eEq eCallSelector (c (abiSelector32 "verifyReceipt(bytes32,bytes32,bytes)").toNat)),
    decodeArgs,
    need (eEq eCalldataSize (eAdd (gv vPEND) (c (40+160*n)))),
    need (eEq (eShr (eCalldataLoad (c 196)) (c 224)) (c 1)),
    calldataCopy (c callBase) (c 0) (gv vPEND),
    need (eEq (gv vCTX) (eKeccakMem (c (callBase+132)) (c (68+40*(n+1))))),
    c 32, c 0, gv vPEND, c callBase, c target, eGas, op 0xfa,
    c 32, op 0x52, need (ld 32), need (eEq eReturndataSize (c 32)), need (eEq (ld 0) (c 1)),
    st TB (c chanH0), sv vUSED (c 4),
    absorbCd (if n == 19 then "sign-pairs/v1" else "sign-pairs/v2") (c 132) (c 64),
    sv vI (c 0), whileDo (eLt (gv vI) (c (n+1))) (seqList [
      drawExt (xAt vectorBase (gv vI)), inc vI]),
    absorbCd "sign-value" (gv vPEND) (c 40),
    loadExt (c SIGMA) (gv vPEND),
    sv vCUR (eAdd (gv vPEND) (c 40)), xOne (c FF), xOne (c ACC),
    sv vI (c 0), whileDo (eLt (gv vI) (c n)) step,
    terminal n, returnWords [c 1]]
}

theorem prog_refines (n target : Nat) (code : ByteArray)
    (hc : (prog n target).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((prog n target).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty

#assert_std_axioms prog_refines
end Dreggference.Evm.ExitSignPair
