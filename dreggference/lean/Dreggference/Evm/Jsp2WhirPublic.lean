-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Jsp2Statement
import Dreggference.Evm.WhirKeccakVerifier

/-!
# Public-input subclaim for a direct prime-field d16 JoinSplit

`jsp2WhirPublic(bytes32,bytes)` takes the expected vault digest and the
eleven packed public words followed by one n14 Johnson128 ZK opening.
It returns the verified opening digest. The control selector
`verifyWhirOpening` checks only the underlying opening for the same key. No binary proof or private inputs
are passed to this contract.

In the proposed table, each JSP2 u64 is two little-endian u32 limbs in Fp.
Cells 0..87 hold the 44 public u64s, cells 88..127 are zero and the remaining
6,132 trace words start at cell 128. After committing, sample seven Ext5
coordinates bound to context, root and tree nonce. Fix the other seven
coordinates to zero. Equality at this point checks the public subcube by
multilinear polynomial identity testing. For a fixed unequal subcube the
uniform independent point error is at most 7 / |Ext5|, before Fiat–Shamir
losses and the separate opening assumptions.

A future full verifier must also constrain the private cells of this same
commitment, their ranges, the ordinary rows, wiring and hash permutations.
This program has no spend or receipt entry point.
-/
namespace Dreggference.Evm.Jsp2WhirPublic

set_option autoImplicit false
open Dreggference.Evm EvmDsl WhirKeccak

private def profile : WhirKeccak.Kat.Profile :=
  { name := "jsp2_n14_johnson128_zk", vk := 0x9b443b47a3c89dcc62936fdc04142f1aa7897f288eccd6e2fb087a4289359fbb, numVars := 14, zk := true, vars := 15, blindCells := 2048, maskDim := 576,
    regimeTag := 4, ood0 := 2, grind := 20, finalVars := 5, finalDim := 18,
    rounds := [(5, 23, 25, 1), (3, 22, 17, 1), (2, 21, 15, 0)] }
#guard profileFits profile && vkOf profile == profile.vk
private def key := profile.vk
private def pub := 100
private def proof := pub + 352
private def point := proof + 68
private def need (e : EvmStmt) := require e "InvalidPublicIO()"
private def atCd (i : Nat) := eCalldataLoad (c i)

/-- The public statement is serialized little-endian by u64. -/
private def little32 (src : EvmStmt) : EvmStmt :=
  let m := c 0x00ff00ff
  seqList [
    sv vT (eShr (eCalldataLoad src) (c 224)),
    sv vT (eOr (eShl (eAnd (gv vT) m) (c 8)) (eAnd (eShr (gv vT) (c 8)) m)),
    eOr (eShl (eAnd (gv vT) (c 65535)) (c 16)) (eShr (gv vT) (c 16))]

/-- Use the same root and nonce as the verified opening, with a distinct
Fiat–Shamir label. The proof cannot select the point. -/
private def link : EvmStmt :=
  seqList [
    st TB (c chanH0), st (TB + 64) (gv vCTX),
    calldataCopy (c (TB + 96)) (c proof) (c 64), absorbBuf "jsp2/public" (c 96),
    -- WHIR has finished, so its temporary memory from FB onward may be reused.
    -- At the first coordinate both coefficients are base-field u32s. Evaluate
    -- exactly 44 pairs and zero-fill the remaining 20, with no extension products.
    drawExt (c EA), loadExt (c T1) (c point), need (xEq (c T1) (c EA)),
    sv vU (c FB), sv vS (c pub),
    forUp vJ (c 0) (c 44) (seqList [
      sv vE (little32 (gv vS)),
      sv vTMP2 (little32 (eAdd (gv vS) (c 4))),
      sv vTMP2 (subMod (gv vTMP2) (gv vE)),
      xMulB (c T2) (c EA) (gv vTMP2),
      st T2 (addMod (ld T2) (gv vE)),
      xCopy (gv vU) (c T2), inc vU 160, inc vS 8]),
    forUp vJ (c 44) (c 64) (seqList [xZero (gv vU), inc vU 160]),
    sv vHALF (c 32),
    forUp vI (c 1) (c profile.numVars) (seqList [
      loadExt (c T1) (eAdd (c point) (eMul (gv vI) (c 40))),
      ifThenElse (eLt (gv vI) (c 7)) (drawExt (c EA)) (xZero (c EA)),
      need (xEq (c T1) (c EA)),
      whenDo (eLt (gv vI) (c 7)) (seqList [
        sv vS (c FB), sv vU (c FB),
        forUp vJ (c 0) (gv vHALF) (seqList [
          xCopy (c T2) (gv vS), xCopy (c T3) (eAdd (gv vS) (c 160)),
          xSub (c EB) (c T3) (c T2), .callFn fnExtMul,
          xAdd (c T2) (c T2) (c EC), xCopy (gv vU) (c T2),
          inc vS 320, inc vU 160]),
        sv vHALF (eShr (gv vHALF) (c 1))])]),
    loadExt (c T1) (c (point + profile.numVars * 40)),
    need (xEq (c T1) (c FB))]

private def run (k : Jsp2Statement.Key) : EvmStmt :=
  seqList [
    need (eIsZero eCallvalue), need (eGe eCalldataSize (c (point + (profile.numVars + 1) * 40))),
    need (eEq (atCd 36) (c 64)),
    need (eLe (atCd 68) (c 131072)),
    sv vPEND (eAdd (c pub) (atCd 68)),
    need (eLe (gv vPEND) eCalldataSize),
    need (eIsZero (eShr (atCd (pub + 256)) (c 128))),
    need (eIsZero (eShr (atCd (pub + 288)) (c 160))),
    need (eEq (atCd 4) (eSpendStatementsRoot (atCd pub) (pub + 32))),
    need (eEq (eShr (atCd (proof + 64)) (c 224)) (c 1)),
    st TB (c (labelNat "jsp2/u32/v1")), st (TB + 32) (c k.vk),
    st (TB + 64) (atCd 4), st (TB + 96) (c key),
    sv vCTX (eKeccakMem (c TB) (c 128)), sv vVK (c key), sv vP0 (c proof),
    .callFn fnVerify, link, returnWords [openingDigest]]

def prog (k : Jsp2Statement.Key) : EvmProg := {
  fns := (whirKeccakProgFor [profile]).fns
  main := selectorDispatch [
    ("jsp2WhirPublic(bytes32,bytes)", run k),
    ("verifyWhirOpening(bytes32,bytes32,bytes)",
      seqList [decodeArgs, .callFn fnVerify, returnWords [openingDigest]])
  ] (revertErr "InvalidTerms()")
}

-- A key of 32 significant bytes is the longest push.
#guard match (prog ⟨2 ^ 256 - 1, []⟩).compile with | .ok code => code.size ≤ maxCodeSize | .error _ => false

theorem prog_refines (k : Jsp2Statement.Key) (code : ByteArray) (hComp : (prog k).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((prog k).eval ctx s) :=
  evmCompile_sound_jaune_exit (prog k) code hComp ctx hCode s hEmpty

#assert_std_axioms prog_refines

end Dreggference.Evm.Jsp2WhirPublic
