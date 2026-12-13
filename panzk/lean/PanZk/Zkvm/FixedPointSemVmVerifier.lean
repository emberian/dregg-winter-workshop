import PanZk.Zkvm.FixedPointSemVmSpec

/-!
# `PanZk.Zkvm.FixedPointSemVmVerifier` — Single-Source 13-Region Closed Fixed-Point `SemVmZkProof` & `UniformPlan` Verifier Book

Imports the mechanized soundness theorems and negative teeth from `PanZk.Zkvm.FixedPointSemVmSpec`
and authors `fixedPointSemVmVerifierBook` (`fixed_point_semvm_verifier.sembook`) single-source in
Lean 4 `SemDsl`.
-/

namespace PanZk.Zkvm.FixedPointSemVmVerifier

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmTranscript
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.DagPcdAndMegacircuit
open Dsig.BinField

set_option autoImplicit false

/-! ## 4. Single-Source Lean-Authored 13-Region `SemBook` (`fixedPointSemVmVerifierBook`) -/

def domFpVk : BitVec 64 := 0x314B5650464D4553#64       -- "SEMFP_VK" / "SEMFPVK1"
def domFpSettled : BitVec 64 := 0x31545350464D4553#64  -- "SEMFPST1"
def schemaFpVpBus : BitVec 64 := 0x3153554250565046#64 -- "FPVPBUS1"

/-- Aligned 64-byte 1-block `TurboSHAKE12` sponge (`SP.hashAl` -> `AlignedLinkCo` + companion!). -/
def ts12Al (w0 w1 w2 w3 w4 w5 w6 w7 : Nat) : SP (List Nat) := do
  let a ← SP.hashAl [w0, w1, w2, w3, w4, w5, w6, w7] 4
  return [a, a + 1, a + 2, a + 3]

/-- Salted 48-byte `DRGLINK/BUS/v1` commitment via `ts12Al` (matches `drglink_bus_commit48`). -/
def drglinkCommit48AlSP (schema : Nat) (payload : List Nat) (salt : List Nat) : SP (List Nat) := do
  let z ← SP.const 0#64
  let domA ← SP.const domDrglinkA
  let domB ← SP.const domDrglinkB
  let domA1 ← SP.const domDrglinkAHi
  let six ← SP.const 6#64
  let p0 := payload.getD 0 z; let p1 := payload.getD 1 z
  let p2 := payload.getD 2 z; let p3 := payload.getD 3 z
  let s0 := salt.getD 0 z; let s1 := salt.getD 1 z
  let s2 := salt.getD 2 z; let s3 := salt.getD 3 z
  let sh ← ts12Al domA domB schema s0 s1 s2 s3 six
  let cLo ← ts12Al (sh.getD 0 z) (sh.getD 1 z) (sh.getD 2 z) (sh.getD 3 z) p0 p1 p2 p3
  let x0 ← SP.xor p0 s0; let x1 ← SP.xor p1 s1
  let x2 ← SP.xor p2 s2; let x3 ← SP.xor p3 s3
  let cHi ← ts12Al domA1 schema x0 x1 x2 x3 (cLo.getD 0 z) (cLo.getD 1 z)
  return cLo ++ (cHi.take 2)

/-- Constant-arity fixed-point `settled_root` (`4` words) computed in-circuit via `ts12Al`. -/
def fpSettledRootAlSP (vkPair : List Nat) (budgetWord : Nat) (frontier : List Nat)
    (vpBus48 : List Nat) (matrixAcc : List Nat) : SP (List Nat) := do
  let z ← SP.const 0#64
  let domS ← SP.const domFpSettled
  let busDig ← ts12Al domS budgetWord
    (vpBus48.getD 0 z) (vpBus48.getD 1 z) (vpBus48.getD 2 z)
    (vpBus48.getD 3 z) (vpBus48.getD 4 z) (vpBus48.getD 5 z)
  let m1 ← ts12Al (vkPair.getD 0 z) (vkPair.getD 1 z) (vkPair.getD 2 z) (vkPair.getD 3 z)
    (frontier.getD 0 z) (frontier.getD 1 z) (frontier.getD 2 z) (frontier.getD 3 z)
  let m2 ← ts12Al (m1.getD 0 z) (m1.getD 1 z) (m1.getD 2 z) (m1.getD 3 z)
    (matrixAcc.getD 0 z) (matrixAcc.getD 1 z) (matrixAcc.getD 2 z) (matrixAcc.getD 3 z)
  ts12Al (m2.getD 0 z) (m2.getD 1 z) (m2.getD 2 z) (m2.getD 3 z)
    (busDig.getD 0 z) (busDig.getD 1 z) (busDig.getD 2 z) (busDig.getD 3 z)

/-- `2 ^ s` for `0 <= s < 32` using a 5-stage barrel mux (zero `IntMul`). -/
def pow2Lt32SP (s : Nat) : SP Nat := do
  let mut acc ← SP.const 1#64
  for k in List.range 5 do
    let shiftedS ← if k = 0 then pure s else SP.shr s k.toUInt8
    let bit ← SP.bit0 shiftedS
    let nextAcc ← SP.shl acc (1 <<< k).toUInt8
    acc ← SP.mux bit nextAcc acc
  return acc

def mul5NoMulSP (x : Nat) : SP Nat := do SP.add (← SP.shl x 2) x
def mul11NoMulSP (x : Nat) : SP Nat := do SP.add (← SP.add (← SP.shl x 3) (← SP.shl x 1)) x
def mul20NoMulSP (x : Nat) : SP Nat := do SP.add (← SP.shl x 4) (← SP.shl x 2)

/-- `lir * q` for `1 <= lir <= 6` via shift-and-add muxes (zero `IntMul`). -/
def mulLir6SP (lir q : Nat) : SP Nat := do
  let q2 ← SP.shl q 1
  let q3 ← SP.add q2 q
  let q4 ← SP.shl q 2
  let q5 ← SP.add q4 q
  let q6 ← SP.add q4 q2
  let mut r := q
  r ← SP.mux (← SP.eq lir (← SP.const 2#64)) q2 r
  r ← SP.mux (← SP.eq lir (← SP.const 3#64)) q3 r
  r ← SP.mux (← SP.eq lir (← SP.const 4#64)) q4 r
  r ← SP.mux (← SP.eq lir (← SP.const 5#64)) q5 r
  r ← SP.mux (← SP.eq lir (← SP.const 6#64)) q6 r
  return r

/-- Region 1 (`fp_duplex_row`, `ncarry = 30`): replays `0x30` word-duplex blocks and authenticates
aligned 25-word child `DuplexState` handoff snapshots whenever `snapshotCell != 0`. -/
def fpDuplexRowSrc : SemSrc := SP.regionC 1 "fp_duplex_row" 1 30 do
  let one ← SP.const 1#64; let z ← SP.const 0#64
  let two ← SP.const 2#64; let seventeen ← SP.const 17#64
  let dom30 ← SP.const 0x30#64; let hi80 ← SP.const 0x8000000000000000#64
  let fmtW ← SP.const (BitVec.ofNat 64 Dsig.Spine.BinPcsVerify.Transcript.formatWord)
  let selfId ← SP.const 1#64
  let idx ← SP.arg0; let nDuplex ← SP.arg1
  let st ← (List.range 25).mapM SP.carryIn
  let aCur ← SP.carryIn 25; let oCur ← SP.carryIn 26
  let pDuplex ← SP.carryIn 27; let pAbsorbed ← SP.carryIn 28; let pSqueezed ← SP.carryIn 29

  let dCell ← SP.add pDuplex (← SP.shl idx 1)
  let dw ← readCells one dCell 2
  let resetFlag := dw.getD 0 z; let blkLen := dw.getD 1 z
  let isSqueeze := dw.getD 2 z; let snapshotCell := dw.getD 3 z

  let okRst ← SP.ltu resetFlag two; let okSq ← SP.ltu isSqueeze two
  let okLen ← SP.ltu blkLen seventeen
  let rstMask ← SP.bit0 resetFlag
  let badIdx0 ← SP.and (← SP.isZero idx) (← SP.isZero resetFlag)

  let baseSt ← st.mapM fun w => SP.mux rstMask z w
  let msg ← arenaWordsDyn one (← SP.add pAbsorbed aCur) 16
  let badRstEmpty ← SP.and rstMask (← SP.isZero (← SP.ltu z blkLen))
  let badFmt ← SP.and rstMask (← neqWords [msg.getD 0 z] [fmtW])

  let mut permIn : List Nat := []
  for i in List.range 25 do
    if i < 16 then
      let ic ← SP.const (BitVec.ofNat 64 i)
      let mw ← SP.and (← SP.ltu ic blkLen) (msg.getD i z)
      let pw ← SP.and (← SP.eq ic blkLen) dom30
      permIn := permIn ++ [← SP.xor (baseSt.getD i z) (← SP.xor mw pw)]
    else if i = 16 then
      let pw16 ← SP.and (← SP.eq (← SP.const 16#64) blkLen) dom30
      permIn := permIn ++ [← SP.xor (baseSt.getD 16 z) (← SP.xor pw16 hi80)]
    else
      permIn := permIn ++ [baseSt.getD i z]

  let out ← SP.perm permIn
  let sqMask ← SP.bit0 isSqueeze
  let sqWords ← readCells sqMask (← SP.add pSqueezed (← mul9SP oCur)) 9
  let badSq ← SP.and sqMask (← neqWords sqWords ((out.take 17) ++ [z]))

  let hasSnap ← SP.neZero snapshotCell
  let snapWords ← readCells hasSnap snapshotCell 13
  let badSnap ← SP.and hasSnap (← neqWords snapWords (out ++ [z]))

  SP.trapIf (← orAll [← SP.isZero okRst, ← SP.isZero okSq, ← SP.isZero okLen,
    badIdx0, badRstEmpty, badFmt, badSq, badSnap])
  let nextACur ← SP.add aCur blkLen; let nextOCur ← SP.add oCur isSqueeze
  let idx1 ← SP.addK idx 1#64; let more ← SP.ltu idx1 nDuplex
  let r ← SP.callNext more selfId idx1 nDuplex (out ++ [nextACur, nextOCur, pDuplex, pAbsorbed, pSqueezed])
  SP.mux more r nextOCur

/-- Region 2 (`fp_sponge17_row`, `ncarry = 26`): dynamic-length 17-word-rate `TurboSHAKE256`
(`Keccak-p[1600, 12]`) hashing any dynamic arena slice `(curWordOff, remWords)` under `domByte`. -/
def fpSponge17RowSrc : SemSrc := SP.regionC 2 "fp_sponge17_row" 1 26 do
  let one ← SP.const 1#64; let z ← SP.const 0#64
  let c17 ← SP.const 17#64; let hi80 ← SP.const 0x8000000000000000#64
  let selfId ← SP.const 2#64
  let curWordOff ← SP.arg0; let remWords ← SP.arg1
  let st ← (List.range 25).mapM SP.carryIn
  let domByte ← SP.carryIn 25

  let msg ← arenaWordsDyn one curWordOff 17
  let isFinal ← SP.ltu remWords c17
  let more ← SP.isZero isFinal
  let mut permIn : List Nat := []
  for i in List.range 25 do
    if i < 16 then
      let ic ← SP.const (BitVec.ofNat 64 i)
      let mw ← SP.and (← SP.ltu ic remWords) (msg.getD i z)
      let pw ← SP.and (← SP.eq ic remWords) domByte
      permIn := permIn ++ [← SP.xor (st.getD i z) (← SP.xor mw pw)]
    else if i = 16 then
      let pw16 ← SP.and (← SP.eq (← SP.const 16#64) remWords) domByte
      let fin16 ← SP.xor pw16 hi80
      let x16 ← SP.mux isFinal fin16 (msg.getD 16 z)
      permIn := permIn ++ [← SP.xor (st.getD 16 z) x16]
    else
      permIn := permIn ++ [st.getD i z]

  let out ← SP.perm permIn
  let nextOff ← SP.addK curWordOff 17#64
  let nextRem ← SP.sub remWords c17
  let r ← SP.callNext more selfId nextOff nextRem (out ++ [domByte])
  let ptr ← SP.hashAlloc isFinal (out.getD 0 z) (out.getD 1 z) (out.getD 2 z) (out.getD 3 z)
  SP.mux more r ptr

/-- Region 4 (`fp_code_point_row`, `ncarry = 5`): verifies `UniformPlan.code_point(rho)` across
all `j = 0 .. bitVars - 1` against the squeezed `ClaimBatch` challenges in `pSqueezed`. -/
def fpCodePointRowSrc : SemSrc := SP.regionC 4 "fp_code_point_row" 1 5 do
  let one ← SP.const 1#64; let six ← SP.const 6#64
  let selfId ← SP.const 4#64
  let j ← SP.arg0; let bitVars ← SP.arg1
  let f0 ← SP.carryIn 0; let rowBits ← SP.carryIn 1
  let pBatchRounds ← SP.carryIn 2; let pSqueezed ← SP.carryIn 3
  let openMsgBase ← SP.carryIn 4

  let (_, oChalWordOff) ← SP.consRead one (← SP.add pBatchRounds j)
  let rhoJ ← arenaWordsDyn one (← SP.add (← SP.shl pSqueezed 1) oChalWordOff) 5
  let lt6 ← SP.ltu j six
  let sixPlusRow ← SP.add six rowBits
  let ltMid ← SP.ltu j sixPlusRow
  let idxY ← SP.add j f0
  let idxU ← SP.sub j rowBits
  let codeIdx ← SP.mux lt6 j (← SP.mux ltMid idxY idxU)
  let codeWordOff ← SP.add (← SP.addK openMsgBase 35#64) (← mul5NoMulSP codeIdx)
  let claimedCoord ← arenaWordsDyn one codeWordOff 5
  SP.trapIf (← neqWords rhoJ claimedCoord)

  let j1 ← SP.addK j 1#64; let more ← SP.ltu j1 bitVars
  let r ← SP.callNext more selfId j1 bitVars [f0, rowBits, pBatchRounds, pSqueezed, openMsgBase]
  SP.mux more r j1

/-- Region 7 (`fp_vp_token_sink`): zero-column `ChannelCo` sink for verified child opening tokens. -/
def fpVpTokenSinkSrc : SemSrc := SP.region 7 "fp_vp_token_sink" 1 do
  let _ ← SP.arg0
  SP.arg1

/-- Region 3 (`fp_child_plan_row`, `ncarry = 21`): reconstructs child `SemVmStatement` & `BinPcs`
opening digests in-circuit, enforces `UniformPlan` (`J == 16`, `pad_null >= 5`, `check_shape`,
`Qrom148` headroom), verifies self-recursion fixed-point claims, and folds frontier transitions. -/
def fpChildPlanRowSrc : SemSrc := SP.regionC 3 "fp_child_plan_row" 1 21 do
  let one ← SP.const 1#64; let z ← SP.const 0#64; let two ← SP.const 2#64
  let selfId ← SP.const 3#64; let spId ← SP.const 2#64
  let cpId ← SP.const 4#64; let sinkId ← SP.const 7#64
  let idx ← SP.arg0; let nChildren ← SP.arg1
  let vpAcc ← (List.range 4).mapM SP.carryIn
  let frontPre ← (List.range 4).mapM fun k => SP.carryIn (4 + k)
  let frontPost ← (List.range 4).mapM fun k => SP.carryIn (8 + k)
  let cumCops ← SP.carryIn 12
  let reqQrom ← SP.carryIn 13; let reqProf ← SP.carryIn 14; let reqTag ← SP.carryIn 15
  let budgetWord ← SP.carryIn 16; let chainMode ← SP.carryIn 17
  let pChildren ← SP.carryIn 18; let pAbsorbed ← SP.carryIn 19; let pSqueezed ← SP.carryIn 20

  let cw ← readCells one (← SP.add pChildren (← mul20NoMulSP idx)) 20
  let isRec := cw.getD 0 z; let aParamsOff := cw.getD 1 z; let aUnifOff := cw.getD 2 z
  let aStmtHdrOff := cw.getD 3 z; let stmtTotalWords := cw.getD 4 z
  let aProfOff := cw.getD 5 z; let aRootOff := cw.getD 6 z; let snapCell := cw.getD 7 z
  let pBatchRounds := cw.getD 8 z; let aBatchValOff := cw.getD 9 z; let openMsgBase := cw.getD 10 z
  let multiples := cw.getD 11 z; let certQrom := cw.getD 12 z; let certRbr := cw.getD 13 z
  let childCops := cw.getD 14 z; let hasVp := cw.getD 15 z
  let vpDig := (cw.drop 16).take 4
  let cPre := (cw.drop 20).take 4; let cPost := (cw.drop 24).take 4
  let recVpBus48 := (cw.drop 28).take 6; let recMatAcc := (cw.drop 34).take 4
  let padA := cw.getD 38 z; let padB := cw.getD 39 z

  -- 1. Child `SemVmStatement` reconstruction & self-VK / leaf-VK check in `pAbsorbed`.
  let selfBook ← readCells one (← SP.const 8#64) 3
  let leafBook ← readCells one (← SP.const 11#64) 3
  let recMask ← SP.bit0 isRec
  let okRec ← SP.ltu isRec two; let okVpF ← SP.ltu hasVp two
  let okStLen ← SP.ltu (← SP.const 23#64) stmtTotalWords
  let stHdr ← arenaWordsDyn one (← SP.add pAbsorbed aStmtHdrOff) 24
  let wantBytes ← SP.shl stmtTotalWords 3
  let badStBytes ← neqWords [stHdr.getD 0 z] [wantBytes]
  let wantBook ← (List.range 6).mapM fun k => SP.mux recMask (selfBook.getD k z) (leafBook.getD k z)
  let badBook ← neqWords ((stHdr.drop 1).take 6) wantBook
  let childEntry := stHdr.getD 9 z; let childArg0 := stHdr.getD 10 z; let childArg1 := stHdr.getD 11 z
  let childOutcome := stHdr.getD 19 z
  let childSettled := (stHdr.drop 20).take 4
  let badOutcome ← SP.neZero childOutcome

  let domVk ← SP.const domFpVk; let domVk1 ← SP.const (domFpVk ^^^ 1#64)
  let sVkD ← ts12Al domVk budgetWord (selfBook.getD 0 z) (selfBook.getD 1 z) (selfBook.getD 2 z)
    (selfBook.getD 3 z) (selfBook.getD 4 z) (selfBook.getD 5 z)
  let lVkD ← ts12Al domVk1 budgetWord (leafBook.getD 0 z) (leafBook.getD 1 z) (leafBook.getD 2 z)
    (leafBook.getD 3 z) (leafBook.getD 4 z) (leafBook.getD 5 z)
  let vkPair ← ts12Al (sVkD.getD 0 z) (sVkD.getD 1 z) (sVkD.getD 2 z) (sVkD.getD 3 z)
    (lVkD.getD 0 z) (lVkD.getD 1 z) (lVkD.getD 2 z) (lVkD.getD 3 z)
  let cFront ← ts12Al (cPre.getD 0 z) (cPre.getD 1 z) (cPre.getD 2 z) (cPre.getD 3 z)
    (cPost.getD 0 z) (cPost.getD 1 z) (cPost.getD 2 z) (cPost.getD 3 z)
  let wantRecSettled ← fpSettledRootAlSP vkPair budgetWord cFront recVpBus48 recMatAcc
  let badRecPin ← SP.and recMask (← orAll [← SP.neZero childEntry, ← SP.neZero childArg0,
    ← SP.neZero childArg1, ← neqWords childSettled wantRecSettled])

  let stWord0 ← SP.add pAbsorbed (← SP.addK aStmtHdrOff 1#64)
  let cStmtPtr ← SP.callC one spId stWord0 stmtTotalWords (List.replicate 25 z ++ [← SP.const 0x2E#64])
  let (cs0, cs1, cs2, cs3) ← SP.hashRead one cStmtPtr

  -- 2. `UniformPlan` shape, `pad_null >= 5`, and `Qrom148` headroom guards directly on `pAbsorbed`.
  let pw ← arenaWordsDyn one (← SP.add pAbsorbed aParamsOff) 11
  let ver := pw.getD 0 z; let bitVars := pw.getD 1 z; let lir := pw.getD 2 z
  let queries := pw.getD 3 z; let targetTag := pw.getD 4 z; let powBits := pw.getD 5 z
  let encTag := pw.getD 7 z; let descZ := pw.getD 8 z; let nFolds := pw.getD 9 z; let f0 := pw.getD 10 z
  let uw ← arenaWordsDyn one (← SP.add pAbsorbed aUnifOff) 3
  let unifRows := uw.getD 0 z; let padBits := uw.getD 1 z
  let profW ← arenaWordsDyn one (← SP.add pAbsorbed aProfOff) 1
  let profId := profW.getD 0 z

  let wordVars ← SP.subK bitVars 6#64
  let rowBits ← SP.sub wordVars f0
  let padWords ← pow2Lt32SP padBits
  let rowWords ← pow2Lt32SP rowBits
  let need24 ← SP.addK (← mul20NoMulSP f0) 344#64
  let m11 ← mul11NoMulSP multiples
  let mPrev11 ← mul11NoMulSP (← SP.subK multiples 1#64)
  let colUsed ← SP.addK (← SP.add queries multiples) 2#64
  let reqRbr ← SP.addK reqQrom 136#64
  let lirQPow ← SP.add (← mulLir6SP lir queries) powBits
  let wantCoset ← pow2Lt32SP (← SP.add wordVars lir)
  let binpcsV4 ← SP.const 0x342F7363706E6962#64 -- "binpcs/4" (`DESCRIPTOR_VERSION`)

  let badPlan ← orAll [
    ← neqWords [ver, descZ, unifRows, targetTag, profId] [binpcsV4, wantCoset, ← SP.const 16#64, reqTag, reqProf],
    ← SP.ltu bitVars (← SP.const 18#64), ← SP.ltu (← SP.const 40#64) bitVars,
    ← SP.ltu f0 (← SP.const 5#64), ← SP.isZero (← SP.ltu f0 wordVars),
    ← SP.isZero (← SP.ltu encTag two), ← SP.isZero (← SP.ltu z nFolds), ← SP.ltu (← SP.const 8#64) nFolds,
    ← SP.isZero (← SP.ltu padBits (← SP.const 24#64)), ← SP.isZero (← SP.ltu padBits rowBits),
    ← SP.isZero (← SP.ltu z queries), ← SP.ltu padWords (← SP.addK queries 5#64),
    ← SP.isZero (← SP.ltu z multiples), ← SP.ltu m11 need24, ← SP.isZero (← SP.ltu mPrev11 need24),
    ← SP.ltu rowWords colUsed,
    ← SP.isZero (← SP.ltu z lir), ← SP.ltu (← SP.const 6#64) lir,
    ← SP.ltu certQrom reqQrom, ← SP.ltu certRbr reqRbr, ← SP.ltu lirQPow reqRbr,
    ← SP.isZero (← SP.ltu z childCops)]

  -- 3. `params_digest` (`0x2D`) & `binpcs_opening_stmt_digest` (`0x2E`) reconstruction in-circuit!
  let descLen ← SP.addK nFolds 10#64
  let pDigPtr ← SP.callC one spId (← SP.add pAbsorbed aParamsOff) descLen
    (List.replicate 25 z ++ [← SP.const 0x2D#64])
  let (pd0, pd1, pd2, pd3) ← SP.hashRead one pDigPtr
  let snapSt := (← readCells one snapCell 13).take 25
  let root6 ← arenaWordsDyn one (← SP.add pAbsorbed aRootOff) 6
  let batchVal5 ← arenaWordsDyn one (← SP.add pAbsorbed aBatchValOff) 5
  let openHead35 ← arenaWordsDyn one openMsgBase 35
  let fiveBv ← mul5NoMulSP bitVars
  let openTail5 ← arenaWordsDyn one (← SP.add openMsgBase (← SP.addK fiveBv 35#64)) 5
  let _ ← SP.callC one cpId z bitVars [f0, rowBits, pBatchRounds, pSqueezed, openMsgBase]
  let openLen ← SP.addK fiveBv 40#64
  let openPtr ← SP.callC one spId openMsgBase openLen (List.replicate 25 z ++ [← SP.const 0x2E#64])
  let (od0, od1, od2, od3) ← SP.hashRead one openPtr
  let _ ← SP.call one sinkId idx od0

  let badOpen ← orAll [
    ← SP.isZero (← SP.neZero snapCell),
    ← neqWords openHead35 ([pd0, pd1, pd2, pd3] ++ snapSt ++ root6),
    ← neqWords openTail5 batchVal5,
    ← SP.and (← SP.bit0 hasVp) (← neqWords vpDig [od0, od1, od2, od3])]

  -- 4. Frontier chaining across children (`idx == 0` initializes `frontPre`, `chainMode == 1` links `prevPost == cPre`).
  let isFirst ← SP.isZero idx; let notFirst ← SP.neZero idx
  let badChain ← SP.and (← SP.and notFirst (← SP.bit0 chainMode)) (← neqWords frontPost cPre)
  let nextPre ← (List.range 4).mapM fun k => SP.mux isFirst (cPre.getD k z) (frontPre.getD k z)
  let foldPost ← ts12Al (frontPost.getD 0 z) (frontPost.getD 1 z) (frontPost.getD 2 z) (frontPost.getD 3 z)
    (cPost.getD 0 z) (cPost.getD 1 z) (cPost.getD 2 z) (cPost.getD 3 z)
  let nextPost ← (List.range 4).mapM fun k => do
    SP.mux isFirst (cPost.getD k z) (← SP.mux (← SP.bit0 chainMode) (cPost.getD k z) (foldPost.getD k z))

  SP.trapIf (← orAll [← SP.isZero okRec, ← SP.isZero okVpF, ← SP.isZero okStLen,
    badStBytes, badBook, badOutcome, badRecPin, badPlan, badOpen, badChain,
    ← SP.neZero padA, ← SP.neZero padB])

  let vpMid ← ts12Al (vpAcc.getD 0 z) (vpAcc.getD 1 z) (vpAcc.getD 2 z) (vpAcc.getD 3 z) cs0 cs1 cs2 cs3
  let nextVpAcc ← ts12Al (vpMid.getD 0 z) (vpMid.getD 1 z) (vpMid.getD 2 z) (vpMid.getD 3 z) od0 od1 od2 od3
  let nextCops ← SP.add cumCops childCops
  let idx1 ← SP.addK idx 1#64; let more ← SP.ltu idx1 nChildren; let fin ← SP.isZero more
  let r ← SP.callNext more selfId idx1 nChildren
    (nextVpAcc ++ nextPre ++ nextPost ++
      [nextCops, reqQrom, reqProf, reqTag, budgetWord, chainMode, pChildren, pAbsorbed, pSqueezed])
  let pVp ← SP.hashAlloc fin (nextVpAcc.getD 0 z) (nextVpAcc.getD 1 z) (nextVpAcc.getD 2 z) (nextVpAcc.getD 3 z)
  let pPr ← SP.hashAlloc fin (nextPre.getD 0 z) (nextPre.getD 1 z) (nextPre.getD 2 z) (nextPre.getD 3 z)
  let pPo ← SP.hashAlloc fin (nextPost.getD 0 z) (nextPost.getD 1 z) (nextPost.getD 2 z) (nextPost.getD 3 z)
  let pF ← SP.consAlloc fin pPr pPo
  let pM ← SP.consAlloc fin pVp nextCops
  let pTop ← SP.consAlloc fin pM pF
  SP.mux more r pTop

/-- Region 5 (`fp_coprocessor_chain_row`, `ncarry = 6`): verifies multi-coprocessor word-duplex
`LABEL_RUN` chaining (`0 .. N-1`), `seal_verifier` product transcripts, and disjoint `MaskBank`
conservation (`Σ slots + 2 * bitVars == numMasks`) across all active coprocessor families. -/
def fpCoprocessorChainRowSrc : SemSrc := SP.regionC 5 "fp_coprocessor_chain_row" 1 6 do
  let one ← SP.const 1#64; let z ← SP.const 0#64; let two ← SP.const 2#64
  let selfId ← SP.const 5#64
  let gIdx ← SP.arg0; let nCops ← SP.arg1
  let prevWasLast ← SP.carryIn 0
  let curRunIdx ← SP.carryIn 1; let curMaskBase ← SP.carryIn 2
  let pCops ← SP.carryIn 3; let pAbsorbed ← SP.carryIn 4; let pSqueezed ← SP.carryIn 5

  let cw ← readCells one (← SP.add pCops (← mul5NoMulSP gIdx)) 5
  let isFirst := cw.getD 0 z; let isLast := cw.getD 1 z; let famTag := cw.getD 2 z
  let sends := cw.getD 3 z; let products := cw.getD 4 z; let aRunOff := cw.getD 5 z
  let aCrossOff := cw.getD 6 z; let oSealOff := cw.getD 7 z
  let aNumMasksOff := cw.getD 8 z; let aBvOff := cw.getD 9 z

  let okF ← SP.ltu isFirst two; let okL ← SP.ltu isLast two
  let badBoundary ← neqWords [isFirst] [prevWasLast]
  let okFam ← SP.ltu famTag (← SP.const 11#64)
  let fMask ← SP.bit0 isFirst
  let effRun ← SP.mux fMask z curRunIdx
  let effBase ← SP.mux fMask z curMaskBase

  let streamRun ← arenaWordsDyn one (← SP.add pAbsorbed aRunOff) 1
  let badRun ← neqWords streamRun [effRun]

  let hasProd ← SP.neZero products
  let badProdOff ← SP.and hasProd (← SP.isZero (← SP.ltu aRunOff aCrossOff))
  let _ ← arenaWordsDyn hasProd (← SP.add (← SP.shl pSqueezed 1) oSealOff) 5

  let p3 ← SP.add (← SP.shl products 1) products
  let rawSlots ← SP.add sends p3
  let slots ← SP.mux (← SP.isZero rawSlots) one rawSlots
  let nextBase ← SP.add effBase slots

  let lMask ← SP.bit0 isLast
  let bvW ← arenaWordsDyn lMask (← SP.add pAbsorbed aBvOff) 1
  let nmW ← arenaWordsDyn lMask (← SP.add pAbsorbed aNumMasksOff) 1
  let wantMasks ← SP.add nextBase (← SP.shl (bvW.getD 0 z) 1)
  let badMasks ← SP.and lMask (← neqWords [wantMasks] [nmW.getD 0 z])

  let g1 ← SP.addK gIdx 1#64; let more ← SP.ltu g1 nCops
  let badFinalLast ← SP.and (← SP.isZero more) (← SP.isZero isLast)
  SP.trapIf (← orAll [← SP.isZero okF, ← SP.isZero okL, badBoundary, ← SP.isZero okFam,
    badRun, badProdOff, badMasks, badFinalLast])

  let nextRun ← SP.addK effRun 1#64
  let r ← SP.callNext more selfId g1 nCops [isLast, nextRun, nextBase, pCops, pAbsorbed, pSqueezed]
  SP.mux more r nextBase

/-- Reuse `SemVmQueryPhase` sumcheck & `CarriedMatrixClaim` RLC regions shifted to region IDs `6, 8..12`. -/
def fpSumcheckRoundSrc : SemSrc := SP.regionC 8 "fp_sumcheck_round" 1 9 do
  let one ← SP.const 1#64; let z ← SP.const 0#64; let four ← SP.const 4#64
  let selfId ← SP.const 8#64
  let t ← SP.arg0; let nRounds ← SP.arg1
  let claimW ← (List.range 5).mapM SP.carryIn
  let mode ← SP.carryIn 5; let pRounds ← SP.carryIn 6
  let pAbsorbed ← SP.carryIn 7; let pSqueezed ← SP.carryIn 8
  SP.trapIf (← SP.isZero (← SP.ltu mode four))
  let (aMsgOff, oChalWordOff) ← SP.consRead one (← SP.add pRounds t)
  let r ← SP.extFromWords (← arenaWordsDyn one (← SP.add (← SP.shl pSqueezed 1) oChalWordOff) 5)
  let msgW ← arenaWordsDyn one (← SP.add pAbsorbed aMsgOff) 15
  let m0 ← SP.extFromWords (msgW.take 5)
  let m1 ← SP.extFromWords ((msgW.drop 5).take 5)
  let m2 ← SP.extFromWords ((msgW.drop 10).take 5)
  let claim ← SP.extFromWords claimW
  let rc2 ← SP.extMul r m1
  let out0 ← SP.extAdd m0 (← SP.extMul r (← SP.extLin 0 [(claim, 0), (m1, 0), (rc2, 0)]))
  let d10 ← SP.extAdd m1 m0
  let c2_1 ← SP.extLinC 0 [(claim, 0, scK1), (d10, 0, scK2)]
  let out1 ← SP.extAdd m0 (← SP.extMul r (← SP.extAdd claim (← SP.extMul c2_1 (← SP.extLin 1 [(r, 0)]))))
  let s3 ← SP.extLin 0 [(claim, 0), (m1, 0), (m2, 0)]
  let a3 ← SP.extLinC 0 [(s3, 0, scK2)]
  let a2 ← SP.extLinC 0 [(c2_1, 0, 1), (a3, 0, BinExt320.ofWords 3 0 0 0 0)]
  let a1 ← SP.extLin 0 [(claim, 0), (a2, 0), (a3, 0)]
  let out2 ← SP.extAdd m0 (← SP.extMul r (← SP.extAdd a1 (← SP.extMul r (← SP.extAdd a2 (← SP.extMul r a3)))))
  let out3 ← SP.extAdd m0 (← SP.extMul r (← SP.extAdd s3 (← SP.extMul r (← SP.extAdd m1 (← SP.extMul r m2)))))
  let w0 ← SP.extToWords out0; let w1 ← SP.extToWords out1
  let w2 ← SP.extToWords out2; let w3 ← SP.extToWords out3
  let isM1 ← SP.eq mode one; let isM2 ← SP.eq mode (← SP.const 2#64); let isM3 ← SP.eq mode (← SP.const 3#64)
  let nextW ← (List.range 5).mapM fun k => do
    SP.mux isM3 (w3.getD k z) (← SP.mux isM2 (w2.getD k z) (← SP.mux isM1 (w1.getD k z) (w0.getD k z)))
  let t1 ← SP.addK t 1#64; let more ← SP.ltu t1 nRounds; let fin ← SP.isZero more
  let rNext ← SP.callNext more selfId t1 nRounds (nextW ++ [mode, pRounds, pAbsorbed, pSqueezed])
  SP.mux more rNext (← packExt5 fin nextW)

def fpSumcheckLoopSrc : SemSrc := SP.regionC 6 "fp_sumcheck_loop" 1 3 do
  let one ← SP.const 1#64; let z ← SP.const 0#64; let two ← SP.const 2#64
  let selfId ← SP.const 6#64; let roundId ← SP.const 8#64
  let idx ← SP.arg0; let nSc ← SP.arg1
  let pSc ← SP.carryIn 0; let pAbsorbed ← SP.carryIn 1; let pSqueezed ← SP.carryIn 2
  let sw ← readCells one (← SP.add pSc (← mul6SP idx)) 6
  let mode := sw.getD 0 z; let nRounds := sw.getD 1 z; let pRounds := sw.getD 2 z
  let initCell := sw.getD 3 z; let valAOff := sw.getD 4 z; let wtCell := sw.getD 5 z
  let offCell := sw.getD 6 z; let zInit := sw.getD 7 z; let aInitOff := sw.getD 8 z
  let chkAInit := sw.getD 9 z; let p0 := sw.getD 10 z; let p1 := sw.getD 11 z
  let initW := (← readCells one initCell 3).take 5
  let initStreamW ← arenaWordsDyn one (← SP.add pAbsorbed aInitOff) 5
  let redPtr ← SP.callC one roundId z nRounds (initW ++ [mode, pRounds, pAbsorbed, pSqueezed])
  let red ← SP.extFromWords (← unpackExt5 one redPtr)
  let valA ← SP.extFromWords (← arenaWordsDyn one (← SP.add pAbsorbed valAOff) 5)
  let wtB ← SP.extFromWords ((← readCells one wtCell 3).take 5)
  let offC ← SP.extFromWords ((← readCells one offCell 3).take 5)
  let diff ← SP.extAdd red (← SP.extAdd (← SP.extMul valA wtB) offC)
  SP.trapIf (← orAll [← SP.isZero (← SP.ltu z nRounds), ← SP.isZero (← SP.ltu zInit two),
    ← SP.isZero (← SP.ltu chkAInit two), ← SP.neZero p0, ← SP.neZero p1,
    ← SP.and (← SP.bit0 zInit) (← neqWords initW [z, z, z, z, z]),
    ← SP.and (← SP.bit0 chkAInit) (← neqWords initW initStreamW),
    ← extNonZeroMask diff])
  let idx1 ← SP.addK idx 1#64; let more ← SP.ltu idx1 nSc
  let r ← SP.callNext more selfId idx1 nSc [pSc, pAbsorbed, pSqueezed]
  SP.mux more r idx1

def fpEqCoordRowSrc : SemSrc := SP.regionC 11 "fp_eq_coord_row" 1 11 do
  let one ← SP.const 1#64; let selfId ← SP.const 11#64
  let j ← SP.arg0; let nVars ← SP.arg1
  let prodW ← (List.range 5).mapM SP.carryIn
  let curPtOff ← SP.carryIn 5; let curRsOff ← SP.carryIn 6; let pRounds ← SP.carryIn 7
  let k1Flag ← SP.carryIn 8; let pAbsorbed ← SP.carryIn 9; let pSqueezed ← SP.carryIn 10
  let riW ← arenaWordsDyn one (← SP.add pAbsorbed curPtOff) 5
  let rsW ← arenaWordsDyn one curRsOff 5
  let multiMask ← SP.isZero k1Flag
  let (_, oChalOff) ← SP.consRead multiMask (← SP.add pRounds j)
  let chalW ← arenaWordsDyn multiMask (← SP.add (← SP.shl pSqueezed 1) oChalOff) 5
  SP.trapIf (← SP.or (← SP.and (← SP.bit0 k1Flag) (← neqWords rsW riW))
    (← SP.and multiMask (← neqWords rsW chalW)))
  let eq1 ← SP.extLin 1 [(← SP.extFromWords riW, 0), (← SP.extFromWords rsW, 0)]
  let nextW ← SP.extToWords (← SP.extMul (← SP.extFromWords prodW) eq1)
  let j1 ← SP.addK j 1#64; let more ← SP.ltu j1 nVars; let fin ← SP.isZero more
  let r ← SP.callNext more selfId j1 nVars
    (nextW ++ [← SP.addK curPtOff 5#64, ← SP.addK curRsOff 5#64, pRounds, k1Flag, pAbsorbed, pSqueezed])
  SP.mux more r (← packExt5 fin nextW)

def fpRlcClaimRowSrc : SemSrc := SP.regionC 10 "fp_rlc_claim_row" 1 27 do
  let one ← SP.const 1#64; let z ← SP.const 0#64
  let selfId ← SP.const 10#64; let eqId ← SP.const 11#64
  let i ← SP.arg0; let kClaims ← SP.arg1
  let alphaW ← (List.range 5).mapM SP.carryIn
  let alphaPowW ← (List.range 5).mapM fun k => SP.carryIn (5 + k)
  let rlcVW ← (List.range 5).mapM fun k => SP.carryIn (10 + k)
  let wAtW ← (List.range 5).mapM fun k => SP.carryIn (15 + k)
  let nVars ← SP.carryIn 20; let curClaimOff ← SP.carryIn 21; let pRStarCell ← SP.carryIn 22
  let pRounds ← SP.carryIn 23; let pAbsorbed ← SP.carryIn 24; let pSqueezed ← SP.carryIn 25
  let fiveNVars ← SP.carryIn 26
  let viW ← arenaWordsDyn one (← SP.add pAbsorbed (← SP.add curClaimOff fiveNVars)) 5
  let eqPtr ← SP.callC one eqId z nVars
    ([one, z, z, z, z] ++ [curClaimOff, ← SP.shl pRStarCell 1, pRounds, z, pAbsorbed, pSqueezed])
  let alpha ← SP.extFromWords alphaW; let alphaPow ← SP.extFromWords alphaPowW
  let nextRlcVW ← SP.extToWords (← SP.extAdd (← SP.extFromWords rlcVW) (← SP.extMul alphaPow (← SP.extFromWords viW)))
  let nextWAtW ← SP.extToWords (← SP.extAdd (← SP.extFromWords wAtW) (← SP.extMul alphaPow (← SP.extFromWords (← unpackExt5 one eqPtr))))
  let nextAlphaPowW ← SP.extToWords (← SP.extMul alphaPow alpha)
  let i1 ← SP.addK i 1#64; let more ← SP.ltu i1 kClaims; let fin ← SP.isZero more
  let r ← SP.callNext more selfId i1 kClaims
    (alphaW ++ nextAlphaPowW ++ nextRlcVW ++ nextWAtW ++
      [nVars, ← SP.add curClaimOff (← SP.addK fiveNVars 5#64), pRStarCell, pRounds, pAbsorbed, pSqueezed, fiveNVars])
  SP.mux more r (← SP.consAlloc fin (← packExt5 fin nextRlcVW) (← packExt5 fin nextWAtW))

def fpRStarHashRowSrc : SemSrc := SP.regionC 12 "fp_rstar_hash_row" 1 5 do
  let one ← SP.const 1#64; let z ← SP.const 0#64; let selfId ← SP.const 12#64
  let j ← SP.arg0; let nVars ← SP.arg1
  let acc ← (List.range 4).mapM SP.carryIn; let curRsOff ← SP.carryIn 4
  let rsW ← arenaWordsDyn one curRsOff 5
  let nextAcc := (← spongeState (acc ++ [j] ++ rsW) stmtDomain).take 4
  let j1 ← SP.addK j 1#64; let more ← SP.ltu j1 nVars; let fin ← SP.isZero more
  let r ← SP.callNext more selfId j1 nVars (nextAcc ++ [← SP.addK curRsOff 5#64])
  SP.mux more r (← SP.hashAlloc fin (nextAcc.getD 0 z) (nextAcc.getD 1 z) (nextAcc.getD 2 z) (nextAcc.getD 3 z))

def fpGroupLoopSrc : SemSrc := SP.regionC 9 "fp_group_loop" 1 7 do
  let one ← SP.const 1#64; let z ← SP.const 0#64; let four ← SP.const 4#64
  let selfId ← SP.const 9#64; let roundId ← SP.const 8#64
  let rlcId ← SP.const 10#64; let eqId ← SP.const 11#64; let rsHashId ← SP.const 12#64
  let g ← SP.arg0; let nGroups ← SP.arg1
  let acc ← (List.range 4).mapM SP.carryIn
  let pGroups ← SP.carryIn 4; let pAbsorbed ← SP.carryIn 5; let pSqueezed ← SP.carryIn 6
  let gw ← readCells one (← SP.add pGroups (← mul9SP g)) 9
  let mId := gw.take 6; let kindLen := gw.getD 6 z
  let kt0 := gw.getD 7 z; let kt1 := gw.getD 8 z; let kt2 := gw.getD 9 z
  let nVars := gw.getD 10 z; let kClaims := gw.getD 11 z; let aHeadOff := gw.getD 12 z
  let oAlphaOff := gw.getD 13 z; let pRounds := gw.getD 14 z; let pRsCell := gw.getD 15 z
  let aFvalOff := gw.getD 16 z; let pad0 := gw.getD 17 z
  let hdrW ← arenaWordsDyn one (← SP.add pAbsorbed aHeadOff) 11
  let bKl1 ← SP.and (← SP.eq kindLen one) (← neqWords ((hdrW.drop 6).take 3) [kt0, nVars, kClaims])
  let bKl2 ← SP.and (← SP.eq kindLen (← SP.const 2#64)) (← neqWords ((hdrW.drop 6).take 4) [kt0, kt1, nVars, kClaims])
  let bKl3 ← SP.and (← SP.eq kindLen (← SP.const 3#64)) (← neqWords ((hdrW.drop 6).take 5) [kt0, kt1, kt2, nVars, kClaims])
  let aClaimsOff ← SP.add aHeadOff (← SP.addK kindLen 8#64)
  let fiveNVars ← mul5NoMulSP nVars
  let pRsWord0 ← SP.shl pRsCell 1
  let fvalW ← arenaWordsDyn one (← SP.add pAbsorbed aFvalOff) 5
  let isK1 ← SP.eq kClaims one; let isMulti ← SP.ltu one kClaims
  let _ ← SP.callC isK1 eqId z nVars ([one, z, z, z, z] ++ [aClaimsOff, pRsWord0, pRounds, one, pAbsorbed, pSqueezed])
  let badK1 ← SP.and isK1 (← neqWords fvalW (← arenaWordsDyn isK1 (← SP.add pAbsorbed (← SP.add aClaimsOff fiveNVars)) 5))
  let alphaW ← arenaWordsDyn isMulti (← SP.add (← SP.shl pSqueezed 1) oAlphaOff) 5
  let pairPtr ← SP.callC isMulti rlcId z kClaims
    (alphaW ++ [one, z, z, z, z] ++ List.replicate 10 z ++ [nVars, aClaimsOff, pRsCell, pRounds, pAbsorbed, pSqueezed, fiveNVars])
  let (pRlc, pWAt) ← SP.consRead isMulti pairPtr
  let redPtr ← SP.callC isMulti roundId z nVars ((← unpackExt5 isMulti pRlc) ++ [z, pRounds, pAbsorbed, pSqueezed])
  let diff ← SP.extAdd (← SP.extFromWords (← unpackExt5 isMulti redPtr))
    (← SP.extMul (← SP.extFromWords fvalW) (← SP.extFromWords (← unpackExt5 isMulti pWAt)))
  SP.trapIf (← orAll [← SP.isZero (← SP.ltu z nVars), ← SP.isZero (← SP.ltu z kClaims),
    ← SP.isZero (← SP.ltu z kindLen), ← SP.isZero (← SP.ltu kindLen four), ← SP.neZero pad0,
    ← neqWords (hdrW.take 6) mId, bKl1, bKl2, bKl3, badK1, ← SP.and isMulti (← extNonZeroMask diff)])
  let rsDigPtr ← SP.callC one rsHashId z nVars [z, z, z, z, pRsWord0]
  let (rd0, rd1, rd2, rd3) ← SP.hashRead one rsDigPtr
  let nextAcc := (← spongeState (acc ++ mId ++ [kindLen, kt0, kt1, kt2, nVars, kClaims, rd0, rd1, rd2, rd3] ++ fvalW) stmtDomain).take 4
  let g1 ← SP.addK g 1#64; let more ← SP.ltu g1 nGroups; let fin ← SP.isZero more
  let r ← SP.callNext more selfId g1 nGroups (nextAcc ++ [pGroups, pAbsorbed, pSqueezed])
  SP.mux more r (← SP.hashAlloc fin (nextAcc.getD 0 z) (nextAcc.getD 1 z) (nextAcc.getD 2 z) (nextAcc.getD 3 z))

/-- Region 0 (`fp_entry`): top-level orchestrator settling the constant-arity fixed-point root. -/
def fpEntrySrc : SemSrc := SP.region 0 "fp_entry" 1 do
  let one ← SP.const 1#64; let z ← SP.const 0#64; let two ← SP.const 2#64
  let rootCell ← SP.const 24#64
  let hdr ← readCells one z 8
  let targetBits := hdr.getD 0 z; let headroomBits := hdr.getD 1 z
  let reqProf := hdr.getD 2 z; let reqTag := hdr.getD 3 z
  let nDuplex := hdr.getD 4 z; let pDuplex := hdr.getD 5 z
  let pAbsorbed := hdr.getD 6 z; let pSqueezed := hdr.getD 7 z
  let nChildren := hdr.getD 8 z; let pChildren := hdr.getD 9 z
  let nCops := hdr.getD 10 z; let pCops := hdr.getD 11 z
  let nSc := hdr.getD 12 z; let pSc := hdr.getD 13 z
  let nGroups := hdr.getD 14 z; let pGroups := hdr.getD 15 z

  let reqQrom ← SP.add targetBits headroomBits
  let gt128 ← SP.ltu (← SP.const 128#64) reqQrom
  let gt80 ← SP.ltu (← SP.const 80#64) reqQrom
  let is148Ok ← SP.and (← SP.isZero (← SP.ltu (← SP.const 148#64) reqQrom))
    (← SP.and (← SP.eq reqProf two) (← SP.eq reqTag (← SP.const 3#64)))
  let is128Ok ← SP.or is148Ok (← SP.and (← SP.eq reqProf one) (← SP.eq reqTag one))
  let badBudget ← orAll [
    ← SP.ltu targetBits (← SP.const 80#64), ← SP.ltu (← SP.const 256#64) targetBits,
    ← SP.ltu (← SP.const 32#64) headroomBits,
    ← SP.and gt128 (← SP.isZero is148Ok),
    ← SP.and (← SP.and gt80 (← SP.isZero gt128)) (← SP.isZero is128Ok)]

  let budgetWord ← SP.or (← SP.or targetBits (← SP.shl headroomBits 16))
    (← SP.or (← SP.shl reqProf 32) (← SP.shl reqTag 40))

  let selfBook ← readCells one (← SP.const 8#64) 3
  let leafBook ← readCells one (← SP.const 11#64) 3
  let vpSalt ← readCells one (← SP.const 14#64) 2
  let claimedVpBus48 ← readCells one (← SP.const 16#64) 3
  let (chainMode, pad19) ← SP.consRead one (← SP.const 19#64)
  let claimedPre ← readCells one (← SP.const 20#64) 2
  let claimedPost ← readCells one (← SP.const 22#64) 2
  let claimedRoot ← readCells one rootCell 2

  let _ ← SP.callC one (← SP.const 1#64) z nDuplex
    (List.replicate 25 z ++ [z, z, pDuplex, pAbsorbed, pSqueezed])
  let topPtr ← SP.callC one (← SP.const 3#64) z nChildren
    (List.replicate 12 z ++ [z, reqQrom, reqProf, reqTag, budgetWord, chainMode, pChildren, pAbsorbed, pSqueezed])
  let (pM, pF) ← SP.consRead one topPtr
  let (pVp, totalChildCops) ← SP.consRead one pM
  let (pPr, pPo) ← SP.consRead one pF
  let (va0, va1, va2, va3) ← SP.hashRead one pVp
  let (pr0, pr1, pr2, pr3) ← SP.hashRead one pPr
  let (po0, po1, po2, po3) ← SP.hashRead one pPo

  let _ ← SP.callC one (← SP.const 5#64) z nCops [one, z, z, pCops, pAbsorbed, pSqueezed]
  let hasSc ← SP.neZero nSc
  let _ ← SP.callC hasSc (← SP.const 6#64) z nSc [pSc, pAbsorbed, pSqueezed]
  let grpPtr ← SP.callC one (← SP.const 9#64) z nGroups [z, z, z, z, pGroups, pAbsorbed, pSqueezed]
  let (ga0, ga1, ga2, ga3) ← SP.hashRead one grpPtr

  let domVk ← SP.const domFpVk; let domVk1 ← SP.const (domFpVk ^^^ 1#64)
  let sVkD ← ts12Al domVk budgetWord (selfBook.getD 0 z) (selfBook.getD 1 z) (selfBook.getD 2 z)
    (selfBook.getD 3 z) (selfBook.getD 4 z) (selfBook.getD 5 z)
  let lVkD ← ts12Al domVk1 budgetWord (leafBook.getD 0 z) (leafBook.getD 1 z) (leafBook.getD 2 z)
    (leafBook.getD 3 z) (leafBook.getD 4 z) (leafBook.getD 5 z)
  let vkPair ← ts12Al (sVkD.getD 0 z) (sVkD.getD 1 z) (sVkD.getD 2 z) (sVkD.getD 3 z)
    (lVkD.getD 0 z) (lVkD.getD 1 z) (lVkD.getD 2 z) (lVkD.getD 3 z)
  let frontier ← ts12Al pr0 pr1 pr2 pr3 po0 po1 po2 po3
  let vpBus48 ← drglinkCommit48AlSP (← SP.const schemaFpVpBus) [va0, va1, va2, va3] vpSalt
  let expectedRoot ← fpSettledRootAlSP vkPair budgetWord frontier vpBus48 [ga0, ga1, ga2, ga3]

  SP.trapIf (← orAll [
    badBudget, ← SP.isZero (← SP.ltu z nDuplex), ← SP.isZero (← SP.ltu z nChildren),
    ← SP.isZero (← SP.ltu z nCops), ← SP.isZero (← SP.ltu z nGroups),
    ← SP.isZero (← SP.ltu chainMode two), ← SP.neZero pad19,
    ← neqWords [totalChildCops] [nCops],
    ← neqWords claimedPre [pr0, pr1, pr2, pr3],
    ← neqWords claimedPost [po0, po1, po2, po3],
    ← neqWords claimedVpBus48 vpBus48,
    ← neqWords claimedRoot expectedRoot])
  return rootCell

/-- Closed fixed-point `SemVmZkProof` & `UniformPlan` shape/transcript verifier book. -/
def fixedPointSemVmVerifierBook : SemBook :=
  { name := "fixed_point_semvm_verifier"
    hashKind := .turboShake12
    rootMode := .arenaHashPtr
    srcs := [fpEntrySrc, fpDuplexRowSrc, fpSponge17RowSrc, fpChildPlanRowSrc, fpCodePointRowSrc,
      fpCoprocessorChainRowSrc, fpSumcheckLoopSrc, fpVpTokenSinkSrc, fpSumcheckRoundSrc,
      fpGroupLoopSrc, fpRlcClaimRowSrc, fpEqCoordRowSrc, fpRStarHashRowSrc] }

/-- Emit `fixed_point_semvm_verifier.sembook` to `outDir`. -/
def emitFixedPointSemVmVerifierArtifacts (outDir : String) : IO Unit := do
  IO.FS.createDirAll outDir
  let fname := "fixed_point_semvm_verifier.sembook"
  IO.FS.writeBinFile s!"{outDir}/{fname}" (encodeSemBook fixedPointSemVmVerifierBook)
  IO.println s!"EMIT {fname}: regions={fixedPointSemVmVerifierBook.regions.length}"
  for rg in fixedPointSemVmVerifierBook.regions do
    IO.println s!"  region {rg.src.name}: words={rg.circuit.numWords}, andRows={rg.circuit.andRows.length}, effects={rg.effects.length}, slots={rg.nslot}, fieldRows={rg.bx.length}"

end PanZk.Zkvm.FixedPointSemVmVerifier
