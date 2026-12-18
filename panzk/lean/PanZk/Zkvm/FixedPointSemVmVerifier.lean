import PanZk.Zkvm.FixedPointSemVmSpec
import PanZk.Zkvm.FpBank
import PanZk.Zkvm.SemVmLabels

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

/-- The little-endian words of `s`'s bytes, the last one zero-padded: how `BinTranscript`
absorbs a label after its length word. -/
def leWords (s : String) : List (BitVec 64) :=
  let b := s.toUTF8.toList
  (List.range ((b.length + 7) / 8)).map fun i =>
    (List.range 8).foldl (fun acc j => acc ||| (BitVec.ofNat 64 (b.getD (8 * i + j) 0).toNat <<< (8 * j))) 0#64

/-- Rust `sem_vm::PROTOCOL_ZK`, the protocol label that opens every hiding SemVM transcript. A
sequential child's prefix is checked against it, so the two change together. -/
def semVmZkProtocol : String := "panzk-zkvm/sem-vm/zk/v11"

/-- The uniform-mode label a hiding SemVM transcript absorbs after its protocol. -/
def zkUniformLabel : String := "dsig-spine/zk/pcs/uniform/v1"

#guard leWords zkUniformLabel ==
  [0x6970732d67697364#64, 0x63702f6b7a2f656e#64, 0x726f66696e752f73#64, 0x31762f6d#64]

/-- Rust `dag_pcd::FOLD_GROUP_LABEL`, the sub-transcript a fold group of several claims opens. -/
def foldGroupLabel : String := "panzk-zkvm/fold-group/v1"

/-- How `BinTranscript::new(label)` absorbs a label: its byte length, then its little-endian words. -/
def labelWords (s : String) : List (BitVec 64) := BitVec.ofNat 64 s.utf8ByteSize :: leWords s

/-- An eight-byte tag read as one little-endian word (`u64::from_le_bytes(*b"…")`). -/
def tagWord (s : String) : BitVec 64 := (leWords s).headD 0#64

/-- The first segment of every ordinary SemVM layout (Rust `sem_vm.rs`, `("entry", …)`). -/
def entrySegment : String := "entry"

/-- The entry segment's variables, `6 + 5` word variables of the plain entry circuits
(`WordAndCo::segment_vars`); the layout header carries it after the segment's name. -/
def entrySegmentVars : Nat := FpBank.entryRun.innerRounds

/-- Word positions in a child's absorbed statement: its byte count, then `statement_bytes` (the
book digest, the hash domain and rounds, then `SemVmStatement` in field order: entry region,
`arg0`, `arg1`, fuel limit, pre-root, `ret0`, fuel out, outcome, settled root). -/
def stmtBookWord : Nat := 1
def stmtEntryWord : Nat := 9
def stmtPreWord : Nat := 13
def stmtOutcomeWord : Nat := 19
def stmtSettledWord : Nat := 20
def stmtHeaderWords : Nat := 24

/-- Word positions in a child's params descriptor (`BinPcsParams::descriptor_words`): version,
bit variables, rate, queries, target tag, grinding bits, final variables, encoding word, domain
offset, fold count, then the folds; `descHeaderWords` precede the folds. -/
def descVersion : Nat := 0
def descBitVars : Nat := 1
def descLogInvRate : Nat := 2
def descQueries : Nat := 3
def descTargetTag : Nat := 4
def descPowBits : Nat := 5
def descEncoding : Nat := 7
def descDomainOffset : Nat := 8
def descFolds : Nat := 9
def descHeaderWords : Nat := 10

/-- A natural number as a circuit constant. -/
def nat (k : Nat) : SP Nat := SP.const (BitVec.ofNat 64 k)

/- `fp_child_plan_row` multiplies by 20 and 11 with shift-and-add circuits, `mulLir6SP` covers
rates up to 6, and the budget check compares the profile and tag with the row's constants one and
two. -/
example : planNeedPerF0 = 20 ∧ planPerColumn = 11 ∧ planMaxLogInvRate = 6 := ⟨rfl, rfl, rfl⟩
example : profileStandard128 = 1 ∧ targetTagQrom128 = 1 ∧ profileQrom148 = 2 := ⟨rfl, rfl, rfl⟩

/- A child's first run is its regions batch, whose region 0 is the entry segment's rows: the
anchor of `fp_child_plan_row` reads that run's family tag in its descriptor. -/
example : CoprocessorFamily.raggedSimdWordAnd.tag = 1 := rfl

def domFpVk : BitVec 64 := tagWord "SEMFPVK1"
def domFpSettled : BitVec 64 := tagWord "SEMFPST1"
def schemaFpVpBus : BitVec 64 := tagWord "FPVPBUS1"

/-- The first word the fixed-point bank digest absorbs, before the statement and the bank header
(`FpPcs.openingBook`; Rust `fp_pcs::BANK_TAG`). -/
def fpBankTag : BitVec 64 := tagWord "DFPBANK2"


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
    (vpBus48 : List Nat) (matrixAcc : List Nat) (steps : Nat) : SP (List Nat) := do
  let z ← SP.const 0#64
  let domS ← SP.const domFpSettled
  let busDig ← ts12Al (← SP.xor domS steps) budgetWord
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

/-- Region 1 (`fp_duplex_row`, `ncarry = 32`): replays `0x30` word-duplex blocks and authenticates
aligned 25-word child `DuplexState` handoff snapshots whenever `snapshotCell != 0`. -/
def fpDuplexRowSrc : SemSrc := SP.regionC 1 "fp_duplex_row" 1 32 do
  let one ← SP.const 1#64; let z ← SP.const 0#64
  let two ← SP.const 2#64; let seventeen ← SP.const 17#64
  let dom30 ← SP.const (BitVec.ofNat 64 Dsig.Emit.Duplex.domain.toNat)
  let hi80 ← SP.const 0x8000000000000000#64
  let fmtW ← SP.const (BitVec.ofNat 64 Dsig.Spine.BinPcsVerify.Transcript.formatWord)
  let selfId ← SP.const 1#64
  let idx ← SP.arg0; let nDuplex ← SP.arg1
  let st ← (List.range 25).mapM SP.carryIn
  let aCur ← SP.carryIn 25; let oCur ← SP.carryIn 26
  let pDuplex ← SP.carryIn 27; let pAbsorbed ← SP.carryIn 28; let pSqueezed ← SP.carryIn 29

  -- A sequential node starts at phase 1. Odd phases expect a fresh
  -- child and even phases continue it up to its opening snapshot. Phase
  -- zero leaves parallel/Twist framing and the matrix grammar separate.
  let phase ← SP.carryIn 30; let bounds ← SP.carryIn 31
  let sequential ← SP.neZero phase
  -- A zero descriptor pointer selects the matrix grammar. In this mode
  -- idx is the number of rounds and nDuplex is the remaining prefix length.
  -- Squeeze exactly at the prefix boundary and after each 10-word round.
  let matrix ← SP.isZero pDuplex; let generic ← SP.neZero pDuplex
  let (flags, snap) ← SP.consRead generic (← SP.add pDuplex idx)
  let close ← SP.ltu nDuplex seventeen
  let prefixLen ← SP.mux close nDuplex (← SP.const 16#64)
  let len ← SP.mux (← SP.isZero nDuplex) (← SP.const 10#64) prefixLen
  let resetFlag ← SP.and flags one
  let blkLen ← SP.mux matrix len (← SP.shr flags 2)
  let isSqueeze ← SP.mux matrix (← SP.and close one) (← SP.and (← SP.shr flags 1) one)
  let snapshotCell := snap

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
  -- Only the first extension element of a draw is addressed. The entire
  -- permutation state still flows to the next call.
  let sqWords ← readCells sqMask (← SP.add pSqueezed (← SP.add oCur (← SP.shl oCur 1))) 3
  let nextACur ← SP.add aCur blkLen
  let drawEnd ← SP.add pAbsorbed nextACur
  let callTag ← SP.or idx (← SP.shl resetFlag 31)
  let locator ← SP.and generic (← SP.or drawEnd (← SP.shl callTag 32))
  let badSq ← SP.and sqMask (← neqWords sqWords ((out.take 5) ++ [locator]))

  let hasSnap ← SP.neZero snapshotCell
  let snapWords ← readCells hasSnap snapshotCell 13
  -- Keep the child start and its first squeeze end in the snapshot's
  -- alignment word. Every earlier non-squeeze call must have been full.
  let starts ← SP.and sequential rstMask
  let firstEnd ← SP.shr bounds 32
  let inPrefix ← SP.or starts (← SP.isZero firstEnd)
  let firstDraw ← SP.and sequential (← SP.and inPrefix sqMask)
  let baseBounds ← SP.mux starts aCur bounds
  let nextBounds ← SP.or baseBounds (← SP.and firstDraw (← SP.shl nextACur 32))
  let nextPhase ← SP.add phase (← SP.and sequential (← SP.or resetFlag (← SP.and hasSnap one)))
  let badStream ← SP.and sequential (← orAll [
    ← SP.xor rstMask (← SP.bit0 phase), ← SP.and rstMask hasSnap,
    ← SP.and (← SP.isZero isSqueeze) (← SP.ltu blkLen (← SP.const 16#64)),
    ← SP.and hasSnap (← SP.isZero firstEnd)])
  let badSnap ← SP.and hasSnap (← neqWords snapWords (out ++ [nextBounds]))

  SP.trapIf (← orAll [← SP.isZero okRst, ← SP.isZero okSq, ← SP.isZero okLen,
    badIdx0, badRstEmpty, badFmt, badSq, badSnap, badStream,
    ← SP.and generic (← SP.neZero (← SP.shr drawEnd 32))])
  let nextOCur ← SP.add oCur isSqueeze
  let idx1 ← SP.addK idx 1#64
  let more ← SP.mux matrix (← SP.isZero (← SP.ltu idx nextOCur)) (← SP.ltu idx1 nDuplex)
  let nextIdx ← SP.mux matrix idx idx1
  let nextLen ← SP.mux matrix (← SP.sub nDuplex prefixLen) nDuplex
  let r ← SP.callNext more selfId nextIdx nextLen (out ++ [nextACur, nextOCur, pDuplex, pAbsorbed, pSqueezed, nextPhase, nextBounds])
  SP.mux more r (← SP.or nextOCur (← SP.shl nextPhase 32))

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

/-- Both hidden ClaimBatch and the public matrix fold use quadratic messages. -/
def fpQuadraticStep (claimW rhoW msgW : List Nat) : SP (List Nat) := do
  let r ← SP.extFromWords rhoW
  let claim ← SP.extFromWords claimW
  let m0 ← SP.extFromWords (msgW.take 5)
  let m2 ← SP.extFromWords ((msgW.drop 5).take 5)
  let rm2 ← SP.extMul r m2
  SP.extToWords (← SP.extAdd m0 (← SP.extMul r (← SP.extLin 0 [(claim, 0), (m2, 0), (rm2, 0)])))

/-- Region 4 checks the opening point and reduces the child ClaimBatch together.
Every message consumes ten absorbed words and each rho starts a fresh six-word
squeeze block. No separate sumcheck routing or choice of recurrence. -/
def fpCodePointRowSrc : SemSrc := SP.regionC 4 "fp_code_point_row" 1 11 do
  let one ← SP.const 1#64; let six ← SP.const 6#64
  let selfId ← SP.const 4#64
  let j ← SP.arg0; let bitVars ← SP.arg1
  let f0 ← SP.carryIn 0; let rowBits ← SP.carryIn 1
  let rhoPtr ← SP.carryIn 2; let msgPtr ← SP.carryIn 3
  let openMsgBase ← SP.carryIn 4
  let claimW ← (List.range 5).mapM fun k => SP.carryIn (5+k)
  let callIdx ← SP.carryIn 10
  let draw ← readCells one (← SP.shr rhoPtr 1) 3
  let rhoJ := draw.take 5
  let nextMsg ← SP.addK msgPtr 10#64
  let expectedLocator ← SP.or nextMsg (← SP.shl callIdx 32)
  let locator := draw.getD 5 callIdx
  let nextW ← fpQuadraticStep claimW rhoJ (← arenaWordsDyn one msgPtr 10)
  let lt6 ← SP.ltu j six
  let sixPlusRow ← SP.add six rowBits
  let ltMid ← SP.ltu j sixPlusRow
  let idxY ← SP.add j f0
  let idxU ← SP.sub j rowBits
  let codeIdx ← SP.mux lt6 j (← SP.mux ltMid idxY idxU)
  let codeWordOff ← SP.add (← SP.addK openMsgBase 35#64) (← mul5NoMulSP codeIdx)
  let claimedCoord ← arenaWordsDyn one codeWordOff 5
  SP.trapIf (← neqWords (rhoJ ++ [locator]) (claimedCoord ++ [expectedLocator]))

  let j1 ← SP.addK j 1#64; let more ← SP.ltu j1 bitVars
  let r ← SP.callNext more selfId j1 bitVars
    ([f0, rowBits, ← SP.addK rhoPtr 6#64, nextMsg, openMsgBase] ++ nextW ++ [← SP.addK callIdx 1#64])
  SP.mux more r (← packExt5 (← SP.isZero more) nextW)

/-- Region 7 (`fp_vp_token_sink`): zero-column `ChannelCo` sink for verified child opening tokens. -/
def fpVpTokenSinkSrc : SemSrc := SP.region 7 "fp_vp_token_sink" 1 do
  let _ ← SP.arg0
  SP.arg1

/-- Verifier-derived transcript and layout inputs for a registered child opening. -/
structure OpeningView where
  mode : Nat
  secondRoute : Nat
  bits : Nat
  padBits : Nat
  masks : Nat
  rhoCell : Nat
  base : Nat
  childCops : Nat
  cumCops : Nat
  pCops : Nat
  aUnifOff : Nat
  start : Nat
  nClaims : Nat

inductive LeafMode where
  | transition
  | parallel
  | upgrade (cmd : Nat)
  | holPair
  | journal
  deriving BEq

abbrev OpeningCheck := OpeningView → (Nat × Nat × Nat × Nat) → List Nat → SP (List Nat)

set_option maxRecDepth 4096 in
/-- Region 3 (`fp_child_plan_row`, `ncarry = 25`): reconstructs child `SemVmStatement` & `BinPcs`
opening digests in-circuit, enforces `UniformPlan` (`J == 16`, `pad_null >= 5`, `check_shape`,
`Qrom148` headroom), verifies self-recursion fixed-point claims, and folds frontier transitions. -/
def fpChildPlanRowWith (opening : Option OpeningCheck) (leafMode : LeafMode := .transition)
    (sourceId : Option Nat := none) : SemSrc := SP.regionC 3 "fp_child_plan_row" 1 25 do
  let one ← SP.const 1#64; let z ← SP.const 0#64; let two ← SP.const 2#64
  let selfId ← SP.const 3#64; let spId ← SP.const 2#64
  let cpId ← SP.const 4#64; let sinkId ← SP.const 7#64
  let idx ← SP.arg0; let nChildren ← SP.arg1
  let vpAcc ← (List.range 4).mapM SP.carryIn
  let frontPre ← (List.range 4).mapM fun k => SP.carryIn (4 + k)
  let frontPost ← (List.range 4).mapM fun k => SP.carryIn (8 + k)
  let cumCops ← SP.carryIn 12
  let reqQrom ← SP.carryIn 13; let reqProf ← SP.carryIn 14; let reqTag ← SP.carryIn 15
  let budgetWord ← SP.carryIn 16; let recIdx ← SP.carryIn 17
  let (chainMode, steps) ← SP.consRead one (← SP.const 19#64)
  let pChildren ← SP.carryIn 18; let pAbsorbed ← SP.carryIn 19; let pSqueezed ← SP.carryIn 20

  let cw ← readCells one (← SP.add pChildren (← SP.shl (← mul9SP idx) 1)) 18
  let isRec := cw.getD 0 z; let aParamsOff := cw.getD 1 z; let aUnifOff := cw.getD 2 z
  let aStmtHdrOff := cw.getD 3 z; let stmtTotalWords := cw.getD 4 z
  let aProfOff := cw.getD 5 z; let aRootOff := cw.getD 6 z; let snapCell := cw.getD 7 z
  let rhoIdx := cw.getD 8 z; let aBatchValOff := cw.getD 9 z; let openMsgBase := cw.getD 10 z
  let multiples := cw.getD 11 z; let certQrom := cw.getD 12 z; let certRbr := cw.getD 13 z
  let childCops := cw.getD 14 z; let hasVp := cw.getD 15 z
  let vpDig := (cw.drop 16).take 4
  let cPre := (cw.drop 20).take 4; let cPost := (cw.drop 24).take 4
  let recVpBus48 := (cw.drop 28).take 6
  let batchCell := cw.getD 34 z; let childSteps := cw.getD 35 z

  -- 1. Child `SemVmStatement` reconstruction & self-VK / leaf-VK check in `pAbsorbed`.
  let selfBook ← readCells one (← SP.const 8#64) 3
  let leafBook ← readCells one (← SP.const 11#64) 3
  let recMask ← SP.bit0 isRec
  let okRec ← SP.ltu isRec two; let okVpF ← SP.ltu hasVp two
  let okStLen ← SP.ltu (← nat (stmtHeaderWords - 1)) stmtTotalWords
  let stHdr ← arenaWordsDyn one (← SP.add pAbsorbed aStmtHdrOff) stmtHeaderWords
  let wantBytes ← SP.shl stmtTotalWords 3
  let badStBytes ← neqWords [stHdr.getD 0 z] [wantBytes]
  let wantBook ← (List.range 6).mapM fun k => SP.mux recMask (selfBook.getD k z) (leafBook.getD k z)
  let badBook ← neqWords ((stHdr.drop stmtBookWord).take 6) wantBook
  let childEntry := stHdr.getD stmtEntryWord z; let childArg0 := stHdr.getD (stmtEntryWord + 1) z
  let childArg1 := stHdr.getD (stmtEntryWord + 2) z
  let childOutcome := stHdr.getD stmtOutcomeWord z
  let childSettled := (stHdr.drop stmtSettledWord).take 4
  let badOutcome ← SP.neZero childOutcome

  let vkPair ← (List.range 4).mapM fun k => SP.carryIn (21 + k)
  let cFront ← ts12Al (cPre.getD 0 z) (cPre.getD 1 z) (cPre.getD 2 z) (cPre.getD 3 z)
    (cPost.getD 0 z) (cPost.getD 1 z) (cPost.getD 2 z) (cPost.getD 3 z)
  -- Rebuild the child's matrix commitment from the parent fold's own
  -- absorbed sources. Recursive children occupy the prefix of each group.
  let (nRec, _) ← SP.consRead one (← SP.const 6#64)
  let (nGroups, pGroups) ← SP.consRead one (← SP.const 7#64)
  if sourceId.isSome then
    let pLeaf ← SP.add (← SP.shl pGroups 1) (← SP.shl nGroups 2)
    let leafHdr ← arenaWordsDyn one pLeaf 2
    SP.trapIf (← orAll [
      ← neqWords [nChildren] [← SP.const 2#64],
      ← neqWords [leafHdr.getD 0 z] [← SP.sub nChildren nRec]])
  let nextRec ← SP.add recIdx isRec
  let matPtr ← SP.callC recMask (← SP.const 9#64) z nGroups [z,z,z,z,pGroups,pAbsorbed,nextRec]
  let (m0,m1,m2,m3) ← SP.hashRead recMask matPtr
  let recMatAcc := [m0,m1,m2,m3]
  let wantRecSettled ← fpSettledRootAlSP vkPair budgetWord cFront recVpBus48 recMatAcc childSteps
  let badRecPin ← SP.and recMask (← orAll [← SP.neZero childEntry, ← SP.neZero childArg0,
    ← SP.neZero childArg1, ← neqWords childSettled wantRecSettled])

  let stWord0 ← SP.add pAbsorbed (← SP.addK aStmtHdrOff 1#64)
  let cStmtPtr ← SP.callC one spId stWord0 stmtTotalWords
    (List.replicate 25 z ++ [← SP.const (BitVec.ofNat 64 stmtDomain.toNat)])
  let (cs0, cs1, cs2, cs3) ← SP.hashRead one cStmtPtr

  -- 2. `UniformPlan` shape, `pad_null >= 5`, and `Qrom148` headroom guards directly on `pAbsorbed`.
  let pw ← arenaWordsDyn one (← SP.add pAbsorbed aParamsOff) (descHeaderWords + 1)
  let ver := pw.getD descVersion z; let bitVars := pw.getD descBitVars z
  let lir := pw.getD descLogInvRate z
  let queries := pw.getD descQueries z; let targetTag := pw.getD descTargetTag z
  let powBits := pw.getD descPowBits z
  let encTag := pw.getD descEncoding z; let descZ := pw.getD descDomainOffset z
  let nFolds := pw.getD descFolds z; let f0 := pw.getD descHeaderWords z
  let uw ← arenaWordsDyn one (← SP.add pAbsorbed aUnifOff) 3
  let unifRows := uw.getD 0 z; let padBits := uw.getD 1 z
  let profW ← arenaWordsDyn one (← SP.add pAbsorbed aProfOff) 1
  let profId := profW.getD 0 z

  let wordVars ← SP.subK bitVars 6#64
  let rowBits ← SP.sub wordVars f0
  let padWords ← pow2Lt32SP padBits
  let rowWords ← pow2Lt32SP rowBits
  let need24 ← SP.addK (← mul20NoMulSP f0) (BitVec.ofNat 64 planNeedBase)
  let m11 ← mul11NoMulSP multiples
  let mPrev11 ← mul11NoMulSP (← SP.subK multiples 1#64)
  let colUsed ← SP.addK (← SP.add queries multiples) (BitVec.ofNat 64 planDeg)
  let reqRbr ← SP.addK reqQrom (BitVec.ofNat 64 qromRbrMarginBits)
  let lirQPow ← SP.add (← mulLir6SP lir queries) powBits
  let wantCoset ← pow2Lt32SP (← SP.add wordVars lir)
  let binpcsV4 ← SP.const (BitVec.ofNat 64 Dsig.Spine.BinPcsVerify.descriptorVersion)

  let badPlan ← orAll [
    ← neqWords [ver, descZ, unifRows, targetTag, profId]
      [binpcsV4, wantCoset, ← SP.const (BitVec.ofNat 64 planUniformRows), reqTag, reqProf],
    ← SP.ltu bitVars (← nat planMinBitVars), ← SP.ltu (← nat planMaxBitVars) bitVars,
    ← SP.ltu f0 (← nat planMinF0), ← SP.isZero (← SP.ltu f0 wordVars),
    ← SP.isZero (← SP.ltu encTag two), ← SP.isZero (← SP.ltu z nFolds), ← SP.ltu (← nat planMaxFolds) nFolds,
    ← SP.isZero (← SP.ltu padBits (← nat planPadBitsBound)), ← SP.isZero (← SP.ltu padBits rowBits),
    ← SP.isZero (← SP.ltu z queries), ← SP.ltu padWords (← SP.addK queries (BitVec.ofNat 64 planPadSlack)),
    ← SP.isZero (← SP.ltu z multiples), ← SP.ltu m11 need24, ← SP.isZero (← SP.ltu mPrev11 need24),
    ← SP.ltu rowWords colUsed,
    ← SP.isZero (← SP.ltu z lir), ← SP.ltu (← nat planMaxLogInvRate) lir,
    ← SP.ltu certQrom reqQrom, ← SP.ltu certRbr reqRbr, ← SP.ltu lirQPow reqRbr,
    ← SP.isZero (← SP.ltu z childCops)]

  -- Reject malformed lengths before reading a relocated subarena.
  if opening.isSome then SP.trapIf badPlan

  -- 3. `params_digest` (`0x2D`) & `binpcs_opening_stmt_digest` (`0x2E`) reconstruction in-circuit!
  let descLen ← SP.addK nFolds (BitVec.ofNat 64 descHeaderWords)
  let pDigPtr ← SP.callC one spId (← SP.add pAbsorbed aParamsOff) descLen
    (List.replicate 25 z ++ [← SP.const (BitVec.ofNat 64 paramsDomain.toNat)])
  let (pd0, pd1, pd2, pd3) ← SP.hashRead one pDigPtr
  let snap ← readCells one snapCell 13
  let snapSt := snap.take 25
  let root6 ← arenaWordsDyn one (← SP.add pAbsorbed aRootOff) 6
  let batchVal5 ← arenaWordsDyn one (← SP.add pAbsorbed aBatchValOff) 5
  let openHead35 ← arenaWordsDyn one openMsgBase 35
  let fiveBv ← mul5NoMulSP bitVars
  let openTail5 ← arenaWordsDyn one (← SP.add openMsgBase (← SP.addK fiveBv 35#64)) 5
  -- Terminal weight and offset remain inputs to this relation.
  -- The child now has exactly bitVars rounds ending immediately before its own value.
  let batch ← readCells one batchCell 6
  let msgWords ← SP.shl fiveBv 1
  let msgPtr ← SP.add pAbsorbed (← SP.sub aBatchValOff msgWords)
  let (_, childDraws) ← SP.consRead one (← SP.const 6#64)
  let rhoCell ← SP.add pSqueezed (← SP.add rhoIdx (← SP.shl rhoIdx 1))
  let rhoPtr ← SP.shl rhoCell 1
  let endDraw ← SP.add rhoIdx bitVars
  let start := batch.getD 0 z
  let countW ← arenaWordsDyn one (← SP.add pAbsorbed start) 1
  let nClaims := countW.getD 0 z
  let countEnd ← SP.add (← SP.addK start 1#64) (← mul5NoMulSP nClaims)
  let block ← SP.const 6#64
  let gammaPtr ← SP.sub rhoPtr block
  let (_, gammaLocator) ← SP.consRead one (← SP.addK (← SP.shr gammaPtr 1) 2#64)
  let gammaCall ← SP.shr gammaLocator 32
  let nextCall ← SP.addK gammaCall 1#64
  let gammaEnd ← SP.and gammaLocator (← SP.const 0xffffffff#64)
  SP.trapIf (← orAll [← SP.isZero nClaims, ← SP.neZero (← SP.shr nClaims 32),
    ← SP.neZero (← SP.shr start 32), ← SP.isZero rhoIdx,
    ← SP.neZero (← SP.shr nextCall 31), ← SP.neZero (← SP.shr msgPtr 32),
    ← SP.neZero (← SP.shr aBatchValOff 32), ← SP.neZero (← SP.shr rhoIdx 31),
    ← SP.ltu childDraws endDraw, ← neqWords [gammaEnd] [msgPtr],
    ← neqWords [countEnd] [← SP.sub aBatchValOff msgWords]])
  FpBank.checkBankDraw rhoIdx bitVars aBatchValOff snapCell pAbsorbed pSqueezed gammaCall
  let initial ← SP.callC one (← SP.const 12#64) z nClaims
    (List.replicate 5 z ++ [msgPtr, gammaPtr])
  let redPtr ← SP.callC one cpId z bitVars ([f0, rowBits, rhoPtr, msgPtr, openMsgBase] ++ (← unpackExt5 one initial) ++ [nextCall])
  let red ← SP.extFromWords (← unpackExt5 one redPtr)
  let weight ← SP.extFromWords ((batch.drop 1).take 5)
  let offset ← SP.extFromWords ((batch.drop 6).take 5)
  let diff ← SP.extAdd red (← SP.extAdd (← SP.extMul (← SP.extFromWords batchVal5) weight) offset)
  SP.trapIf (← orAll [← SP.ltu aBatchValOff msgWords, ← extNonZeroMask diff,
    ← if opening.isSome then pure z else SP.neZero (batch.getD 11 z)])
  let openLen ← SP.addK fiveBv 40#64
  let openPtr ← SP.callC one spId openMsgBase openLen
    (List.replicate 25 z ++ [← SP.const (BitVec.ofNat 64 stmtDomain.toNat)])
  let (od0, od1, od2, od3) ← SP.hashRead one openPtr
  let _ ← SP.call one sinkId idx od0

  let badOpen ← orAll [
    ← SP.isZero (← SP.neZero snapCell),
    ← neqWords openHead35 ([pd0, pd1, pd2, pd3] ++ snapSt ++ root6),
    ← neqWords openTail5 batchVal5,
    ← SP.and (← SP.bit0 hasVp) (← neqWords vpDig [od0, od1, od2, od3])]

  -- 4. Frontier chaining across children (`idx == 0` initializes `frontPre`, `chainMode == 1` links `prevPost == cPre`).
  let isFirst ← SP.isZero idx; let notFirst ← SP.neZero idx
  -- Parallel nodes have count zero throughout. A chain is either one
  -- transition or exactly [receipt for n-1, transition]. The leaf book
  -- settles H(pre,post). The old receipt must bind its own positive count.
  let sequential ← SP.bit0 chainMode
  -- With at most two children, the predecessor's end is always the
  -- first descriptor's final value plus five words. The bank handoff
  -- pins this child's snapshot to the call immediately after its last ρ.
  let (_, prevBatchEnd) ← SP.consRead (← SP.and sequential notFirst) (← SP.addK pChildren 4#64)
  let streamStart ← SP.mux isFirst z (← SP.addK prevBatchEnd 5#64)
  let streamHeader ← arenaWordsDyn sequential (← SP.add pAbsorbed streamStart) 10
  let firstDrawEnd ← SP.addK aRootOff 8#64
  let runSeg ← arenaWordsDyn sequential (← SP.add pAbsorbed (← SP.addK aRootOff 6#64)) 2
  let shapeCount ← arenaWordsDyn sequential (← SP.add pAbsorbed (← SP.addK aUnifOff 3#64)) 1
  let shapeEnd ← SP.add (← SP.addK aUnifOff 4#64) (← SP.add childCops (← SP.shl childCops 1))
  let expectedBounds ← SP.or streamStart (← SP.shl firstDrawEnd 32)
  let fmt ← SP.const (BitVec.ofNat 64 Dsig.Spine.BinPcsVerify.Transcript.formatWord)
  -- `BinTranscript::new(PROTOCOL_ZK)` and uniform mode: each label's length, then its words.
  let badPrefix ← neqWords streamHeader
    (fmt :: (← (labelWords semVmZkProtocol).mapM SP.const) ++ (← (labelWords zkUniformLabel).mapM SP.const))
  let large ← orAll (← [streamStart, childCops, aStmtHdrOff, stmtTotalWords, firstDrawEnd].mapM
    fun w => do SP.neZero (← SP.shr w 31))
  SP.trapIf (← SP.and sequential (← orAll [
    large, badPrefix, ← neqWords (runSeg.take 1) [z], ← neqWords shapeCount [childCops],
    ← SP.ltu aStmtHdrOff (← SP.addK shapeEnd 3#64), ← SP.ltu start firstDrawEnd,
    ← neqWords [snap.getD 25 z, aParamsOff, aUnifOff, aProfOff, aRootOff]
      [expectedBounds, ← SP.addK streamStart 10#64, ← SP.add aParamsOff descLen,
       ← SP.addK (← SP.add aStmtHdrOff stmtTotalWords) 1#64, ← SP.addK aProfOff 1#64]]))
  -- Bind this child's shape table to its first coprocessor, the regions
  -- batch (`RaggedSimdWordAndCo`, the entry's rows its region 0): its run
  -- word (zero) and its region count (one product a region: `products`),
  -- then `sends` five-word sends, the last of them the last
  -- region's masked segment value, then the run's products and cross values.
  -- Its claims are the claim batch's first `products`, the last of them that
  -- segment value. The registered parallel leaf bank checker also follows
  -- these child coprocessor descriptors, although its frontier is not sequential.
  let (_, pCops) ← SP.consRead one (← SP.const 5#64)
  if let some sid := sourceId then
    let leafSource ← SP.and (← SP.isZero recMask) (← SP.isZero chainMode)
    let _ ← SP.callC leafSource (← SP.const (BitVec.ofNat 64 sid)) idx z
      [pGroups, nGroups, pAbsorbed, pSqueezed, pCops, cumCops, uw.getD 2 z, nClaims]
  let regionsCop ← readCells sequential (← SP.add pCops (← mul5NoMulSP cumCops)) 5
  let sends := regionsCop.getD 3 z; let products := regionsCop.getD 4 z
  let run ← SP.addK aRootOff 6#64
  let fiveSends ← mul5NoMulSP sends; let fiveProducts ← mul5NoMulSP products
  -- `run + 2 + 5 (sends - 1)`, `run + 2 + 5 sends + 5 products`, `cross + 10 products`.
  let segValOff ← SP.subK (← SP.add run fiveSends) 3#64
  let crossOff ← SP.add (← SP.addK run 2#64) (← SP.add fiveSends fiveProducts)
  let runEnd ← SP.add crossOff (← SP.shl fiveProducts 1)
  let segVal ← arenaWordsDyn sequential (← SP.add pAbsorbed segValOff) 5
  let lastClaim ← arenaWordsDyn sequential (← SP.subK (← SP.add (← SP.add pAbsorbed start) fiveProducts) 4#64) 5
  let regionsShape ← orAll [
    ← neqWords ((regionsCop.take 3) ++ [regionsCop.getD 5 z, regionsCop.getD 6 z] ++ regionsCop.drop 8)
      [one, z, ← SP.const (BitVec.ofNat 64 CoprocessorFamily.raggedSimdWordAnd.tag), run, crossOff,
        ← SP.addK aUnifOff 2#64, ← SP.addK aParamsOff 1#64],
    ← SP.isZero sends, ← SP.isZero products,
    ← SP.neZero (← SP.shr sends 24), ← SP.neZero (← SP.shr products 24)]
  let layoutHdr ← arenaWordsDyn sequential (← SP.add pAbsorbed shapeEnd) 5
  -- The first segment of every ordinary SemVM layout is `entry`.
  let layoutVars := layoutHdr.getD 0 z
  SP.trapIf (← SP.and sequential (← orAll [
    regionsShape, ← neqWords lastClaim segVal, ← neqWords (runSeg.drop 1) [products],
    ← SP.ltu start runEnd,
    ← SP.ltu aStmtHdrOff (← SP.addK shapeEnd 7#64),
    ← SP.ltu layoutVars (← SP.const (BitVec.ofNat 64 entrySegmentVars)),
    ← SP.ltu (← SP.const 40#64) layoutVars,
    ← SP.isZero (layoutHdr.getD 1 z),
    ← neqWords (layoutHdr.drop 2)
      ((← (labelWords entrySegment).mapM SP.const) ++ [← SP.const (BitVec.ofNat 64 entrySegmentVars)])]))
  let isStep ← SP.ltu one steps
  let pair := leafMode == .holPair
  let journal := leafMode == .journal
  let parallel := leafMode == .parallel
  let wantRec ← if pair then pure z else SP.and isFirst isStep
  let badShape ← SP.xor wantRec recMask
  -- The ordinary transition ABI and the reflected zkLean upgrade
  -- have different entry points. The registered book selects one.
  let badCount ← match leafMode with
    | .transition => do
      SP.mux recMask
        (← SP.neZero (← SP.xor (← SP.addK childSteps 1#64) steps))
        (← orAll [← SP.neZero childSteps, ← neqWords childSettled cFront,
          ← SP.neZero childEntry, ← SP.neZero childArg0, ← SP.neZero childArg1])
    | .parallel => do
      SP.trapIf (← SP.neZero chainMode)
      SP.mux recMask
        (← SP.neZero (← SP.xor (← SP.addK childSteps 1#64) steps))
        (← orAll [← SP.neZero childSteps, ← neqWords childSettled cFront,
          ← SP.neZero childEntry, ← SP.neZero childArg0, ← SP.neZero childArg1])
    | .journal => do
      -- The journal exposes the hash of the entire SemVM statement,
      -- including the book, actual hash mode, input, output and shape.
      -- No assumed transition ABI and no privileged entry index.
      SP.trapIf (← neqWords ([chainMode] ++ cPre) [one,z,z,z,z])
      SP.mux recMask
        (← SP.neZero (← SP.xor (← SP.addK childSteps 1#64) steps))
        (← orAll [← SP.neZero childSteps, ← neqWords cPost [cs0,cs1,cs2,cs3]])
    | .holPair => do
      -- Two closed theorem entries with the same binding of the theory.
      -- Position chooses the transcript program even at identical widths.
      SP.trapIf (← neqWords [chainMode, steps, nChildren] [one, two, two])
      orAll [← SP.neZero childSteps, ← neqWords childSettled cFront,
        ← neqWords ((stHdr.drop stmtPreWord).take 4) cPre,
        ← neqWords [childEntry, childArg0, childArg1] [z, two, z]]
    | .upgrade cmd => do
      -- One reflected theorem. Its output is H(bindPre, bindGoal).
      -- Check the entry tuple and bindPre as well as this digest.
      SP.trapIf (← neqWords [chainMode, steps] [one, one])
      orAll [← SP.neZero childSteps, ← neqWords childSettled cFront,
        ← neqWords ((stHdr.drop stmtPreWord).take 4) cPre,
        ← neqWords [childEntry, childArg0, childArg1]
          [← SP.const 15#64, ← SP.const 10#64, ← SP.const (BitVec.ofNat 64 cmd)]]
  let badMode ← SP.mux sequential (← SP.or badShape badCount) (← SP.neZero childSteps)
  let badChain ← SP.and (← SP.and notFirst (← SP.bit0 chainMode)) (← neqWords (if pair || journal then frontPre else frontPost) cPre)
  let nextPre ← (List.range 4).mapM fun k => SP.mux isFirst (cPre.getD k z) (frontPre.getD k z)
  let foldPost ← ts12Al (frontPost.getD 0 z) (frontPost.getD 1 z) (frontPost.getD 2 z) (frontPost.getD 3 z)
    (cPost.getD 0 z) (cPost.getD 1 z) (cPost.getD 2 z) (cPost.getD 3 z)
  let nextPost ← (List.range 4).mapM fun k => do
    let tail ← if pair || journal then pure (foldPost.getD k z)
      else SP.mux (← SP.bit0 chainMode) (cPost.getD k z) (foldPost.getD k z)
    SP.mux isFirst (cPost.getD k z) tail

  SP.trapIf (← orAll [← SP.isZero okRec, ← SP.isZero okVpF, ← SP.isZero okStLen,
    badStBytes, badBook, badOutcome, badRecPin, badPlan, badOpen, badChain,
    badMode])

  let vpMid ← ts12Al (vpAcc.getD 0 z) (vpAcc.getD 1 z) (vpAcc.getD 2 z) (vpAcc.getD 3 z) cs0 cs1 cs2 cs3
  let ordinaryAcc ← ts12Al (vpMid.getD 0 z) (vpMid.getD 1 z) (vpMid.getD 2 z) (vpMid.getD 3 z) od0 od1 od2 od3
  let nextVpAcc ← match opening with
    | none => pure ordinaryAcc
    | some check =>
      let routeBit ← if pair then pure idx else if parallel then SP.add (← SP.shl isRec 1) idx else pure isRec
      check
        ⟨chainMode, routeBit, bitVars, padBits, uw.getD 2 z,
          rhoCell, batch.getD 11 z, childCops, cumCops, pCops, aUnifOff, start, nClaims⟩
        (od0,od1,od2,od3) ordinaryAcc
  let nextCops ← SP.add cumCops childCops
  let idx1 ← SP.addK idx 1#64; let more ← SP.ltu idx1 nChildren; let fin ← SP.isZero more
  SP.trapIf (← SP.and fin (← neqWords [nextRec] [nRec]))
  let r ← SP.callNext more selfId idx1 nChildren
    (nextVpAcc ++ nextPre ++ nextPost ++
      [nextCops, reqQrom, reqProf, reqTag, budgetWord, nextRec, pChildren, pAbsorbed, pSqueezed] ++ vkPair)
  let pVp ← SP.hashAlloc fin (nextVpAcc.getD 0 z) (nextVpAcc.getD 1 z) (nextVpAcc.getD 2 z) (nextVpAcc.getD 3 z)
  let pPr ← SP.hashAlloc fin (nextPre.getD 0 z) (nextPre.getD 1 z) (nextPre.getD 2 z) (nextPre.getD 3 z)
  let pPo ← SP.hashAlloc fin (nextPost.getD 0 z) (nextPost.getD 1 z) (nextPost.getD 2 z) (nextPost.getD 3 z)
  let pF ← SP.consAlloc fin pPr pPo
  let pM ← SP.consAlloc fin pVp nextCops
  let pTop ← SP.consAlloc fin pM pF
  SP.mux more r pTop

def fpChildPlanRowSrc : SemSrc := fpChildPlanRowWith none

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
  let aCrossOff := cw.getD 6 z; let sealIdx := cw.getD 7 z
  let aNumMasksOff := cw.getD 8 z; let aBvOff := cw.getD 9 z

  let okF ← SP.ltu isFirst two; let okL ← SP.ltu isLast two
  let badBoundary ← neqWords [isFirst] [prevWasLast]
  let okFam ← SP.ltu famTag (← SP.const (BitVec.ofNat 64 CoprocessorFamily.count))
  let fMask ← SP.bit0 isFirst
  let effRun ← SP.mux fMask z curRunIdx
  let effBase ← SP.mux fMask z curMaskBase

  let streamRun ← arenaWordsDyn one (← SP.add pAbsorbed aRunOff) 1
  let badRun ← neqWords streamRun [effRun]

  let hasProd ← SP.neZero products
  FpBank.checkSeal hasProd products aRunOff aCrossOff sealIdx pAbsorbed pSqueezed

  let p3 ← SP.add (← SP.shl products 1) products
  let rawSlots ← SP.add sends p3
  let slots ← SP.mux (← SP.isZero rawSlots) one rawSlots
  let nextBase ← SP.add effBase slots

  let lMask ← SP.bit0 isLast
  let bvW ← arenaWordsDyn lMask (← SP.add pAbsorbed aBvOff) 1
  let nmW ← arenaWordsDyn lMask (← SP.add pAbsorbed aNumMasksOff) 1
  let wantMasks ← SP.add nextBase (← SP.shl (bvW.getD 0 z) 1)
  let badMasks ← SP.and lMask (← neqWords [wantMasks] [nmW.getD 0 z])

  -- One hidden-shape block per coprocessor. All runs of a sequential
  -- child must use the same UniformPlan, in the order bound in its
  -- shape vector. A product-bearing run ends with p opened values.
  let (mode, _) ← SP.consRead one (← SP.const 19#64)
  let sequential ← SP.bit0 mode
  let shapeBase ← SP.addK (← SP.add pAbsorbed aNumMasksOff) 1#64
  let nRuns := (← arenaWordsDyn sequential shapeBase 1).getD 0 z
  let runShape ← arenaWordsDyn sequential (← SP.addK (← idx3 shapeBase effRun) 1#64) 3
  let continueRun ← SP.and sequential (← SP.isZero lMask)
  let nextCop ← SP.addK (← SP.add pCops (← mul5NoMulSP gIdx)) 5#64
  let (nextNm, nextBv) ← SP.consRead continueRun (← SP.addK nextCop 4#64)
  let (_, nextRunOff) ← SP.consRead continueRun (← SP.addK nextCop 2#64)
  let nextIdx ← SP.addK effRun 1#64
  let openedEnd ← SP.add aCrossOff (← SP.shl (← mul5NoMulSP products) 1)
  SP.trapIf (← SP.and sequential (← orAll [
    ← SP.neZero (← SP.shr sends 32), ← SP.neZero (← SP.shr aRunOff 32),
    ← neqWords runShape [one, one, ← SP.subK slots 1#64],
    ← SP.xor lMask (← SP.eq nextIdx nRuns), ← SP.ltu nRuns nextIdx,
    ← SP.and continueRun (← orAll [
      ← neqWords [aNumMasksOff, aBvOff] [nextNm, nextBv],
      ← SP.isZero (← SP.ltu aRunOff nextRunOff),
      ← SP.and hasProd (← neqWords [openedEnd] [nextRunOff])])]))
  let g1 ← SP.addK gIdx 1#64; let more ← SP.ltu g1 nCops
  let badFinalLast ← SP.and (← SP.isZero more) (← SP.isZero isLast)
  SP.trapIf (← orAll [← SP.isZero okF, ← SP.isZero okL, badBoundary, ← SP.isZero okFam,
    badRun, badMasks, badFinalLast])

  let r ← SP.callNext more selfId g1 nCops [isLast, nextIdx, nextBase, pCops, pAbsorbed, pSqueezed]
  SP.mux more r nextBase

/-- Reverse Horner on the absorbed child claim constants. The count
    and the constants immediately precede the first quadratic round.
    The last row returns c₀ + γ(c₁ + ...). No initial scalar witness. -/
def fpClaimConstantsSrc : SemSrc := SP.regionC 12 "fp_claim_constants" 1 7 do
  let one ← SP.const 1#64; let selfId ← SP.const 12#64
  let j ← SP.arg0; let n ← SP.arg1
  let acc ← SP.extFromWords (← (List.range 5).mapM SP.carryIn)
  let endPtr ← SP.carryIn 5; let gammaPtr ← SP.carryIn 6
  let gamma ← SP.extFromWords (← arenaWordsDyn one gammaPtr 5)
  let ptr ← SP.sub endPtr (← SP.const 5#64)
  let c ← SP.extFromWords (← arenaWordsDyn one ptr 5)
  let next ← SP.extToWords (← SP.extAdd c (← SP.extMul gamma acc))
  let j1 ← SP.addK j 1#64; let more ← SP.ltu j1 n
  let r ← SP.callNext more selfId j1 n (next ++ [ptr, gammaPtr])
  SP.mux more r (← packExt5 (← SP.isZero more) next)

/-- Quadratic public matrix fold. -/
def fpSumcheckRoundSrc : SemSrc := SP.regionC 8 "fp_sumcheck_round" 1 7 do
  let one ← SP.const 1#64; let selfId ← SP.const 8#64
  let t ← SP.arg0; let nRounds ← SP.arg1
  let claimW ← (List.range 5).mapM SP.carryIn
  let msgPtr ← SP.carryIn 5; let rhoPtr ← SP.carryIn 6
  let rhoW ← arenaWordsDyn one rhoPtr 5
  let nextW ← fpQuadraticStep claimW rhoW (← arenaWordsDyn one msgPtr 10)
  let t1 ← SP.addK t 1#64; let more ← SP.ltu t1 nRounds; let fin ← SP.isZero more
  let rNext ← SP.callNext more selfId t1 nRounds (nextW ++ [← SP.addK msgPtr 10#64, ← SP.addK rhoPtr 6#64])
  SP.mux more rNext (← packExt5 fin nextW)

def fpEqCoordRowSrc : SemSrc := SP.regionC 11 "fp_eq_coord_row" 1 7 do
  let one ← SP.const 1#64; let selfId ← SP.const 11#64
  let j ← SP.arg0; let nVars ← SP.arg1
  let prodW ← (List.range 5).mapM SP.carryIn
  let curPtOff ← SP.carryIn 5; let curRsOff ← SP.carryIn 6
  let riW ← arenaWordsDyn one curPtOff 5
  let rsW ← arenaWordsDyn one curRsOff 5
  let eq1 ← SP.extLin 1 [(← SP.extFromWords riW, 0), (← SP.extFromWords rsW, 0)]
  let nextW ← SP.extToWords (← SP.extMul (← SP.extFromWords prodW) eq1)
  let j1 ← SP.addK j 1#64; let more ← SP.ltu j1 nVars; let fin ← SP.isZero more
  let r ← SP.callNext more selfId j1 nVars
    (nextW ++ [← SP.addK curPtOff 5#64, ← SP.addK curRsOff 6#64])
  SP.mux more r (← packExt5 fin nextW)

def fpRlcClaimRowSrc : SemSrc := SP.regionC 10 "fp_rlc_claim_row" 1 25 do
  let one ← SP.const 1#64; let z ← SP.const 0#64
  let selfId ← SP.const 10#64; let eqId ← SP.const 11#64
  let i ← SP.arg0; let kClaims ← SP.arg1
  let alphaW ← (List.range 5).mapM SP.carryIn
  let alphaPowW ← (List.range 5).mapM fun k => SP.carryIn (5 + k)
  let rlcVW ← (List.range 5).mapM fun k => SP.carryIn (10 + k)
  let wAtW ← (List.range 5).mapM fun k => SP.carryIn (15 + k)
  let nVars ← SP.carryIn 20; let curClaimOff ← SP.carryIn 21; let rhoBase ← SP.carryIn 22
  let fiveNVars ← SP.carryIn 23; let msgPtr ← SP.carryIn 24
  let viW ← arenaWordsDyn one (← SP.add curClaimOff fiveNVars) 5
  let eqPtr ← SP.callC one eqId z nVars
    ([one, z, z, z, z] ++ [curClaimOff, rhoBase])
  let alpha ← SP.extFromWords alphaW; let alphaPow ← SP.extFromWords alphaPowW
  let nextRlcVW ← SP.extToWords (← SP.extAdd (← SP.extFromWords rlcVW) (← SP.extMul alphaPow (← SP.extFromWords viW)))
  let nextWAtW ← SP.extToWords (← SP.extAdd (← SP.extFromWords wAtW) (← SP.extMul alphaPow (← SP.extFromWords (← unpackExt5 one eqPtr))))
  let nextAlphaPowW ← SP.extToWords (← SP.extMul alphaPow alpha)
  let i1 ← SP.addK i 1#64; let more ← SP.ltu i1 kClaims; let fin ← SP.isZero more
  let nextClaim ← SP.add curClaimOff (← SP.addK fiveNVars 5#64)
  SP.trapIf (← SP.and fin (← neqWords [nextClaim] [msgPtr]))
  let r ← SP.callNext more selfId i1 kClaims
    (alphaW ++ nextAlphaPowW ++ nextRlcVW ++ nextWAtW ++
      [nVars, nextClaim, rhoBase, fiveNVars, msgPtr])
  SP.mux more r (← SP.consAlloc fin (← packExt5 fin nextRlcVW) (← packExt5 fin nextWAtW))

def fpRStarHashRowSrc : SemSrc := SP.regionC 6 "fp_rstar_hash_row" 1 6 do
  let one ← SP.const 1#64; let z ← SP.const 0#64; let selfId ← SP.const 6#64
  let j ← SP.arg0; let nVars ← SP.arg1
  let acc ← (List.range 4).mapM SP.carryIn; let curRsOff ← SP.carryIn 4; let stride ← SP.carryIn 5
  let rsW ← arenaWordsDyn one curRsOff 5
  let nextAcc := (← spongeState (acc ++ [j] ++ rsW) stmtDomain).take 4
  let j1 ← SP.addK j 1#64; let more ← SP.ltu j1 nVars; let fin ← SP.isZero more
  let r ← SP.callNext more selfId j1 nVars (nextAcc ++ [← SP.add curRsOff stride, stride])
  SP.mux more r (← SP.hashAlloc fin (nextAcc.getD 0 z) (nextAcc.getD 1 z) (nextAcc.getD 2 z) (nextAcc.getD 3 z))

def fpGroupLoopSrc : SemSrc := SP.regionC 9 "fp_group_loop" 1 7 do
  let one ← SP.const 1#64; let z ← SP.const 0#64; let four ← SP.const 4#64
  let selfId ← SP.const 9#64; let roundId ← SP.const 8#64
  let rlcId ← SP.const 10#64; let rsHashId ← SP.const 6#64
  let g ← SP.arg0; let nGroups ← SP.arg1
  let acc ← (List.range 4).mapM SP.carryIn
  let pGroups ← SP.carryIn 4; let pAbsorbed ← SP.carryIn 5; let child ← SP.carryIn 6
  let parent ← SP.isZero child; let source ← SP.neZero child
  let (_, pSqueezed) ← SP.consRead one (← SP.const 3#64)
  let (nRec, _) ← SP.consRead one (← SP.const 6#64)
  let (nChildren, _) ← SP.consRead one (← SP.const 4#64)
  -- The host supplies offsets, not a second copy of the transcript header.
  let gw ← readCells one (← SP.add pGroups (← SP.shl g 1)) 2
  let aHeadOff := gw.getD 0 z; let alphaCell ← SP.add pSqueezed (gw.getD 1 z)
  let aFvalOff := gw.getD 2 z
  let hdrW ← arenaWordsDyn one (← SP.add pAbsorbed aHeadOff) 11
  let mId := hdrW.take 6; let kt0 := hdrW.getD 6 z
  let short ← SP.or (← SP.eq kt0 (← SP.const 2#64)) (← SP.eq kt0 (← SP.const 3#64))
  let long ← SP.or (← SP.eq kt0 one) (← SP.eq kt0 four)
  let kindLen ← SP.mux short one (← SP.mux long (← SP.const 3#64) (← SP.const 2#64))
  let kt1 ← SP.mux short z (hdrW.getD 7 z)
  let kt2 ← SP.mux long (hdrW.getD 8 z) z
  let nVars ← SP.mux short (hdrW.getD 7 z) (← SP.mux long (hdrW.getD 9 z) (hdrW.getD 8 z))
  let kClaims ← SP.mux short (hdrW.getD 8 z) (← SP.mux long (hdrW.getD 10 z) (hdrW.getD 9 z))
  let aClaimsOff ← SP.add aHeadOff (← SP.addK kindLen 8#64)
  let fiveNVars ← mul5NoMulSP nVars
  let isK1 ← SP.eq kClaims one; let isMulti ← SP.and parent (← SP.ltu one kClaims)
  let claimPtr ← SP.add pAbsorbed aClaimsOff
  let msgWords ← SP.shl fiveNVars 1
  let msgPtr ← SP.add pAbsorbed (← SP.sub aFvalOff msgWords)
  -- Adjacent rows share a boundary cell. Zero count skips this child
  -- without consuming a source. A nonzero count belongs to the child
  -- digest and consumes exactly one point/value pair in the parent.
  let slot ← SP.add (gw.getD 3 z) (← SP.sub child one)
  let (off, count) ← SP.consRead source slot
  let (stop, _) ← SP.consRead source (← SP.addK slot 1#64)
  let present ← SP.neZero count
  let stride ← SP.addK fiveNVars 5#64
  let endOff ← SP.sub (← SP.mux isK1 aFvalOff (← SP.sub aFvalOff msgWords)) aClaimsOff
  let exact ← SP.and (← SP.eq child nRec) (← SP.eq nRec nChildren)
  SP.trapIf (← SP.and source (← orAll [
    ← SP.and (← SP.eq child one) (← SP.neZero off),
    ← neqWords [stop] [← SP.add off (← SP.and present stride)],
    ← SP.ltu stop off, ← SP.ltu endOff stop,
    ← SP.and exact (← neqWords [stop] [endOff])]))
  let usePoint ← SP.or parent present
  let srcPtr ← SP.add claimPtr off
  let valPtr ← SP.mux parent (← SP.add pAbsorbed aFvalOff) (← SP.add srcPtr fiveNVars)
  let fvalW ← arenaWordsDyn usePoint valPtr 5
  -- Bind the exact fold context, claims and round messages to the
  -- challenges used below. Singletons consume no challenges.
  let five ← SP.const 5#64
  let ctxPtr ← SP.add pAbsorbed (← SP.sub aHeadOff five)
  let ctx ← arenaWordsDyn isMulti ctxPtr 5
  let fmt ← SP.const (BitVec.ofNat 64 Dsig.Spine.BinPcsVerify.Transcript.formatWord)
  let badCtx ← neqWords ctx (fmt :: (← (labelWords foldGroupLabel).mapM SP.const))
  SP.trapIf (← orAll [← SP.neZero (← SP.shr aHeadOff 32), ← SP.neZero (← SP.shr aFvalOff 32),
    ← SP.neZero (← SP.shr (gw.getD 1 z) 32), ← SP.ltu aHeadOff five,
    ← SP.and isMulti (← SP.or badCtx (← SP.ltu aFvalOff (← SP.add msgWords aClaimsOff)))])
  let _ ← SP.callC isMulti (← SP.const 1#64) nVars (← SP.sub msgPtr ctxPtr)
    (List.replicate 25 z ++ [z, z, z, ctxPtr, alphaCell, z, z])
  let alphaPtr ← SP.shl alphaCell 1
  let rhoPtr ← SP.addK alphaPtr 6#64
  SP.trapIf (← orAll [← SP.and isMulti (← SP.ltu aFvalOff msgWords),
    ← SP.and isK1 (← neqWords [aFvalOff] [← SP.add aClaimsOff (← SP.addK fiveNVars 5#64)])])
  -- The root point is a view of existing transcript words. A singleton
  -- inherits the absorbed input. A fold uses exactly its round challenges.
  let pointBase ← SP.mux parent (← SP.mux isK1 claimPtr rhoPtr) srcPtr
  let pointStride ← SP.mux (← SP.or source isK1) five (← SP.const 6#64)
  let singleton ← SP.and parent isK1
  let badK1 ← SP.and singleton (← neqWords fvalW (← arenaWordsDyn singleton (← SP.add pAbsorbed (← SP.add aClaimsOff fiveNVars)) 5))
  let alphaW ← arenaWordsDyn isMulti alphaPtr 5
  let pairPtr ← SP.callC isMulti rlcId z kClaims
    (alphaW ++ [one, z, z, z, z] ++ List.replicate 10 z ++ [nVars, claimPtr, rhoPtr, fiveNVars, msgPtr])
  let (pRlc, pWAt) ← SP.consRead isMulti pairPtr
  let redPtr ← SP.callC isMulti roundId z nVars ((← unpackExt5 isMulti pRlc) ++ [msgPtr, rhoPtr])
  let diff ← SP.extAdd (← SP.extFromWords (← unpackExt5 isMulti redPtr))
    (← SP.extMul (← SP.extFromWords fvalW) (← SP.extFromWords (← unpackExt5 isMulti pWAt)))
  SP.trapIf (← orAll [← SP.isZero (← SP.ltu z nVars), ← SP.neZero (← SP.shr nVars 32), ← SP.neZero (← SP.shr kClaims 32), ← SP.isZero (← SP.ltu z kClaims),
    ← SP.isZero kt0, ← SP.ltu (← SP.const 6#64) kt0,
    badK1, ← SP.and isMulti (← extNonZeroMask diff)])
  let rsDigPtr ← SP.callC usePoint rsHashId z nVars [z, z, z, z, pointBase, pointStride]
  let (rd0, rd1, rd2, rd3) ← SP.hashRead usePoint rsDigPtr
  let k ← SP.mux parent kClaims count
  let hashed := (← spongeState (acc ++ mId ++ [kindLen, kt0, kt1, kt2, nVars, k, rd0, rd1, rd2, rd3] ++ fvalW) stmtDomain).take 4
  let nextAcc ← (List.range 4).mapM fun j => SP.mux usePoint (hashed.getD j z) (acc.getD j z)
  let g1 ← SP.addK g 1#64; let more ← SP.ltu g1 nGroups; let fin ← SP.isZero more
  let r ← SP.callNext more selfId g1 nGroups (nextAcc ++ [pGroups, pAbsorbed, child])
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
  let childDraws := hdr.getD 13 z
  let nGroups := hdr.getD 14 z; let pGroups := hdr.getD 15 z

  let reqQrom ← SP.add targetBits headroomBits
  let gt128 ← SP.ltu (← nat budgetStandardBits) reqQrom
  let gt80 ← SP.ltu (← nat budgetEverydayBits) reqQrom
  let is148Ok ← SP.and (← SP.isZero (← SP.ltu (← nat budgetQrom148Bits) reqQrom))
    (← SP.and (← SP.eq reqProf two) (← SP.eq reqTag (← nat targetTagQrom148)))
  let is128Ok ← SP.or is148Ok (← SP.and (← SP.eq reqProf one) (← SP.eq reqTag one))
  let badBudget ← orAll [
    ← SP.ltu targetBits (← nat budgetEverydayBits), ← SP.ltu (← nat budgetMaxTargetBits) targetBits,
    ← SP.ltu (← nat budgetMaxHeadroomBits) headroomBits,
    ← SP.and gt128 (← SP.isZero is148Ok),
    ← SP.and (← SP.and gt80 (← SP.isZero gt128)) (← SP.isZero is128Ok)]

  let budgetWord ← SP.or (← SP.or targetBits (← SP.shl headroomBits 16))
    (← SP.or (← SP.shl reqProf 32) (← SP.shl reqTag 40))

  let selfBook ← readCells one (← SP.const 8#64) 3
  let leafBook ← readCells one (← SP.const 11#64) 3
  let vpSalt ← readCells one (← SP.const 14#64) 2
  let claimedVpBus48 ← readCells one (← SP.const 16#64) 3
  let (chainMode, steps) ← SP.consRead one (← SP.const 19#64)
  let claimedPre ← readCells one (← SP.const 20#64) 2
  let claimedPost ← readCells one (← SP.const 22#64) 2
  let claimedRoot ← readCells one rootCell 2

  let draws ← SP.callRow0 one 1 z nDuplex
    (List.replicate 25 z ++ [z, z, pDuplex, pAbsorbed, pSqueezed, chainMode, z])
  let domVk ← SP.const domFpVk; let domVk1 ← SP.const (domFpVk ^^^ 1#64)
  let sVkD ← ts12Al domVk budgetWord (selfBook.getD 0 z) (selfBook.getD 1 z) (selfBook.getD 2 z)
    (selfBook.getD 3 z) (selfBook.getD 4 z) (selfBook.getD 5 z)
  let lVkD ← ts12Al domVk1 budgetWord (leafBook.getD 0 z) (leafBook.getD 1 z) (leafBook.getD 2 z)
    (leafBook.getD 3 z) (leafBook.getD 4 z) (leafBook.getD 5 z)
  let vkPair ← ts12Al (sVkD.getD 0 z) (sVkD.getD 1 z) (sVkD.getD 2 z) (sVkD.getD 3 z)
    (lVkD.getD 0 z) (lVkD.getD 1 z) (lVkD.getD 2 z) (lVkD.getD 3 z)
  let topPtr ← SP.callRow0 one 3 z nChildren
    (List.replicate 12 z ++ [z, reqQrom, reqProf, reqTag, budgetWord, z, pChildren, pAbsorbed, pSqueezed] ++ vkPair)
  let (pM, pF) ← SP.consRead one topPtr
  let (pVp, totalChildCops) ← SP.consRead one pM
  let (pPr, pPo) ← SP.consRead one pF
  let (va0, va1, va2, va3) ← SP.hashRead one pVp
  let (pr0, pr1, pr2, pr3) ← SP.hashRead one pPr
  let (po0, po1, po2, po3) ← SP.hashRead one pPo

  let _ ← SP.callRow0 one 5 z nCops [one, z, z, pCops, pAbsorbed, pSqueezed]
  let wantPhase ← SP.and (← SP.bit0 chainMode) (← SP.addK (← SP.shl nChildren 1) 1#64)
  SP.trapIf (← orAll [← SP.neZero (← SP.shr childDraws 31), ← SP.neZero (← SP.shr pAbsorbed 32),
    ← neqWords [draws] [← SP.or childDraws (← SP.shl wantPhase 32)]])
  let grpPtr ← SP.callC one (← SP.const 9#64) z nGroups [z, z, z, z, pGroups, pAbsorbed, z]
  let (ga0, ga1, ga2, ga3) ← SP.hashRead one grpPtr

  let frontier ← ts12Al pr0 pr1 pr2 pr3 po0 po1 po2 po3
  let vpBus48 ← drglinkCommit48AlSP (← SP.const schemaFpVpBus) [va0, va1, va2, va3] vpSalt
  let expectedRoot ← fpSettledRootAlSP vkPair budgetWord frontier vpBus48 [ga0, ga1, ga2, ga3] steps
  -- Two proof nodes per transition. Variable shift of 1 by the bounded
  -- headroom exponent, with the count bounded before doubling.
  let mut cap := one
  for i in [:6] do
    let b ← if i == 0 then pure headroomBits else SP.shr headroomBits i.toUInt8
    cap ← SP.mux (← SP.bit0 b) (← SP.shl cap (2^i : Nat).toUInt8) cap
  let badSteps ← orAll [← SP.neZero (← SP.shr steps 32), ← SP.ltu cap (← SP.shl steps 1),
    ← SP.xor (← SP.bit0 chainMode) (← SP.neZero steps),
    ← SP.and (← SP.bit0 chainMode) (← neqWords [nChildren] [← SP.mux (← SP.eq steps one) one two])]

  SP.trapIf (← orAll [
    badBudget, ← SP.neZero (← SP.shr nDuplex 31), ← SP.neZero (← SP.shr pSqueezed 32), ← SP.isZero pDuplex, ← SP.isZero (← SP.ltu z nDuplex), ← SP.isZero (← SP.ltu z nChildren),
    ← SP.isZero (← SP.ltu z nCops), ← SP.isZero (← SP.ltu z nGroups),
    ← SP.isZero (← SP.ltu chainMode two), badSteps,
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
      fpCoprocessorChainRowSrc, fpRStarHashRowSrc, fpVpTokenSinkSrc, fpSumcheckRoundSrc,
      fpGroupLoopSrc, fpRlcClaimRowSrc, fpEqCoordRowSrc, fpClaimConstantsSrc] }

/-- Small transition for the inductive wire test: append a public counter
    increment to three unchanged words and commit the two endpoints. -/
def counterStepSrc : SemSrc := SP.regionC 0 "fp_counter_step" 1 0 do
  let one ← SP.const 1#64
  let x ← readCells one (← SP.const 0#64) 2
  let a := x.getD 0 one; let b := x.getD 1 one
  let c := x.getD 2 one; let e := x.getD 3 one
  let y ← SP.addK a 1#64
  SP.trapIf (← SP.isZero y)
  let r ← ts12Al a b c e y b c e
  SP.hashAlloc one (r.getD 0 one) (r.getD 1 one) (r.getD 2 one) (r.getD 3 one)

def emitCounterStep (outDir : String) : IO Unit := do
  IO.FS.writeBinFile s!"{outDir}/fp_counter_step.sembook" (encodeSemBook {
    name := "fp_counter_step", hashKind := .turboShake12, rootMode := .arenaHashPtr,
    srcs := [counterStepSrc] })

/-- Every constant of these books that Rust holds too, as `name value` lines of
`fixed_point_semvm_verifier.ties`: numbers in decimal, labels as their text. The Rust test
`fixed_point_recursion::lean_ties::lean_ties_match_rust` compares each with the Rust constant or
computation it names, so a change on either side that the other does not follow fails there.
The `entry_*` lines past the segment's name and variables describe the `WordAndCo` run of an
entry circuit alone, the run of the bank fixture `fp_bank_entry_product`. -/
def rustTies : List (String × String) :=
  let n (x : Nat) := toString x
  [ ("format_word", n Dsig.Spine.BinPcsVerify.Transcript.formatWord),
    ("descriptor_version", n Dsig.Spine.BinPcsVerify.descriptorVersion),
    ("protocol_zk", semVmZkProtocol),
    ("zk_uniform_label", zkUniformLabel),
    ("fold_group_label", foldGroupLabel),
    ("dom_fp_vk", n domFpVk.toNat),
    ("dom_fp_settled", n domFpSettled.toNat),
    ("schema_fp_vp_bus", n schemaFpVpBus.toNat),
    ("fp_bank_tag", n fpBankTag.toNat),
    ("domain_params", n paramsDomain.toNat),
    ("domain_statement", n stmtDomain.toNat),
    ("domain_duplex", n Dsig.Emit.Duplex.domain.toNat),
    ("plan_uniform_rows", n planUniformRows),
    ("family_count", n CoprocessorFamily.count),
    ("keccak_statement", SemVmLabels.keccakStatement),
    ("keccak_in_place_statement", SemVmLabels.keccakInPlaceStatement),
    ("pointer_link_shared_tag", SemVmLabels.pointerLinkSharedTag),
    ("plan_min_bit_vars", n planMinBitVars), ("plan_max_bit_vars", n planMaxBitVars),
    ("plan_min_f0", n planMinF0), ("plan_max_folds", n planMaxFolds),
    ("plan_pad_bits_bound", n planPadBitsBound), ("plan_max_log_inv_rate", n planMaxLogInvRate),
    ("plan_pad_slack", n planPadSlack), ("plan_per_column", n planPerColumn),
    ("plan_deg", n planDeg), ("plan_need_base", n planNeedBase),
    ("plan_need_per_f0", n planNeedPerF0),
    ("qrom_rbr_margin_bits", n qromRbrMarginBits),
    ("budget_everyday_bits", n budgetEverydayBits), ("budget_standard_bits", n budgetStandardBits),
    ("budget_qrom148_bits", n budgetQrom148Bits),
    ("profile_standard128", n profileStandard128), ("profile_qrom148", n profileQrom148),
    ("target_tag_qrom128", n targetTagQrom128), ("target_tag_qrom148", n targetTagQrom148),
    ("stmt_book_word", n stmtBookWord), ("stmt_entry_word", n stmtEntryWord),
    ("stmt_pre_word", n stmtPreWord), ("stmt_outcome_word", n stmtOutcomeWord),
    ("stmt_settled_word", n stmtSettledWord), ("stmt_header_words", n stmtHeaderWords),
    ("desc_version", n descVersion), ("desc_bit_vars", n descBitVars),
    ("desc_log_inv_rate", n descLogInvRate), ("desc_queries", n descQueries),
    ("desc_target_tag", n descTargetTag), ("desc_pow_bits", n descPowBits),
    ("desc_encoding", n descEncoding), ("desc_domain_offset", n descDomainOffset),
    ("desc_folds", n descFolds), ("desc_header_words", n descHeaderWords),
    ("entry_segment", entrySegment),
    ("entry_segment_vars", n entrySegmentVars),
    ("entry_outer_rounds", n FpBank.entryRun.outerRounds),
    ("entry_sends", n FpBank.entryRun.sends),
    ("entry_products", n FpBank.entryRun.products),
    ("entry_run_words", n FpBank.entryRun.words) ]

/-- Emit `fixed_point_semvm_verifier.sembook` and its `.ties` to `outDir`. -/
def emitFixedPointSemVmVerifierArtifacts (outDir : String) : IO Unit := do
  IO.FS.createDirAll outDir
  emitCounterStep outDir
  IO.FS.writeFile s!"{outDir}/fixed_point_semvm_verifier.ties"
    (String.join (rustTies.map fun (k, v) => s!"{k} {v}\n"))
  let fname := "fixed_point_semvm_verifier.sembook"
  IO.FS.writeBinFile s!"{outDir}/{fname}" (encodeSemBook fixedPointSemVmVerifierBook)
  IO.println s!"EMIT {fname}: regions={fixedPointSemVmVerifierBook.regions.length}"
  for rg in fixedPointSemVmVerifierBook.regions do
    IO.println s!"  region {rg.src.name}: words={rg.circuit.numWords}, andRows={rg.circuit.andRows.length}, effects={rg.effects.length}, slots={rg.nslot}, fieldRows={rg.bx.length}"

end PanZk.Zkvm.FixedPointSemVmVerifier
