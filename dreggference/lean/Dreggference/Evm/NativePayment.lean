-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.DreggFiVault
import Dreggference.Evm.CompileSound
import Dreggference.Evm.ChainGuard
import Dsig.Tactics.StdAxioms

/-!
DirectP3Lab on local Osaka and a separate direct S03 route for Sepolia.
The wallet proves the vault statement directly.
One static link per deployed vault, AIR, opening decision and payment key.
The AIR reading carries no payment authority. Only the current vault call can
use a completed verification. An RFQ authorization is consumable only as a
pair with its exact counter-leg and deadline. Neither side locks a note.
-/
namespace Dreggference.Evm.NativePayment
set_option autoImplicit false
open Dreggference.Evm EvmDsl

structure Links where
  pool : Nat
  air : Nat
  pcs : Nat
  vk : Nat

private def c := pushNat
private def m (i : Nat) := eMload (c i)
private def put (i : Nat) := mstore (c i)
private def cd (i : Nat) := eCalldataLoad (c i)
private def need (p : EvmStmt) := require p "InvalidPayment()"
private def check (i x : Nat) := need (eEq (cd i) (c x))
private def size (n : Nat) := need (eEq eCalldataSize (c n))
private def tag := 0x52465131
private def data := 0x1200
private def leftId := 0x200
private def rightId := 0x220
private def memo := 0x240
private def scope := 0x260
private def result := 0x280
private def held := 0x2a0
private def target := 0x2c0
private def len := 0x2e0
private def start := 0x300
private def command (sig : String) := put data (pushWord (abiSelectorLeftWord sig))

-- Require canonical offsets and total ABI length. The bound precedes all
-- additions on variable lengths. The supplied payload never includes padding.
private def tailAt (off floor : Nat) := seqList [
  put len (cd (off-32)), need (eLe (m len) (c 0x20000)), need (eGe (m len) (c floor)),
  need (eEq eCalldataSize (eAdd (c off) (eAnd (eAdd (m len) (c 31)) (eNot (c 31)))))]
private def viewWord (l : Links) (sig : String) (n dst : Nat) := seqList [
  command sig, need (eStaticCall eGas (c l.pool) (c data) (c n) (c dst) (c 32)),
  need (eEq eReturndataSize (c 32))]
private def getScope (l : Links) := viewWord l "poolScope()" 4 scope
private def subject (off id : Nat) := seqList [
  check (off-32) 352, need (eEq (cd off) (m scope)),
  need (eIsZero (eShr (cd (off+256)) (c 128))),
  need (eIsZero (eShr (cd (off+288)) (c 160))),
  put id (eSpendStatementsRoot (m scope) (off+32))]
private def solo (l : Links) (off : Nat) := seqList [
  getScope l, subject off leftId,
  need (eNe (eShr (cd (off+320)) (c 224)) (c tag))]

-- The reduction writes root || point || value over its own input buffer.
private def reduce (l : Links) (s p : EvmStmt) (batch : Bool := false) (salted : Bool := false) := seqList [
  need (eEq (eShr (eCalldataLoad p) (c 192)) (c (if salted then 0x4457575033533033 else 0x44575750334e3031))),
  calldataCopy (c data) s (c 352),
  calldataCopy (c (data+352)) (eAdd p (c 8)) (c 2840),
  if batch then calldataCopy (c (data+3192)) (eAdd p (c 2848)) (c 192) else .skip,
  need (eStaticCall eGas (c l.air) (c data) (c (if batch then 3384 else 3192)) (c data) (c 608)),
  need (eEq eReturndataSize (c 608))]
private def opening (l : Links) (p n : EvmStmt) (salted : Bool := false)
    (statement : EvmStmt := c 132) := seqList [
  calldataCopy (c (data+608)) p n,
  if salted then calldataCopy (eAdd (c (data+608)) n) statement (c 352) else .skip,
  need (eStaticCall eGas (c l.pcs) (c data) (eAdd (c (if salted then 960 else 608)) n) (c result) (c 32)),
  need (eEq eReturndataSize (c 32)), need (eEq (m result) (c 1))]
private def verify (l : Links) (s : EvmStmt) (p : Nat) (salted : Bool := false) := seqList [
  reduce l s (c p) false salted,
  opening l (c (p+2848)) (eSub (m len) (c 2848)) salted s]

-- The fixed vault is the only callee during the transient authorization.
private def omitEmpty (base : Nat) :=
  seqList ([0,32,64].map fun i => put (base+i) (c 0))
private def pay (l : Links) (off id : Nat) (cash : Bool := false) := seqList [
  put data (c (0x5db45e00 <<< 224)), calldataCopy (c (data+4)) (c (off+32)) (c 320),
  if cash then omitEmpty (data+100) else .skip,
  put (data+324) (c 352), put (data+356) (c 0),
  tstore (c 0) (m id), tstore (c 1) (c 1),
  need (eCall eGas (c l.pool) (c 0) (c data) (c 388) (c 0) (c 0)),
  tstore (c 0) (c 0), tstore (c 1) (c 0)]
private def callback (l : Links) := seqList [
  size 132, check 68 96, check 100 0,
  returnWords [eAnd (eAnd (eEq eCaller (c l.pool)) (eEq (cd 4) (c l.vk)))
    (eAnd (eTload (c 1)) (eEq (cd 36) (eTload (c 0))))]]

private def pendingKey := seqList [
  put (data-32) (m leftId), eKeccakMem (c (data-32)) (c 640)]
private def prepare (l : Links) := seqList [
  check 4 64, check 36 448, check 452 2848, size (484+2848),
  solo l 100, reduce l (c 100) (c 484),
  sstoreMap pendingKey 0 (c 1),
  put (data-64) (c 32), put (data-32) (c 608),
  pushWord (abiEventTopic "Reading(bytes)"), c 672, c (data-64), .prim (.coreOp 0xa1), stopOk]
private def finish (l : Links) := seqList [
  check 4 96, check 36 480, check 68 1120, check 484 608, tailAt 1156 3256,
  solo l 132, calldataCopy (c data) (c 516) (c 608),
  put held (eMapSlot pendingKey 0),
  need (eSload (m held)), sstore (m held) (c 0),
  opening l (c 1156) (m len), pay l 132 leftId, stopOk]
private def spend (l : Links) := seqList [
  check 4 64, check 36 448, tailAt 484 (2848+3256),
  solo l 100, verify l (c 100) 484, pay l 100 leftId, stopOk]

private def privateLeg (s id : Nat) := seqList [
  subject s id, need (cd (s+128)), check (s+224) 0, check (s+256) 0, check (s+288) 0]
private def pair (l : Links) (s : Nat) (expired : Bool := false) :=
  let r := s+384
  let capsule := fun (off dst : Nat) => seqList [
    calldataCopy (c data) (c off) (c 320), put dst (eKeccakMem (c data) (c 320))]
  let hash := eKeccakPacked [
    .ascii "DRGPOOL5/EVM/RFQ/v1", .b32 (cd 4),
    .b32 (m 0x340), .b32 (cd (s+128)), .b32 (m 0x360), .b32 (cd (r+128))]
  seqList [
    need (cd 4), need (eIsZero (eShr (cd 4) (c 64))),
    need (if expired then eGt eTimestamp (cd 4) else eLe eTimestamp (cd 4)),
    getScope l, privateLeg s leftId, privateLeg r rightId,
    need (eNe (m leftId) (m rightId)), capsule s 0x340, capsule r 0x360,
    put memo (eOr (c (tag <<< 224)) (eShr hash (c 32))),
    need (eEq (cd (s+320)) (m memo)), need (eEq (cd (r+320)) (m memo))]
private def ready (id : Nat) := eSloadMap (m id) 1
private def clear := seqList [sstoreMap (m leftId) 1 (c 0), sstoreMap (m rightId) 1 (c 0)]
private def fresh (l : Links) (s : Nat) (offsets : List Nat := [64,96,448,480]) :=
  seqList (offsets.map fun off => seqList [
    command "nullifiers(bytes32)", put (data+4) (cd (s+off)),
    need (eStaticCall eGas (c l.pool) (c data) (c 36) (c result) (c 32)),
    need (eEq eReturndataSize (c 32)),
    need (eIsZero (m result))])
private def publishRoot (l : Links) := seqList [
  command "commitRoot()",
  need (eCall eGas (c l.pool) (c 0) (c data) (c 4) (c result) (c 32)),
  need (eEq eReturndataSize (c 32))]
private def applyBoth (l : Links) (s : Nat) := seqList [
  clear, pay l s leftId, pay l (s+384) rightId, publishRoot l,
  emitEvent "Matched(bytes32,bytes32,bytes32,bytes32)" [m leftId,m rightId,m memo] [m result], stopOk]
private def stage (l : Links) (salted : Bool := false) := seqList [
  need (eLe (cd 36) (c 1)), check 68 160, check 100 544, check 132 928,
  tailAt 964 (2848+3256), pair l 196,
  put target (m leftId), put start (c 196),
  whenDo (cd 36) (seqList [put target (m rightId), put start (c 580)]),
  need (eIsZero (ready target)), fresh l 196, verify l (m start) 964 salted,
  sstoreMap (m target) 1 (c 1),
  emitEvent "Ready(bytes32,bytes32)" [m target,m memo] [], stopOk]
private def last (l : Links) (salted : Bool := false) := seqList [
  check 36 128, check 68 512, check 100 896, tailAt 932 (2848+3256), pair l 164,
  put held (ready leftId), need (eNe (m held) (ready rightId)),
  put start (eAdd (c 164) (eMul (m held) (c 384))),
  fresh l 164, verify l (m start) 932 salted, applyBoth l 164]
private def settle (l : Links) (expired : Bool) := seqList [
  size 868, check 36 96, check 68 480, pair l 132 expired,
  if expired then seqList [clear, stopOk]
  else seqList [need (eAnd (ready leftId) (ready rightId)), applyBoth l 132]]

-- The original spend method remains independent. The optional method
-- inserts 192 bytes after the prefix, keeping the original PCS tail.
private def viaBook (l : Links) := seqList [
  check 4 64,check 36 448,tailAt 484 (2848+192+3256),solo l 100,
  -- A direct or competing spend never reserves other rows. Check
  -- freshness early, then let the vault enforce it again at payment.
  fresh l 100 [64,96],
  reduce l (c 100) (c 484) true,
  opening l (c (484+2848+192)) (eSub (m len) (c (2848+192))),
  pay l 100 leftId,stopOk]

-- Delivery bytes and vault effects share one atomic transaction.
private def delivered (l : Links) (batch salted : Bool) (publish : Bool := false) :=
 let extra := if batch then 192 else 0
 seqList [
  check 4 96,check 36 480,check 68 6912,check 484 6386,
  tailAt 6948 (2848+extra+3256),solo l 132,
  calldataCopy (c data) (c 516) (c 6386),
  need (eEq (eKeccakMem (c data) (c 6386)) (cd 452)),
  need (eEq (eShr (cd 516) (c 192)) (c 0x445247554d454d31)),
  fresh l 132 [64,96],
  reduce l (c 132) (c 6948) batch salted,
  opening l (c (6948+2848+extra)) (eSub (m len) (c (2848+extra))) salted,
  pay l 132 leftId,
  -- pay clears the transient authorization before publication. Failure
  -- of either vault call reverts the whole send, including all logs.
  if publish then publishRoot l else .skip,
  put data (c 32),put (data+32) (c (352+6386)),
  calldataCopy (c (data+64)) (c 132) (c 352),
  calldataCopy (c (data+64+352)) (c 516) (c 6386),
  put (data+64+352+6386) (c 0),
  cd 452,m leftId,pushWord (abiEventTopic "Delivery(bytes32,bytes32,bytes)"),
  c 6816,c data,.prim (.coreOp 0xa3),stopOk]

-- Full withdrawal. Verify the original circuit statement, then
-- translate only three canonical zero-value notes into absent vault slots.
-- The callback and the compact event bind the same resulting vault digest.
private def checkEmpty (s : Nat) := seqList [
  need (cd (s+256)), need (cd (s+288)),
  need (eEq (cd (s+320)) (eKeccakMem (c 0) (c 0))),
  put held (eNoteCommitment (cd (s+224)) (c 0) (c 0) (c 0) (c 0)),
  seqList ([128,160,192].map fun i => need (eEq (cd (s+i)) (m held)))]

private def emitCash (l : Links) (s : Nat) := seqList [
  put leftId (eKeccakPacked [
    .ascii "DRGPOOL5/EVM/SPEND/v1", .b32 (m scope), .b32 (cd (s+32)),
    .b32 (cd (s+64)), .b32 (cd (s+96)), .b32 (c 0), .b32 (c 0), .b32 (c 0),
    .b32 (cd (s+224)), .u128 (cd (s+256)), .addr (cd (s+288)), .b32 (cd (s+320))]),
  pay l s leftId true,
  put data (c 32), put (data+32) (c 352),
  calldataCopy (c (data+64)) (c s) (c 352), omitEmpty (data+64+128),
  cd (s+320),m leftId,pushWord (abiEventTopic "Delivery(bytes32,bytes32,bytes)"),
  c 416,c data,.prim (.coreOp 0xa3),stopOk]

private def cashOut (l : Links) (batch : Bool) :=
 let extra := if batch then 192 else 0
 seqList [
  check 4 96, check 36 480, check 68 512, check 484 0,
  tailAt 548 (2848+extra+3256), solo l 132, checkEmpty 132,
  fresh l 132 [64,96],
  reduce l (c 132) (c 548) batch true,
  opening l (c (548+2848+extra)) (eSub (m len) (c (2848+extra))) true,
  emitCash l 132]

-- Local ExitP. AIR and PCS each bind the full S03 statement in a
-- separate domain. Authorize through the same vault callback only once
-- both checks finish. The specialized relation covers native ETH only.
private def privateExit (l : Links) (air pcs : Nat) := seqList [
  check 4 64, check 36 448, tailAt 484 2600,
  solo l 100, check 324 0, checkEmpty 100, fresh l 100 [64,96],
  calldataCopy (c data) (c 100) (c 352),
  calldataCopy (c (data+352)) (c 484) (c 2600),
  need (eStaticCall eGas (c air) (c data) (c 2952) (c data) (c 560)),
  need (eEq eReturndataSize (c 560)),
  put target (eSub (m len) (c 2600)),
  calldataCopy (c (data+560)) (c 3084) (m target),
  calldataCopy (eAdd (c (data+560)) (m target)) (c 100) (c 352),
  need (eStaticCall eGas (c pcs) (c data) (eAdd (c 912) (m target)) (c result) (c 32)),
  need (eEq eReturndataSize (c 32)), need (eEq (m result) (c 1)),
  emitCash l 100]

private def deliveryRoute (l : Links) (batch salted : Bool) (publish : Bool := false) :=
  if salted then ifThenElse (eIsZero (cd 484)) (cashOut l batch) (delivered l batch true publish)
  else delivered l batch false

-- Atomic S03 with the ExitP selector on chain `chain`. General S03 remains
-- available independently of the new proof profile, with the same consumption map.
def atomicWithExit (chain : Nat) (l : Links) (air pcs : Nat) : EvmProg := {
  fns := #[]
  main := seqList [
    need (eEq eChainId (c chain)), need (eIsZero eCallvalue),
    selectorDispatch [
      ("verifyReceipt(bytes32,bytes32,bytes)", callback l),
      ("spendDelivered(bytes,bytes,bytes)", deliveryRoute l false true true),
      ("exitPrivate(bytes,bytes)", privateExit l air pcs)]
      (revertErr "InvalidPayment()")] }

theorem atomicWithExit_refines (chain : Nat) (l : Links) (air pcs : Nat) (code : ByteArray)
    (hc : (atomicWithExit chain l air pcs).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (frame : Jaune.Frame.State)
    (hEmpty : frame.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0,ctx,frame⟩) ((atomicWithExit chain l air pcs).eval ctx frame) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode frame hEmpty

#assert_std_axioms atomicWithExit_refines

-- RFQ1 packets use the selected leg for both AIR and salted PCS. On this
-- isolated pool the only independent spend is a full cash-out.
def saltedQuote (chain : Nat) (l : Links) : EvmProg := {
  fns := #[]
  main := seqList [
    need (eEq eChainId (c chain)), need (eIsZero eCallvalue),
    selectorDispatch [
      ("verifyReceipt(bytes32,bytes32,bytes)", callback l),
      ("spendDelivered(bytes,bytes,bytes)", cashOut l false),
      ("legReady(bytes32)", seqList [size 36, returnWords [eSloadMap (cd 4) 1]]),
      ("stageQuoteLeg(uint256,bool,bytes,bytes,bytes)", stage l true),
      ("settleLast(uint256,bytes,bytes,bytes)", last l true),
      ("settlePair(uint256,bytes,bytes)", settle l false),
      ("clearExpired(uint256,bytes,bytes)", settle l true)]
      (revertErr "InvalidPayment()")] }

theorem saltedQuote_refines (chain : Nat) (l : Links) (code : ByteArray)
    (hc : (saltedQuote chain l).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((saltedQuote chain l).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty

#assert_std_axioms saltedQuote_refines

private def configuredFor (chain : Nat) (l : Links) (batch delivery salted : Bool) (publish : Bool := false) : EvmProg := {
  fns := #[]
  main := seqList [
    need (eEq eChainId (c chain)), need (eIsZero eCallvalue),
    selectorDispatch ([
      ("verifyReceipt(bytes32,bytes32,bytes)", callback l)] ++
      if delivery then
        [("spendDelivered(bytes,bytes,bytes)",
          deliveryRoute l false salted publish)] ++
        (if batch then [("spendDeliveredViaBook(bytes,bytes,bytes)",deliveryRoute l true salted)] else [])
      else [
      ("spend(bytes,bytes)", spend l),
      ("prepare(bytes,bytes)", prepare l),
      ("finish(bytes,bytes,bytes)", finish l),
      ("legReady(bytes32)", seqList [size 36, returnWords [eSloadMap (cd 4) 1]]),
      ("stageQuoteLeg(uint256,bool,bytes,bytes,bytes)", stage l),
      ("settleLast(uint256,bytes,bytes,bytes)", last l),
      ("settlePair(uint256,bytes,bytes)", settle l false),
      ("clearExpired(uint256,bytes,bytes)", settle l true)] ++
      (if batch then [("spendViaBook(bytes,bytes)", viaBook l)] else []))
      (revertErr "InvalidPayment()")] }

def configured (chain : Nat) (l : Links) (batch delivery : Bool) := configuredFor chain l batch delivery false

-- Both direct and shared S03 spends bind the same delivery statement to the PCS.
def saltedDelivery (chain : Nat) (l : Links) (batch : Bool := false) := configuredFor chain l batch true true

-- Standalone payments that publish every delivery. Keep the original
-- compact cash-out path and give no submitter a deferred selector here.
def atomicDelivery (chain : Nat) (l : Links) := configuredFor chain l false true true true

-- The single-proof, salted, delivered profile with deferred root publication.
-- The published Sepolia router is `deferredDelivery 11155111`.
def deferredDelivery (chain : Nat) (l : Links) := configuredFor chain l false true true

/-- Standalone ETH payments. Reuse the vault's original handler bodies and
    internal call indices, but omit ERC20, escrow, refund and flash routes.
    In particular the payment proof is the only writer of nullifiers. -/
def paymentVault : EvmProg := {
  fns := #[vFnInsertLeaf, { name := "unusedPull", body := .skip },
           vFnTransferAssetOut, vFnVerifyProofCall,
           { name := "unusedIntent", body := .skip }, vFnCommitRoot,
           { name := "depositEth", body := vaultDepositEth }]
  main := selectorDispatch ([
    ("initialize(bytes32,address,address,bytes32,bytes32,uint64)", vaultInitialize),
    ("depositEth(bytes32,bytes32,bytes24)", .callFn 6),
    (ethAndCommit, .callFn 6),
    ("commitRoot()", vaultCommitRoot),
    ("spendPrivate((bytes32,bytes32,bytes32,bytes32[3],bytes32,uint128,address,bytes32),bytes)",
      seqList [vRequireInitialized, need (eEq eCaller (eSload (c vSlotProofVerifier))),
               check 196 0, vaultSpendPrivate])
    ] ++ vaultViewRoutes.filter (fun route => [
      "MAX_LEAVES()", "poolId()", "poolScope()", "proofVerifier()", "spineBridge()",
      "spendVkDigest()", "coreceiptFillVkDigest()", "finalityGracePeriod()",
      "nextLeafIndex()", "currentRoot()", "committedLeafCount()", "zeroHashes(uint256)",
      "knownRoots(bytes32)", "rootTimestamp(bytes32)", "nullifiers(bytes32)",
      "vaultLiability(bytes32)"].contains route.1)) (revertErr "InvalidConfig()")
}

theorem paymentVault_refines (code : ByteArray) (hc : paymentVault.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (frame : Jaune.Frame.State)
    (hEmpty : frame.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0,ctx,frame⟩) (paymentVault.eval ctx frame) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode frame hEmpty
#assert_std_axioms paymentVault_refines

def linked (chain : Nat) (l : Links) (batch : Bool) := configured chain l batch false

def prog (chain : Nat) (l : Links) := linked chain l false

theorem prog_refines (chain : Nat) (l : Links) (code : ByteArray)
    (hc : (prog chain l).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((prog chain l).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty

#assert_std_axioms prog_refines

theorem linked_refines (chain : Nat) (l : Links) (b : Bool) (code : ByteArray)
    (hc : (linked chain l b).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0,ctx,s⟩) ((linked chain l b).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty
#assert_std_axioms linked_refines

theorem configured_refines (chain : Nat) (l : Links) (b d : Bool) (code : ByteArray)
    (hc : (configured chain l b d).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0,ctx,s⟩) ((configured chain l b d).eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty
#assert_std_axioms configured_refines

theorem saltedDelivery_refines (chain : Nat) (l : Links) (batch : Bool) (code : ByteArray)
    (hc : (saltedDelivery chain l batch).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (frame : Jaune.Frame.State)
    (hEmpty : frame.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0,ctx,frame⟩) ((saltedDelivery chain l batch).eval ctx frame) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode frame hEmpty
#assert_std_axioms saltedDelivery_refines

theorem atomicDelivery_refines (chain : Nat) (l : Links) (code : ByteArray)
    (hc : (atomicDelivery chain l).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (frame : Jaune.Frame.State)
    (hEmpty : frame.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0,ctx,frame⟩) ((atomicDelivery chain l).eval ctx frame) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode frame hEmpty
#assert_std_axioms atomicDelivery_refines

theorem deferredDelivery_refines (chain : Nat) (l : Links) (code : ByteArray)
    (hc : (deferredDelivery chain l).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (frame : Jaune.Frame.State)
    (hEmpty : frame.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0,ctx,frame⟩) ((deferredDelivery chain l).eval ctx frame) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode frame hEmpty
#assert_std_axioms deferredDelivery_refines

/-! ## Chain binding of the compiled routers

Every router begins with `require (CHAINID == chain)`. For the bytes the compiler emits, a call
whose `CHAINID` word differs from `ChainGuard.chainWord chain` ends in a revert or an exceptional
halt, never in a finished frame. The statement the router accepts names a pool scope, which must
equal the vault's `poolScope()`; the vault computes that scope at `initialize` from its own
`CHAINID`, address and pool id (`vaultInitialize`), and the deployment bootstrap and `pool5-plan
verify` check it. Hypotheses: `hNz` (the chain id is not zero modulo 2^256) is discharged by
`decide` at each instance; `hNe` is the case analysed. -/
open ChainGuard Tactics in
private theorem guarded_reverts (prog : EvmProg) (chain : Nat) (rest : EvmStmt)
    (hMain : prog.main = .seq (need (eEq eChainId (c chain))) rest)
    (hNz : (BitVec.ofNat 256 chain == 0#256) = false)
    (code : ByteArray) (hc : prog.compile = .ok code) (ctx : Jaune.CallContext)
    (hCode : ctx.code = code) (frame : Jaune.Frame.State) (hEmpty : frame.machine.stack = [])
    (hNe : Jaune.UInt64.toU256 ctx.block.chainId ≠ chainWord chain) :
    IsRevertOrHalt (Jaune.Frame.run ⟨0, ctx, frame⟩) :=
  hoare_to_jaune_run (P := fun _ => True) (Q := fun _ => False) hc hCode
    (fun _ _ h h2 => IsRevertOrHalt.of_obsEq h h2) (fun _ h => h.elim)
    (by
      rw [hMain]
      exact haltsWhen_seq_left rest (requireChain_halts _ ctx _ 0 chain "InvalidPayment()" hNz hNe))
    frame hEmpty trivial

open ChainGuard Tactics in
/-- The compiled ExitP router for `chain` finishes only when `CHAINID` is `chainWord chain`. -/
theorem atomicWithExit_chain (chain : Nat) (l : Links) (air pcs : Nat)
    (hNz : (BitVec.ofNat 256 chain == 0#256) = false) (code : ByteArray)
    (hc : (atomicWithExit chain l air pcs).compile = .ok code) (ctx : Jaune.CallContext)
    (hCode : ctx.code = code) (frame : Jaune.Frame.State) (hEmpty : frame.machine.stack = [])
    (hNe : Jaune.UInt64.toU256 ctx.block.chainId ≠ chainWord chain) :
    IsRevertOrHalt (Jaune.Frame.run ⟨0, ctx, frame⟩) :=
  guarded_reverts _ chain _ rfl hNz code hc ctx hCode frame hEmpty hNe
#assert_std_axioms atomicWithExit_chain

open ChainGuard Tactics in
/-- The same for every `configuredFor` router: `atomicDelivery`, `deferredDelivery`,
    `saltedDelivery`, `configured`, `linked` and `prog`. -/
theorem configuredFor_chain (chain : Nat) (l : Links) (batch delivery salted publish : Bool)
    (hNz : (BitVec.ofNat 256 chain == 0#256) = false) (code : ByteArray)
    (hc : (configuredFor chain l batch delivery salted publish).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (frame : Jaune.Frame.State)
    (hEmpty : frame.machine.stack = [])
    (hNe : Jaune.UInt64.toU256 ctx.block.chainId ≠ chainWord chain) :
    IsRevertOrHalt (Jaune.Frame.run ⟨0, ctx, frame⟩) :=
  guarded_reverts _ chain _ rfl hNz code hc ctx hCode frame hEmpty hNe
#assert_std_axioms configuredFor_chain

open ChainGuard Tactics in
theorem saltedQuote_chain (chain : Nat) (l : Links)
    (hNz : (BitVec.ofNat 256 chain == 0#256) = false) (code : ByteArray)
    (hc : (saltedQuote chain l).compile = .ok code) (ctx : Jaune.CallContext)
    (hCode : ctx.code = code) (frame : Jaune.Frame.State) (hEmpty : frame.machine.stack = [])
    (hNe : Jaune.UInt64.toU256 ctx.block.chainId ≠ chainWord chain) :
    IsRevertOrHalt (Jaune.Frame.run ⟨0, ctx, frame⟩) :=
  guarded_reverts _ chain _ rfl hNz code hc ctx hCode frame hEmpty hNe
#assert_std_axioms saltedQuote_chain

open ChainGuard Tactics in
/-- The ExitP routers the planner deploys: on Sepolia and on a local chain each finishes only
    on its own chain id. -/
theorem atomicWithExit_sepolia (l : Links) (air pcs : Nat) (code : ByteArray)
    (hc : (atomicWithExit 11155111 l air pcs).compile = .ok code) (ctx : Jaune.CallContext)
    (hCode : ctx.code = code) (frame : Jaune.Frame.State) (hEmpty : frame.machine.stack = [])
    (hNe : ctx.block.chainId ≠ 11155111) :
    IsRevertOrHalt (Jaune.Frame.run ⟨0, ctx, frame⟩) :=
  atomicWithExit_chain _ l air pcs (by decide) code hc ctx hCode frame hEmpty
    (by rw [chainWord_11155111]; exact fun h => hNe (toU256_inj h))
#assert_std_axioms atomicWithExit_sepolia

open ChainGuard Tactics in
theorem atomicWithExit_local (l : Links) (air pcs : Nat) (code : ByteArray)
    (hc : (atomicWithExit 31337 l air pcs).compile = .ok code) (ctx : Jaune.CallContext)
    (hCode : ctx.code = code) (frame : Jaune.Frame.State) (hEmpty : frame.machine.stack = [])
    (hNe : ctx.block.chainId ≠ 31337) :
    IsRevertOrHalt (Jaune.Frame.run ⟨0, ctx, frame⟩) :=
  atomicWithExit_chain _ l air pcs (by decide) code hc ctx hCode frame hEmpty
    (by rw [chainWord_31337]; exact fun h => hNe (toU256_inj h))
#assert_std_axioms atomicWithExit_local
end Dreggference.Evm.NativePayment
