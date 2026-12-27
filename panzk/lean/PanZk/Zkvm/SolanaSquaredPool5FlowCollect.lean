-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5Leg

/-!
# An owner takes its cleared order out, as a leg inside the batch's proof

An order of a flow curve that nobody but its owner can open waits in the account of notes after its batch cleared: the state has its escrow note's
commitment beside what the batch cleared at (`FlowSelfSettle.Pending`). The owner proves that two notes are what the rule makes of that escrow at
that clearing (`FlowSelfSettle.selfWordKey`). This program checks that proof and carries the collection out on the account's state. Its statement is
that of the other programs of the account (`Pool5Leg`), so the closing book takes it in the lane of proofs that say where their leg is.

1. The proof, under the descriptor that the account's terms name, is of the venue and the two assets of the account, for this ledger and this account.
2. The entry (escrow, clearing) is one of the waiting ones, and the state after has the others in their order and it no more (`PackedTable.take_sound`).
   The regions here are `push`, `finish` and the walk over the later entries.
3. The two notes enter the tree, the new root the window. Nullifiers and the reserve stay. Nothing moves in the open.
-/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowCollect

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.DirectoryIndex (Node checkCanonicalM pairM selectM)
open PanZk.Zkvm.SolanaSquared.Pool5Leg hiding entryId entryProg book abi emit frontAt postAt anchorsAt proofAt transitionM

set_option autoImplicit false

/-- The first output. `Pool5Leg` has 0, 1 and 2. -/
def opKindFlowSelfSettle : Nat := 3

def entryId : Nat := 9
def pendingSuffixId : Nat := 10
def pendingPushId : Nat := 11
def pendingFinalizeId : Nat := 12

def pendingDepth : Nat := 24
def pendingCap : Nat := 2 ^ pendingDepth

/-! ## The waiting orders -/

/-- Exact `digest50("solana-squared.flow-waiting/v1", [escrow (32 B), clear.to_bytes() (33 B)])`. -/
def pendingLeafM (escrow : DW) (tick price size kBuy kSell : Wire) : SemM Node := do
  let w0 ← orW tick (← shlW price 8)
  let w1 ← orW (← shrW price 56) (← shlW size 8)
  let w2 ← orW (← shrW size 56) (← shlW kBuy 8)
  let w3 ← orW (← shrW kBuy 56) (← shlW kSell 8)
  let w4 ← shrW kSell 56
  rawM (← framed "solana-squared.flow-waiting/v1" [(32, escrow.wires), (33, [w0, w1, w2, w3, w4])])

/-- A leaf of zeros is an entry that is not there (`PackedTable.tooth_a_zero_entry_hides_that_the_table_is_empty`). -/
def presentM (x : Node) : SemM Unit := do
  let ab ← orW x.lo.a x.lo.b
  let cd ← orW x.lo.c x.lo.d
  let ef ← orW x.e x.f
  let abcd ← orW ab cd
  let efg ← orW ef x.g
  requireW (← neZeroW (← orW abcd efg))

/-- A frontier is `pendingDepth` nodes, lowest first, four cells each. Region 11 says that the one at the second argument is the one at the first after one more leaf
(`PackedTable.push`): `rem` slots are to be compared, `idx` is the count above them, and while `active` the carry has not found its place. -/
def pendingPushProg : SemM Wire := do
  let oldFp ← arg0W .u64
  let newFp ← arg1W .u64
  let rem : Wire := ⟨2⟩
  let idx : Wire := ⟨3⟩
  let active : Wire := ⟨4⟩
  let carry := nodeAt 5
  let zero ← k 0
  let more ← neZeroW rem
  let safe ← k 20
  let oldSlot ← readNode (← muxW more oldFp safe)
  let newSlot ← readNode (← muxW more newFp safe)
  let act ← neZeroW active
  let bit ← bit0W idx
  let joins ← andW act bit
  let stays ← andW act (← ~w bit)
  let kept ← selectM stays carry oldSlot
  let want ← selectM joins ⟨⟨zero, zero, zero, zero⟩, zero, zero, zero⟩ kept
  whenW more (sameNode newSlot want)
  let next ← selectM joins (← pairM 27 oldSlot carry) carry
  let one ← k 1
  let active' ← muxW joins one zero
  let rem' ← rem -w one
  let idx' ← shrW idx 1
  let oldFp' ← addKW oldFp 4#64
  let newFp' ← addKW newFp 4#64
  let _ ← withGuard more (callW (← k pendingPushId) oldFp' newFp' ([rem', idx', active'] ++ limbs next))
  return zero

/-- Region 12: the root of the frontier at the first argument (`PackedTable.finish`), as two digests. `acc` is the node to the right of the slots above and `emp` one over nothing. -/
def pendingFinalizeProg : SemM Wire := do
  let fp ← arg0W .u64
  let rem ← arg1W .u64
  let idx : Wire := ⟨2⟩
  let acc := nodeAt 3
  let emp := nodeAt 10
  let zero ← k 0
  let more ← neZeroW rem
  let slot ← readNode (← muxW more fp (← k 20))
  let bit ← bit0W idx
  let acc' ← selectM bit (← pairM 27 slot acc) (← pairM 27 acc emp)
  let emp' ← pairM 27 emp emp
  let fp' ← addKW fp 4#64
  let rem' ← rem -w (← k 1)
  let idx' ← shrW idx 1
  let next ← withGuard more (callW (← k pendingFinalizeId) fp' rem' ([idx'] ++ limbs acc' ++ limbs emp'))
  let done ← withGuard (← ~w more) (do
    let l ← allocD acc.lo
    let r ← allocD ⟨acc.e, acc.f, acc.g, zero⟩
    consAllocW l.fromHashPtr r.fromHashPtr)
  muxW more next done.fromConsPtr

/-- Region 10 walks the entries after the taken one, `left` of them. A record is six cells: the leaf, and the two frontiers after it. The leaf goes onto both, onto the first
as leaf number `at_` and onto the second as the one before. What is returned is the two last frontiers. -/
def pendingSuffixProg : SemM Wire := do
  let rec_ ← arg0W .u64
  let left ← arg1W .u64
  let at_ : Wire := ⟨2⟩
  let preFp : Wire := ⟨3⟩
  let postFp : Wire := ⟨4⟩
  let zero ← k 0
  let more ← neZeroW left
  let leaf ← readNode (← muxW more rec_ (← k 20))
  let fps ← consReadW (← muxW more (← addKW rec_ 4#64) (← k 30)).toConsPtr
  let one ← k 1
  let depth ← k pendingDepth
  let before ← at_ -w one
  let after ← addKW at_ 1#64
  let rest ← left -w one
  let rec' ← addKW rec_ 6#64
  let cap ← k pendingCap
  let push ← k pendingPushId
  let self ← k pendingSuffixId
  let next ← withGuard more (do
    presentM leaf
    requireLtW zero at_
    requireLtW at_ cap
    let _ ← callW push preFp fps.1 ([depth, at_, one] ++ limbs leaf)
    let _ ← callW push postFp fps.2 ([depth, before, one] ++ limbs leaf)
    callW self rec' rest [after, fps.1, fps.2])
  let done ← withGuard (← ~w more) (consAllocW preFp postFp)
  muxW more next done.fromConsPtr

def finalizeFrontierM (fp count : Wire) : SemM Node := do
  let z ← k 0
  let none_ : Node := ⟨⟨z, z, z, z⟩, z, z, z⟩
  let ptr ← callW (← k pendingFinalizeId) fp (← k pendingDepth) ([count] ++ limbs none_ ++ limbs none_)
  let (l, r) ← consReadW ptr.toConsPtr
  let lo ← readD l
  let hi ← readD r
  return ⟨lo, hi.a, hi.b, hi.c⟩

/-! ## The entry -/

def frontAt : Nat := 38
def postAt : Nat := frontAt + 6 * frontierRows
def anchorsAt : Nat := postAt + 6 * frontierRows

/-- Check the account's terms, the transaction, both states and the proof, and carry the collection out. -/
def transitionM (tx account inst post : DW) : SemM Unit := do
  let zero ← k 0
  let one ← k 1
  let z : DW := ⟨zero, zero, zero, zero⟩
  let (childBase, asset) ← consReadW (← k 7).toConsPtr
  let salt ← readD (← k 8)
  let vk ← readD (← k 10)
  let venue ← readD (← k 12)
  let selfSettleDesc ← readD (← k 14)
  let smallDesc ← readD (← k 32)
  let wideDesc ← readD (← k 34)
  let (room, _) ← consReadW (← k 36).toConsPtr
  let (next, n) ← consReadW (← k 16).toConsPtr
  let (depth, nfNext) ← consReadW (← k 17).toConsPtr
  let (idx, suffixLen) ← consReadW (← k 18).toConsPtr
  let (reserve0, reserve1) ← consReadW (← k 19).toConsPtr
  let nfRoot ← readNode (← k 20)
  let prePending ← readNode (← k 24)
  let (preFp0, preFp1) ← consReadW (← k 30).toConsPtr
  let (suffixPtr, _) ← consReadW (← k 31).toConsPtr
  requireLtW zero asset
  neZeroD selfSettleDesc z
  let terms ← chainM z [⟨asset, room, asset, room⟩, vk, venue, smallDesc, wideDesc, selfSettleDesc]
  sameD terms (dwAt 6)
  -- 2. Verify transaction opening: `Opening { exits: [], keys: [account] }`
  let expectedTx ← chainM z [← hashD salt z, account]
  sameD expectedTx tx
  -- 3. Verify bounds & open pre-state `View` (`present = 1` required)
  requireLeW (← k startDepth) depth
  requireLeW depth (← k maxDepth)
  requireLtW zero nfNext
  requireLeW n (← k 256)
  requireLeW room (← k pool5Cap)
  requireLeW (← addKW next 2#64) room
  requireLeW next (← k (pool5Cap - 2))
  requireLtW idx (← k pendingCap)
  requireLtW suffixLen (← k pendingCap)
  let postLen ← idx +w suffixLen
  let preLen ← addKW postLen 1#64
  requireLtW preLen (← k pendingCap)
  let t : Tree := ⟨depth, nfRoot, nfNext⟩
  let (leftArr, preTree) ← frontierM (← k frontAt) next z
  let base ← k anchorsAt
  sameD (← viewM preTree t base n reserve0 reserve1 one prePending) (dwAt 2)
  -- 4. Compute exact `scope(inst, account)` and `flow_self_settle_binding(scope)`
  let scope ← hash32FramedM "solana-squared.shielded-scope/v1" [(32, inst.wires), (32, account.wires)]
  let binding ← hash32FramedM "solana-squared.flow-self-settle/v1" [(32, scope.wires)]
  -- 5. Invoke `TransparentMachine` region `0` on `childBase` (`flow_self_settle/verifier.desc`)
  requireLtW zero childBase
  let out ← childM childBase
  sameD selfSettleDesc (← fourM (fun i => wordM out (0 + i)) 0)
  -- Bind all 29 public words of `FlowSelfSettle.selfPublics` + 4 context words (`binding`)
  sameD venue (← fourM (fun i => wordM out (nameWords + i)) 0)
  sameD z (← fourM (fun i => wordM out (nameWords + i)) 4)
  sameD ⟨asset, zero, zero, zero⟩ (← fourM (fun i => wordM out (nameWords + i)) 8)
  let tick ← wordM out (nameWords + 12)
  let price ← wordM out (nameWords + 13)
  let size ← wordM out (nameWords + 14)
  let kBuy ← wordM out (nameWords + 15)
  let kSell ← wordM out (nameWords + 16)
  requireLtW tick (← k 128)
  requireLtW zero price
  requireLtW zero size
  requireLeW kBuy (← k 256)
  requireLeW kSell (← k 256)
  let escrowCm ← fourM (fun i => wordM out (nameWords + i)) 17
  let moneyCm ← fourM (fun i => wordM out (nameWords + i)) 21
  let goodsCm ← fourM (fun i => wordM out (nameWords + i)) 25
  neZeroD escrowCm z
  neZeroD moneyCm z
  neZeroD goodsCm z
  sameD binding (← fourM (fun i => wordM out (nameWords + i)) 29)
  -- 6. Exact packed `Pending.take` on depth-24 `flow-pending/v2` tree
  let leafOld ← pendingLeafM escrowCm tick price size kBuy kSell
  presentM leafOld
  let _ ← callW (← k pendingPushId) preFp0 preFp1 ([← k pendingDepth, idx, one] ++ limbs leafOld)
  let idxAfter ← addKW idx 1#64
  let finalPtr ← callW (← k pendingSuffixId) suffixPtr suffixLen [idxAfter, preFp1, preFp0]
  let (finalPreFp, finalPostFp) ← consReadW finalPtr.toConsPtr
  let finalizedPre ← finalizeFrontierM finalPreFp preLen
  sameNode finalizedPre prePending
  let postPending ← finalizeFrontierM finalPostFp postLen
  let presentPost ← muxW (← neZeroW postLen) one zero
  -- 7. Push `[moneyCm, goodsCm]` into dynamic-depth quad frontier & append new anchor
  let (next1, left1) ← frontierPushM next leftArr moneyCm z
  let (next2, left2) ← frontierPushM next1 left1 goodsCm z
  let (claimed, postTree) ← frontierM (← k postAt) next2 z
  sameGridM (left2.toList.zip claimed.toList)
  let newRoot ← frontierRootM next2 left2 z
  sameD newRoot (← readD (← base +w (← shlW n 1)))
  let full ← eqW n (← k 256)
  let newBase ← muxW full (← addKW base 2#64) base
  let count ← muxW full n (← addKW n 1#64)
  -- 8. Commit post-state `View` (preserving `t` and `reserve`)
  let postState ← viewM postTree t newBase count reserve0 reserve1 presentPost postPending
  sameD postState post

/-- Region 9 entry (`StateAbi ⟨4, 17⟩`, `boundKey` head `23`): publishes zero net public movement
`(d0 = 0, d1 = 0)` and binds `(opKind = 3, tx, nonce, slot, account, inst)`. -/
def entryProg : SemM Wire := do
  let zero ← k 0
  let tx ← readD (← k 0)
  let account ← readD (← k 2)
  let inst ← readD (← k 4)
  let (nonce, slot) ← consReadW (← k 6).toConsPtr
  let post ← readD (← k 28)
  transitionM tx account inst post
  let rootPtr ← allocD post
  let tail ← publishM zero ([← k opKindFlowSelfSettle, zero, zero] ++ tx.wires ++ [nonce, slot] ++ account.wires ++ inst.wires)
  let ret ← consAllocW rootPtr.fromHashPtr tail
  return ret.fromConsPtr

/-- Complete 13-region `Pool5FlowCollect` (`FlowSelfSettle`) lane-18 `SemBook`. -/
def book : SemBook where
  name := "pool5_flow_collect_leg"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := TransparentMachine.machineBook.srcs ++
    [ SemM.regionC entryId "flow_collect_entry" 1 8 entryProg,
      SemM.regionC pendingSuffixId "flow_collect_suffix" 1 3 pendingSuffixProg,
      SemM.regionC pendingPushId "flow_collect_push" 1 10 pendingPushProg,
      SemM.regionC pendingFinalizeId "flow_collect_finalize" 1 15 pendingFinalizeProg ]

def abi : StateAbi := ⟨4, 17⟩

/-- Emit `pool5_flow_collect_leg.semstate` after checking all region costs, IDs, and port widths. -/
def emit (dest : String) : IO Unit := do
  unless checkBookCosts book && checkUniqueRegionIds book && (chainedRegions book).isEmpty &&
      book.srcs.any (fun src => src.regionId == entryId) &&
      book.regions.all (fun r => decide (SemVmLinks.RegionWF book r)) do
    throw (IO.userError "invalid pool5_flow_collect_leg state book")
  IO.FS.writeBinFile dest (encodeStateBook book abi)

#assert_std_axioms pendingLeafM pendingPushProg pendingFinalizeProg pendingSuffixProg transitionM entryProg book

end PanZk.Zkvm.SolanaSquared.Pool5FlowCollect
