-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5Leg
import PanZk.Zkvm.SolanaSquaredBook.SignedRights

/-!
# The MASP spend leg

The bound entry checks the zero asset sentinel and the MASP terms, executes
a Pool5Spend child, and publishes the 17 words of a lane 18 claim.
Renew has no public movement. Exit and SolPay debit the native port.
RightPay binds the public asset to the right's home and kind, checks the
account's debit digest and hashes the ordered transaction names through
the final rights account. Its two public ports are zero.

The signed rights book checks the cells separately. Matching the two
transactions is a hypothesis of the joint accounting theorem in
`SolanaSquaredMaspLegConservation`. This entry alone cannot establish that
a corresponding lane 19 claim was settled.
-/

namespace PanZk.Zkvm.SolanaSquared.MaspLeg

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.DirectoryIndex (Node checkCanonicalM pairM selectM)

set_option autoImplicit false

abbrev Wire := W .u64

def tagMaspLeg : Word := 0x5353514d41535031#64  -- "SSQMASP1"
def entryId : Nat := 9
def pathId : Nat := 10
def txChainId : Nat := 11
def startDepth : Nat := 16
def maxDepth : Nat := 40
def initialDepth : Nat := 12
def pool5Depth : Nat := 20
def frontierRows : Nat := pool5Depth + 1
def pool5Cap : Nat := 4 ^ pool5Depth
def amountLimit : Nat := 2 ^ 62
/-- The reserved wide-descriptor word of Rust `MaspTerms::small`, little endian. -/
def d12Marker : Word := 0x594c4e4f5f323144#64
def d12Only : Dg := ⟨d12Marker, 0#64, 0#64, 0#64⟩
def maxRightsOwners : Nat := 4
def maxRightsNames : Nat := 37 -- 4 owners + 32 cells + 1 rightsHome

/-- Terms committed under `markedKey H shapes terms 0#64` (`boundHead 0#64`, trailing `rightsMark`). -/
structure MaspTerms where
  maspKey : Dg
  pool5Desc : Dg
  wideDesc : Dg

def MaspTerms.commit (H : Comp) (t : MaspTerms) : Dg :=
  chain H [⟨tagMaspLeg, 0#64, BitVec.ofNat 64 startDepth, BitVec.ofNat 64 maxDepth⟩,
    t.maspKey, t.pool5Desc, t.wideDesc]

-- Both books use the same note frontier, gap update, path and output writer.
-- Only those operations are shared. The entry, arena offsets, terms, public
-- asset and transaction rules below belong to MASP.
export Pool5Leg (
  poolNodeTagWord poolNodePadWord quadNodeDg xorL pool5Zero pool5Zeros
  k constDg eqDM' neZeroD Part literalWords
  constWordsM literalPart packOnePartM packPartsLoop packParts limbs
  take50 framedLoop framed absorbBlockM absorbLoop absorbM
  rawM hash32FramedM chunksWordLoop chunksLoop chunksM quadBlkLoop
  quadNodeM readNode sameNode ltLimbsM ltNode keyM
  emptyTable emptyM nodeAt ascendM pathProg updateM
  Tree growLookupM growM insertM treeCommitM frontierRowReadM
  frontierRowsM frontierM viewM frontierPushLoop frontierPushM frontierRootLoop
  frontierRootM sameRowM sameGridM publishM)

/-! ## Region `11`: `RightsTx` account-list chain ending at `rightsHome` -/

/-- Region `11`: verifies that `rem ≥ 1` account digests at `p` chain from `acc` to `wantTx`,
and that the final account digest equals `wantLast` (`SignedRights.rightsHome`). -/
def txChainProg : SemM Wire := do
  let p ← arg0W .u64
  let rem ← arg1W .u64
  let acc : DW := dwAt 2
  let wantLast : DW := dwAt 6
  let wantTx : DW := dwAt 10
  let zero ← k 0
  let one ← k 1
  requireLtW zero rem
  let cur ← readD p
  let acc' ← hashD acc cur
  let rem' ← rem -w one
  let more ← neZeroW rem'
  let self ← k txChainId
  let q ← addKW p 2#64
  let _ ← withGuard more (callW self q rem' (acc'.wires ++ wantLast.wires ++ wantTx.wires))
  let last ← ~w more
  let _ ← withGuard last (do
    sameD cur wantLast
    sameD acc' wantTx
    pure zero)
  pure zero

/-! ## Arena Layout & Multi-Asset `RightPay` Witness Checking -/

def frontAt : Nat := 34
def postAt : Nat := frontAt + 6 * frontierRows
def anchorsAt : Nat := postAt + 6 * frontierRows
def proofAt : Nat := anchorsAt + 2 * 257
def runCells : Nat := 10 + 8 * maxDepth
def rightsAt : Nat := proofAt + 2 * runCells          -- 1460 (even)
def rightsPairsAt : Nat := rightsAt + 6               -- 1466 (even), 4 owners * 4 cells = 16 cells
def rightsNamesAt : Nat := rightsPairsAt + 16         -- 1482 (even), up to 37 names * 2 cells

/-- Pure `rightsHome` computation matching `SignedRights.rightsHome H` (`homeOf false ⟨28,0,0,0⟩ 0 0 0`). -/
def rightsHomeM (z : DW) : SemM DW := do
  let rk ← k 28
  let tp ← k 5
  chainM z [⟨rk, z.a, z.a, z.a⟩, z, z, ⟨tp, z.a, z.a, z.a⟩]

/-- Fold the bounded `RightsTx` owner-record (`1 ≤ numOwners ≤ 4`) into `rightsSalt` and enforce
that slot `maspOwnerIdx` binds `(account, myRights)`. -/
def rightsSaltLoop (account myRights : DW) (numOwners maspOwnerIdx : Wire) (isRightPay : W .mask) :
    List Nat → DW → SemM DW
  | [], acc => pure acc
  | j :: rest, acc => do
    let ownerJ ← readD (← k (rightsPairsAt + 4 * j))
    let digestJ ← readD (← k (rightsPairsAt + 4 * j + 2))
    let jW ← k j
    let active ← ltW jW numOwners
    let step1 ← hashD acc ownerJ
    let step2 ← hashD step1 digestJ
    let acc' ← muxD active step2 acc
    let isMe ← andW isRightPay (← eqW jW maspOwnerIdx)
    whenW isMe (do
      sameD ownerJ account
      sameD digestJ myRights)
    rightsSaltLoop account myRights numOwners maspOwnerIdx isRightPay rest acc'

/-- Authenticate the account's rights record on RightPay. Other operations
use the native public asset. A private renewal exposes zero of it. -/
def rightsM (tx account : DW) (amt0 : Wire) (isRightPay : W .mask) (zero : Wire) : SemM DW := do
  let z : DW := ⟨zero, zero, zero, zero⟩
  let rightHome ← readD (← k rightsAt)
  let (rightKind, rightsNumber) ← consReadW (← k (rightsAt + 2)).toConsPtr
  let (numOwners, maspOwnerIdx) ← consReadW (← k (rightsAt + 3)).toConsPtr
  let (numNames, _) ← consReadW (← k (rightsAt + 4)).toConsPtr
  let rVk ← rightVkM rightHome rightKind zero
  let pubAssetW0 ← muxW isRightPay rVk.a zero
  let negAmt ← zero -w amt0
  let myRights ← chainM z [rightHome, ⟨rightKind, negAmt, zero, zero⟩]
  let saltHead ← hashD z ⟨← k 26, rightsNumber, zero, zero⟩
  let rightsSalt ← rightsSaltLoop account myRights numOwners maspOwnerIdx isRightPay
    (List.range maxRightsOwners) saltHead
  let rHome ← rightsHomeM z
  -- A transaction folds the salt and empty exits block into zero before its account names.
  let rightsTx0 ← chainM z [← hashD rightsSalt z]
  whenW isRightPay (do
    requireLtW zero numOwners
    requireLeW numOwners (← k maxRightsOwners)
    requireLtW maspOwnerIdx numOwners
    requireLtW zero numNames
    requireLeW numNames (← k maxRightsNames)
    let _ ← callW (← k txChainId) (← k rightsNamesAt) numNames (rightsTx0.wires ++ rHome.wires ++ tx.wires)
    pure ())
  return ⟨pubAssetW0, zero, zero, zero⟩

/-- The authenticated outputs used by both state updates. -/
structure Spent where
  nf0 : DW
  nf1 : DW
  cm0 : DW
  cm1 : DW
  cm2 : DW

def authenticateM (tx account inst recipient smallDesc wideDesc pubAsset z : DW)
    (zero amt0 fee pubOut childBase next base anchorIdx : Wire) (isRenew isExit : W .mask) : SemM Spent := do
  -- Exact `scope(inst, account)` & `binding` matching `shielded_note.rs` and `wallet.wasm`
  let scope ← hash32FramedM "solana-squared.shielded-scope/v1" [(32, inst.wires), (32, account.wires)]
  let bRenew ← hash32FramedM "solana-squared.shielded-renew/v1" [(32, scope.wires)]
  let bExit ← hash32FramedM "solana-squared.shielded-exit/v1"
    [(32, scope.wires), (32, recipient.wires), (8, [amt0]), (8, [fee])]
  let bPay ← hash32FramedM "solana-squared.shielded-pay/v1"
    [(32, scope.wires), (32, tx.wires), (8, [amt0])]
  let binding ← muxD isRenew bRenew (← muxD isExit bExit bPay)
  -- Invoke `TransparentMachine` region `0` on `childBase` (`pool5` depth 12 or `pool5_wide` depth 20)
  requireLtW zero childBase
  let out ← childM childBase
  let pool5Desc ← fourM (fun i => wordM out (0 + i)) 0
  let wide ← eqDM' wideDesc pool5Desc
  requireW (← orW wide (← eqDM' smallDesc pool5Desc))
  whenW wide (requireLeW (← k (4 ^ initialDepth)) next)
  -- Bind all 37 public words + 4 context words of `Pool5Spend`
  let anchor ← fourM (fun i => wordM out (nameWords + i)) 0
  sameD scope (← fourM (fun i => wordM out (nameWords + i)) 4)
  let nf0 ← fourM (fun i => wordM out (nameWords + i)) 8
  let nf1 ← fourM (fun i => wordM out (nameWords + i)) 12
  let cm0 ← fourM (fun i => wordM out (nameWords + i)) 16
  let cm1 ← fourM (fun i => wordM out (nameWords + i)) 20
  let cm2 ← fourM (fun i => wordM out (nameWords + i)) 24
  sameD pubAsset (← fourM (fun i => wordM out (nameWords + i)) 28)
  requireEqW pubOut (← wordM out (nameWords + 32))
  sameD binding (← fourM (fun i => wordM out (nameWords + i)) 33)
  sameD binding (← fourM (fun i => wordM out (nameWords + i)) 37)
  -- Distinct nonzero nullifiers & dynamic frontier + anchor ring + sequential GlobalNullifiers
  neZeroD nf0 z
  neZeroD nf1 z
  requireW (← ~w (← eqDM' nf0 nf1))
  sameD anchor (← readD (← base +w (← shlW anchorIdx 1)))
  return ⟨nf0, nf1, cm0, cm1, cm2⟩

def settleM (next : Wire) (leftArr : Array (Array DW)) (z : DW) (base n : Wire) (t : Tree)
    (reserve0 reserve1 present : Wire) (pending : Node) (post : DW) (spent : Spent) : SemM Unit := do
  let (next1, left1) ← frontierPushM next leftArr spent.cm0 z
  let (next2, left2) ← frontierPushM next1 left1 spent.cm1 z
  let (next3, left3) ← frontierPushM next2 left2 spent.cm2 z
  let (claimed, postTree) ← frontierM (← k postAt) next3 z
  sameGridM (left3.toList.zip claimed.toList)
  let newRoot ← frontierRootM next3 left3 z
  sameD newRoot (← readD (← base +w (← shlW n 1)))
  let full ← eqW n (← k 256)
  let newBase ← muxW full (← addKW base 2#64) base
  let count ← muxW full n (← addKW n 1#64)
  let first ← insertM t spent.nf0 proofAt
  let last ← insertM first spent.nf1 (proofAt + runCells)
  let postState ← viewM postTree last newBase count reserve0 reserve1 present pending
  sameD postState post

/-- Core transition check for all 4 MASP operations (`Renew`, `Exit`, `SolPay`, `RightPay`). -/
def transitionM (tx account inst post : DW) (opKind amt0 fee outExit pubOut : Wire)
    (isRenew isExit isSolPay isRightPay : W .mask) : SemM Unit := do
  let zero ← k 0
  let one ← k 1
  let z : DW := ⟨zero, zero, zero, zero⟩
  let (childBase, sentinel) ← consReadW (← k 9).toConsPtr
  let recipient ← readD (← k 10)
  let salt ← readD (← k 12)
  let smallDesc ← readD (← k 14)
  let wideDesc ← readD (← k 30)
  let (next, n) ← consReadW (← k 16).toConsPtr
  let (depth, nfNext) ← consReadW (← k 17).toConsPtr
  let (anchorIdx, present) ← consReadW (← k 18).toConsPtr
  let (reserve0, reserve1) ← consReadW (← k 19).toConsPtr
  let root ← readNode (← k 20)
  let pending ← readNode (← k 24)
  let maspVk ← readD (← k 28)
  -- MASP terms pin `sentinel = 0` (`MASP_ASSET`), domain-separated from legacy v5 (`asset > 0`).
  requireEqW sentinel zero
  neZeroD smallDesc z
  neZeroD wideDesc z
  -- The D12 archive cannot encode the row-12 carry or the eight-byte
  -- count of a wide frontier. The small child itself checks neither.
  let marker ← constW d12Marker
  let narrow ← eqDM' wideDesc ⟨marker, zero, zero, zero⟩
  whenW narrow (requireLeW next (← k (4 ^ initialDepth - 4)))
  let terms ← chainM z [⟨← constW tagMaspLeg, zero, ← k startDepth, ← k maxDepth⟩, maspVk, smallDesc, wideDesc]
  sameD terms (dwAt 6)
  requireLeW present one
  requireLeW n (← k 256)
  requireLtW anchorIdx n
  requireLeW next (← k (pool5Cap - 3))
  let t : Tree := ⟨depth, root, nfNext⟩
  let (leftArr, preTree) ← frontierM (← k frontAt) next z
  let base ← k anchorsAt
  sameD (← viewM preTree t base n reserve0 reserve1 present pending) (dwAt 2)
  -- Validate `opKind ∈ {0=Renew, 1=Exit, 2=SolPay, 3=RightPay}` & amounts
  requireLtW opKind (← k 4)
  let lim ← k amountLimit
  whenW isRenew (do
    requireEqW amt0 zero
    requireEqW fee zero)
  whenW isExit (do
    requireLtW amt0 lim
    requireLtW fee lim
    requireLtW zero outExit
    requireLtW outExit lim)
  whenW (← orW isSolPay isRightPay) (do
    requireLtW zero amt0
    requireLtW amt0 lim
    requireEqW fee zero)
  -- Recompute transaction digest for `Renew` and `Exit`
  let eight ← k 8
  let exitDue ← hashD recipient (← hashD z (← hashD ⟨eight, amt0, zero, zero⟩ z))
  let txDue ← muxD isExit exitDue z
  let expectedTx ← chainM z [← hashD salt txDue, account]
  whenW (← orW isRenew isExit) (sameD expectedTx tx)
  let pubAsset ← rightsM tx account amt0 isRightPay zero
  let spent ← authenticateM tx account inst recipient smallDesc wideDesc pubAsset z
    zero amt0 fee pubOut childBase next base anchorIdx isRenew isExit
  settleM next leftArr z base n t reserve0 reserve1 present pending post spent

/-- Region `9`: MASP bound entry publishing 17 outputs. `ClosingBook` lane 18 reads words 1–16, skipping the opcode.
For `Renew` and `RightPay`, `d0 = 0, d1 = 0` (value in `RightPay` moves via `RightsTx` cells checked
by `ClosingBook` lane 19 `rightsProg`); for `Exit` and `SolPay`, `d0 = -pubOut, d1 = 0`. -/
def entryProg : SemM Wire := do
  let zero ← k 0
  let one ← k 1
  let tx ← readD (← k 0)
  let account ← readD (← k 2)
  let inst ← readD (← k 4)
  let (nonce, slot) ← consReadW (← k 6).toConsPtr
  let (opKind, _) ← consReadW (← k 7).toConsPtr
  let (amt0, fee) ← consReadW (← k 8).toConsPtr
  let post ← readD (← k 32)
  let isRenew ← eqW opKind zero
  let isExit ← eqW opKind one
  let isSolPay ← eqW opKind (← k 2)
  let isRightPay ← eqW opKind (← k 3)
  let outExit ← amt0 +w fee
  let pubOut ← muxW isRenew zero (← muxW isExit outExit amt0)
  let negOut ← zero -w pubOut
  let solMoves ← orW isExit isSolPay
  let d0 ← muxW solMoves negOut zero
  let d1 := zero
  transitionM tx account inst post opKind amt0 fee outExit pubOut isRenew isExit isSolPay isRightPay
  let rootPtr ← allocD post
  let tail ← publishM zero ([opKind, d0, d1] ++ tx.wires ++ [nonce, slot] ++ account.wires ++ inst.wires)
  let ret ← consAllocW rootPtr.fromHashPtr tail
  return ret.fromConsPtr

def book : SemBook where
  name := "masp_spend_leg"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := TransparentMachine.machineBook.srcs ++
    [SemM.regionC entryId "masp_entry" 1 8 entryProg,
     SemM.regionC pathId "masp_path" 1 22 pathProg,
     SemM.regionC txChainId "masp_tx_chain" 1 12 txChainProg]

def abi : StateAbi := ⟨4, 17⟩

def emit (dest : String) : IO Unit := do
  unless checkBookCosts book && checkUniqueRegionIds book && (chainedRegions book).isEmpty &&
      book.srcs.any (fun src => src.regionId == entryId) &&
      book.regions.all (fun r => decide (SemVmLinks.RegionWF book r)) do
    throw (IO.userError "invalid masp_spend_leg state book")
  IO.FS.writeBinFile dest (encodeStateBook book abi)

#assert_std_axioms quadNodeDg pool5Zero MaspTerms.commit hash32FramedM quadNodeM
  keyM growM pathProg insertM treeCommitM frontierPushM frontierRootM
  txChainProg rightsHomeM rightsSaltLoop transitionM entryProg book

end PanZk.Zkvm.SolanaSquared.MaspLeg
