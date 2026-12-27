-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5FlowCollect
import PanZk.Pool.GlobalNullifiers

/-!
# `Pool5FlowInsert` (Keeperless `FlowCurveOrder` Escrow Insertion) Lane-18 `SemBook` (`StateAbi ⟨4, 17⟩`, `boundKey` head `23`)

Exact dual of `PanZk.Zkvm.SolanaSquared.Pool5FlowCollect`: verifies one keeperless `FlowCurveOrder`
escrow spend (`Pool5Spend` with `pub_out = 0` and `binding = flow_order_binding_of(scope, venue,
until, ciphertextDigest)`) as a bound child of `ClosingBook` lane `18`, advancing the live
`shielded_amm::View` commitment:

1. **Hiding-slab `Pool5Spend` child (`pool5/verifier.desc` or `pool5_wide/verifier.desc`)**:
   verifies all 37 public words + 4 context words through `TransparentMachine` (regions `0..8`),
   checking `anchor ∈ anchors`, `scope(inst, account)`, `pub_asset = 0`, `pub_out = 0`,
   `binding = hash32("solana-squared.flow-order/v2", [scope, venue, until, ciphertextDigest])`,
   `slot ≤ until`, distinct nonzero `nf0, nf1`, and nonzero `escrowCm = cm0, change0 = cm1,
   change1 = cm2`.
2. **Global sorted-gap nullifiers (`GlobalNullifiers`, Region 13 `flow_insert_nf_path`)**:
   inserts `nf0` and `nf1` sequentially into `(depth, nfRoot, nfNext)` with exact auto-doubling
   growth (`16 ≤ depth ≤ 40`).
3. **Note frontier & rolling anchors**:
   appends ONLY the two change notes `[change0, change1]` (`cm1, cm2`) into the dynamic-depth
   (12/20) quad note frontier (never `cm0 = escrowCm`, matching `ShieldedFlowDeferred.clear_balance`
   and `shielded_amm.rs`), and appends the new root to the 256-slot rolling `anchors` window.
4. **Exact sorted `Nodup` insertion into depth-24 `flow-pending/v2` (`View::add_pending`)**:
   - Reuses Regions `10..12` from `SolanaSquaredPool5FlowCollect` in dual orientation:
     `pre = prefix ++ suffix`, `post = prefix ++ leafNew :: suffix`, where
     `leafNew = pendingLeafM escrowCm tick price size kBuy kSell`.
   - Enforces exact `[u8; 32]` byte-lexicographic strict ordering (`prevCm < escrowCm` when
     `idx > 0` and `escrowCm < nextCm` when `suffixLen > 0`) via `ltBytes32M` (`bswap64`),
     proving canonical `BTreeMap<Hash, FlowClear>` ordering and `Nodup` (`escrowCm ∉ pre`).
5. **Bound lane-18 publication (`StateAbi ⟨4, 17⟩`)**:
   publishes `[opKind = 4, 0, 0] ++ tx ++ [nonce, slot] ++ account ++ inst`.
-/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowInsert

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.DirectoryIndex (Node checkCanonicalM pairM selectM)
open PanZk.Zkvm.SolanaSquared.Pool5FlowCollect

set_option autoImplicit false

/-! ## Constants & Terms -/

/-- `"SSQP5FI1"` domain tag for `FlowInsertTerms`. -/
def tagPool5FlowInsert : Word := 0x5353515035464931#64

/-- Operation kind published in output slot 0 (distinct from `Pool5Spend` 0..2 and `FlowCollect` 3). -/
def opKindFlowInsert : Nat := 4

def nfPathId : Nat := 13

/-- Account terms committed under `ClosingBook` lane 18 (`boundKey` head `23`). -/
structure FlowInsertTerms where
  asset : Word
  key : Dg
  venue : Dg
  pool5Desc : Dg
  wideDesc : Dg

def FlowInsertTerms.commit (H : Comp) (t : FlowInsertTerms) : Dg :=
  chain H [⟨tagPool5FlowInsert, t.asset, BitVec.ofNat 64 startDepth, BitVec.ofNat 64 maxDepth⟩,
    t.key, t.venue, t.pool5Desc, t.wideDesc]

/-! ## Exact `[u8; 32]` Byte-Lexicographic Comparison (`bswap64`) -/

/-- Pure 64-bit byte-swap turning a little-endian `u64` word into big-endian byte-lex order. -/
def bswap64 (w : Word) : Word :=
  ((w &&& 0x00000000000000ff#64) <<< 56) |||
  ((w &&& 0x000000000000ff00#64) <<< 40) |||
  ((w &&& 0x0000000000ff0000#64) <<< 24) |||
  ((w &&& 0x00000000ff000000#64) <<< 8)  |||
  ((w &&& 0x000000ff00000000#64) >>> 8)  |||
  ((w &&& 0x0000ff0000000000#64) >>> 24) |||
  ((w &&& 0x00ff000000000000#64) >>> 40) |||
  ((w &&& 0xff00000000000000#64) >>> 56)

/-- Exact `[u8; 32]` lexicographic `<` on 4-word LE-packed `Dg` (matching `BTreeMap<[u8; 32], _>`). -/
def ltBytes32 (a b : Dg) : Bool :=
  let aa := bswap64 a.a; let ba := bswap64 b.a
  let ab := bswap64 a.b; let bb := bswap64 b.b
  let ac := bswap64 a.c; let bc := bswap64 b.c
  let ad := bswap64 a.d; let bd := bswap64 b.d
  if aa != ba then aa < ba
  else if ab != bb then ab < bb
  else if ac != bc then ac < bc
  else ad < bd

def bswap64M (w : Wire) : SemM Wire := do
  let b0 ← shlW (← andW w (← constW 0x00000000000000ff#64)) 56
  let b1 ← shlW (← andW w (← constW 0x000000000000ff00#64)) 40
  let b2 ← shlW (← andW w (← constW 0x0000000000ff0000#64)) 24
  let b3 ← shlW (← andW w (← constW 0x00000000ff000000#64)) 8
  let b4 ← shrW (← andW w (← constW 0x000000ff00000000#64)) 8
  let b5 ← shrW (← andW w (← constW 0x0000ff0000000000#64)) 24
  let b6 ← shrW (← andW w (← constW 0x00ff000000000000#64)) 40
  let b7 ← shrW (← andW w (← constW 0xff00000000000000#64)) 56
  orW (← orW (← orW b0 b1) (← orW b2 b3)) (← orW (← orW b4 b5) (← orW b6 b7))

/-- `SemM` exact `[u8; 32]` lexicographic `<` matching `BTreeMap<Hash, FlowClear>`. -/
def ltBytes32M (a b : DW) : SemM (W .mask) := do
  let aa ← bswap64M a.a; let ba ← bswap64M b.a
  let ab ← bswap64M a.b; let bb ← bswap64M b.b
  let ac ← bswap64M a.c; let bc ← bswap64M b.c
  let ad ← bswap64M a.d; let bd ← bswap64M b.d
  let lt3 ← ltW ad bd
  let lt2 ← orW (← ltW ac bc) (← andW (← eqW ac bc) lt3)
  let lt1 ← orW (← ltW ab bb) (← andW (← eqW ab bb) lt2)
  orW (← ltW aa ba) (← andW (← eqW aa ba) lt1)

/-! ## Global Sorted-Gap Nullifier Tree (`DRG-GNF/v1`, Region 13) -/

private def wordOfBytes (bs : List UInt8) (off : Nat) : Word :=
  BitVec.ofNat 64 <| (List.range 8).foldl (fun acc i => acc + (bs.getD (off + i) 0).toNat * 256 ^ i) 0

def ltLimbsM : List (Wire × Wire) → W .mask → SemM (W .mask)
  | [], r => pure r
  | (x, y) :: rest, r => do
    let r' ← orW (← ltW x y) (← andW (← eqW x y) r)
    ltLimbsM rest r'

def ltNode (a b : Node) : SemM (W .mask) := do
  let r0 ← ltW a.lo.a b.lo.a
  ltLimbsM ((limbs a).tail.zip (limbs b).tail) r0

/-- `DRG-GNF/v1`, clamping byte 49 to `1 + byte % 254`. -/
def gnfKeyM (nf : DW) : SemM Node := do
  let x ← rawM [← literalPart "DRG-GNF/v1", (32, nf.wires)]
  let top ← shrW x.g 8
  let wrap ← leW (← k 254) top
  let g ← addKW x.g 256#64
  return { x with g := ← muxW wrap (← g -w (← k (254 * 256))) g }

def nfEmptyTable : Array D50 := Id.run do
  let mut bs := Dsig.Emit.turboShake256List (List.replicate 100 0) 26 50
  let mut out := #[]
  for _ in [0:maxDepth + 1] do
    out := out.push ⟨wordOfBytes bs 0, wordOfBytes bs 8, wordOfBytes bs 16,
      wordOfBytes bs 24, wordOfBytes bs 32, wordOfBytes bs 40, wordOfBytes bs 48⟩
    bs := Dsig.Emit.turboShake256List (bs ++ bs) 27 50
  return out

def nfEmptyM (i : Nat) : SemM Node := do
  let x := nfEmptyTable[i]?.getD (headD50 [])
  return ⟨← constDg ⟨x.a, x.b, x.c, x.d⟩, ← constW x.e, ← constW x.f, ← constW x.g⟩

def ascendM (idx : Wire) (s x : Node) : SemM Node := do
  let side ← bit0W idx
  pairM 27 (← selectM side s x) (← selectM side x s)

/-- Region 13 (`ncarry = 22`): paired old/new path in `GlobalNullifiers` with shared siblings. -/
def nfPathProg : SemM Wire := do
  let p ← arg0W .u64
  let remaining ← arg1W .u64
  let idx : Wire := ⟨2⟩
  let old := nodeAt 3
  let fresh := nodeAt 10
  let want := nodeAt 17
  let z ← k 0
  let more ← neZeroW remaining
  let s ← readNode (← muxW more p (← k 20))
  let a ← ascendM idx s old
  let b ← ascendM idx s fresh
  let self ← k nfPathId
  let q ← addKW p 4#64
  let d ← remaining -w (← k 1)
  let j ← shrW idx 1
  let next ← withGuard more (callW self q d ([j] ++ limbs a ++ limbs b ++ limbs want))
  let last ← ~w more
  let e ← withGuard last (do
    requireEqW idx z
    sameNode old want
    let l ← allocD fresh.lo
    let r ← allocD ⟨fresh.e, fresh.f, fresh.g, z⟩
    consAllocW l.fromHashPtr r.fromHashPtr)
  muxW more next e.fromConsPtr

def nfUpdateM (p depth idx : Wire) (old fresh want : Node) : SemM Node := do
  let ptr ← callW (← k nfPathId) p depth ([idx] ++ limbs old ++ limbs fresh ++ limbs want)
  let (l, r) ← consReadW ptr.toConsPtr
  let lo ← readD l
  let hi ← readD r
  return ⟨lo, hi.a, hi.b, hi.c⟩

def growLookupM (depth : Wire) : List Nat → Wire → Node → SemM (Wire × Node)
  | [], cap, empty => pure (cap, empty)
  | i :: rest, cap, empty => do
    let hit ← eqW depth (← k i)
    let cap' ← muxW hit (← k (2 ^ i)) cap
    let empty' ← selectM hit (← nfEmptyM i) empty
    growLookupM depth rest cap' empty'

def growM (t : Tree) : SemM Tree := do
  requireLeW (← k startDepth) t.depth
  requireLeW t.depth (← k maxDepth)
  requireLtW (← k 0) t.next
  let cap0 ← k (2 ^ startDepth)
  let empty0 ← nfEmptyM startDepth
  let (cap, empty) ← growLookupM t.depth (List.range' (startDepth + 1) (maxDepth - startDepth)) cap0 empty0
  requireLeW t.next cap
  let full ← eqW t.next cap
  whenW full (requireLtW t.depth (← k maxDepth))
  let depth ← muxW full (← addKW t.depth 1#64) t.depth
  let root ← selectM full (← pairM 27 t.root empty) t.root
  return ⟨depth, root, t.next⟩

def nfInsertM (t : Tree) (nf : DW) (base : Nat) : SemM Tree := do
  let ready ← growM t
  let x ← gnfKeyM nf
  let idx := (← consReadW (← k base).toConsPtr).1
  requireLtW idx ready.next
  let lo ← readNode (← k (base + 2))
  let hi ← readNode (← k (base + 6))
  requireW (← ltNode lo x)
  requireW (← ltNode x hi)
  let mid ← nfUpdateM (← k (base + 10)) ready.depth idx (← pairM 26 lo hi) (← pairM 26 lo x) ready.root
  let root ← nfUpdateM (← k (base + 170)) ready.depth ready.next (← nfEmptyM 0) (← pairM 26 x hi) mid
  return ⟨ready.depth, root, ← addKW ready.next 1#64⟩

/-! ## Region 9: Keeperless `FlowCurveOrder` Escrow Insertion Entry (`StateAbi ⟨4, 17⟩`) -/

def insertFrontAt : Nat := 58
def insertPostAt : Nat := insertFrontAt + 6 * frontierRows
def insertAnchorsAt : Nat := insertPostAt + 6 * frontierRows
def insertProofAt : Nat := insertAnchorsAt + 2 * 257

/-- Verify `FlowInsertTerms`, `Pool5Spend` child with `flow-order/v2` binding, `GlobalNullifiers`
insertion of `(nf0, nf1)`, change-note insertion `[cm1, cm2]`, and exact sorted `Nodup` insertion
of `(cm0, clear)` into `View::pending`. -/
def insertTransitionM (account inst post : DW) (slot : Wire) : SemM Unit := do
  let zero ← k 0
  let one ← k 1
  let z : DW := ⟨zero, zero, zero, zero⟩
  let (childBase, asset) ← consReadW (← k 7).toConsPtr
  let (untilSlot, anchorIdx) ← consReadW (← k 8).toConsPtr
  let (tick, price) ← consReadW (← k 9).toConsPtr
  let vk ← readD (← k 10)
  let venue ← readD (← k 12)
  let smallDesc ← readD (← k 14)
  let (next, n) ← consReadW (← k 16).toConsPtr
  let (depth, nfNext) ← consReadW (← k 17).toConsPtr
  let (idx, suffixLen) ← consReadW (← k 18).toConsPtr
  let (reserve0, reserve1) ← consReadW (← k 19).toConsPtr
  let nfRoot ← readNode (← k 20)
  let prePending ← readNode (← k 24)
  let (preFp0, postFp1) ← consReadW (← k 30).toConsPtr
  let (suffixPtr, preFpPrev) ← consReadW (← k 31).toConsPtr
  let wideDesc ← readD (← k 32)
  let ctDigest ← readD (← k 34)
  let (size, kBuy) ← consReadW (← k 36).toConsPtr
  let (kSell, _) ← consReadW (← k 37).toConsPtr
  -- Optional strict-order neighbor witnesses for `[u8; 32]` `BTreeMap` sortedness & `Nodup`:
  let prevCm ← readD (← k 38)
  let (prevTick, prevPrice) ← consReadW (← k 40).toConsPtr
  let (prevSize, prevKBuy) ← consReadW (← k 41).toConsPtr
  let (prevKSell, _) ← consReadW (← k 42).toConsPtr
  let nextCm ← readD (← k 44)
  let (nextTick, nextPrice) ← consReadW (← k 46).toConsPtr
  let (nextSize, nextKBuy) ← consReadW (← k 47).toConsPtr
  let (nextKSell, _) ← consReadW (← k 48).toConsPtr
  -- 1. Verify pinned `FlowInsertTerms` (`dwAt 6`)
  requireLtW zero asset
  neZeroD vk z
  neZeroD venue z
  neZeroD smallDesc z
  neZeroD wideDesc z
  let terms ← chainM z [⟨← constW tagPool5FlowInsert, asset, ← k startDepth, ← k maxDepth⟩,
    vk, venue, smallDesc, wideDesc]
  sameD terms (dwAt 6)
  -- 2. Verify clearing & expiry bounds (`slot ≤ until`, `FlowClear::well_formed()`)
  requireLeW slot untilSlot
  requireLtW tick (← k 128)
  requireLtW zero price
  requireLtW zero size
  requireLeW kBuy (← k 256)
  requireLeW kSell (← k 256)
  requireLeW n (← k 256)
  requireLtW anchorIdx n
  requireLeW next (← k (pool5Cap - 2))
  requireLtW idx (← k pendingCap)
  requireLtW suffixLen (← k pendingCap)
  let preLen ← idx +w suffixLen
  let postLen ← addKW preLen 1#64
  requireLtW postLen (← k pendingCap)
  let presentPre ← muxW (← neZeroW preLen) one zero
  -- 3. Open pre-state `View`
  let t : Tree := ⟨depth, nfRoot, nfNext⟩
  let (leftArr, preTree) ← frontierM (← k insertFrontAt) next z
  let base ← k insertAnchorsAt
  sameD (← viewM preTree t base n reserve0 reserve1 presentPre prePending) (dwAt 2)
  -- 4. Compute exact `scope(inst, account)` and `flow_order_binding_of(scope, venue, until, ctDigest)`
  let scope ← hash32FramedM "solana-squared.shielded-scope/v1" [(32, inst.wires), (32, account.wires)]
  let binding ← hash32FramedM "solana-squared.flow-order/v2"
    [(32, scope.wires), (32, venue.wires), (8, [untilSlot]), (32, ctDigest.wires)]
  -- 5. Verify `Pool5Spend` hiding-slab child (`pub_asset = 0`, `pub_out = 0`)
  requireLtW zero childBase
  let out ← childM childBase
  let desc ← fourM (fun i => wordM out (0 + i)) 0
  let isSmall ← eqDM' smallDesc desc
  let isWide ← andW (← ~w isSmall) (← eqDM' wideDesc desc)
  requireW (← orW isSmall isWide)
  whenW isWide (requireLeW (← k (4 ^ initialDepth)) next)
  let anchor ← fourM (fun i => wordM out (nameWords + i)) 0
  sameD scope (← fourM (fun i => wordM out (nameWords + i)) 4)
  let nf0 ← fourM (fun i => wordM out (nameWords + i)) 8
  let nf1 ← fourM (fun i => wordM out (nameWords + i)) 12
  let escrowCm ← fourM (fun i => wordM out (nameWords + i)) 16
  let change0 ← fourM (fun i => wordM out (nameWords + i)) 20
  let change1 ← fourM (fun i => wordM out (nameWords + i)) 24
  sameD z (← fourM (fun i => wordM out (nameWords + i)) 28)
  requireEqW zero (← wordM out (nameWords + 32))
  sameD binding (← fourM (fun i => wordM out (nameWords + i)) 33)
  sameD binding (← fourM (fun i => wordM out (nameWords + i)) 37)
  neZeroD nf0 z
  neZeroD nf1 z
  requireW (← ~w (← eqDM' nf0 nf1))
  neZeroD escrowCm z
  neZeroD change0 z
  neZeroD change1 z
  sameD anchor (← readD (← base +w (← shlW anchorIdx 1)))
  -- 6. Strict `[u8; 32]` sortedness & `Nodup` boundary checks on `View::pending`
  let hasPrev ← neZeroW idx
  let prevLeaf ← pendingLeafM prevCm prevTick prevPrice prevSize prevKBuy prevKSell
  let idxMinus1 ← idx -w one
  let _ ← withGuard hasPrev (do
    requireLtW prevTick (← k 128)
    requireW (← ltBytes32M prevCm escrowCm)
    callW (← k pendingPushId) preFpPrev preFp0 ([← k pendingDepth, idxMinus1, one] ++ limbs prevLeaf))
  let hasNext ← neZeroW suffixLen
  let nextLeaf ← pendingLeafM nextCm nextTick nextPrice nextSize nextKBuy nextKSell
  let firstSfxLeaf ← readNode (← muxW hasNext suffixPtr (← k 20))
  whenW hasNext (do
    requireLtW nextTick (← k 128)
    requireW (← ltBytes32M escrowCm nextCm)
    sameNode firstSfxLeaf nextLeaf)
  -- 7. Dual packed `Pending` insertion: `pre = prefix ++ suffix`, `post = prefix ++ leafNew :: suffix`
  let leafNew ← pendingLeafM escrowCm tick price size kBuy kSell
  let _ ← callW (← k pendingPushId) preFp0 postFp1 ([← k pendingDepth, idx, one] ++ limbs leafNew)
  let idxAfter ← addKW idx 1#64
  -- Note: `pendingSuffixProg` pushes each suffix leaf into `arg_pre` at `idxPre` and `arg_post` at `idxPre - 1`.
  -- Passing `[idxAfter, postFp1, preFp0]` advances `postFp1` at `idx + 1 + j` and `preFp0` at `idx + j`!
  let finalPtr ← callW (← k pendingSuffixId) suffixPtr suffixLen [idxAfter, postFp1, preFp0]
  let (finalPostFp, finalPreFp) ← consReadW finalPtr.toConsPtr
  let finalizedPre ← finalizeFrontierM finalPreFp preLen
  whenW (← neZeroW preLen) (sameNode finalizedPre prePending)
  let postPending ← finalizeFrontierM finalPostFp postLen
  -- 8. Append ONLY `[change0, change1]` to note frontier & update rolling anchor window
  let (next1, left1) ← frontierPushM next leftArr change0 z
  let (next2, left2) ← frontierPushM next1 left1 change1 z
  let (claimed, postTree) ← frontierM (← k insertPostAt) next2 z
  sameGridM (left2.toList.zip claimed.toList)
  let newRoot ← frontierRootM next2 left2 z
  sameD newRoot (← readD (← base +w (← shlW n 1)))
  let full ← eqW n (← k 256)
  let newBase ← muxW full (← addKW base 2#64) base
  let count ← muxW full n (← addKW n 1#64)
  -- 9. Insert `(nf0, nf1)` into `GlobalNullifiers` & commit post-state `View` (`present = 1`)
  let firstNf ← nfInsertM t nf0 insertProofAt
  let lastNf ← nfInsertM firstNf nf1 (insertProofAt + 330)
  let postState ← viewM postTree lastNf newBase count reserve0 reserve1 one postPending
  sameD postState post

/-- Region 9 entry (`StateAbi ⟨4, 17⟩`, `boundKey` head `23`): publishes zero net public movement
`(d0 = 0, d1 = 0)` and binds `(opKind = 4, tx, nonce, slot, account, inst)`. -/
def insertEntryProg : SemM Wire := do
  let zero ← k 0
  let tx ← readD (← k 0)
  let account ← readD (← k 2)
  let inst ← readD (← k 4)
  let (nonce, slot) ← consReadW (← k 6).toConsPtr
  let post ← readD (← k 28)
  insertTransitionM account inst post slot
  let rootPtr ← allocD post
  let tail ← publishM zero ([← k opKindFlowInsert, zero, zero] ++ tx.wires ++ [nonce, slot] ++ account.wires ++ inst.wires)
  let ret ← consAllocW rootPtr.fromHashPtr tail
  return ret.fromConsPtr

/-- Complete 14-region `Pool5FlowInsert` lane-18 `SemBook`. -/
def insertBook : SemBook where
  name := "pool5_flow_insert_leg"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := TransparentMachine.machineBook.srcs ++
    [ SemM.regionC Pool5FlowCollect.entryId "flow_insert_entry" 1 8 insertEntryProg,
      SemM.regionC pendingSuffixId "flow_insert_suffix" 1 3 pendingSuffixProg,
      SemM.regionC pendingPushId "flow_insert_push" 1 10 pendingPushProg,
      SemM.regionC pendingFinalizeId "flow_insert_finalize" 1 15 pendingFinalizeProg,
      SemM.regionC nfPathId "flow_insert_nf_path" 1 22 nfPathProg ]

def insertAbi : StateAbi := ⟨4, 17⟩

/-- Emit `pool5_flow_insert_leg.semstate` after validating all region costs, IDs, and port widths. -/
def emitInsert (dest : String) : IO Unit := do
  unless checkBookCosts insertBook && checkUniqueRegionIds insertBook && (chainedRegions insertBook).isEmpty &&
      insertBook.srcs.any (fun src => src.regionId == Pool5FlowCollect.entryId) &&
      insertBook.regions.all (fun r => decide (SemVmLinks.RegionWF insertBook r)) do
    throw (IO.userError "invalid pool5_flow_insert_leg state book")
  IO.FS.writeBinFile dest (encodeStateBook insertBook insertAbi)

#assert_std_axioms FlowInsertTerms.commit bswap64 ltBytes32 bswap64M ltBytes32M
  gnfKeyM growM nfPathProg nfInsertM insertTransitionM insertEntryProg insertBook

end PanZk.Zkvm.SolanaSquared.Pool5FlowInsert
