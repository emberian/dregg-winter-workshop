-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.EscapeItemBase

/-!
# Universal frozen-vault escape for `boundKey` programs, venues, and LP-tracked pools

One common exit path for every program or venue whose frozen ledger account is under
`Closing.boundKey` (`head = [23, asset, 0, 0]`, tail `10 × [19, 0, 0, 0]`):

* `opProgramInit (35)`: opens the frozen account record under `vault.v3StateRoot`, verifies
  `boundKey(names, terms, asset)`, resolves `(mint, decimals)` from `regRoot` at `l1Key(asset)`
  when `asset` is an L1-bridged asset (`asset >>> 48 == 0x351D`), and creates the 224-byte
  `SSQEPRG0` state PDA tracking `(vk, cm, nonce, frozen_slot, rem_sol, asset, rem_tok, paid_sol,
  paid_tok, mint, decimals, lock_*, misses)`. For `asset = 0` or a ledger-only asset
  (`asset >>> 48 ≠ 0x351D`, e.g. default `USD`), `mint = 0` and `rem_tok = 0`: SOL-only legs
  leave cleanly while any leg with `pay_tok > 0` is refused (check 1736/1737).
* `opProgramLock (37)`: optional `900`-slot (~6 min, covering proof generation + upload/cranks)
  turn lease on `SSQEPRG0` with refundable escalating bond (`leaseBond << misses`, `0.01 SOL`
  up to `10.24 SOL`). An expired unused bond is slashed permanently into `vault` (preventing
  two-address ping-pong bond recycling) and the expired locker is forbidden from immediate
  re-lock. An honest leg never requires a lease once any prior lease has expired.
* `opProgramLeg (36)`: verifies a pinned `VerifiedReceipt` (`status == 2`, `SSQVVK01` + optional
  3-level `vkPath` == `vault.v3VkHash`, word 20 == `word "SSQBLG01"` provably disjoint from
  `Clean.settle` checks 312–313), verifies `(inst, account, vk, before, nonce, slot, asset)`,
  strict positive drain (`pay_sol + pay_tok > 0`), Mode 0 (`DirectExit`), Mode 1 (`LedgerHolder`),
  or Mode 2 (`LedgerOneTime` via finished `SSQRUN01` Consent run) `tx`, advances `SSQEPRG0`
  atomically, refunds `lock_bond`, creates the 104-byte `SSQELEG0` voucher PDA, updates per-asset
  `SSQECNT0` counters (`k` for SOL, `Keccak("SSQECNTK"||k||mint)` for bridged SPL), and writes
  616-byte `EscapeStatementV3` receipt(s) directly.
* `opProgramReceipt (38)`: crash-safe re-emission of SOL or SPL `EscapeReceipt` from an existing
  `SSQELEG0` voucher without re-proving or recounting.
-/

namespace SolanaLift.Shown.EscapeItem.ProgramOut
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit
open SolanaLift.Shown.Notes SolanaLift.Shown.Notes.Leaving
open SolanaLift.Vault.Crossing (xAt xLeft xBytes xLen xFrom xAmount zState zInbox rec_)

set_option autoImplicit false

/-! ## Opcodes, tags, and constants -/

def opInit := 35
def opLeg := 36
def opLock := 37
def opReceipt := 38

def progTag := "SSQEPRG0"
def legTag := "SSQELEG0"
def boundLegTag : UInt64 := word "SSQBLG01"

def leaseSlots : Nat := 900
def leaseBond : Nat := 10_000_000
def maxMisses : Nat := 10

/-! ## `ProgramState` PDA layout (`224` bytes, `[b"SSQEPRG0", vault, root, k]`) -/

def psTag := aData + 0
def psVk := aData + 8
def psCm := aData + 40
def psNonce := aData + 72
def psFrozenSlot := aData + 80
def psRemSol := aData + 88
def psAsset := aData + 96
def psRemTok := aData + 104
def psPaidSol := aData + 112
def psPaidTok := aData + 120
def psMint := aData + 128
def psDecimals := aData + 160
def psLockPayer := aData + 168
def psLockUntil := aData + 200
def psLockBond := aData + 208
def psMisses := aData + 216
def progStateLen : Nat := 224

/-! ## `LegVoucher` PDA layout (`104` bytes, `[b"SSQELEG0", vault, root, k, nonce_le8]`) -/

def lvTag := aData + 0
def lvTo := aData + 8
def lvPaySol := aData + 40
def lvPayTok := aData + 48
def lvMint := aData + 56
def lvDecimals := aData + 88
def lvFlags := aData + 96
def legVoucherLen : Nat := 104

/-! ## Private scratch memory (`own + 17000`, disjoint from every other handler) -/

def pBase := own + 17000
def pVk := pBase + 0          -- 32 B
def pRegRoot := pBase + 32    -- 32 B
def pMint := pBase + 64       -- 32 B
def pBridge := pBase + 96     -- 32 B
def pDigest := pBase + 128    -- 32 B
def pOwed := pBase + 160      -- 32 B
def pTx := pBase + 192        -- 32 B
def pBlk := pBase + 224       -- 32 B
def pItemPin := pBase + 256   -- 32 B
def pCntName := pBase + 288   -- 32 B
def pTmp := pBase + 320       -- 32 B
def pAsset := pBase + 352     -- 8 B
def pDec := pBase + 360       -- 8 B
def pRemSol := pBase + 368    -- 8 B
def pRemTok := pBase + 376    -- 8 B
def pPaySol := pBase + 384    -- 8 B
def pPayTok := pBase + 392    -- 8 B
def pNonce := pBase + 400     -- 8 B
def pFrozenSlot := pBase + 408 -- 8 B
def pMode := pBase + 416      -- 8 B
def pHasPath := pBase + 424   -- 8 B
def pVkIdx := pBase + 432     -- 8 B
def pSibs := pBase + 440      -- 8 B (ptr)
def pPtr := pBase + 448       -- 8 B (ptr)
def pLam0 := pBase + 456      -- 8 B
def pTok0 := pBase + 464      -- 8 B
def pBond := pBase + 472      -- 8 B
def pMiss := pBase + 480      -- 8 B
def pReqBond := pBase + 488   -- 8 B

/-! ## Shared verification helpers -/

/-- Verify `v` is a Clean v3 vault (`len >= 416`), frozen or past `wind_slots`, and pins
`bName = Keccak256("SSQESCK1" || pins[168])` under `vault.v3EscapeVkHash`. -/
def checkFrozenPinnedVault (v pinsPtr : E) : Stm := .all [
  must 1700 (.mk .ge (w8 v aLen) (lit Clean.vaultV3Len)),
  must 1700 (le (w1 v (aData + Clean.v3Frozen)) 1),
  .unless (eq (w1 v (aData + Clean.v3Frozen)) 1) <| .all [
    clock,
    must 1701 (le (w8 v (aData + Clean.v3LastSettleSlot)) (.lit 0xffffffffffffffff - w8 v (aData + Clean.v3WindSlots))),
    must 1702 (lt (w8 v (aData + Clean.v3LastSettleSlot) + w8 v (aData + Clean.v3WindSlots)) slotNow)],
  need 1703 [eq (w8 pinsPtr 128) 1, eq (w8 pinsPtr 128) 2],
  putName 0 "SSQESCK1", hash (lit bName) [(lit (nameAt 0), 8), (pinsPtr, lit pinsLen)],
  putName 0 "SSQEVK01", hash (lit pItemPin) [(lit (nameAt 0), 8), (pid, 32), (lit bName, 32), (v + lit aKey, 32)],
  same 1704 32 (lit pItemPin) v 0 (aData + Clean.v3EscapeVkHash)]

/-- Recompute `Closing.boundKey(names, terms, asset)` into `pVk`. -/
def computeBoundKey (namesPtr termsPtr assetVal : E) : Stm :=
  let up (b : E) : Stm := compress fPermute (lit pVk) (lit pVk) b
  .all <| [
    zero 32 (lit pVk), put pVk 23, put (pVk + 8) assetVal,
    up namesPtr, up termsPtr,
    zero 32 (lit pBlk), put pBlk 19] ++ List.replicate 10 (up (lit pBlk))

/-- Resolve bridged L1 asset `asset` (`asset >>> 48 == 0x351D`) from `pRegRoot` at `l1Key(asset)`
into `pMint` (32 B) and `pDec` (8 B), reading `[mint (32), decimals (1), rise_opening]` from `xAt`. -/
def resolveBridgedMint : Stm :=
  let a := at_ pAsset
  let d := at_ pDec
  .all [
    must 1706 (eq (.bin .rsh a 48) (.lit 0x351D)),
    Crossing.next 1706 pPtr 33,
    copy 32 (lit pMint) (at_ pPtr),
    put pDec (w1 (at_ pPtr) 32),
    -- `bridgeOf = chain H [mint, ⟨19, 5 | (decimals << 8), 0, 0⟩]`.
    zero 32 (lit pBridge),
    compress fPermute (lit pBridge) (lit pBridge) (lit pMint),
    zero 32 (lit pBlk), put pBlk 19, put (pBlk + 8) (.bin .or 5 (.bin .lsh d 8)),
    compress fPermute (lit pBridge) (lit pBridge) (lit pBlk),
    -- `mintAsset = (bridgeOf.a & 0xffffffffffff) | (0x351D << 48)`.
    must 1707 (eq (.bin .or (.bin .and (at_ pBridge) (.lit 0xffffffffffff)) (.lit 0x351D000000000000)) a),
    -- Registry leaf at `l1Key(asset) = [0, asset, 1, 0]` holding `bridgeOf`.
    zero 32 (lit pBlk), put (pBlk + 8) a, put (pBlk + 16) 1,
    zero 32 (lit pTmp),
    compress fPermute (lit Crossing.zHome) (lit pTmp) (lit pBlk),
    compress fPermute (lit Crossing.xNode) (lit Crossing.zHome) (lit pBridge),
    Crossing.rise,
    same 1708 32 (lit Crossing.xNode) (lit pRegRoot)]

/-- Verify `pState` is our initialized `ProgramState` PDA for `(v, v.state_root, kPtr)`. -/
def checkProgState (pState v kPtr : E) : Stm :=
  let seeds : List (E × E) := [(lit (nameAt 0), 8), (v + lit aKey, 32), (v + lit (aData + Clean.v3StateRoot), 32), (kPtr, 32)]
  .all [
    owned 1710 pState,
    must 1710 (eq (w8 pState aLen) (lit progStateLen)),
    must 1710 (eq (w8 pState psTag) (.lit (word progTag))),
    putName 0 progTag, findPda seeds, isPda 1711 pState]

/-- Verify `rcpt` is a finished `BoundLegStatement` receipt (`status == 2`, `word 20 == SSQBLG01`,
words 30..31 == 0, 56 trailing zeros) pinned under `v.v3VkHash` (with optional 3-level `vkPath`). -/
def verifyBoundReceipt (v rcpt : E) : Stm :=
  let vkNode (j : Nat) : Stm :=
    let sib : E := at_ pSibs + lit (32 * j)
    let combine (a b : E) := hash (lit pDigest) [(lit (nameAt 0), 8), (a, 32), (b, 32)]
    .ite (eq (.bin .and (at_ pVkIdx) (lit (2 ^ j))) 0) (combine (lit pDigest) sib) (combine sib (lit pDigest))
  .all [
    must 1720 (.mk .ge (w8 rcpt aLen) (lit Clean.receiptMinLen)),
    must 1721 (eq (w8 rcpt aData) (lit checked)),
    allZero 1722 56 rcpt (aData + 392),
    must 1723 (eq (w8 rcpt (aData + 296)) (.lit boundLegTag)),
    allZero 1723 16 rcpt (aData + 376),
    putName 0 "SSQVVK01",
    hash (lit pDigest) [(lit (nameAt 0), 8), (rcpt + lit aOwner, 32), (rcpt + lit (aData + 8), 32), (rcpt + lit (aData + 136), 32)],
    .ite (eq (at_ pHasPath) 0)
      (same 1724 32 rcpt v aOwner (aData + Clean.v3Decider))
      (.all [must 1724 (lt (at_ pVkIdx) 8), putName 0 "SSQVKS03", vkNode 0, vkNode 1, vkNode 2]),
    same 1725 32 (lit pDigest) v 0 (aData + Clean.v3VkHash)]

/-- Increment the shared `SSQECNT0` counter PDA `[b"SSQECNT0", vault, root, namePtr]` by `amt`,
enforcing `left + amt <= cap`. -/
def countAsset (c v namePtr cap amt : E) : Stm :=
  let seeds : List (E × E) := [(lit (nameAt 0), 8), (v + lit aKey, 32), (v + lit (aData + Clean.v3StateRoot), 32), (namePtr, 32)]
  let left : E := w8 c (aData + 8)
  .all [
    putName 0 "SSQECNT0",
    Crossing.ifOwned c
      (.all [findPda seeds, isPda 1740 c, must 1740 (eq (w8 c aLen) 16), must 1740 (eq (w8 c aData) (.lit (word "SSQECNT0")))])
      (.all [create (acct 0) c seeds 16, .st .b8 c aData (.lit (word "SSQECNT0"))]),
    must 1741 (le left cap), must 1741 (le amt (cap - left)), .st .b8 c (aData + 8) (left + amt)]

/-- Create and populate a 616-byte `EscapeReceipt` PDA `[b"SSQESACT", payer, saltPtr]` matching
`Clean.escapeFrozen` and `EscapeItem.shut`. -/
def emitReceipt (dst saltPtr v proofAcctPtr proofStmtPtr itemIdPtr mintPtr toPtr decVal amtVal : E) : Stm := .all [
  putName 0 aTag,
  create (acct 0) dst [(lit (nameAt 0), 8), (acct 0 + lit aKey, 32), (saltPtr, 8)] (lit nLen),
  fillZero (dst + lit aData) (lit nLen),
  .st .b8 dst aData (lit checked),
  copy 32 dst (lit bName) (aData + 8) 0,
  copy 32 dst proofAcctPtr (aData + 40) 0,
  copy 32 dst proofStmtPtr (aData + 72) 0,
  copy 32 dst (acct 0) (aData + 104) aKey,
  copy 32 dst v (aData + 136) aKey,
  copy 32 dst v (aData + 168) (aData + Clean.v3StateRoot),
  copy 32 dst itemIdPtr (aData + 200) 0,
  copy 32 dst mintPtr (aData + 232) 0,
  copy 32 dst toPtr (aData + 264) 0,
  .st .b8 dst (aData + 296) decVal,
  .st .b8 dst (aData + 304) amtVal]

/-! ## Opcode 35: `init` -/

/-- Accounts (4 or 5): `0: payer (signer)`, `1: progState PDA`, `2: vault`, `3: System`,
optional `4: data buffer`.
Data: `[op=35 (1), inbox (8), pins (168), Crossing.brought(...) ]` where the brought stream is:
`[account_opening, names (32), terms (32), asset (8), (if asset != 0: mint (32), decimals (1), reg_opening)]`. -/
def init_ : Stm :=
  let v := acct 2
  let ps := acct 1
  let dInbox_ := ixd + 1
  let dPins_ := ixd + 9
  let dStream := ixd + 177
  let seeds : List (E × E) := [(lit (nameAt 0), 8), (v + lit aKey, 32), (v + lit (aData + Clean.v3StateRoot), 32), (lit Out.oKey, 32)]
  .all [
    need 1700 [eq (at_ countAt) 4, eq (at_ countAt) 5],
    must 1700 (lt 177 ixl),
    signer 1700 (acct 0),
    isSystem 1700 (acct 3),
    otherKey 1700 (acct 0) ps,
    checkFrozenPinnedVault v dPins_,
    put (bNone + aLen) 0, put xFrom (lit bNone),
    .unless (eq (at_ countAt) 4) <| put xFrom (acct 4),
    put xAt dStream, put xLeft (ixl - 177), Crossing.brought,
    put xAt (at_ xBytes), put xLeft (at_ xLen),
    copy 32 (lit zState) v 0 (aData + Clean.v3StateRoot),
    put zInbox (w8 dInbox_),
    .call Crossing.fAccount,
    -- Save `regRoot` (`zOpening + 32`) and `frozen_slot` (`zOpening + 80`) before any `Crossing.rise`.
    copy 32 (lit pRegRoot) (at_ Crossing.zOpening) 0 32,
    put pFrozenSlot (w8 (at_ Crossing.zOpening) 80),
    -- Record must be a keyed `VkAccount` (`tag ∈ {5, 6}`, `m.c = m.d = 0`, `portTag ≤ 2`).
    need 1705 [eq (w8 rec_ 64) 5, eq (w8 rec_ 64) 6],
    allZero 1705 16 rec_ 80,
    must 1705 (le (w8 rec_ 160) 2),
    copy 32 (lit Out.oKey) rec_,
    copy 32 (lit Out.oVk) rec_ 0 32,
    copy 32 (lit Out.oCm) rec_ 0 128,
    put pNonce (w8 rec_ 72),
    -- Read `names (32)`, `terms (32)`, `asset (8)` and verify `boundKey`.
    Crossing.next 1705 pPtr 72,
    put pAsset (w8 (at_ pPtr) 64),
    computeBoundKey (at_ pPtr) (at_ pPtr + 32) (at_ pAsset),
    same 1705 32 (lit pVk) (lit Out.oVk),
    -- Extract frozen `(rem_sol, rem_tok)` from `port` at `rec_ + 160`.
    put pRemSol 0,
    .unless (eq (w8 rec_ 160) 0) <| put pRemSol (w8 rec_ 168),
    must 1705 (lt (at_ pRemSol) limit),
    put pRemTok 0, zero 32 (lit pMint), put pDec 0,
    -- Only L1-bridged assets (`asset >>> 48 == 0x351D`) resolve to an SPL/Token-2022 mint.
    -- Ledger-only assets (e.g. default `USD`) initialize with `mint = 0, remTok = 0` so SOL
    -- legs still leave while `payTok > 0` fails check 1737.
    .unless (ne (.bin .rsh (at_ pAsset) 48) (.lit 0x351D)) <| .all [
      resolveBridgedMint,
      .unless (ne (w8 rec_ 160) 2) <| .unless (ne (w8 rec_ 176) (at_ pAsset)) <|
        put pRemTok (w8 rec_ 184),
      must 1709 (lt (at_ pRemTok) limit)],
    must 1709 (eq (at_ xLeft) 0),
    -- Create `ProgramState` PDA (`224` bytes).
    putName 0 progTag,
    create (acct 0) ps seeds (lit progStateLen),
    fillZero (ps + lit aData) (lit progStateLen),
    .st .b8 ps psTag (.lit (word progTag)),
    copy 32 ps (lit Out.oVk) psVk 0,
    copy 32 ps (lit Out.oCm) psCm 0,
    .st .b8 ps psNonce (at_ pNonce),
    .st .b8 ps psFrozenSlot (at_ pFrozenSlot),
    .st .b8 ps psRemSol (at_ pRemSol),
    .st .b8 ps psAsset (at_ pAsset),
    .st .b8 ps psRemTok (at_ pRemTok),
    copy 32 ps (lit pMint) psMint 0,
    .st .b8 ps psDecimals (at_ pDec)]

/-! ## Opcode 37: `lock` (bonded turn lease) -/

/-- Accounts (4): `0: payer (signer, rw)`, `1: progState PDA (rw)`, `2: vault (rw)`, `3: System (ro)`.
Data: `[op=37 (1), k (32)]` (`33` bytes). -/
def lock_ : Stm :=
  let payer := acct 0
  let ps := acct 1
  let v := acct 2
  .all [
    must 1715 (eq (at_ countAt) 4),
    must 1715 (eq ixl 33),
    signer 1715 payer,
    isSystem 1715 (acct 3),
    otherKey 1715 payer ps,
    otherKey 1715 payer v,
    otherKey 1715 ps v,
    must 1715 (.mk .ge (w8 v aLen) (lit Clean.vaultV3Len)),
    checkProgState ps v (ixd + 1),
    clock,
    must 1716 (lt (w8 ps psLockUntil) slotNow),
    must 1716 (le slotNow (.lit 0xffffffffffffffff - lit leaseSlots)),
    -- Forbid an expired locker from immediately re-locking; double required bond on consecutive
    -- misses (decaying `misses` back to 0 if an idle `leaseSlots` cooldown elapsed since expiry).
    put pBond (w8 ps psLockBond),
    put pMiss (w8 ps psMisses),
    .unless (eq (w8 ps psLockUntil) 0) <|
      .unless (le slotNow (w8 ps psLockUntil + lit leaseSlots)) <| .all [
        put pMiss 0,
        .st .b8 ps psMisses 0],
    .unless (eq (at_ pBond) 0) <| .all [
      differ 1716 32 ps payer psLockPayer aKey,
      .unless (.mk .ge (at_ pMiss) (lit maxMisses)) <| put pMiss (at_ pMiss + 1),
      .st .b8 ps psMisses (at_ pMiss)],
    -- Post the new refundable bond `leaseBond << misses` (0.01 SOL up to 10.24 SOL) into `ps`.
    put pReqBond (.bin .lsh (lit leaseBond) (at_ pMiss)),
    transfer payer ps (at_ pReqBond),
    -- Slash any expired unused bond permanently into `vault` after the transfer CPI, preventing
    -- two colluding addresses from recycling each other's bonds via ping-pong re-locks.
    .unless (eq (at_ pBond) 0) <| .all [
      debit 1717 ps (at_ pBond),
      credit 1717 v (at_ pBond)],
    copy 32 ps payer psLockPayer aKey,
    .st .b8 ps psLockUntil (slotNow + lit leaseSlots),
    .st .b8 ps psLockBond (at_ pReqBond)]

/-! ## Opcode 36: `leg` -/

/-- Compute `tx_of(txSalt, exitList(to, mint, dec, paySol, payTok), [k])` into `pTx`. -/
def computeDirectTx (txSaltPtr kPtr toPtr mintPtr : E) : Stm := .all [
  zero 32 (lit pOwed),
  -- Reverse fold: token crossing first (last in `exitList`), then SOL crossing.
  .unless (eq (at_ pPayTok) 0) <| .all [
    zero 32 (lit pBlk), put pBlk 8, put (pBlk + 8) (at_ pPayTok),
    put (pBlk + 16) (.bin .or 5 (.bin .lsh (at_ pDec) 8)),
    compress fPermute (lit pOwed) (lit pBlk) (lit pOwed),
    compress fPermute (lit pOwed) mintPtr (lit pOwed),
    compress fPermute (lit pOwed) toPtr (lit pOwed)],
  .unless (eq (at_ pPaySol) 0) <| .all [
    zero 32 (lit pBlk), put pBlk 8, put (pBlk + 8) (at_ pPaySol),
    compress fPermute (lit pOwed) (lit pBlk) (lit pOwed),
    zero 32 (lit pTmp),
    compress fPermute (lit pOwed) (lit pTmp) (lit pOwed),
    compress fPermute (lit pOwed) toPtr (lit pOwed)],
  compress fPermute (lit pTx) txSaltPtr (lit pOwed),
  zero 32 (lit pTmp),
  compress fPermute (lit pTx) (lit pTmp) (lit pTx),
  compress fPermute (lit pTx) (lit pTx) kPtr]

/-- Verify Mode 1 (`LedgerHolder` bare/Ed25519 signer) or Mode 2 (`LedgerOneTime` finished
`SSQRUN01` Consent run for web-wallet one-time keys): open holder account `h` under
`vault.v3StateRoot`, verify authorization for `toPtr`, and compute `tx_of(txSalt, [], [k, h])`. -/
def verifyLedgerHolderTx (v txSaltPtr kPtr toPtr : E) : Stm :=
  let auth := acct 10
  .all [
    Crossing.next 1739 pPtr 8,
    copy 32 (lit zState) v 0 (aData + Clean.v3StateRoot),
    put zInbox (w8 (at_ pPtr)),
    .call Crossing.fAccount,
    .ite (eq (at_ pMode) 1)
      (.all [
        signer 1739 auth,
        .ite (eq (w8 rec_ 64) 1)
          (.all [
            SealedQueue.isKey 1739 rec_ 32 Out.emptyData,
            allZero 1739 112 rec_ 80,
            same 1739 32 rec_ auth 0 aKey])
          (.ite (eq (w8 rec_ 64) 2)
            (.all [
              SealedQueue.isKey 1739 rec_ 32 Out.emptyData,
              allZero 1739 96 rec_ 96,
              same 1739 32 rec_ auth 0 aKey])
            (.all [
              -- Tag 5 (no floor) or tag 6 (with floor): matches `EscapeItemBase` frozen exit;
              -- floors govern live state transitions, whereas here the holder only authorizes
              -- receiving the program leg's payout into `to`.
              need 1739 [eq (w8 rec_ 64) 5, eq (w8 rec_ 64) 6],
              framed "solana-squared.vk.signer/v1" [(auth + lit aKey, 32)],
              same 1739 32 (lit lanes) rec_ 0 32]))])
      (.all [
        need 1739 [eq (w8 rec_ 64) 5, eq (w8 rec_ 64) 6],
        owned 1739 auth,
        must 1739 (eq (w8 auth aLen) (lit Consent.runLen)),
        must 1739 (eq (w8 auth aData) (.lit (word "SSQRUN01"))),
        must 1739 (eq (w8 auth (aData + Consent.rLeft)) 0),
        must 1739 (eq (w8 auth (aData + Consent.rOp)) (lit Consent.kConsent)),
        same 1739 32 auth v (aData + Consent.rVault) aKey,
        same 1739 32 auth rec_ (aData + Consent.rKey) 32,
        -- `consentFor(vault, h, to) = chain [vault, h, to, [10, 0, 0, 0]]`.
        zero 32 (lit pTmp),
        compress fPermute (lit pTmp) (lit pTmp) (v + lit aKey),
        compress fPermute (lit pTmp) (lit pTmp) rec_,
        compress fPermute (lit pTmp) (lit pTmp) toPtr,
        zero 32 (lit pBlk), put pBlk 10,
        compress fPermute (lit pTmp) (lit pTmp) (lit pBlk),
        same 1739 32 (lit pTmp) auth 0 (aData + Consent.rMessage)]),
    zero 32 (lit pOwed),
    compress fPermute (lit pTx) txSaltPtr (lit pOwed),
    zero 32 (lit pTmp),
    compress fPermute (lit pTx) (lit pTmp) (lit pTx),
    compress fPermute (lit pTx) (lit pTx) kPtr,
    compress fPermute (lit pTx) (lit pTx) rec_]

/-- Accounts:
  `0: payer (signer, rw)`, `1: progState (rw)`, `2: boundReceipt (ro)`, `3: vault (ro)`,
  `4: System (ro)`, `5: legVoucher PDA (rw)`, `6: solReceipt (rw)`, `7: solCount (rw)`,
  `8: tokReceipt (rw)`, `9: tokCount (rw)`,
  optional `10: holderAuth (signer for mode 1, finished SSQRUN01 Consent run for mode 2)`,
  optional `11: buffer (ro, iff mode ∈ {1, 2})`.
Data header (`291` bytes):
  `[0] op=36`, `[1..9] saltSol`, `[9..17] saltTok`, `[17..185] pins (168)`, `[185..217] k (32)`,
  `[217..249] to (32)`, `[249..257] l1_slot (8)`, `[257..289] tx_salt (32)`,
  `[289] mode (0|1|2)`, `[290] has_vk_path (0|1)`,
  then optional `[vk_index (8), sib0..2 (96)]` if `has_vk_path == 1`,
  then optional `Crossing.brought([inbox (8), h_opening])` if `mode ∈ {1, 2}`. -/
def leg_ : Stm :=
  let payer := acct 0
  let ps := acct 1
  let rcpt := acct 2
  let v := acct 3
  let lv := acct 5
  let dSaltSol := ixd + 1
  let dSaltTok := ixd + 9
  let dPins_ := ixd + 17
  let dK := ixd + 185
  let dTo_ := ixd + 217
  let dSlot := ixd + 249
  let dTxSalt := ixd + 257
  let dMode := ixd + 289
  let dHasPath := ixd + 290
  let dTail := ixd + 291
  let since : E := w8 v (aData + Clean.v3LastSettleSlot)
  let lvSeeds : List (E × E) := [(lit (nameAt 0), 8), (v + lit aKey, 32), (v + lit (aData + Clean.v3StateRoot), 32), (dK, 32), (lit pNonce, 8)]
  .all [
    must 1719 (le 291 ixl),
    signer 1719 payer,
    isSystem 1719 (acct 4),
    otherKey 1719 payer ps,
    otherKey 1719 payer lv,
    otherKey 1719 ps lv,
    nonzero 1719 32 dTo_,
    put pMode (w1 dMode), must 1719 (le (at_ pMode) 2),
    put pHasPath (w1 dHasPath), must 1719 (le (at_ pHasPath) 1),
    .ite (eq (at_ pMode) 0)
      (must 1719 (eq (at_ countAt) 10))
      (need 1719 [eq (at_ countAt) 11, eq (at_ countAt) 12]),
    checkFrozenPinnedVault v dPins_,
    checkProgState ps v dK,
    -- Turn lease guard (bond refund runs at the very end, after all `create` CPIs).
    clock,
    .unless (lt (w8 ps psLockUntil) slotNow) <|
      same 1726 32 ps payer psLockPayer aKey,
    put pBond (w8 ps psLockBond),
    -- Parse optional `vkPath` from tail.
    put xAt dTail, put xLeft (ixl - 291),
    .unless (eq (at_ pHasPath) 0) <| .all [
      Crossing.next 1724 pPtr 104,
      put pVkIdx (w8 (at_ pPtr)),
      put pSibs (at_ pPtr + 8)],
    verifyBoundReceipt v rcpt,
    -- Compare BoundLegStatement fields against `vault` and `progState`.
    same 1730 32 rcpt v (aData + 136) aKey,
    same 1730 32 rcpt dK (aData + 168) 0,
    same 1731 32 rcpt ps (aData + 200) psVk,
    same 1731 32 rcpt ps (aData + 232) psCm,
    put pNonce (w8 ps psNonce),
    must 1732 (eq (w8 rcpt (aData + 304)) (at_ pNonce)),
    must 1732 (ne (at_ pNonce) (.lit 0xffffffffffffffff)),
    put pAsset (w8 ps psAsset),
    must 1733 (eq (w8 rcpt (aData + 360)) (at_ pAsset)),
    -- Slot window check (`lastSettleSlot <= l1_slot <= slotNow`, age <= proofAge).
    must 1734 (le since (w8 dSlot)),
    must 1734 (le (w8 dSlot) slotNow),
    must 1734 (le (slotNow - w8 dSlot) (lit Out.proofAge)),
    put pFrozenSlot (w8 ps psFrozenSlot),
    must 1734 (le (at_ pFrozenSlot) (.lit 0xffffffffffffffff - (w8 dSlot - since))),
    must 1734 (eq (w8 rcpt (aData + 344)) (at_ pFrozenSlot + (w8 dSlot - since))),
    -- Positive drain & remaining balance guards.
    put pPaySol (w8 rcpt (aData + 352)),
    put pPayTok (w8 rcpt (aData + 368)),
    must 1735 (lt (at_ pPaySol) limit),
    must 1735 (lt (at_ pPayTok) limit),
    must 1736 (ne (at_ pPaySol + at_ pPayTok) 0),
    .unless (ne (at_ pAsset) 0) <| must 1736 (eq (at_ pPayTok) 0),
    put pRemSol (w8 ps psRemSol),
    put pRemTok (w8 ps psRemTok),
    must 1737 (le (at_ pPaySol) (at_ pRemSol)),
    must 1737 (le (at_ pPayTok) (at_ pRemTok)),
    put pLam0 (w8 ps psPaidSol + at_ pRemSol),
    put pTok0 (w8 ps psPaidTok + at_ pRemTok),
    copy 32 (lit pMint) ps 0 psMint,
    put pDec (w8 ps psDecimals),
    -- Transaction binding check (Mode 0 DirectExit, Mode 1 LedgerHolder, or Mode 2 LedgerOneTime).
    .ite (eq (at_ pMode) 0)
      (.all [must 1738 (eq (at_ xLeft) 0), computeDirectTx dTxSalt dK dTo_ (lit pMint)])
      (.all [
        put (bNone + aLen) 0, put xFrom (lit bNone),
        .unless (eq (at_ countAt) 11) <| put xFrom (acct 11),
        Crossing.brought, put xAt (at_ xBytes), put xLeft (at_ xLen),
        verifyLedgerHolderTx v dTxSalt dK dTo_,
        must 1738 (eq (at_ xLeft) 0)]),
    same 1738 32 (lit pTx) rcpt 0 (aData + 312),
    -- Advance `progState` atomically.
    copy 32 ps rcpt psCm (aData + 264),
    .st .b8 ps psNonce (at_ pNonce + 1),
    .st .b8 ps psRemSol (at_ pRemSol - at_ pPaySol),
    .st .b8 ps psRemTok (at_ pRemTok - at_ pPayTok),
    .st .b8 ps psPaidSol (w8 ps psPaidSol + at_ pPaySol),
    .st .b8 ps psPaidTok (w8 ps psPaidTok + at_ pPayTok),
    -- Create `LegVoucher` PDA (`104` bytes) for crash-safe receipt re-emission.
    putName 0 legTag,
    create payer lv lvSeeds (lit legVoucherLen),
    fillZero (lv + lit aData) (lit legVoucherLen),
    .st .b8 lv lvTag (.lit (word legTag)),
    copy 32 lv dTo_ lvTo 0,
    .st .b8 lv lvPaySol (at_ pPaySol),
    .st .b8 lv lvPayTok (at_ pPayTok),
    copy 32 lv (lit pMint) lvMint 0,
    .st .b8 lv lvDecimals (at_ pDec),
    -- Emit SOL receipt & increment SOL `SSQECNT0` when `paySol > 0`.
    .unless (eq (at_ pPaySol) 0) <| .all [
      countAsset (acct 7) v dK (at_ pLam0) (at_ pPaySol),
      putName 1 "SSQEPRGS",
      hash (lit bItem) [(lit (nameAt 1), 8), (dK, 32), (lit pNonce, 8)],
      zero 32 (lit pTmp),
      emitReceipt (acct 6) dSaltSol v (rcpt + lit aKey) (lit pTx) (lit bItem) (lit pTmp) dTo_ 0 (at_ pPaySol)],
    -- Emit SPL receipt & increment per-asset `SSQECNT0` (`SSQECNTK`) when `payTok > 0`.
    .unless (eq (at_ pPayTok) 0) <| .all [
      putName 1 "SSQECNTK",
      hash (lit pCntName) [(lit (nameAt 1), 8), (dK, 32), (lit pMint, 32)],
      countAsset (acct 9) v (lit pCntName) (at_ pTok0) (at_ pPayTok),
      putName 1 "SSQEPRGT",
      hash (lit bItem) [(lit (nameAt 1), 8), (dK, 32), (lit pNonce, 8), (lit pMint, 32)],
      emitReceipt (acct 8) dSaltTok v (rcpt + lit aKey) (lit pTx) (lit bItem) (lit pMint) dTo_ (at_ pDec) (at_ pPayTok)],
    -- Refund turn-lease bond (or award expired bond) after all `create` CPIs, and reset miss streak.
    .unless (eq (at_ pBond) 0) <| .all [
      debit 1727 ps (at_ pBond),
      credit 1727 payer (at_ pBond),
      zero 32 ps psLockPayer,
      .st .b8 ps psLockUntil 0,
      .st .b8 ps psLockBond 0],
    .st .b8 ps psMisses 0]

/-! ## Opcode 38: `receipt` (crash-safe receipt re-emission from `LegVoucher`) -/

/-- Accounts (5): `0: payer (signer, rw)`, `1: legVoucher PDA (ro)`, `2: receipt PDA (rw)`,
`3: vault (ro)`, `4: System (ro)`.
Data (`218` bytes): `[0] op=38`, `[1..9] salt`, `[9..177] pins (168)`, `[177..209] k (32)`,
`[209..217] nonce (8)`, `[217] is_token (0|1)`. -/
def receipt_ : Stm :=
  let lv := acct 1
  let dst := acct 2
  let v := acct 3
  let dSalt := ixd + 1
  let dPins_ := ixd + 9
  let dK := ixd + 177
  let dNonce := ixd + 209
  let dIsTok := ixd + 217
  let lvSeeds : List (E × E) := [(lit (nameAt 0), 8), (v + lit aKey, 32), (v + lit (aData + Clean.v3StateRoot), 32), (dK, 32), (dNonce, 8)]
  .all [
    must 1745 (eq (at_ countAt) 5),
    must 1745 (eq ixl 218),
    signer 1745 (acct 0),
    isSystem 1745 (acct 4),
    checkFrozenPinnedVault v dPins_,
    owned 1746 lv,
    must 1746 (eq (w8 lv aLen) (lit legVoucherLen)),
    must 1746 (eq (w8 lv lvTag) (.lit (word legTag))),
    putName 0 legTag, findPda lvSeeds, isPda 1746 lv,
    put pMode (w1 dIsTok), must 1747 (le (at_ pMode) 1),
    zero 32 (lit pTmp),
    .ite (eq (at_ pMode) 0)
      (.all [
        put pPaySol (w8 lv lvPaySol), must 1748 (ne (at_ pPaySol) 0),
        putName 1 "SSQEPRGS",
        hash (lit bItem) [(lit (nameAt 1), 8), (dK, 32), (dNonce, 8)],
        emitReceipt dst dSalt v (lv + lit aKey) (lit pTmp) (lit bItem) (lit pTmp) (lv + lit lvTo) 0 (at_ pPaySol)])
      (.all [
        put pPayTok (w8 lv lvPayTok), must 1748 (ne (at_ pPayTok) 0),
        putName 1 "SSQEPRGT",
        hash (lit bItem) [(lit (nameAt 1), 8), (dK, 32), (dNonce, 8), (lv + lit lvMint, 32)],
        emitReceipt dst dSalt v (lv + lit aKey) (lit pTmp) (lit bItem) (lv + lit lvMint) (lv + lit lvTo) (w8 lv lvDecimals) (at_ pPayTok)])]

end SolanaLift.Shown.EscapeItem.ProgramOut
