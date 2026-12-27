-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Emitted
import SolanaLift.Vault.TokenProgram
import SolanaLift.Vault.Invokes

/-!
# Clean-Slate 7-Instruction L1 Custody Program (`vault_node.so`, `SolanaLift.Vault.Clean`)

Implements the 7-opcode non-reentrant Solana² L1 custody vault (`[1, 2, 3, 4, 5, 6, 7]`):
1. `OP_INIT_VAULT (1)` — Creates the 424-byte `Vault` PDA (`[b"SSQVAULT", authority, namespace]`), with the fee of a
   forced entry (`forced_fee`, at most `2^32` lamports) and the length of a seal window (`seal_window_log2 <= 8`).
   A vault stays shorter than a receipt (448 bytes at least), so no vault is taken for one.
2. `OP_ENQUEUE (2)` — Appends a SOL (`mint == [0; 32]`) or SPL Token / Token-2022 (`mint != [0; 32]`)
   `InboxRecord` PDA (`[b"SSQINBOX", vault, seq_le8]`) of an amount below `2^62`, auto-initializing the canonical reserve ATA
   `[b"SSQRESRV", vault, mint]` on first deposit and recording only the spendable reserve delta after any Token-2022 withheld fee.
   A deposit (`kind == 0`) pays nothing more. A forced entry (`kind >= 1`) pays `forced_fee` lamports into its own record,
   which holds them beside its rent. A sealed entry (`kind == 3`, where `seal_window_log2 != 0`) begins
   `window_le8 || epoch_le8` with `window == Clock::slot >> seal_window_log2` and `epoch == vault.epoch`. The vault checks these two words.
3. `OP_SETTLE (3)` — Verifies an external `>= 448`-byte `VerifiedReceipt` (`status == 2`,
   owner and circuit approved under `vault.vk_hash`), monotonic non-suicidal `l1_ref_slot`
   (`last_l1_ref_slot <= l1_ref_slot <= Clock::slot` and `< next_record.posted_slot + lag_slots`),
   Stage-2 `force_window` permissionless self-propose (`proved_committee_root == [0; 32]`), optional
   `SSQROT01` committee/epoch-key rotation (only of a settlement that names the vault's committee), and creates
   `BatchOutbox` `[b"SSQOUTBX", vault, batch_seq_le8]`.
4. `OP_CLAIM_EXIT (4)` — Verifies an 11-level `SSQEXIT3`/`SSQENOD3` Keccak Merkle path against
   `BatchOutbox.exits_merkle_root`, marks bit `exit_idx` claimed FIRST, pays SOL / SPL `TransferChecked`
   (with exact reserve delta `pre - post == amount`) / zero-CPI `[b"SSQTRAMP", vault]` signer check
   on call exits (or direct recovery from a frozen vault), and closes `BatchOutbox` to `opener` once `claimed_count == exits_count`.
5. `OP_CLOSE_CONSUMED_INBOX (5)` — Refunds `InboxRecord` rent to `refund_to` once `seq < vault.consumed_seq`. The fee of
   a forced entry goes to the fourth account: whoever closes the record of an entry that a settlement took has its
   fee. Settlement does not reserve this fee for the settler.
6. `OP_RECLAIM_UNCONSUMED_INBOX (6)` — Freezes `vault` once `Clock::slot > last_settle_slot + wind_slots`
   (or when already frozen), refunds SOL or SPL `TransferChecked` for `seq >= consumed_seq`, and closes `InboxRecord`
   to `refund_to`, the fee of a forced entry with its rent.
7. `OP_ESCAPE_FROZEN (7)` — Freezes `vault` past `wind_slots` (or when already frozen), verifies an
   external `EscapeReceipt` (of the program that `vault.escape_vk_hash` names under `SSQEVK01`, at `vault.state_root`), creates the
   16-byte `[b"SSQESCAP", vault, escape_item_id]` nullifier PDA FIRST, and pays SOL or SPL `TransferChecked`.
-/

namespace SolanaLift.Vault.Clean
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false

/-! ## Opcodes & Fixed Layout Constants -/

def opInitVault : Nat := 1
def opEnqueue : Nat := 2
def opSettle : Nat := 3
def opClaimExit : Nat := 4
def opCloseConsumedInbox : Nat := 5
def opReclaimUnconsumedInbox : Nat := 6
def opEscapeFrozen : Nat := 7

def vaultV3Len : Nat := 424
def inboxHeaderLen : Nat := 200
/-- A sealed body of about 1.6 kB and its envelope, in one 4,096-byte transaction. -/
def maxPayloadLen : Nat := 3584
def outboxLen : Nat := 344
def exitDepth : Nat := 11
def maxExits : Nat := 2048
def escapeNullifierLen : Nat := 16
def receiptMinLen : Nat := 448
def maxWindSlots : Nat := 2 ^ 26

def initVaultIxLen : Nat := 290
def enqueueHeaderIxLen : Nat := 113
def settleRotIxLen : Nat := 65
def claimExitIxLen : Nat := 481

-- `Vault` v3 byte offsets (424 bytes, including packed clock and fee fields).
def v3Authority : Nat := 8
def v3Namespace : Nat := 40
def v3Decider : Nat := 72
def v3Trampoline : Nat := 104
def v3VkHash : Nat := 136
def v3EscapeVkHash : Nat := 168
def v3CommitteeRoot : Nat := 200
def v3EpochEncKey : Nat := 232
def v3StateRoot : Nat := 264
def v3Epoch : Nat := 296
def v3BatchSeq : Nat := 304
def v3InboxSeq : Nat := 312
def v3InboxChain : Nat := 320
def v3ConsumedSeq : Nat := 352
def v3LastL1RefSlot : Nat := 360
def v3LastSettleSlot : Nat := 368
def v3LagSlots : Nat := 376
/-- High bit (bit 63) of `v3LagSlots`, set only at `OP_INIT_VAULT` (immutable thereafter).
When `0` (default and all existing vaults), `OP_ENQUEUE` refuses native (`mint == [0; 32]`)
forced public calls (`kind == 1`); when `1`, native `kind == 1` is admitted under the
1-signer legacy-message checks. Minted token records (`mint != [0; 32]`) are unaffected. -/
def flagAllowForcedPublicTx : UInt64 := 0x8000000000000000
def lagSlotsMask : UInt64 := 0x7fffffffffffffff
def v3ForceWindow : Nat := 384
def v3WindSlots : Nat := 392
def v3SolReserve : Nat := 400
def v3Bump : Nat := 408
def v3Frozen : Nat := 409
/-- Lamports a forced entry pays, at most `maxForcedFee`: the low seven bytes of the word at 416. -/
def v3ForcedFee : Nat := 416
/-- A sealed entry names the window `Clock::slot >> seal_window_log2`; at most 8, and 0 where the vault asks no window.
One byte, the last of the fee's word. -/
def v3SealWindowLog2 : Nat := 423
def maxForcedFee : UInt64 := 0x100000000
-- Bytes 410..415 store the inbox clock in the high 48 bits of the same word.
def maxProgressSlot : UInt64 := 0xffffffffffff

-- `InboxRecord` v3 byte offsets (200 + payload_len bytes).
def inSeq : Nat := 8
def inPostedSlot : Nat := 16
def inMint : Nat := 24
def inAmount : Nat := 56
def inRefundTo : Nat := 64
def inL2Recipient : Nat := 96
def inKindAndDecimals : Nat := 128
def inDecimalsByte : Nat := 132
def inPayloadHash : Nat := 136
def inChain : Nat := 168
def inPayload : Nat := 200

-- `OP_ENQUEUE (2)` calldata: the kind at 105, the decimals at 109.
def eqKind : Nat := 105

-- `BatchOutbox` v3 byte offsets (344 bytes).
def obMerkleRoot : Nat := 8
def obOpener : Nat := 40
def obExitsCount : Nat := 72
def obClaimedCount : Nat := 80
def obBitmap : Nat := 88

-- `OP_CLAIM_EXIT (4)` calldata byte offsets (481 bytes).
def cxBatchSeq : Nat := 1
def cxExitIdx : Nat := 9
def cxMint : Nat := 17
def cxAmount : Nat := 49
def cxDecimals : Nat := 57
def cxRecipient : Nat := 65
def cxCallHash : Nat := 97
def cxSiblings : Nat := 129

-- SPL Token / Token-2022 constants.
def tTransferChecked : Nat := 12
def tGetAccountDataSize : Nat := 21
def sysGetReturnData : UInt32 := 0x5d2245e4
def tkMint : Nat := 0
def tkOwner : Nat := 32
def tkAmount : Nat := 64
def tkState : Nat := 108
def mintDecimalsOff : Nat := 44
def mintInitOff : Nat := 45
def tokenMinLen : Nat := 165
def mintMinLen : Nat := 82

/-! ## Handler Scratch Heap (`own + 2048 ..`, disjoint from `shared` & `tokenAt`) -/

def cBase : Nat := own + 2048
def cVault : Nat := cBase
def cPayer : Nat := cBase + 8
def cRec : Nat := cBase + 16
def cOutbox : Nat := cBase + 24
def cDest : Nat := cBase + 32
def cOpener : Nat := cBase + 40
def cReserve : Nat := cBase + 48
def cMintAcct : Nat := cBase + 56
def cTokProg : Nat := cBase + 64
def cWhich : Nat := cBase + 72
def cAmount : Nat := cBase + 80
def cDecimals : Nat := cBase + 88
def cSeq : Nat := cBase + 96
def cNow : Nat := cBase + 104
def cPreBal : Nat := cBase + 112
def cPostBal : Nat := cBase + 120
def cAccSize : Nat := cBase + 128
def cRetLen : Nat := cBase + 136
def cRetBuf : Nat := cBase + 144
def cRetProg : Nat := cBase + 152
def cLevel : Nat := cBase + 184
def cIdx : Nat := cBase + 192
def cSibPtr : Nat := cBase + 200
def cExitsCnt : Nat := cBase + 208
def cSolTot : Nat := cBase + 216
def cConsTo : Nat := cBase + 224
def cRefSlot : Nat := cBase + 232
def cByteOff : Nat := cBase + 240
def cBitMask : Nat := cBase + 248
def cClaimed : Nat := cBase + 256
def cNeedInit : Nat := cBase + 264
def cDigest1 : Nat := cBase + 272
def cDigest2 : Nat := cBase + 304
def cEffRecip : Nat := cBase + 336
def cForcedFee : Nat := cBase + 368

example : tokenAt + 32 ≤ cBase ∧ cForcedFee + 64 ≤ heap + 32768 := by decide

/-! ## Low-Depth Helpers & Token / Reserve Primitives -/

/-- Left-associative 4-word OR (`need = 1` when `a` has `need = 0`): nonzero iff the 32 bytes at `a + o` are nonzero. -/
def any32 (a : E) (o : Nat) : E :=
  .bin .or (.bin .or (.bin .or (w8 a o) (w8 a (o + 8))) (w8 a (o + 16))) (w8 a (o + 24))

/-- Nonzero iff all 32 bytes at `a + o` are `0xFF` (`SETTLER_SENTINEL`). -/
def isAllFf32 (a : E) (o : Nat) : Test :=
  let m : E := .lit 0xffffffffffffffff
  eq (.bin .and (.bin .and (.bin .and (w8 a o) (w8 a (o + 8))) (w8 a (o + 16))) (w8 a (o + 24))) m

def vf (v : E) (o : Nat) : E := w8 v (aData + o)

def lagSlots (v : E) : E := .bin .and (vf v v3LagSlots) (.lit lagSlotsMask)

def lastInboxProgressSlot (v : E) : E := .bin .rsh (vf v v3Bump) 16

/-- Keep the bump and frozen flag intact. Never truncate an out-of-range slot. -/
def stampInboxProgress (v : E) : Stm := .all [
  must 113 (le (at_ cNow) (.lit maxProgressSlot)),
  .st .b8 v (aData + v3Bump)
    (.bin .or (.bin .and (vf v v3Bump) 0xffff) (.bin .lsh (at_ cNow) 16))]

/-- Compare against the old cursor, before the settlement advances it. -/
def updateInboxProgress (v : E) : Stm :=
  .ite (lt (vf v v3ConsumedSeq) (at_ cConsTo)) (stampInboxProgress v)
    (.ite (eq (at_ cConsTo) (vf v v3InboxSeq)) (stampInboxProgress v) .skip)

/-- Verify `v` is a 424-byte `Vault` owned by `pid` with magic `SSQVAULT` and clean flag bytes. -/
def isCleanVault (v : E) : Stm := .all [
  owned 10 v,
  must 11 (eq (w8 v aLen) (lit vaultV3Len)),
  must 12 (eq (w8 v aData) (.lit (word "SSQVAULT")))]

def isLiveCleanVault (v : E) : Stm := .all [
  isCleanVault v,
  must 13 (eq (w1 v (aData + v3Frozen)) 0),
  must 13 (ne (w1 v aWritable) 0)]

/-- Frozen, or past the wind deadline. -/
def checkFrozenOrPastWind (v : E) : Stm := .all [
  must 14 (le (w1 v (aData + v3Frozen)) 1),
  .unless (eq (w1 v (aData + v3Frozen)) 1) <| .all [
    clock,
    must 15 (le (vf v v3LastSettleSlot) (.lit 0xffffffffffffffff - vf v v3WindSlots)),
    must 16 (lt (vf v v3LastSettleSlot + vf v v3WindSlots) slotNow)]]

/-- Reclaim and escape latch the freeze, preventing further settlements. -/
def ensureFrozenOrPastWind (v : E) : Stm := .all [
  isCleanVault v,
  must 14 (ne (w1 v aWritable) 0),
  checkFrozenOrPastWind v,
  .st .b1 v (aData + v3Frozen) 1]

/-- `Vault` v3 PDA signing seeds (`[b"SSQVAULT", authority, namespace, bump]` at `v3Bump = 408`). -/
def cleanVaultSeeds (v : E) : Stm :=
  let s (i : Nat) (a n : E) : Stm := .st .b8 (lit seedsAt) (16 * i) a ++ .st .b8 (lit seedsAt) (16 * i + 8) n
  .all [
    s 0 (v + lit aData) 8,
    s 1 (v + lit (aData + v3Authority)) 32,
    s 2 (v + lit (aData + v3Namespace)) 32,
    s 3 (v + lit (aData + v3Bump)) 1]

/-- Identify whether `progAcct.key` is classic `SPL Token` (`1`) or `Token-2022` (`2`). -/
def identifyTokenProgram (r : Nat) (progAcct : E) : Stm :=
  put cWhich 0 ++
  (.all <| Crossing.tokenKeys.zipIdx.map fun (k, j) =>
    let d (i : Nat) : E := .bin .xor (w8 progAcct (aKey + 8 * i)) (.lit (k.getD i 0))
    .unless (ne (.bin .or (.bin .or (.bin .or (d 0) (d 1)) (d 2)) (d 3)) 0) (put cWhich (lit (j + 1)))) ++
  must r (ne (at_ cWhich) 0)

def byTokenWhich (s : List UInt64 → Stm) : Stm :=
  .all <| Crossing.tokenKeys.zipIdx.map fun (k, j) =>
    .unless (ne (at_ cWhich) (lit (j + 1))) (s k)

/-- Invoke SPL Token / Token-2022 `TransferChecked` (tag `12`: `[12, amount_le8, decimals_u8]`,
4 accounts `[src, mint, dst, auth]`), optionally signed by `vault` PDA seeds. -/
def transferChecked (src mint dst auth amount decimals : E) (vaultSigned : Bool) : Stm :=
  byTokenWhich fun key => .all [
    tokenId key,
    ixAccount 0 src true false,
    ixAccount 1 mint false false,
    ixAccount 2 dst true false,
    ixAccount 3 auth false true,
    .st .b1 (lit ixData) 0 (lit tTransferChecked),
    .st .b8 (lit ixData) 1 amount,
    .st .b1 (lit ixData) 9 decimals,
    if vaultSigned then cleanVaultSeeds auth else .skip,
    invoke (lit tokenAt) 4 10 (if vaultSigned then some 4 else none)]

/-- Verify `mintAcct` is owned by `tokProg`, `len >= 82`, initialized, matches `mintKeyPtr`, and has `decimals`. -/
def checkMintAcct (r : Nat) (mintAcct tokProg mintKeyPtr decimals : E) : Stm := .all [
  same r 32 mintAcct mintKeyPtr aKey 0,
  same r 32 mintAcct tokProg aOwner aKey,
  must r (.mk .ge (w8 mintAcct aLen) (lit mintMinLen)),
  must r (eq (w1 mintAcct (aData + mintDecimalsOff)) decimals),
  must r (eq (w1 mintAcct (aData + mintInitOff)) 1)]

/-- Verify `ata` is an initialized token account owned by `tokProg` for `(mintKeyPtr, expectedOwnerPtr)`. -/
def checkInitializedAta (r : Nat) (ata tokProg mintKeyPtr expectedOwnerPtr : E) : Stm := .all [
  notOurs r ata,
  same r 32 ata tokProg aOwner aKey,
  must r (.mk .ge (w8 ata aLen) (lit tokenMinLen)),
  same r 32 ata mintKeyPtr (aData + tkMint) 0,
  same r 32 ata expectedOwnerPtr (aData + tkOwner) 0,
  must r (eq (w1 ata (aData + tkState)) 1)]

/-- Ensure canonical reserve ATA `[b"SSQRESRV", vault, mint]` exists (auto-creating and initializing via
`InitializeAccount3 (18)` on first deposit when `len == 0 && owner == [0; 32]`) and is owned by `vault`. -/
def ensureReserveAta (payer v reserve mintAcct tokProg : E) (allowCreate : Bool) : Stm :=
  let seeds : List (E × E) := [(lit (nameAt 0), 8), (v + lit aKey, 32), (mintAcct + lit aKey, 32)]
  .all [
    putName 0 "SSQRESRV",
    if allowCreate then .all [
      put cNeedInit 0,
      .unless (ne (w8 reserve aLen) 0) <| .unless (ne (any32 reserve aOwner) 0) <| put cNeedInit 1,
      .unless (ne (at_ cNeedInit) 1) <| .all [
        put cAccSize (lit tokenMinLen),
        .unless (ne (at_ cWhich) 2) <| .all [
          tokenId token22Key,
          ixAccount 0 mintAcct false false,
          .st .b1 (lit ixData) 0 (lit tGetAccountDataSize),
          invoke (lit tokenAt) 1 1 none,
          .ask sysGetReturnData [lit cRetBuf, 8, lit cRetProg] cRetLen,
          must 140 (eq (at_ cRetLen) 8),
          same 141 32 (lit cRetProg) tokProg 0 aKey,
          put cAccSize (at_ cRetBuf),
          must 142 (le (lit tokenMinLen) (at_ cAccSize)),
          must 142 (le (at_ cAccSize) 1024)],
        putName 0 "SSQRESRV",
        create payer reserve seeds (at_ cAccSize),
        copy 32 reserve tokProg aOwner aKey,
        must 143 (eq (w8 reserve aLen) (at_ cAccSize)),
        byTokenWhich fun k => newAccount k reserve mintAcct (v + lit aKey)]]
    else .skip,
    putName 0 "SSQRESRV",
    findPda seeds,
    isPda 144 reserve,
    checkInitializedAta 145 reserve tokProg (mintAcct + lit aKey) (v + lit aKey)]

/-- What a forced entry pays. -/
def forcedFee (v : E) : E := .bin .and (vf v v3ForcedFee) (.lit 0x00ffffffffffffff)
def sealWindowLog2 (v : E) : E := w1 v (aData + v3SealWindowLog2)

/-- Debit `amount` native SOL from `v` to `dest`, preserving `v.lamports - amount >= rent_min(424) + v.sol_reserve`. -/
def paySolFromVault (r : Nat) (v dest amount : E) : Stm :=
  .unless (eq amount 0) <| .all [
    rent,
    must r (le amount (w8 v aLamports)),
    must r (le (least (lit vaultV3Len)) (.lit 0xffffffffffffffff - vf v v3SolReserve)),
    must r (le (least (lit vaultV3Len) + vf v v3SolReserve) (w8 v aLamports - amount)),
    debit r v amount,
    credit r dest amount]

/-! ## Subroutine `fExitRoot = 5`: 11-Level `SSQEXIT3` / `SSQENOD3` Keccak Merkle Climb -/

def fExitRoot : Nat := 5

/-- Computes the 160-byte `SSQEXIT3` leaf for `(cVault, ixd[9..129))` and climbs 11 `SSQENOD3` levels into `cDigest1`.
The batch number is not in it: the outbox the root is compared with is already the one of that batch, and a
settlement's statement has no word that could say which number its exit tree was made for. -/
def exitMerkleRootF : Stm := .all [
  putName 0 "SSQEXIT3",
  hash (lit cDigest1) [(lit (nameAt 0), 8), (at_ cVault + lit aKey, 32), (ixd + lit cxExitIdx, 120)],
  putName 1 "SSQENOD3",
  put cIdx (w8 ixd cxExitIdx),
  put cSibPtr (ixd + lit cxSiblings),
  put cLevel 0,
  .loop (.all [
    slicesOf [(lit (nameAt 1), 8), (lit cDigest1, 32), (at_ cSibPtr, 32)],
    .unless (eq (.bin .and (at_ cIdx) 1) 0) <|
      slicesOf [(lit (nameAt 1), 8), (at_ cSibPtr, 32), (lit cDigest1, 32)],
    .sys sysKeccak [lit slices, 3, lit cDigest1],
    put cIdx (.bin .rsh (at_ cIdx) 1),
    put cSibPtr (at_ cSibPtr + 32),
    put cLevel (at_ cLevel + 1)]) (lt (at_ cLevel) (lit exitDepth))]

/-! ## 1. `OP_INIT_VAULT (1)` -/

def initVault : Stm :=
  let payer := acct 0
  let v := acct 1
  let c (n i o : Nat) : Stm := copy n v ixd (aData + o) i
  .all [
    must 100 (eq (at_ countAt) 3),
    must 101 (eq ixl (lit initVaultIxLen)),
    signer 102 payer,
    isSystem 103 (acct 2),
    must 104 (ne payer v),
    -- Mandatory external `decider_program` (`!= [0; 32]`, `!= pid`), `trampoline_program != pid`,
    -- and nonzero `vk_hash` & `escape_vk_hash`.
    nonzero 105 32 ixd 33,
    differ 106 32 ixd pid 33 0,
    differ 107 32 ixd pid 65 0,
    nonzero 108 32 ixd 97,
    nonzero 109 32 ixd 129,
    -- Liveness / wind-out window bounds: low 63 bits of `ixd[257..265)` carry `lag_slots`
    -- (`0 < lag_slots <= MAX_WIND_SLOTS`); bit 63 is `flagAllowForcedPublicTx` (0 = closed by default,
    -- immutable after creation). Reserved bits 27..62 remain rejected by `<= maxWindSlots`.
    must 110 (ne (.bin .and (w8 ixd 257) (.lit lagSlotsMask)) 0),
    must 110 (le (.bin .and (w8 ixd 257) (.lit lagSlotsMask)) (lit maxWindSlots)),
    must 111 (ne (w8 ixd 265) 0),
    must 111 (le (w8 ixd 265) (w8 ixd 273)),
    must 112 (le (w8 ixd 273) (lit maxWindSlots)),
    -- `forced_fee <= 2^32` lamports and `seal_window_log2 <= 8` (0: sealed entries name no window).
    must 114 (le (w8 ixd 281) (.lit maxForcedFee)),
    must 115 (le (w1 ixd 289) 8),
    clock,
    put cNow slotNow,
    putName 0 "SSQVAULT",
    create payer v [(lit (nameAt 0), 8), (payer + lit aKey, 32), (ixd + 1, 32)] (lit vaultV3Len),
    .st .b8 v aData (.lit (word "SSQVAULT")),
    copy 32 v payer (aData + v3Authority) aKey,
    c 32 1 v3Namespace,
    c 32 33 v3Decider,
    c 32 65 v3Trampoline,
    c 32 97 v3VkHash,
    c 32 129 v3EscapeVkHash,
    c 32 161 v3CommitteeRoot,
    c 32 193 v3EpochEncKey,
    c 32 225 v3StateRoot,
    .st .b8 v (aData + v3LastL1RefSlot) (at_ cNow),
    .st .b8 v (aData + v3LastSettleSlot) (at_ cNow),
    c 8 257 v3LagSlots,
    c 8 265 v3ForceWindow,
    c 8 273 v3WindSlots,
    c 8 281 v3ForcedFee,
    .st .b1 v (aData + v3SealWindowLog2) (w1 ixd 289),
    .st .b1 v (aData + v3Bump) (w1 (lit bumpAt)),
    stampInboxProgress v]

/-! ## 2. `OP_ENQUEUE (2)` -/

/-- The mint and reserve layouts of `Cpi.MappedFee.mintRate` and the canonical
`TransferFeeAmount` account made by `ensureReserveAta`. The clock names the
active schedule. Split the gross amount at 10,000 before multiplying so even
a deposit just below 2^62 needs only word arithmetic. -/
def cFee : Nat := cBase + 400
def cBps : Nat := cBase + 408
def cMaximum : Nat := cBase + 416
def cHeld : Nat := cBase + 424
example : cForcedFee + 8 ≤ cFee := by decide
example : cHeld + 8 ≤ heap + 32768 := by decide

def predictWithheld : Stm :=
  let mint := at_ cMintAcct
  let reserve := at_ cReserve
  let rate (off : Nat) := put cMaximum (vf mint (off + 8)) ++ put cBps (w2 mint (aData + off + 16))
  .all [
    put cFee 0,
    .unless (ne (at_ cWhich) 2) <|
      .unless (ne (w8 mint aLen) 278) <| .all [
        must 228 (eq (w1 mint (aData + 165)) 1),
        must 228 (eq (w2 mint (aData + 166)) 1),
        must 228 (eq (w2 mint (aData + 168)) 108),
        must 228 (eq (w8 reserve aLen) 178),
        must 228 (eq (w1 reserve (aData + 165)) 2),
        must 228 (eq (w2 reserve (aData + 166)) 2),
        must 228 (eq (w2 reserve (aData + 168)) 8),
        put cHeld (vf reserve 170),
        .ite (lt (w8 (lit clockAt) 16) (vf mint 260)) (rate 242) (rate 260),
        must 228 (le (at_ cBps) 10000),
        put cFee (.bin .mul (.bin .div (at_ cAmount) 10000) (at_ cBps)),
        put cFee (at_ cFee + .bin .div ((.bin .mul (.bin .mod (at_ cAmount) 10000) (at_ cBps) : E) + 9999) 10000),
        .unless (le (at_ cFee) (at_ cMaximum)) (put cFee (at_ cMaximum))]]

/-- A sealed entry names the window of this slot and the vault's epoch: the clock is its ticket. `cNow` holds the slot. -/
def sealedGate (v : E) : Stm := .all [
  must 232 (le (lit (enqueueHeaderIxLen + 16)) ixl),
  must 233 (eq (w8 ixd enqueueHeaderIxLen) (.bin .rsh (at_ cNow) (sealWindowLog2 v))),
  must 234 (eq (w8 ixd (enqueueHeaderIxLen + 8)) (vf v v3Epoch))]

/-- Asked of a sealed entry (`kind == 3`) of a vault that names a window length. -/
def enqueueSealedGate (v : E) : Stm :=
  .unless (ne (w4 ixd eqKind) 3) <| .unless (eq (sealWindowLog2 v) 0) <| sealedGate v

def enqueue : Stm :=
  let payer := acct 0
  let v := acct 1
  let r := acct 2
  .all [
    need 200 [eq (at_ countAt) 4, eq (at_ countAt) 8],
    must 201 (le (lit enqueueHeaderIxLen) ixl),
    must 201 (le ixl (lit (enqueueHeaderIxLen + maxPayloadLen))),
    signer 202 payer,
    isSystem 203 (acct 3),
    isLiveCleanVault v,
    -- A native public post (`mint == [0; 32]`, `kind == 1`) requires the vault's creation-time
    -- `flagAllowForcedPublicTx` bit (bit 63 of `v3LagSlots`) and carries a bare legacy message
    -- whose first (and only) signer equals `payer` and `l2_recipient`. A mint always selects
    -- the token path, regardless of the record tag or this bit.
    .ite (eq (w4 ixd 105) 1)
      (.ite (eq (any32 ixd 1) 0) (.all [
        must 202 (ne (.bin .and (vf v v3LagSlots) (.lit flagAllowForcedPublicTx)) 0),
        must 202 (le (lit (enqueueHeaderIxLen + 36)) ixl),
        must 202 (eq (w1 ixd enqueueHeaderIxLen) 1),
        must 202 (eq (w1 ixd (enqueueHeaderIxLen + 1)) 0),
        must 202 (ne (w1 ixd (enqueueHeaderIxLen + 3)) 0),
        must 202 (lt (w1 ixd (enqueueHeaderIxLen + 3)) 128),
        same 202 32 ixd payer 73 aKey,
        same 202 32 ixd payer (enqueueHeaderIxLen + 4) aKey
      ]) .skip) .skip,
    Crossing.apart 204 [(0, 1), (0, 2), (1, 2)],
    differ 205 32 ixd v 41 aKey,
    -- `kind <= 3` and `pad3 == [0; 3]`.
    must 206 (le (w4 ixd eqKind) 3),
    must 207 (eq (w2 ixd 110) 0),
    must 207 (eq (w1 ixd 112) 0),
    put cSeq (vf v v3InboxSeq),
    must 208 (ne (at_ cSeq) (.lit 0xffffffffffffffff)),
    put cAmount (w8 ixd 33),
    -- The ledger's deposit steps take an amount below `2^62` for granted. A token's supply may be more.
    must 209 (lt (at_ cAmount) (.lit 0x4000000000000000)),
    put cDecimals (w1 ixd 109),
    clock,
    put cNow slotNow,
    enqueueSealedGate v,
    -- Compute `payload_hash = Keccak256(b"SSQPLD01" || payload)`.
    putName 0 "SSQPLD01",
    hash (lit cDigest1) [(lit (nameAt 0), 8), (ixd + lit enqueueHeaderIxLen, ixl - lit enqueueHeaderIxLen)],
    -- Create `InboxRecord` (`200 + payload_len` bytes) at `[b"SSQINBOX", vault, seq_le8]`.
    putName 0 "SSQINBOX",
    create payer r [(lit (nameAt 0), 8), (v + lit aKey, 32), (lit cSeq, 8)] (lit inboxHeaderLen + (ixl - lit enqueueHeaderIxLen)),
    .st .b8 r aData (.lit (word "SSQINBOX")),
    .st .b8 r (aData + inSeq) (at_ cSeq),
    .st .b8 r (aData + inPostedSlot) (at_ cNow),
    copy 32 r ixd (aData + inMint) 1,
    .st .b8 r (aData + inAmount) (at_ cAmount),
    copy 32 r ixd (aData + inRefundTo) 41,
    copy 32 r ixd (aData + inL2Recipient) 73,
    .st .b8 r (aData + inKindAndDecimals) (w8 ixd 105),
    copy 32 r (lit cDigest1) (aData + inPayloadHash) 0,
    .unless (eq ixl (lit enqueueHeaderIxLen)) <|
      copyN (r + lit (aData + inPayload)) (ixd + lit enqueueHeaderIxLen) (ixl - lit enqueueHeaderIxLen),
    -- Native SOL (`mint == [0; 32]`) vs SPL Token / Token-2022 (`mint != [0; 32]`) custody move.
    .ite (eq (any32 ixd 1) 0)
      (.all [
        must 210 (eq (at_ countAt) 4),
        must 211 (eq (at_ cDecimals) 0),
        .unless (eq (at_ cAmount) 0) <| .all [
          must 212 (le (at_ cAmount) (.lit 0xffffffffffffffff - vf v v3SolReserve)),
          put cPreBal (w8 v aLamports),
          transfer payer v (at_ cAmount),
          put cPostBal (w8 v aLamports),
          must 213 (le (at_ cPreBal) (at_ cPostBal)),
          must 213 (eq (at_ cPostBal - at_ cPreBal) (at_ cAmount)),
          .st .b8 v (aData + v3SolReserve) (vf v v3SolReserve + at_ cAmount)]])
      (.all [
        must 220 (eq (at_ countAt) 8),
        Crossing.apart 221 [(4, 6), (6, 1), (6, 2), (5, 6), (4, 1), (4, 2)],
        put cMintAcct (acct 5),
        put cReserve (acct 6),
        put cTokProg (acct 7),
        identifyTokenProgram 222 (at_ cTokProg),
        checkMintAcct 223 (at_ cMintAcct) (at_ cTokProg) (ixd + 1) (at_ cDecimals),
        ensureReserveAta payer v (at_ cReserve) (at_ cMintAcct) (at_ cTokProg) true,
        .unless (eq (at_ cAmount) 0) <| .all [
          notOurs 224 (acct 4),
          same 225 32 (acct 4) (at_ cTokProg) aOwner aKey,
          must 226 (.mk .ge (w8 (acct 4) aLen) (lit tokenMinLen)),
          same 227 32 (acct 4) (ixd + 1) (aData + tkMint) 0,
          predictWithheld,
          put cPreBal (w8 (at_ cReserve) (aData + tkAmount)),
          transferChecked (acct 4) (at_ cMintAcct) (at_ cReserve) payer (at_ cAmount) (at_ cDecimals) false,
          put cPostBal (w8 (at_ cReserve) (aData + tkAmount)),
          must 228 (le (at_ cPreBal) (at_ cPostBal)),
          must 228 (eq (at_ cPostBal - at_ cPreBal) (at_ cAmount - at_ cFee)),
          .unless (eq (at_ cFee) 0) <| .all [
            must 228 (le (at_ cHeld) (vf (at_ cReserve) 170)),
            must 228 (eq (vf (at_ cReserve) 170 - at_ cHeld) (at_ cFee)),
            .st .b8 r (aData + inAmount) (at_ cPostBal - at_ cPreBal)]]]),
    -- A forced entry carries its fee: its record holds it beside the rent until the entry is taken or given back.
    .unless (eq (w4 ixd eqKind) 0) <| .all [
      put cForcedFee (forcedFee v),
      .unless (eq (at_ cForcedFee) 0) <| .all [
        put cPreBal (w8 r aLamports),
        transfer payer r (at_ cForcedFee),
        put cPostBal (w8 r aLamports),
        must 252 (le (at_ cPreBal) (at_ cPostBal)),
        must 252 (eq (at_ cPostBal - at_ cPreBal) (at_ cForcedFee))]],
    -- Compute `chain = Keccak256(b"SSQILNK1" || prev_inbox_chain (32) || record[8..168] (160))`.
    putName 0 "SSQILNK1",
    hash (lit cDigest2) [(lit (nameAt 0), 8), (v + lit (aData + v3InboxChain), 32), (r + lit (aData + 8), 160)],
    copy 32 r (lit cDigest2) (aData + inChain) 0,
    .st .b8 v (aData + v3InboxSeq) (at_ cSeq + 1),
    copy 32 v (lit cDigest2) (aData + v3InboxChain) 0]

/-! ## 3. `OP_SETTLE (3)` -/

/-- Verify `recAcct` is `InboxRecord(expectedSeq)` of `v`. -/
def checkInboxRecordAt (r : Nat) (v recAcct : E) (seqSlot : Nat) : Stm := .all [
  owned r recAcct,
  must r (.mk .ge (w8 recAcct aLen) (lit inboxHeaderLen)),
  must r (eq (w8 recAcct aData) (.lit (word "SSQINBOX"))),
  must r (eq (w8 recAcct (aData + inSeq)) (at_ seqSlot)),
  putName 0 "SSQINBOX",
  findPda [(lit (nameAt 0), 8), (v + lit aKey, 32), (lit seqSlot, 8)],
  isPda r recAcct]

/-- The optional suffix is a little-endian index, then three siblings, leaf first.
The walk points `pid` at the first byte after the instruction. The old 1/65-byte
messages still authorize only the original verifier. -/
def vkPathLen : Nat := 104

def vkSibling (j : Nat) : E := pid - lit (96 - 32 * j)
def vkIndex : E := w8 (pid - lit vkPathLen) 0

def vkNode (j : Nat) : Stm :=
  let digest := lit cDigest1
  let sib := vkSibling j
  let combine (a b : E) := hash digest [(lit (nameAt 0), 8), (a, 32), (b, 32)]
  .ite (eq (.bin .and vkIndex (lit (2 ^ j))) 0) (combine digest sib) (combine sib digest)

def vkPath : Stm := .ite (lt ixl (lit vkPathLen))
  (same 305 32 (acct 2) (acct 1) aOwner (aData + v3Decider))
  (.all [must 339 (lt vkIndex 8), putName 0 "SSQVKS03", vkNode 0, vkNode 1, vkNode 2])

def settleLength (r base : Nat) : Stm :=
  need r [eq ixl (lit base), eq ixl (lit (base + vkPathLen))]

def settle : Stm :=
  let payer := acct 0
  let v := acct 1
  let rcpt := acct 2
  let ob := acct 3
  .all [
    must 300 (eq (at_ countAt) 7),
    need 301 [eq ixl 1, eq ixl (lit settleRotIxLen), eq ixl (lit (1 + vkPathLen)), eq ixl (lit (settleRotIxLen + vkPathLen))],
    signer 302 payer,
    isSystem 303 (acct 4),
    isLiveCleanVault v,
    must 304 (ne (vf v v3BatchSeq) (.lit 0xffffffffffffffff)),
    -- Verify external `VerifiedReceipt` (`len >= 448`, owner included in the leaf, `status == 2`, 56 guard zero bytes).
    must 306 (.mk .ge (w8 rcpt aLen) (lit receiptMinLen)),
    must 307 (eq (w8 rcpt aData) 2),
    allZero 308 56 rcpt (aData + 392),
    putName 0 "SSQVVK01",
    hash (lit cDigest1) [(lit (nameAt 0), 8), (rcpt + lit aOwner, 32), (rcpt + lit (aData + 8), 32), (rcpt + lit (aData + 136), 32)],
    vkPath,
    same 309 32 (lit cDigest1) v 0 (aData + v3VkHash),
    same 310 32 rcpt v (aData + 136) aKey,
    same 311 32 rcpt v (aData + 168) (aData + v3StateRoot),
    differ 311 32 rcpt rcpt (aData + 200) (aData + 168),
    -- Read `exits_count`, `exits_sol_total`, `consumed_to`, and `l1_ref_slot`.
    must 312 (eq (w4 rcpt (aData + 300)) 0),
    put cExitsCnt (w4 rcpt (aData + 296)),
    must 313 (le (at_ cExitsCnt) (lit maxExits)),
    put cSolTot (w8 rcpt (aData + 304)),
    must 314 (le (at_ cSolTot) (vf v v3SolReserve)),
    put cConsTo (w8 rcpt (aData + 376)),
    must 315 (le (vf v v3ConsumedSeq) (at_ cConsTo)),
    must 315 (le (at_ cConsTo) (vf v v3InboxSeq)),
    clock,
    put cNow slotNow,
    put cRefSlot (w8 rcpt (aData + 384)),
    must 316 (le (vf v v3LastL1RefSlot) (at_ cRefSlot)),
    must 316 (le (at_ cRefSlot) (at_ cNow)),
    -- Committee authorization OR Stage-2 `force_window` permissionless self-propose (`proved_committee_root == [0; 32]`).
    .ite (eq (any32 rcpt (aData + 312)) 0)
      (.all [
        must 317 (le (lastInboxProgressSlot v) (.lit 0xffffffffffffffff - vf v v3ForceWindow)),
        must 317 (lt (lastInboxProgressSlot v + vf v v3ForceWindow) (at_ cNow)),
        must 318 (lt (vf v v3ConsumedSeq) (at_ cConsTo))])
      (same 319 32 rcpt v (aData + 312) (aData + v3CommitteeRoot)),
    -- Verify `consumed_inbox_chain` (`rcpt[344..376)`) at `consumed_to`:
    -- When `consumed_to == vault.consumed_seq` (0 new inbox records consumed), `consumed_inbox_chain == [0; 32]`
    -- and `acct 5` is unused (so closing `InboxRecord(< consumed_seq)` NEVER blocks future settlements!).
    -- When `consumed_to > vault.consumed_seq`, `consumed_to - 1 >= vault.consumed_seq` is guaranteed unclosed.
    .ite (eq (at_ cConsTo) (vf v v3ConsumedSeq))
      (allZero 320 32 rcpt (aData + 344))
      (.ite (eq (at_ cConsTo) (vf v v3InboxSeq))
        (same 321 32 rcpt v (aData + 344) (aData + v3InboxChain))
        (.all [
          put cSeq (at_ cConsTo - 1),
          checkInboxRecordAt 322 v (acct 5) cSeq,
          same 323 32 rcpt (acct 5) (aData + 344) (aData + inChain)])),
    -- Non-suicidal `l1_ref_slot` lag bound whenever unconsumed inbox entries remain (`consumed_to < vault.inbox_seq`).
    .unless (eq (at_ cConsTo) (vf v v3InboxSeq)) <| .all [
      put cSeq (at_ cConsTo),
      checkInboxRecordAt 324 v (acct 6) cSeq,
      must 325 (le (w8 (acct 6) (aData + inPostedSlot)) (.lit 0xffffffffffffffff - lagSlots v)),
      must 326 (lt (at_ cRefSlot) (w8 (acct 6) (aData + inPostedSlot) + lagSlots v))],
    -- Optional epoch / committee rotation (`rcpt[232..264)`).
    .ite (eq (any32 rcpt (aData + 232)) 0)
      (settleLength 327 1)
      (.all [
        -- Only a settlement that names the vault's committee hands over: one of the force window names none.
        must 338 (ne (any32 rcpt (aData + 312)) 0),
        settleLength 328 settleRotIxLen,
        must 329 (ne (vf v v3Epoch) (.lit 0xffffffffffffffff)),
        nonzero 330 32 ixd 1,
        putName 0 "SSQROT01",
        hash (lit cDigest2) [(lit (nameAt 0), 8), (ixd + 1, 32), (ixd + 33, 32)],
        same 331 32 (lit cDigest2) rcpt 0 (aData + 232),
        copy 32 v ixd (aData + v3CommitteeRoot) 1,
        copy 32 v ixd (aData + v3EpochEncKey) 33,
        .st .b8 v (aData + v3Epoch) (vf v v3Epoch + 1)]),
    -- Create `BatchOutbox` PDA `[b"SSQOUTBX", vault, batch_seq_le8]` (using `batch_seq` BEFORE increment) iff `exits_count > 0`.
    put cSeq (vf v v3BatchSeq),
    .ite (eq (at_ cExitsCnt) 0)
      (.all [
        allZero 332 32 rcpt (aData + 264),
        must 333 (eq (at_ cSolTot) 0)])
      (.all [
        must 334 (ne ob v),
        must 334 (ne ob payer),
        putName 0 "SSQOUTBX",
        create payer ob [(lit (nameAt 0), 8), (v + lit aKey, 32), (lit cSeq, 8)] (lit outboxLen),
        .st .b8 ob aData (.lit (word "SSQOUTBX")),
        copy 32 ob rcpt (aData + obMerkleRoot) (aData + 264),
        copy 32 ob rcpt (aData + obOpener) (aData + 104),
        .st .b8 ob (aData + obExitsCount) (at_ cExitsCnt),
        .st .b8 ob (aData + obClaimedCount) 0]),
    -- Advance vault state.
    copy 32 v rcpt (aData + v3StateRoot) (aData + 200),
    .st .b8 v (aData + v3SolReserve) (vf v v3SolReserve - at_ cSolTot),
    updateInboxProgress v,
    .st .b8 v (aData + v3ConsumedSeq) (at_ cConsTo),
    .st .b8 v (aData + v3LastL1RefSlot) (at_ cRefSlot),
    .st .b8 v (aData + v3LastSettleSlot) (at_ cNow),
    .st .b8 v (aData + v3BatchSeq) (at_ cSeq + 1)]

/-! ## 4. `OP_CLAIM_EXIT (4)` -/

/-- Who may claim a call: the vault's trampoline, which signs and then runs the target; or, with four accounts,
anybody, of a frozen vault alone. So nobody skips a call of a vault that may settle again. -/
def claimCallGate : Stm :=
  let v := at_ cVault
  .ite (eq (at_ countAt) 4)
    (must 428 (eq (w1 v (aData + v3Frozen)) 1))
    (.all [
      must 420 (eq (at_ countAt) 5),
      nonzero 423 32 v (aData + v3Trampoline),
      signer 424 (acct 4),
      putName 0 "SSQTRAMP",
      Life.findPdaBy (v + lit (aData + v3Trampoline)) [(lit (nameAt 0), 8), (v + lit aKey, 32)],
      isPda 425 (acct 4)])

/-- A call exit pays only the committed SOL recipient, whoever claims it. -/
def claimCallBranch : Stm :=
  let v := at_ cVault
  let dest := at_ cDest
  .all [
    allZero 421 32 ixd cxMint,
    must 422 (eq (at_ cDecimals) 0),
    claimCallGate,
    same 426 32 dest (lit cEffRecip) aKey 0,
    paySolFromVault 427 v dest (at_ cAmount)]

def claimExit : Stm :=
  let v := at_ cVault
  let ob := at_ cOutbox
  let dest := at_ cDest
  let opener := at_ cOpener
  .all [
    need 400 [eq (at_ countAt) 4, eq (at_ countAt) 5, eq (at_ countAt) 8],
    must 401 (eq ixl (lit claimExitIxLen)),
    put cVault (acct 0),
    put cOutbox (acct 1),
    put cDest (acct 2),
    put cOpener (acct 3),
    isCleanVault v,
    must 402 (ne (w1 v aWritable) 0),
    owned 403 ob,
    must 404 (eq (w8 ob aLen) (lit outboxLen)),
    must 404 (eq (w8 ob aData) (.lit (word "SSQOUTBX"))),
    must 405 (ne (w1 ob aWritable) 0),
    must 405 (ne (w1 dest aWritable) 0),
    must 405 (ne (w1 opener aWritable) 0),
    Crossing.apart 406 [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3)],
    putName 0 "SSQOUTBX",
    findPda [(lit (nameAt 0), 8), (v + lit aKey, 32), (ixd + lit cxBatchSeq, 8)],
    isPda 407 ob,
    same 408 32 opener ob aKey (aData + obOpener),
    put cExitsCnt (w8 ob (aData + obExitsCount)),
    must 409 (ne (at_ cExitsCnt) 0),
    must 409 (le (at_ cExitsCnt) (lit maxExits)),
    must 410 (lt (w8 ixd cxExitIdx) (at_ cExitsCnt)),
    put cAmount (w8 ixd cxAmount),
    put cDecimals (w8 ixd cxDecimals),
    -- Verify 11-level `SSQEXIT3`/`SSQENOD3` Keccak Merkle proof against `BatchOutbox.exits_merkle_root`.
    .call fExitRoot,
    same 411 32 (lit cDigest1) ob 0 (aData + obMerkleRoot),
    -- CHECK & SET BITMAP FIRST (before any lamport or token movement!).
    put cByteOff (lit (aData + obBitmap) + .bin .rsh (w8 ixd cxExitIdx) 3),
    put cBitMask (.bin .lsh 1 (.bin .and (w8 ixd cxExitIdx) 7)),
    must 412 (eq (.bin .and (w1 (ob + at_ cByteOff)) (at_ cBitMask)) 0),
    .st .b1 (ob + at_ cByteOff) 0 (.bin .or (w1 (ob + at_ cByteOff)) (at_ cBitMask)),
    put cClaimed (w8 ob (aData + obClaimedCount) + 1),
    must 413 (le (at_ cClaimed) (at_ cExitsCnt)),
    .st .b8 ob (aData + obClaimedCount) (at_ cClaimed),
    -- Resolve `SETTLER_SENTINEL` (`[0xFF; 32]`) to `BatchOutbox.opener` for value exits and four-account recovery.
    copy 32 (lit cEffRecip) ixd 0 cxRecipient,
    .ite (isAllFf32 ixd cxRecipient)
      (.all [
        need 414 [eq (any32 ixd cxCallHash) 0, eq (at_ countAt) 4],
        copy 32 (lit cEffRecip) ob 0 (aData + obOpener)])
      .skip,
    -- Dispatch payout: call exit (`call_hash != 0`) vs native SOL (`mint == 0`) vs SPL `TransferChecked`.
    .ite (ne (any32 ixd cxCallHash) 0)
      claimCallBranch
      (.ite (eq (any32 ixd cxMint) 0)
        (.all [
          must 430 (eq (at_ countAt) 4),
          must 431 (eq (at_ cDecimals) 0),
          same 432 32 dest (lit cEffRecip) aKey 0,
          paySolFromVault 433 v dest (at_ cAmount)])
        (.all [
          must 440 (eq (at_ countAt) 8),
          must 441 (le (at_ cDecimals) 255),
          Crossing.apart 442 [(2, 4), (4, 0), (4, 1), (4, 3)],
          put cReserve (acct 4),
          put cMintAcct (acct 5),
          put cTokProg (acct 6),
          identifyTokenProgram 443 (at_ cTokProg),
          checkMintAcct 444 (at_ cMintAcct) (at_ cTokProg) (ixd + lit cxMint) (at_ cDecimals),
          ensureReserveAta v v (at_ cReserve) (at_ cMintAcct) (at_ cTokProg) false,
          checkInitializedAta 445 dest (at_ cTokProg) (ixd + lit cxMint) (lit cEffRecip),
          .unless (eq (at_ cAmount) 0) <| .all [
            put cPreBal (w8 (at_ cReserve) (aData + tkAmount)),
            must 446 (le (at_ cAmount) (at_ cPreBal)),
            transferChecked (at_ cReserve) (at_ cMintAcct) dest v (at_ cAmount) (at_ cDecimals) true,
            put cPostBal (w8 (at_ cReserve) (aData + tkAmount)),
            must 447 (le (at_ cPostBal) (at_ cPreBal)),
            must 447 (eq (at_ cPreBal - at_ cPostBal) (at_ cAmount))]])),
    -- Close `BatchOutbox` to `opener` once all exits have been claimed.
    .unless (ne (at_ cClaimed) (at_ cExitsCnt)) <| close ob opener]

/-! ## 5. `OP_CLOSE_CONSUMED_INBOX (5)` -/

def closeConsumedInbox : Stm :=
  let v := acct 0
  let r := acct 1
  let refund := acct 2
  let taker := acct 3
  .all [
    must 500 (eq (at_ countAt) 4),
    must 501 (eq ixl 1),
    isCleanVault v,
    must 502 (ne (w1 r aWritable) 0),
    must 502 (ne (w1 refund aWritable) 0),
    Crossing.apart 503 [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3)],
    put cSeq (w8 r (aData + inSeq)),
    checkInboxRecordAt 504 v r cSeq,
    must 505 (lt (at_ cSeq) (vf v v3ConsumedSeq)),
    same 506 32 refund r aKey (aData + inRefundTo),
    -- The fee of a forced entry goes to the fourth account, the rest of the record's lamports to `refund_to`.
    .unless (eq (w4 r (aData + inKindAndDecimals)) 0) <| .unless (eq (forcedFee v) 0) <| .all [
      must 507 (ne (w1 taker aWritable) 0),
      put cForcedFee (forcedFee v),
      debit 508 r (at_ cForcedFee),
      credit 509 taker (at_ cForcedFee)],
    close r refund]

/-! ## 6. `OP_RECLAIM_UNCONSUMED_INBOX (6)` -/

def reclaimUnconsumedInbox : Stm :=
  let v := acct 0
  let r := acct 1
  let refund := acct 2
  .all [
    need 600 [eq (at_ countAt) 3, eq (at_ countAt) 7],
    must 601 (eq ixl 1),
    ensureFrozenOrPastWind v,
    must 602 (ne (w1 r aWritable) 0),
    must 602 (ne (w1 refund aWritable) 0),
    Crossing.apart 603 [(0, 1), (0, 2), (1, 2)],
    put cSeq (w8 r (aData + inSeq)),
    checkInboxRecordAt 604 v r cSeq,
    must 605 (le (vf v v3ConsumedSeq) (at_ cSeq)),
    same 606 32 refund r aKey (aData + inRefundTo),
    put cAmount (w8 r (aData + inAmount)),
    put cDecimals (w1 r (aData + inDecimalsByte)),
    .ite (eq (any32 r (aData + inMint)) 0)
      (.all [
        must 610 (eq (at_ countAt) 3),
        .unless (eq (at_ cAmount) 0) <| .all [
          must 611 (le (at_ cAmount) (vf v v3SolReserve)),
          .st .b8 v (aData + v3SolReserve) (vf v v3SolReserve - at_ cAmount),
          paySolFromVault 612 v refund (at_ cAmount)]])
      (.all [
        must 620 (eq (at_ countAt) 7),
        Crossing.apart 621 [(3, 5), (3, 0), (3, 1), (5, 0), (5, 1)],
        put cReserve (acct 3),
        put cMintAcct (acct 4),
        put cDest (acct 5),
        put cTokProg (acct 6),
        must 622 (ne (w1 (at_ cReserve) aWritable) 0),
        must 622 (ne (w1 (at_ cDest) aWritable) 0),
        identifyTokenProgram 623 (at_ cTokProg),
        checkMintAcct 624 (at_ cMintAcct) (at_ cTokProg) (r + lit (aData + inMint)) (at_ cDecimals),
        ensureReserveAta v v (at_ cReserve) (at_ cMintAcct) (at_ cTokProg) false,
        checkInitializedAta 625 (at_ cDest) (at_ cTokProg) (r + lit (aData + inMint)) (refund + lit aKey),
        .unless (eq (at_ cAmount) 0) <| .all [
          put cPreBal (w8 (at_ cReserve) (aData + tkAmount)),
          must 626 (le (at_ cAmount) (at_ cPreBal)),
          transferChecked (at_ cReserve) (at_ cMintAcct) (at_ cDest) v (at_ cAmount) (at_ cDecimals) true,
          put cPostBal (w8 (at_ cReserve) (aData + tkAmount)),
          must 627 (le (at_ cPostBal) (at_ cPreBal)),
          must 627 (eq (at_ cPreBal - at_ cPostBal) (at_ cAmount))]]),
    -- Close `InboxRecord` to `refund_to` so it can never be reclaimed twice.
    close r refund]

/-! ## 7. `OP_ESCAPE_FROZEN (7)` -/

def escapeFrozen : Stm :=
  let payer := acct 0
  let v := acct 1
  let rcpt := acct 2
  let nullifier := acct 3
  let dest := acct 4
  .all [
    need 700 [eq (at_ countAt) 6, eq (at_ countAt) 10],
    must 701 (eq ixl 1),
    signer 702 payer,
    isSystem 703 (acct 5),
    ensureFrozenOrPastWind v,
    must 704 (ne (w1 dest aWritable) 0),
    Crossing.apart 705 [(0, 1), (0, 3), (1, 3), (1, 4), (3, 4)],
    -- Verify external `EscapeReceipt` (`len >= 448`, `status == 2`). Its owner is the program that `escape_vk_hash`
    -- names under `SSQEVK01`, which need not be the settlement's; it is never this program.
    notOurs 706 rcpt,
    must 707 (.mk .ge (w8 rcpt aLen) (lit receiptMinLen)),
    must 708 (eq (w8 rcpt aData) 2),
    allZero 709 56 rcpt (aData + 392),
    allZero 710 80 rcpt (aData + 312),
    putName 0 "SSQEVK01",
    hash (lit cDigest1) [(lit (nameAt 0), 8), (rcpt + lit aOwner, 32), (rcpt + lit (aData + 8), 32), (rcpt + lit (aData + 136), 32)],
    same 711 32 (lit cDigest1) v 0 (aData + v3EscapeVkHash),
    same 712 32 rcpt v (aData + 136) aKey,
    same 713 32 rcpt v (aData + 168) (aData + v3StateRoot),
    put cDecimals (w8 rcpt (aData + 296)),
    put cAmount (w8 rcpt (aData + 304)),
    -- CREATE NULLIFIER PDA FIRST (`[b"SSQESCAP", vault, escape_item_id]`, 16 bytes) before any payout!
    putName 0 "SSQESCAP",
    create payer nullifier [(lit (nameAt 0), 8), (v + lit aKey, 32), (rcpt + lit (aData + 200), 32)] (lit escapeNullifierLen),
    .st .b8 nullifier aData (.lit (word "SSQESCAP")),
    .st .b8 nullifier (aData + 8) 1,
    -- Pay SOL or SPL `TransferChecked`.
    .ite (eq (any32 rcpt (aData + 232)) 0)
      (.all [
        must 720 (eq (at_ countAt) 6),
        must 721 (eq (at_ cDecimals) 0),
        same 722 32 dest rcpt aKey (aData + 264),
        .unless (eq (at_ cAmount) 0) <| .all [
          must 723 (le (at_ cAmount) (vf v v3SolReserve)),
          .st .b8 v (aData + v3SolReserve) (vf v v3SolReserve - at_ cAmount),
          paySolFromVault 724 v dest (at_ cAmount)]])
      (.all [
        must 730 (eq (at_ countAt) 10),
        must 731 (le (at_ cDecimals) 255),
        Crossing.apart 732 [(4, 6), (6, 1), (6, 3)],
        put cReserve (acct 6),
        put cMintAcct (acct 7),
        put cTokProg (acct 8),
        must 733 (ne (w1 (at_ cReserve) aWritable) 0),
        identifyTokenProgram 734 (at_ cTokProg),
        checkMintAcct 735 (at_ cMintAcct) (at_ cTokProg) (rcpt + lit (aData + 232)) (at_ cDecimals),
        ensureReserveAta v v (at_ cReserve) (at_ cMintAcct) (at_ cTokProg) false,
        checkInitializedAta 736 dest (at_ cTokProg) (rcpt + lit (aData + 232)) (rcpt + lit (aData + 264)),
        .unless (eq (at_ cAmount) 0) <| .all [
          put cPreBal (w8 (at_ cReserve) (aData + tkAmount)),
          must 737 (le (at_ cAmount) (at_ cPreBal)),
          transferChecked (at_ cReserve) (at_ cMintAcct) dest v (at_ cAmount) (at_ cDecimals) true,
          put cPostBal (w8 (at_ cReserve) (aData + tkAmount)),
          must 738 (le (at_ cPostBal) (at_ cPreBal)),
          must 738 (eq (at_ cPreBal - at_ cPostBal) (at_ cAmount))]])]

/-! ## Dispatch Table, Pure-`Stm` Image & Machine-Code Soundness -/

def handlers : List (Nat × Stm) := [
  (opInitVault, initVault),
  (opEnqueue, enqueue),
  (opSettle, settle),
  (opClaimExit, claimExit),
  (opCloseConsumedInbox, closeConsumedInbox),
  (opReclaimUnconsumedInbox, reclaimUnconsumedInbox),
  (opEscapeFrozen, escapeFrozen)]

structure All where
  instructions : List (Nat × Stm)

def all : All := ⟨handlers⟩

def fCleanHandlers : Nat := 6

def main : Stm := .all <| [accounts, must 7 (ne ixl 0), put tagAt (w1 ixd)] ++
  (handlers.zipIdx.map fun ((op, _), i) => .unless (ne (at_ tagAt) (lit op)) (.call (fCleanHandlers + i))) ++
  [need 8 (handlers.map fun (op, _) => eq (at_ tagAt) (lit op))]

def statements : List Stm :=
  [main, roundF, permuteF fRound, absorbF fPermute, createF, exitMerkleRootF] ++ handlers.map (·.2)

example : [main, roundF, permuteF fRound, absorbF fPermute, createF, exitMerkleRootF].length = fCleanHandlers := by decide

/-- Function calls inside a statement. -/
def calls : Stm → List Nat
  | .call n => [n]
  | .seq a b | .ite _ a b => calls a ++ calls b
  | .unless _ s | .loop s _ => calls s
  | _ => []

/-- The System program, or one of the two SPL Token programs (`SPL Token`, `Token-2022`). -/
def outside (k : List UInt64) : Bool := k == [0, 0, 0, 0] || Crossing.tokenKeys.contains k

/-- Whoever this statement invokes is `SystemProgram`, `SPL Token`, or `Token-2022`. -/
def outsideOnly (s : Stm) : Bool := (s.only outside (List.range statements.length).contains []).isSome

theorem clean_opcodes_eq : handlers.map (·.1) = [1, 2, 3, 4, 5, 6, 7] := by decide +kernel

theorem clean_opcodes_nodup : (handlers.map (·.1)).Nodup := by decide +kernel

theorem clean_calls_in_bounds : (statements.all fun s => (calls s).all (· < statements.length)) = true := by decide +kernel

theorem clean_only_system_or_token_cpi : statements.all outsideOnly = true := by decide +kernel

def build : Except String Assembled :=
  if !(statements.all fun s => (calls s).all (· < statements.length)) then .error "a call of a function that is not there" else
  if !(handlers.map (·.1)).Nodup then .error "two instructions with one opcode" else
  if !(statements.all outsideOnly) then .error "non-system/non-token CPI in vault_node.so" else
  buildOf statements

theorem clean_loaded {out : Assembled} (h : build = .ok out) : Loaded out.prog statements := by
  unfold build at h
  simp only [clean_calls_in_bounds, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    decide_eq_true clean_opcodes_nodup, clean_only_system_or_token_cpi] at h
  exact buildOf_loaded h

/-- **Machine-code soundness of `vault_node.so` (`clean_accepted`)**: every accepting sBPF run evaluates `Clean.main` over `Clean.statements`. -/
theorem clean_accepted {out : Assembled} (b : build = .ok out) {h : SyscallHandler} {S : Runtime} (hS : Answers h S)
    {vm v : VmState} (V : Entry vm) {k : Nat} (e : Accepts out.prog h k vm v) :
    main.eval S statements k 0 vm.mem = .ok v.mem :=
  accepted (clean_loaded b) hS rfl V e

theorem clean_taken {out : Assembled} (b : build = .ok out) {h : SyscallHandler} {S : Runtime} (hS : Answers h S)
    {vm : VmState} (V : Entry vm) {n : Nat} {g : GuestMem} (e : main.eval S statements n 0 vm.mem = .ok g) (k : Nat) :
    (∃ v, runFuel out.prog h k vm = .halt .outOfCompute v) ∨ ∃ v, Accepts out.prog h k vm v ∧ v.mem = g :=
  taken (clean_loaded b) hS rfl V e k

#assert_std_axioms
  clean_opcodes_eq
  clean_opcodes_nodup
  clean_calls_in_bounds
  clean_only_system_or_token_cpi
  clean_loaded
  clean_accepted
  clean_taken

end SolanaLift.Vault.Clean
