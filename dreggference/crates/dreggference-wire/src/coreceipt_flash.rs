// SPDX-License-Identifier: AGPL-3.0-or-later
//! Zero-alloc `#![no_std]` Rolling Partial-Fill Atomic Flash-Settled `CoReceipt`s & `PQMMRA02`
//! Multi-ZKP Bus-Port Linking (`DRGLINK/BUS/v1`) over `DRGPOOL5`.
//!
//! # Atomic Rolling Partial-Fill Lifecycle (`4,096 B` Solana v1 Transaction)
//!
//! 1. **Active Order Note (`ShieldedCoReceipt`):** A user mints a `135 B` `DRGPOOL5` note whose
//!    `app_tag = ShieldedCoReceiptTerms::app_tag()` binds `(sell_mint, buy_mint, total_sell,
//!    start_min_buy, end_min_buy, auction_start_slot, auction_end_slot, expiry_slot, min_lot,
//!    receive_precommit, owner_root, predicate_vk_digest, linked_context_digest, nonce)`.
//! 2. **Solver Atomic Flash-Fill (`FLASH_BEGIN_CORECEIPT_FILL` -> DEX Swap CPI -> `FLASH_SETTLE_CORECEIPT_FILL`):**
//!    * For any fill size `0 < sold <= rem_sell` (satisfying `sold == rem_sell || sold >= min_lot`),
//!      `FLASH_BEGIN_CORECEIPT_FILL` verifies the `PQVERF02` fill receipt (`OP_FINALIZE_EPHEMERAL_CLOSE`,
//!      `0` net rent), optionally verifies a linked `.zolean` theorem or `pqtlsn` oracle fact in
//!      `< 1,000 CU` against `PQMMRA02` (`OP_VERIFY_MMR_INCLUSION`) pinned to the exact same `32 B`
//!      salted `DRGLINK/BUS/v1` port commitment `C_bus`, marks the consumed note's nullifier spent,
//!      creates the ephemeral `FlashFillLock` (`DRGFLSH1`), verifies a matching
//!      `FLASH_SETTLE_CORECEIPT_FILL` instruction appears later in the same transaction, and
//!      flash-transfers `sold` of `sell_mint` from the pool vault to the solver.
//!    * The solver executes any on-chain DEX / CLOB swap or cross-fills another `CoReceipt` in
//!      intermediate instructions of the same transaction.
//!    * `FLASH_SETTLE_CORECEIPT_FILL` enforces `buy_delivered >= min_buy_required` (reverting the
//!      entire transaction on any shortfall!), pulls `buy_delivered` of `buy_mint` into the pool
//!      vault, inserts `BuyProceedsNote(buy_delivered, receive_precommit)` (passing 100% of any
//!      price improvement directly to the maker!), atomically inserts
//!      `RemainderCoReceiptNote(rem_sell - sold)` when `sold < rem_sell`, and closes
//!      `FlashFillLock` back to the solver (`0` permanent rent!).
//! 3. **Instant Private Owner Cancel & Post-Expiry Owner Reclaim (`CANCEL_OR_RECLAIM_CORECEIPT`):**
//!    Authorized strictly by a `PQVERF02` ZKP proving knowledge of `owner_root` (Branch 0 FaceID-PRF
//!    fast path or Branch 1 `(t, N)` guardian recovery), consuming the `ShieldedCoReceipt` note's
//!    nullifier before or after `expiry_slot` without revealing any public owner wallet!

#[cfg(feature = "alloc")]
use alloc::vec::Vec;

use dsig_field::keccak::turboshake256;
#[cfg(feature = "alloc")]
use dsig_field::keccak::{round, State, RC12};

use crate::anon_pool::{keccak256_hash, ZK_RECEIPT_TIER, ZK_RECEIPT_TIER_STANDARD128};
#[cfg(feature = "alloc")]
use crate::pool5::{
    absorb_one_block, pool5_owner_root, pool5_pk_prf, POOL5_NOTE_TAG, POOL5_NULLIFIER_TAG,
    POOL5_OWNER_TAG, POOL5_PK_TAG, POOL5_QUAD_DEPTH,
};
use crate::pool5::{
    DrgPool5Note, Pool5Error, Pool5Params, Pool5SpendPublic, POOL5_CORECEIPT_APP_DOMAIN,
};
use crate::pool5_payword::{
    Pool5PayWordSettlePublic, PAYWORD_SETTLE_MODE_REFUND, PAYWORD_SETTLE_MODE_TICKS,
};
#[cfg(feature = "alloc")]
use crate::pool_spend::{QuadStep, POOL_NODE_TAG};
use crate::pool_spend::POOL_HASH_DOMAIN;

/// Instruction opcodes for `DRGPOOL5` & rolling partial-fill `CoReceipt` flash settlement.
pub mod ix {
    /// Initialize a `DRGPOOL5` depth-`12` multi-asset 4-ary pool account (`10,096 B`).
    pub const INIT_POOL5: u8 = 96;
    /// Deposit SOL or SPL/Token-2022 into a per-asset `DRGPVLT5` vault and insert a `135 B` note.
    pub const DEPOSIT_POOL5_NOTE: u8 = 97;
    /// Execute a `2-in / 3-out` `DRGPOOL5` private spend / transfer / withdrawal / PayWord fund.
    pub const SPEND_POOL5_PRIVATE: u8 = 98;
    /// Step 1 of atomic rolling partial-fill `CoReceipt` flash settlement (with optional `PQMMRA02`
    /// multi-ZKP `DRGLINK/BUS/v1` port-commitment verification).
    pub const FLASH_BEGIN_CORECEIPT_FILL: u8 = 99;
    /// Step 2 of atomic rolling partial-fill `CoReceipt` flash settlement: enforces
    /// `buy_delivered >= min_buy_required`, mints `BuyProceedsNote` + `RemainderCoReceiptNote`,
    /// and closes `FlashFillLock`.
    pub const FLASH_SETTLE_CORECEIPT_FILL: u8 = 100;
    /// Instant private owner cancel (`now_slot <= expiry_slot`) or post-expiry owner reclaim
    /// (`now_slot > expiry_slot`) authorized by `owner_root` ZKP.
    pub const CANCEL_OR_RECLAIM_CORECEIPT: u8 = 101;
    /// Settle earned `DRGPAYW/v1` shielded PayWord ticks (`settle_mode = 0`, payee-authenticated)
    /// or refund an unspent channel post-expiry (`settle_mode = 1`, `now_slot >= expiry_slot`,
    /// payer-authenticated) into `DRGPOOL5`.
    pub const SETTLE_OR_REFUND_POOL5_PAYWORD: u8 = 102;
    /// Execute a gasless `2-in / 2-out` `Pool5JoinSplit`: verifies the `PQVERF02` receipt under
    /// `joinsplit_vk_digest`, burns both nullifiers, inserts both output notes, pays
    /// `relayer_fee` to the bound relayer and `public_withdraw_amount` to the bound recipient, and
    /// emits the `DRGDISC2` discovery event.
    pub const EXECUTE_POOL5_JOINSPLIT: u8 = 103;
    /// Execute two independently staged, mutually bound private JoinSplits.
    /// Body: inclusive expiry slot (LE64), followed by two canonical
    /// ExecutePool5JoinSplitArgs bodies in negotiated order.
    pub const EXECUTE_POOL5_RFQ: u8 = 115;
}

/// Top-level opcode constant alias for `SETTLE_OR_REFUND_POOL5_PAYWORD` (`102`).
pub const OP_SETTLE_OR_REFUND_POOL5_PAYWORD: u8 = ix::SETTLE_OR_REFUND_POOL5_PAYWORD;
/// Top-level opcode constant alias for `EXECUTE_POOL5_JOINSPLIT` (`103`).
pub const OP_EXECUTE_POOL5_JOINSPLIT: u8 = ix::EXECUTE_POOL5_JOINSPLIT;

/// Account indices for `DRGPOOL5` & `CoReceipt` flash-settlement instructions.
pub mod accounts {
    // INIT_POOL5: [authority(s,w), config(ro), pool5(w), system(ro)]
    pub const INIT_LEN: usize = 4;
    pub const INIT_AUTHORITY: usize = 0;
    pub const INIT_CONFIG: usize = 1;
    pub const INIT_POOL5: usize = 2;
    pub const INIT_SYSTEM: usize = 3;

    // DEPOSIT_POOL5_NOTE (SOL: 5, SPL: 9):
    // SOL: [depositor(s,w), pool5(w), asset_vault(w), system(ro)]  -- wait: 4 accounts!
    // SPL: [depositor(s,w), pool5(w), asset_vault(w), system(ro), mint(ro), depositor_tok(w), vault_tok(w), token_program(ro)] -- 8 accounts!
    pub const DEPOSIT_SOL_LEN: usize = 4;
    pub const DEPOSIT_SPL_LEN: usize = 8;
    pub const DEPOSIT_PAYER: usize = 0;
    pub const DEPOSIT_POOL5: usize = 1;
    pub const DEPOSIT_VAULT: usize = 2;
    pub const DEPOSIT_SYSTEM: usize = 3;
    pub const DEPOSIT_MINT: usize = 4;
    pub const DEPOSIT_PAYER_TOK: usize = 5;
    pub const DEPOSIT_VAULT_TOK: usize = 6;
    pub const DEPOSIT_TOKEN_PROG: usize = 7;

    // SPEND_POOL5_PRIVATE:
    // Private / SOL (9):
    //   [fee_payer(s,w), zk_stage(w), pool5(w), asset_vault(w), nf0_pda(w), nf1_pda(w),
    //    recipient(w), zk_verifier(ro), system(ro)]
    // SPL withdrawal (13) appends: [mint(ro), vault_tok(w), recipient_tok(w), token_program(ro)]
    pub const SPEND_SOL_LEN: usize = 9;
    pub const SPEND_SPL_LEN: usize = 13;
    pub const SPEND_FEE_PAYER: usize = 0;
    pub const SPEND_ZK_STAGE: usize = 1;
    pub const SPEND_POOL5: usize = 2;
    pub const SPEND_VAULT: usize = 3;
    pub const SPEND_NF0: usize = 4;
    pub const SPEND_NF1: usize = 5;
    pub const SPEND_RECIPIENT: usize = 6;
    pub const SPEND_ZK_VERIFIER: usize = 7;
    pub const SPEND_SYSTEM: usize = 8;
    pub const SPEND_MINT: usize = 9;
    pub const SPEND_VAULT_TOK: usize = 10;
    pub const SPEND_RECIPIENT_TOK: usize = 11;
    pub const SPEND_TOKEN_PROG: usize = 12;

    // FLASH_BEGIN_CORECEIPT_FILL:
    // Base (9):
    //   [solver(s,w), zk_stage(w), pool5(ro), sell_vault(w), nullifier_pda(w), flash_lock(w),
    //    zk_verifier(ro), instructions_sysvar(ro), system(ro)]
    // Optional linked PQMMRA02 MMR account when `has_mmr_link == 1`: index 9 (`mmr_pda(ro)`).
    // Optional SPL sell accounts (4): `[sell_mint(ro), sell_vault_tok(w), solver_sell_tok(w), sell_token_prog(ro)]`
    // immediately following (at index 9 if no MMR, or index 10 if MMR present).
    pub const FLASH_BEGIN_BASE_LEN: usize = 9;
    pub const FLASH_BEGIN_SOLVER: usize = 0;
    pub const FLASH_BEGIN_ZK_STAGE: usize = 1;
    pub const FLASH_BEGIN_POOL5: usize = 2;
    pub const FLASH_BEGIN_SELL_VAULT: usize = 3;
    pub const FLASH_BEGIN_NULLIFIER: usize = 4;
    pub const FLASH_BEGIN_LOCK: usize = 5;
    pub const FLASH_BEGIN_ZK_VERIFIER: usize = 6;
    pub const FLASH_BEGIN_IX_SYSVAR: usize = 7;
    pub const FLASH_BEGIN_SYSTEM: usize = 8;

    // FLASH_SETTLE_CORECEIPT_FILL:
    // SOL buy (5): [solver(s,w), pool5(w), buy_vault(w), flash_lock(w), system(ro)]
    // SPL buy (9): appends [buy_mint(ro), solver_buy_tok(w), buy_vault_tok(w), buy_token_prog(ro)]
    pub const FLASH_SETTLE_SOL_LEN: usize = 5;
    pub const FLASH_SETTLE_SPL_LEN: usize = 9;
    pub const FLASH_SETTLE_SOLVER: usize = 0;
    pub const FLASH_SETTLE_POOL5: usize = 1;
    pub const FLASH_SETTLE_BUY_VAULT: usize = 2;
    pub const FLASH_SETTLE_LOCK: usize = 3;
    pub const FLASH_SETTLE_SYSTEM: usize = 4;
    pub const FLASH_SETTLE_BUY_MINT: usize = 5;
    pub const FLASH_SETTLE_SOLVER_BUY_TOK: usize = 6;
    pub const FLASH_SETTLE_BUY_VAULT_TOK: usize = 7;
    pub const FLASH_SETTLE_BUY_TOKEN_PROG: usize = 8;

    // CANCEL_OR_RECLAIM_CORECEIPT:
    // Shielded / SOL (8):
    //   [fee_payer(s,w), zk_stage(w), pool5(w), asset_vault(w), nullifier_pda(w),
    //    recipient(w), zk_verifier(ro), system(ro)]
    // SPL public reclaim (12): appends [mint(ro), vault_tok(w), recipient_tok(w), token_program(ro)]
    pub const CANCEL_SOL_LEN: usize = 8;
    pub const CANCEL_SPL_LEN: usize = 12;
    pub const CANCEL_FEE_PAYER: usize = 0;
    pub const CANCEL_ZK_STAGE: usize = 1;
    pub const CANCEL_POOL5: usize = 2;
    pub const CANCEL_VAULT: usize = 3;
    pub const CANCEL_NULLIFIER: usize = 4;
    pub const CANCEL_RECIPIENT: usize = 5;
    pub const CANCEL_ZK_VERIFIER: usize = 6;
    pub const CANCEL_SYSTEM: usize = 7;
    pub const CANCEL_MINT: usize = 8;
    pub const CANCEL_VAULT_TOK: usize = 9;
    pub const CANCEL_RECIPIENT_TOK: usize = 10;
    pub const CANCEL_TOKEN_PROG: usize = 11;

    // SETTLE_OR_REFUND_POOL5_PAYWORD (opcode 102):
    // Base / SOL (7):
    //   [fee_payer(s,w), zk_stage(w), pool5(w), nullifier_pda(w),
    //    recipient(w), zk_verifier(ro), system(ro)]
    // Optional SPL recipient token account binding (8): appends [recipient_tok(ro)]
    pub const PAYWORD_SOL_LEN: usize = 7;
    pub const PAYWORD_SPL_LEN: usize = 8;
    pub const PAYWORD_FEE_PAYER: usize = 0;
    pub const PAYWORD_ZK_STAGE: usize = 1;
    pub const PAYWORD_POOL5: usize = 2;
    pub const PAYWORD_NULLIFIER: usize = 3;
    pub const PAYWORD_RECIPIENT: usize = 4;
    pub const PAYWORD_ZK_VERIFIER: usize = 5;
    pub const PAYWORD_SYSTEM: usize = 6;
    pub const PAYWORD_RECIPIENT_TOK: usize = 7;

    // EXECUTE_POOL5_JOINSPLIT (opcode 103):
    // Base / SOL (9):
    //   [relayer(s,w), zk_stage(w), pool5(w), asset_vault(w), nf0_pda(w), nf1_pda(w),
    //    recipient(w), zk_verifier(ro), system(ro)]
    // SPL public flow (14) appends:
    //   [mint(ro), vault_tok(w), recipient_tok(w), relayer_tok(w), token_program(ro)]
    // The relayer signs, pays gas and nullifier rent, and receives `relayer_fee`. The proof binds
    // `relayer` and `recipient` (and, for SPL, their token accounts must be owned by them).
    pub const JOINSPLIT_SOL_LEN: usize = 9;
    pub const JOINSPLIT_SPL_LEN: usize = 14;
    pub const JOINSPLIT_RELAYER: usize = 0;
    pub const JOINSPLIT_ZK_STAGE: usize = 1;
    pub const JOINSPLIT_POOL5: usize = 2;
    pub const JOINSPLIT_VAULT: usize = 3;
    pub const JOINSPLIT_NF0: usize = 4;
    pub const JOINSPLIT_NF1: usize = 5;
    pub const JOINSPLIT_RECIPIENT: usize = 6;
    pub const JOINSPLIT_ZK_VERIFIER: usize = 7;
    pub const JOINSPLIT_SYSTEM: usize = 8;
    pub const JOINSPLIT_MINT: usize = 9;
    pub const JOINSPLIT_VAULT_TOK: usize = 10;
    pub const JOINSPLIT_RECIPIENT_TOK: usize = 11;
    pub const JOINSPLIT_RELAYER_TOK: usize = 12;
    pub const JOINSPLIT_TOKEN_PROG: usize = 13;

    // EXECUTE_POOL5_RFQ: [writer(s,w), stage_a(w), stage_b(w), pool(w),
    // nf_a0(w), nf_a1(w), nf_b0(w), nf_b1(w), verifier(ro), system(ro)].
    // No vault or token account participates in an entirely private transfer.
    pub const RFQ_SYSTEM: usize = 9;
}

/// Ephemeral flash-fill lock PDA discriminator (`8 B`).
pub const FLASH_LOCK_DISC: [u8; 8] = *b"DRGFLSH1";
/// PDA seed prefix for an ephemeral flash-fill lock: `[SEED_CORECEIPT_FLASH, pool_id, nullifier]`.
pub const SEED_CORECEIPT_FLASH: &[u8] = b"coreceipt_flash";

/// Salted `32 B` multi-ZKP bus-port linking domain tag (`14 B`).
pub const BUS_PORT_LINK_TAG: &[u8; 14] = b"DRGLINK/BUS/v1";
/// Domain tag binding `(fill_key, maker_owner_root)` into a `ShieldedCoReceipt` note's `owner_root` (`9 B`).
pub const CORECEIPT_OWNER_TAG: &[u8; 9] = b"DRGCRWN/1";
/// Deterministic in-circuit chained remainder-note salt domain tag (`16 B`, `56 B <= 135 B` 1 block).
pub const REMAINDER_SALT_TAG: &[u8; 16] = b"DRGCOREC/RSALT/1";
/// Exact `16 B` domain tag of the deterministic in-circuit `BuyProceedsNote` salt
/// (`PanZk.Pool.CoReceiptFill.prcsSaltTag`).
pub const PROCEEDS_SALT_TAG: &[u8; 16] = b"DRGCOREC/PSALT/1";
/// Domain tag of the `CoReceiptFillClaim` statement binding (`16 B`).
pub const CORECEIPT_FILL_BIND_DOMAIN: &[u8; 16] = b"DRGCOREC/FILL/v1";
/// Domain tag of the `CoReceiptCancelClaim` statement binding (`18 B`).
pub const CORECEIPT_CANCEL_BIND_DOMAIN: &[u8; 18] = b"DRGCOREC/CANCEL/v1";

/// Schema ID for linking a `CoReceipt` fill witness `(sell_mint, buy_mint, sold, min_buy, expiry)`.
pub const SCHEMA_CORECEIPT_FILL_V1: u64 = 1;
/// Schema ID for linking a proof-carrying `.zolean` (`ZLTHM01`) theorem ZKP via `PQMMRA02`.
pub const SCHEMA_ZOLEAN_THEOREM_V1: u64 = 2;
/// Schema ID for linking a `pqtlsn` HTTPS-attested oracle fact via `PQMMRA02`.
pub const SCHEMA_PQTLSN_ORACLE_V1: u64 = 3;

/// `dsig-solana-sbf` opcode `OP_VERIFY_MMR_INCLUSION` (`11`).
pub const ZK_OP_VERIFY_MMR_INCLUSION: u8 = 11;
/// `dsig-solana-sbf` `StatementMmrAccumulator` account magic (`"PQMMRA02"`).
pub const ZK_MMR_MAGIC: [u8; 8] = *b"PQMMRA02";
/// `dsig-solana-sbf` `StatementMmrAccumulator` fixed byte length (`1,680 B`).
pub const ZK_MMR_BYTES: usize = 1_680;
/// `dsig-solana-sbf` `StatementMmrAccumulator` `pinned_vk_digest` offset (`72`).
pub const ZK_MMR_PINNED_VK_OFF: usize = 72;
/// Maximum MMR mountain-peak siblings (`32`, covering up to `2^32` statements).
pub const MAX_MMR_SIBLINGS: usize = 32;

/// Owner cancel mode (`now_slot <= expiry_slot`, instant private override via `owner_root`).
pub const CANCEL_MODE_OWNER_CANCEL: u8 = 0;
/// Post-expiry owner reclaim mode (`now_slot > expiry_slot`, authorized via `owner_root`).
pub const CANCEL_MODE_POST_EXPIRY_RECLAIM: u8 = 1;

#[inline]
fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff = 0u8;
    for i in 0..32 {
        diff |= a[i] ^ b[i];
    }
    diff == 0
}

#[inline]
fn is_zero_32(a: &[u8; 32]) -> bool {
    ct_eq_32(a, &[0u8; 32])
}

#[inline]
fn arr32(b: &[u8], at: usize) -> &[u8; 32] {
    b[at..at + 32].try_into().unwrap()
}

/// Errors produced by rolling partial-fill `CoReceipt` flash settlement and bus-port linking.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoReceiptFlashError {
    InvalidTerms,
    OrderExpired,
    NotYetExpired,
    InvalidFillAmount,
    BelowMinLot,
    ShortfallBuyDelivered,
    RemainderCommitmentMismatch,
    ProceedsCommitmentMismatch,
    MissingLinkedMmrFact,
    LinkedVkMismatch,
    InvalidMmrLink,
    MissingAtomicSettleInstruction,
    FlashLockMismatch,
    Overflow,
    Pool5(Pool5Error),
}

impl From<Pool5Error> for CoReceiptFlashError {
    #[inline]
    fn from(e: Pool5Error) -> Self {
        Self::Pool5(e)
    }
}

// -------------------------------------------------------------------------------------------------
// Salted `32 B` `DRGLINK/BUS/v1` Multi-ZKP Bus-Port Commitments & `PQMMRA02` Linking
// -------------------------------------------------------------------------------------------------

/// Compute the salted `32 B` `DRGLINK/BUS/v1` multi-ZKP port commitment (`0 B` heap for payloads
/// up to `256 B`):
/// ```text
/// C_bus = TurboSHAKE256_0x1F("DRGLINK/BUS/v1" || schema_id_le8 || payload || r_bus)[0..32]
/// ```
///
/// Two independent ZKPs (e.g., a `CoReceipt` fill proof and a `.zolean` theorem or `pqtlsn` oracle
/// proof) absorbing the same private witness `payload` and `256`-bit blinding `r_bus` emit the
/// exact same `32 B` `C_bus`, proving witness agreement on-chain without revealing `payload`.
pub fn bus_port_commitment(schema_id: u64, payload: &[u8], r_bus: &[u8; 32]) -> Option<[u8; 32]> {
    if payload.len() > 256 || is_zero_32(r_bus) {
        return None;
    }
    let mut buf = [0u8; 14 + 8 + 256 + 32];
    let mut p = 0usize;
    buf[p..p + 14].copy_from_slice(BUS_PORT_LINK_TAG);
    p += 14;
    buf[p..p + 8].copy_from_slice(&schema_id.to_le_bytes());
    p += 8;
    buf[p..p + payload.len()].copy_from_slice(payload);
    p += payload.len();
    buf[p..p + 32].copy_from_slice(r_bus);
    p += 32;
    let mut out = [0u8; 32];
    turboshake256(&buf[..p], POOL_HASH_DOMAIN, &mut out);
    Some(out)
}

/// Canonical `8`-word (`82 B`) public I/O block of a linked `.zolean` or `pqtlsn` proof in
/// `PQMMRA02`: words `0..4` hold `linked_context_digest` (e.g., `zlface_digest` / goal commitment
/// or notarized server SPKI digest), and words `4..8` hold the shared salted `32 B`
/// `bus_port_commit` (`C_bus`).
pub fn linked_bus_public_io(
    linked_context_digest: &[u8; 32],
    bus_port_commit: &[u8; 32],
) -> [u8; 2 + 10 * 8] {
    let mut out = [0u8; 82];
    out[0..2].copy_from_slice(&8u16.to_le_bytes());
    for (k, src) in [linked_context_digest, bus_port_commit].into_iter().enumerate() {
        for i in 0..4 {
            let w_idx = (4 * k + i) as u16;
            let at = 2 + 10 * usize::from(w_idx);
            out[at..at + 2].copy_from_slice(&w_idx.to_le_bytes());
            out[at + 2..at + 10].copy_from_slice(&src[8 * i..8 * i + 8]);
        }
    }
    out
}

/// Canonical `PQMMRA02` `statements_root` reconstructed on-chain from `(linked_context_digest,
/// bus_port_commit)`: `keccak256(1_le16 || keccak256(linked_bus_public_io(...)))`.
///
/// Reconstructing this root inside `FLASH_BEGIN_CORECEIPT_FILL` before CPI-ing
/// `OP_VERIFY_MMR_INCLUSION` cryptographically forces the linked `.zolean` / `pqtlsn` proof in
/// `PQMMRA02` to commit to the **exact same `32 B` `C_bus`** as the `CoReceipt` fill proof.
pub fn linked_bus_statements_root(
    linked_context_digest: &[u8; 32],
    bus_port_commit: &[u8; 32],
) -> [u8; 32] {
    let pio = linked_bus_public_io(linked_context_digest, bus_port_commit);
    let mut buf = [0u8; 2 + 32];
    buf[0..2].copy_from_slice(&1u16.to_le_bytes());
    buf[2..34].copy_from_slice(&keccak256_hash(&pio));
    keccak256_hash(&buf)
}

/// Zero-alloc witness linking one `PQMMRA02` (`StatementMmrAccumulator`) verified statement
/// (`.zolean` theorem or `pqtlsn` oracle fact) to a `CoReceipt` fill via `bus_port_commit` (`C_bus`).
///
/// Setting `num_siblings == 0` uses the `< 1,000 CU` `PQMMRA02` `recent_ring` fast path!
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LinkedMmrLinkArgs {
    pub leaf_index: u64,
    pub vk_digest: [u8; 32],
    pub linked_context_digest: [u8; 32],
    pub batch_count: u16,
    pub security_tier: u8,
    pub num_siblings: u8,
    pub siblings: [[u8; 32]; MAX_MMR_SIBLINGS],
}

impl LinkedMmrLinkArgs {
    pub const FIXED_LEN: usize = 8 + 32 + 32 + 2 + 1 + 1; // 76 B before siblings

    pub fn encoded_len(&self) -> usize {
        Self::FIXED_LEN + usize::from(self.num_siblings) * 32
    }

    pub fn encode_into(&self, dst: &mut [u8]) -> Option<usize> {
        let ns = usize::from(self.num_siblings);
        if ns > MAX_MMR_SIBLINGS {
            return None;
        }
        let len = Self::FIXED_LEN + ns * 32;
        if dst.len() < len {
            return None;
        }
        dst[0..8].copy_from_slice(&self.leaf_index.to_le_bytes());
        dst[8..40].copy_from_slice(&self.vk_digest);
        dst[40..72].copy_from_slice(&self.linked_context_digest);
        dst[72..74].copy_from_slice(&self.batch_count.to_le_bytes());
        dst[74] = self.security_tier;
        dst[75] = self.num_siblings;
        for i in 0..ns {
            let off = Self::FIXED_LEN + i * 32;
            dst[off..off + 32].copy_from_slice(&self.siblings[i]);
        }
        Some(len)
    }

    pub fn decode(src: &[u8]) -> Option<(Self, usize)> {
        if src.len() < Self::FIXED_LEN {
            return None;
        }
        let num_siblings = src[75];
        let ns = usize::from(num_siblings);
        if ns > MAX_MMR_SIBLINGS {
            return None;
        }
        let len = Self::FIXED_LEN + ns * 32;
        if src.len() < len {
            return None;
        }
        let mut siblings = [[0u8; 32]; MAX_MMR_SIBLINGS];
        for i in 0..ns {
            let off = Self::FIXED_LEN + i * 32;
            siblings[i] = *arr32(src, off);
        }
        Some((
            Self {
                leaf_index: u64::from_le_bytes(src[0..8].try_into().ok()?),
                vk_digest: *arr32(src, 8),
                linked_context_digest: *arr32(src, 40),
                batch_count: u16::from_le_bytes(src[72..74].try_into().ok()?),
                security_tier: src[74],
                num_siblings,
                siblings,
            },
            len,
        ))
    }

    /// Encode the exact `dsig-solana-sbf` `OP_VERIFY_MMR_INCLUSION` CPI instruction data
    /// (`77 + 32 * num_siblings` bytes) binding `statements_root` to `bus_port_commit`.
    pub fn encode_mmr_verify_ix(&self, bus_port_commit: &[u8; 32], dst: &mut [u8]) -> Option<usize> {
        let ns = usize::from(self.num_siblings);
        let valid_tier =
            self.security_tier == ZK_RECEIPT_TIER || self.security_tier == ZK_RECEIPT_TIER_STANDARD128;
        if ns > MAX_MMR_SIBLINGS || self.batch_count == 0 || !valid_tier {
            return None;
        }
        let len = 1 + 76 + ns * 32;
        if dst.len() < len {
            return None;
        }
        let stmts_root = linked_bus_statements_root(&self.linked_context_digest, bus_port_commit);
        dst[0] = ZK_OP_VERIFY_MMR_INCLUSION;
        dst[1..9].copy_from_slice(&self.leaf_index.to_le_bytes());
        dst[9..41].copy_from_slice(&self.vk_digest);
        dst[41..73].copy_from_slice(&stmts_root);
        dst[73..75].copy_from_slice(&self.batch_count.to_le_bytes());
        dst[75] = self.security_tier;
        dst[76] = self.num_siblings;
        for i in 0..ns {
            let off = 77 + i * 32;
            dst[off..off + 32].copy_from_slice(&self.siblings[i]);
        }
        Some(len)
    }

    /// Zero-copy encoder from a raw encoded [`LinkedMmrLinkArgs`] slice directly into an
    /// `OP_VERIFY_MMR_INCLUSION` CPI buffer (avoiding a `1 KiB` `siblings` stack copy on SBF).
    /// Returns `(vk_digest, linked_context_digest, security_tier, written_len)`.
    pub fn encode_mmr_verify_ix_from_raw(
        raw: &[u8],
        bus_port_commit: &[u8; 32],
        dst: &mut [u8],
    ) -> Option<([u8; 32], [u8; 32], u8, usize)> {
        if raw.len() < Self::FIXED_LEN {
            return None;
        }
        let num_siblings = raw[75];
        let ns = usize::from(num_siblings);
        if ns > MAX_MMR_SIBLINGS || raw.len() != Self::FIXED_LEN + ns * 32 {
            return None;
        }
        let batch_count = u16::from_le_bytes(raw[72..74].try_into().ok()?);
        let security_tier = raw[74];
        let valid_tier =
            security_tier == ZK_RECEIPT_TIER || security_tier == ZK_RECEIPT_TIER_STANDARD128;
        if batch_count == 0 || !valid_tier {
            return None;
        }
        let len = 1 + 76 + ns * 32;
        if dst.len() < len {
            return None;
        }
        let vk_digest = *arr32(raw, 8);
        let linked_context_digest = *arr32(raw, 40);
        let stmts_root = linked_bus_statements_root(&linked_context_digest, bus_port_commit);
        dst[0] = ZK_OP_VERIFY_MMR_INCLUSION;
        dst[1..9].copy_from_slice(&raw[0..8]); // leaf_index
        dst[9..41].copy_from_slice(&vk_digest);
        dst[41..73].copy_from_slice(&stmts_root);
        dst[73..75].copy_from_slice(&raw[72..74]); // batch_count
        dst[75] = security_tier;
        dst[76] = num_siblings;
        dst[77..len].copy_from_slice(&raw[Self::FIXED_LEN..]);
        Some((vk_digest, linked_context_digest, security_tier, len))
    }
}

// -------------------------------------------------------------------------------------------------
// Rolling Partial-Fill `ShieldedCoReceiptTerms` & `PartialFillCoReceipt`
// -------------------------------------------------------------------------------------------------

/// Immutable order & predicate terms committed inside a `ShieldedCoReceipt` note's `app_tag`
/// (`DRGCOREC/v1`). Supports fixed limits, linear Dutch auctions, anti-dust `min_lot`, rolling
/// partial fills (`0 < sold <= rem_sell`), instant private owner cancel, post-expiry owner reclaim,
/// and optional `PQMMRA02` `.zolean` / `pqtlsn` theorem linking!
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShieldedCoReceiptTerms {
    pub sell_mint: [u8; 32],
    pub buy_mint: [u8; 32],
    pub total_sell: u64,
    pub start_min_buy: u64,
    pub end_min_buy: u64,
    pub auction_start_slot: u64,
    pub auction_end_slot: u64,
    pub expiry_slot: u64,
    pub min_lot: u64,
    /// Shielded `owner_root` receiving `BuyProceedsNote` on every partial or full fill.
    pub receive_precommit: [u8; 32],
    /// Maker's two-branch `DRGOWN/v1` `owner_root` (overrides for private cancel / post-expiry reclaim).
    pub owner_root: [u8; 32],
    /// Optional pinned `.zolean` theorem / `pqtlsn` oracle VK required via `PQMMRA02` (`[0; 32]` = none).
    pub predicate_vk_digest: [u8; 32],
    /// Pinned context digest for the required `PQMMRA02` theorem/oracle (`[0; 32]` when no link).
    pub linked_context_digest: [u8; 32],
    pub nonce: [u8; 32],
}

impl ShieldedCoReceiptTerms {
    /// Exact canonical packed byte length (`280 B`).
    pub const LEN: usize = 32 * 7 + 8 * 7;

    pub fn validate(&self) -> Result<(), CoReceiptFlashError> {
        if ct_eq_32(&self.sell_mint, &self.buy_mint) {
            return Err(CoReceiptFlashError::InvalidTerms);
        }
        if self.total_sell == 0
            || self.end_min_buy == 0
            || self.start_min_buy < self.end_min_buy
            || self.min_lot == 0
            || self.min_lot > self.total_sell
            || self.auction_start_slot > self.auction_end_slot
            || self.auction_end_slot > self.expiry_slot
        {
            return Err(CoReceiptFlashError::InvalidTerms);
        }
        if is_zero_32(&self.receive_precommit)
            || is_zero_32(&self.owner_root)
            || is_zero_32(&self.nonce)
        {
            return Err(CoReceiptFlashError::InvalidTerms);
        }
        if is_zero_32(&self.predicate_vk_digest) != is_zero_32(&self.linked_context_digest) {
            return Err(CoReceiptFlashError::InvalidTerms);
        }
        Ok(())
    }

    #[inline]
    pub fn requires_mmr_link(&self) -> bool {
        !is_zero_32(&self.predicate_vk_digest)
    }

    pub fn encode(&self) -> [u8; Self::LEN] {
        let mut out = [0u8; Self::LEN];
        out[0..32].copy_from_slice(&self.sell_mint);
        out[32..64].copy_from_slice(&self.buy_mint);
        out[64..72].copy_from_slice(&self.total_sell.to_le_bytes());
        out[72..80].copy_from_slice(&self.start_min_buy.to_le_bytes());
        out[80..88].copy_from_slice(&self.end_min_buy.to_le_bytes());
        out[88..96].copy_from_slice(&self.auction_start_slot.to_le_bytes());
        out[96..104].copy_from_slice(&self.auction_end_slot.to_le_bytes());
        out[104..112].copy_from_slice(&self.expiry_slot.to_le_bytes());
        out[112..120].copy_from_slice(&self.min_lot.to_le_bytes());
        out[120..152].copy_from_slice(&self.receive_precommit);
        out[152..184].copy_from_slice(&self.owner_root);
        out[184..216].copy_from_slice(&self.predicate_vk_digest);
        out[216..248].copy_from_slice(&self.linked_context_digest);
        out[248..280].copy_from_slice(&self.nonce);
        out
    }

    pub fn decode(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN {
            return None;
        }
        Some(Self {
            sell_mint: *arr32(src, 0),
            buy_mint: *arr32(src, 32),
            total_sell: u64::from_le_bytes(src[64..72].try_into().ok()?),
            start_min_buy: u64::from_le_bytes(src[72..80].try_into().ok()?),
            end_min_buy: u64::from_le_bytes(src[80..88].try_into().ok()?),
            auction_start_slot: u64::from_le_bytes(src[88..96].try_into().ok()?),
            auction_end_slot: u64::from_le_bytes(src[96..104].try_into().ok()?),
            expiry_slot: u64::from_le_bytes(src[104..112].try_into().ok()?),
            min_lot: u64::from_le_bytes(src[112..120].try_into().ok()?),
            receive_precommit: *arr32(src, 120),
            owner_root: *arr32(src, 152),
            predicate_vk_digest: *arr32(src, 184),
            linked_context_digest: *arr32(src, 216),
            nonce: *arr32(src, 248),
        })
    }

    /// Canonical `32 B` `app_tag = keccak256("DRGCOREC/v1" || self.encode())`.
    pub fn app_tag(&self) -> [u8; 32] {
        let mut buf = [0u8; 11 + Self::LEN];
        buf[0..11].copy_from_slice(POOL5_CORECEIPT_APP_DOMAIN);
        buf[11..].copy_from_slice(&self.encode());
        keccak256_hash(&buf)
    }

    /// Exact integer ceiling minimum proceeds `Phi_min(sold, now_slot)` for filling `sold` units
    /// of `sell_mint` at slot `now_slot`:
    /// * Linearly decays the full-order floor from `start_min_buy` to `end_min_buy` over
    ///   `[auction_start_slot, auction_end_slot]` (constant limit price when `start == end`).
    /// * Uses ceiling division `ceil(sold * full_floor / total_sell)` so splitting an order into
    ///   multiple partial fills NEVER rounds down against the maker.
    pub fn min_buy_for_fill(&self, sold: u64, now_slot: u64) -> Result<u64, CoReceiptFlashError> {
        self.validate()?;
        if now_slot > self.expiry_slot {
            return Err(CoReceiptFlashError::OrderExpired);
        }
        if sold == 0 || sold > self.total_sell {
            return Err(CoReceiptFlashError::InvalidFillAmount);
        }
        let full_floor: u128 = if now_slot <= self.auction_start_slot
            || self.auction_start_slot == self.auction_end_slot
        {
            u128::from(self.start_min_buy)
        } else if now_slot >= self.auction_end_slot {
            u128::from(self.end_min_buy)
        } else {
            let elapsed = u128::from(now_slot - self.auction_start_slot);
            let span = u128::from(self.auction_end_slot - self.auction_start_slot);
            let drop = u128::from(self.start_min_buy - self.end_min_buy);
            u128::from(self.start_min_buy) - (drop * elapsed) / span
        };
        let total = u128::from(self.total_sell);
        let num = u128::from(sold)
            .checked_mul(full_floor)
            .ok_or(CoReceiptFlashError::Overflow)?;
        let ceil_buy = num
            .checked_add(total - 1)
            .ok_or(CoReceiptFlashError::Overflow)?
            / total;
        u64::try_from(ceil_buy).map_err(|_| CoReceiptFlashError::Overflow)
    }

    /// Canonical `ShieldedCoReceipt` note `owner_root` binding BOTH `fill_key` (for solver fills
    /// and canonical 1-note-1-nullifier uniqueness) AND `self.owner_root` (for maker cancel/reclaim).
    pub fn note_owner_root(&self, fill_secret: &[u8; 32]) -> [u8; 32] {
        let app_tag = self.app_tag();
        let fk = coreceipt_fill_key(&app_tag, fill_secret);
        coreceipt_note_owner_root(&fk, &self.owner_root)
    }

    /// Initial `135 B` `DRGPOOL5` note representing `100%` (`total_sell`) of the open `CoReceipt`.
    pub fn initial_note(&self, fill_secret: &[u8; 32], salt: [u8; 24]) -> DrgPool5Note {
        DrgPool5Note {
            asset_id: self.sell_mint,
            amount: self.total_sell,
            owner_root: self.note_owner_root(fill_secret),
            app_tag: self.app_tag(),
            salt,
        }
    }

    /// Deterministic `24 B` chained salt for a rolling partial-fill remainder note, matching
    /// `PanZk.Pool.CoReceiptFill.remSalt5` (`TurboSHAKE256_0x1F("DRGCOREC/RSALT/1" || nf || rem_after)[0..24]`).
    pub fn remainder_salt(prev_nullifier: &[u8; 32], rem_after: u64) -> [u8; 24] {
        coreceipt_remainder_salt_in_circuit(prev_nullifier, rem_after)
    }

    /// Deterministic `24 B` salt of the `BuyProceedsNote` minted by the fill that consumes the
    /// order note with nullifier `nf`, matching `PanZk.Pool.CoReceiptFill.proceedsSalt5`.
    /// The maker recomputes it from its own `fill_secret` and the public `nf`.
    pub fn proceeds_salt(&self, fill_secret: &[u8; 32], nf: &[u8; 32]) -> [u8; 24] {
        coreceipt_proceeds_salt_in_circuit(&coreceipt_fill_key(&self.app_tag(), fill_secret), nf)
    }

    /// `BuyProceedsNote` minted to `receive_precommit` in `buy_mint` for `buy_delivered` by the
    /// fill that consumes the order note with nullifier `nf`. Its salt is
    /// [`Self::proceeds_salt`]; the circuit accepts no other.
    pub fn buy_proceeds_note(
        &self,
        buy_delivered: u64,
        fill_secret: &[u8; 32],
        nf: &[u8; 32],
    ) -> DrgPool5Note {
        DrgPool5Note::standard(
            self.buy_mint,
            buy_delivered,
            self.receive_precommit,
            self.proceeds_salt(fill_secret, nf),
        )
    }

    /// `RemainderCoReceiptNote` minted atomically when `sold < rem_sell`, preserving `app_tag` and
    /// `note_owner_root(fill_secret)` so subsequent partial fills, owner cancel, or post-expiry
    /// reclaim chain seamlessly under one canonical `fill_key` nullifier.
    pub fn remainder_note(
        &self,
        fill_secret: &[u8; 32],
        rem_after: u64,
        prev_nullifier: &[u8; 32],
    ) -> DrgPool5Note {
        DrgPool5Note {
            asset_id: self.sell_mint,
            amount: rem_after,
            owner_root: self.note_owner_root(fill_secret),
            app_tag: self.app_tag(),
            salt: Self::remainder_salt(prev_nullifier, rem_after),
        }
    }

    /// Standard (`app_tag == [0; 32]`) maker refund note minted by `CANCEL_OR_RECLAIM_CORECEIPT`
    /// back to `self.owner_root` (spendable directly via `SPEND_POOL5_PRIVATE`).
    pub fn refund_note(&self, rem_after: u64, refund_salt: [u8; 24]) -> DrgPool5Note {
        DrgPool5Note::standard(self.sell_mint, rem_after, self.owner_root, refund_salt)
    }
}

/// Validated state transition for one rolling partial fill of a [`ShieldedCoReceiptTerms`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PartialFillCoReceipt {
    pub rem_sell_before: u64,
    pub sold: u64,
    pub rem_after: u64,
    pub min_buy_required: u64,
    pub buy_proceeds_note: DrgPool5Note,
    pub remainder_note: Option<DrgPool5Note>,
}

impl PartialFillCoReceipt {
    /// Validate one rolling partial fill (`0 < sold <= rem_sell_before`) and derive both output
    /// notes (`BuyProceedsNote` + optional `RemainderCoReceiptNote`).
    #[allow(clippy::too_many_arguments)]
    pub fn evaluate_step(
        terms: &ShieldedCoReceiptTerms,
        fill_secret: &[u8; 32],
        rem_sell_before: u64,
        sold: u64,
        buy_delivered: u64,
        now_slot: u64,
        prev_nullifier: &[u8; 32],
    ) -> Result<Self, CoReceiptFlashError> {
        terms.validate()?;
        if now_slot > terms.expiry_slot {
            return Err(CoReceiptFlashError::OrderExpired);
        }
        if rem_sell_before == 0 || rem_sell_before > terms.total_sell {
            return Err(CoReceiptFlashError::InvalidFillAmount);
        }
        if sold == 0 || sold > rem_sell_before {
            return Err(CoReceiptFlashError::InvalidFillAmount);
        }
        if sold < rem_sell_before && sold < terms.min_lot {
            return Err(CoReceiptFlashError::BelowMinLot);
        }
        let min_buy_required = terms.min_buy_for_fill(sold, now_slot)?;
        if buy_delivered < min_buy_required {
            return Err(CoReceiptFlashError::ShortfallBuyDelivered);
        }
        let rem_after = rem_sell_before - sold;
        let buy_proceeds_note = terms.buy_proceeds_note(buy_delivered, fill_secret, prev_nullifier);
        let remainder_note = if rem_after > 0 {
            Some(terms.remainder_note(fill_secret, rem_after, prev_nullifier))
        } else {
            None
        };
        Ok(Self {
            rem_sell_before,
            sold,
            rem_after,
            min_buy_required,
            buy_proceeds_note,
            remainder_note,
        })
    }
}

// -------------------------------------------------------------------------------------------------
// Ephemeral On-Chain `FlashFillLock` PDA (`DRGFLSH1`, `304 B`, 0 Permanent Rent, Blinded Proceeds)
// -------------------------------------------------------------------------------------------------

/// Ephemeral lock PDA `[b"coreceipt_flash", pool_id, nullifier]` created in
/// `FLASH_BEGIN_CORECEIPT_FILL` and atomically settled & closed back to `solver` in
/// `FLASH_SETTLE_CORECEIPT_FILL` within the SAME transaction.
///
/// Stores the ZK-proven blinded `buy_proceeds_cm` (its salt is derived in-circuit from the private
/// `fill_key` and never appears on-chain).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FlashFillLock {
    pub pool_id: [u8; 32],
    pub nullifier: [u8; 32],
    pub solver: [u8; 32],
    pub sell_mint: [u8; 32],
    pub buy_mint: [u8; 32],
    pub sold_amount: u64,
    pub rem_after: u64,
    pub min_buy_required: u64,
    pub buy_delivered: u64,
    pub buy_proceeds_cm: [u8; 32],
    pub remainder_cm: [u8; 32],
    pub bus_port_commit: [u8; 32],
    pub bump: u8,
}

impl FlashFillLock {
    /// Exact packed account length (`304 B`, 8-byte aligned).
    pub const LEN: usize = 8 + 32 * 5 + 8 * 4 + 32 * 3 + 1 + 7;

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        if dst.len() != Self::LEN {
            return None;
        }
        dst[0..8].copy_from_slice(&FLASH_LOCK_DISC);
        dst[8..40].copy_from_slice(&self.pool_id);
        dst[40..72].copy_from_slice(&self.nullifier);
        dst[72..104].copy_from_slice(&self.solver);
        dst[104..136].copy_from_slice(&self.sell_mint);
        dst[136..168].copy_from_slice(&self.buy_mint);
        dst[168..176].copy_from_slice(&self.sold_amount.to_le_bytes());
        dst[176..184].copy_from_slice(&self.rem_after.to_le_bytes());
        dst[184..192].copy_from_slice(&self.min_buy_required.to_le_bytes());
        dst[192..200].copy_from_slice(&self.buy_delivered.to_le_bytes());
        dst[200..232].copy_from_slice(&self.buy_proceeds_cm);
        dst[232..264].copy_from_slice(&self.remainder_cm);
        dst[264..296].copy_from_slice(&self.bus_port_commit);
        dst[296] = self.bump;
        dst[297..304].fill(0);
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN
            || src[0..8] != FLASH_LOCK_DISC
            || is_zero_32(arr32(src, 8))
            || is_zero_32(arr32(src, 40))
            || is_zero_32(arr32(src, 200))
            || src[297..304] != [0u8; 7]
        {
            return None;
        }
        Some(Self {
            pool_id: *arr32(src, 8),
            nullifier: *arr32(src, 40),
            solver: *arr32(src, 72),
            sell_mint: *arr32(src, 104),
            buy_mint: *arr32(src, 136),
            sold_amount: u64::from_le_bytes(src[168..176].try_into().ok()?),
            rem_after: u64::from_le_bytes(src[176..184].try_into().ok()?),
            min_buy_required: u64::from_le_bytes(src[184..192].try_into().ok()?),
            buy_delivered: u64::from_le_bytes(src[192..200].try_into().ok()?),
            buy_proceeds_cm: *arr32(src, 200),
            remainder_cm: *arr32(src, 232),
            bus_port_commit: *arr32(src, 264),
            bump: src[296],
        })
    }
}

const _: () = {
    assert!(FlashFillLock::LEN == 304);
};

// -------------------------------------------------------------------------------------------------
// Canonical `PQVERF02` Claim Bindings & Instruction Payloads
// -------------------------------------------------------------------------------------------------

/// Domain-separated `32 B` `binding` digest committed in words `46..50` of
/// [`CoReceiptFillPublic`] for `FLASH_BEGIN_CORECEIPT_FILL`.
///
/// `solver` is the account that signs `FLASH_BEGIN_CORECEIPT_FILL` and receives the flash
/// transfer. The program recomputes the binding from its own signer, so a fill proof is only
/// usable by the solver it was made for; copied proof bytes do not verify for another signer.
#[allow(clippy::too_many_arguments)]
pub fn coreceipt_fill_binding(
    program_id: &[u8; 32],
    pool_id: &[u8; 32],
    pool_scope: &[u8; 32],
    app_tag: &[u8; 32],
    rem_sell: u64,
    sold: u64,
    remainder_cm: &[u8; 32],
    buy_proceeds_cm: &[u8; 32],
    bus_port_commit: &[u8; 32],
    solver: &[u8; 32],
) -> [u8; 32] {
    let mut buf = [0u8; 16 + 32 * 8 + 8 * 2];
    let mut p = 0usize;
    buf[p..p + 16].copy_from_slice(CORECEIPT_FILL_BIND_DOMAIN);
    p += 16;
    buf[p..p + 32].copy_from_slice(program_id);
    p += 32;
    buf[p..p + 32].copy_from_slice(pool_id);
    p += 32;
    buf[p..p + 32].copy_from_slice(pool_scope);
    p += 32;
    buf[p..p + 32].copy_from_slice(app_tag);
    p += 32;
    buf[p..p + 8].copy_from_slice(&rem_sell.to_le_bytes());
    p += 8;
    buf[p..p + 8].copy_from_slice(&sold.to_le_bytes());
    p += 8;
    buf[p..p + 32].copy_from_slice(remainder_cm);
    p += 32;
    buf[p..p + 32].copy_from_slice(buy_proceeds_cm);
    p += 32;
    buf[p..p + 32].copy_from_slice(bus_port_commit);
    p += 32;
    buf[p..p + 32].copy_from_slice(solver);
    keccak256_hash(&buf)
}

/// Canonical `PQVERF02` `50`-word `statements_root` for `FLASH_BEGIN_CORECEIPT_FILL`, matching
/// `PanZk.Pool.CoReceiptFill.coReceiptFillCircuit` (`actionMode = 0`) with public
/// `(sell_mint, bus_schema, buy_mint, min_buy_required, buy_delivered, receive_precommit, buy_proceeds_cm)`.
#[allow(clippy::too_many_arguments)]
pub fn coreceipt_fill_statements_root(
    program_id: &[u8; 32],
    pool_id: &[u8; 32],
    pool_scope: &[u8; 32],
    pool_root: &[u8; 32],
    nullifier: &[u8; 32],
    app_tag: &[u8; 32],
    sell_mint: &[u8; 32],
    rem_sell: u64,
    sold: u64,
    remainder_cm: &[u8; 32],
    bus_schema: u64,
    buy_mint: &[u8; 32],
    min_buy_required: u64,
    buy_delivered: u64,
    receive_precommit: &[u8; 32],
    buy_proceeds_cm: &[u8; 32],
    bus_port_commit: &[u8; 32],
    solver: &[u8; 32],
) -> [u8; 32] {
    let binding = coreceipt_fill_binding(
        program_id,
        pool_id,
        pool_scope,
        app_tag,
        rem_sell,
        sold,
        remainder_cm,
        buy_proceeds_cm,
        bus_port_commit,
        solver,
    );
    CoReceiptFillPublic {
        pool_root: *pool_root,
        pool_scope: *pool_scope,
        nf: *nullifier,
        app_tag: *app_tag,
        sell_mint: *sell_mint,
        action_mode: CORECEIPT_ACTION_FILL,
        rem_sell_before: rem_sell,
        out_amount: sold,
        remainder_or_refund_cm: *remainder_cm,
        bus_schema,
        buy_mint: *buy_mint,
        min_buy_req: min_buy_required,
        buy_delivered,
        receive_precommit: *receive_precommit,
        buy_proceeds_cm: *buy_proceeds_cm,
        bus_port_commit: *bus_port_commit,
        binding,
    }
    .statements_root()
}

/// Domain-separated `32 B` `binding` digest committed in words `46..50` of
/// [`CoReceiptFillPublic`] for `CANCEL_OR_RECLAIM_CORECEIPT` (deterministically binding
/// `recipient`, `recipient_tok`, `mode`, `expiry_slot`, and `decimals` on-chain!).
#[allow(clippy::too_many_arguments)]
pub fn coreceipt_cancel_binding(
    program_id: &[u8; 32],
    pool_id: &[u8; 32],
    pool_scope: &[u8; 32],
    mode: u8,
    expiry_slot: u64,
    recipient: &[u8; 32],
    recipient_tok: &[u8; 32],
    decimals: u8,
) -> [u8; 32] {
    let mut buf = [0u8; 18 + 32 * 5 + 1 + 8 + 1];
    let mut p = 0usize;
    buf[p..p + 18].copy_from_slice(CORECEIPT_CANCEL_BIND_DOMAIN);
    p += 18;
    buf[p..p + 32].copy_from_slice(program_id);
    p += 32;
    buf[p..p + 32].copy_from_slice(pool_id);
    p += 32;
    buf[p..p + 32].copy_from_slice(pool_scope);
    p += 32;
    buf[p] = mode;
    p += 1;
    buf[p..p + 8].copy_from_slice(&expiry_slot.to_le_bytes());
    p += 8;
    buf[p..p + 32].copy_from_slice(recipient);
    p += 32;
    buf[p..p + 32].copy_from_slice(recipient_tok);
    p += 32;
    buf[p] = decimals;
    keccak256_hash(&buf)
}

/// Canonical `PQVERF02` `50`-word `statements_root` for `CANCEL_OR_RECLAIM_CORECEIPT` under
/// `meta.coreceipt_fill_vk_digest` (`actionMode = 1` for owner cancel, `2` for post-expiry reclaim).
#[allow(clippy::too_many_arguments)]
pub fn coreceipt_cancel_statements_root(
    program_id: &[u8; 32],
    pool_id: &[u8; 32],
    pool_scope: &[u8; 32],
    pool_root: &[u8; 32],
    nullifier: &[u8; 32],
    app_tag: &[u8; 32],
    sell_mint: &[u8; 32],
    mode: u8,
    expiry_slot: u64,
    rem_sell_before: u64,
    refund_cm: &[u8; 32],
    public_out: u64,
    recipient: &[u8; 32],
    recipient_tok: &[u8; 32],
    decimals: u8,
) -> [u8; 32] {
    let action_mode = if mode == CANCEL_MODE_OWNER_CANCEL {
        CORECEIPT_ACTION_MAKER_CANCEL
    } else {
        CORECEIPT_ACTION_POST_EXPIRY_RECLAIM
    };
    let binding = coreceipt_cancel_binding(
        program_id,
        pool_id,
        pool_scope,
        mode,
        expiry_slot,
        recipient,
        recipient_tok,
        decimals,
    );
    CoReceiptFillPublic {
        pool_root: *pool_root,
        pool_scope: *pool_scope,
        nf: *nullifier,
        app_tag: *app_tag,
        sell_mint: *sell_mint,
        action_mode,
        rem_sell_before,
        out_amount: public_out,
        remainder_or_refund_cm: *refund_cm,
        bus_schema: 0,
        buy_mint: [0u8; 32],
        min_buy_req: 0,
        buy_delivered: 0,
        receive_precommit: [0u8; 32],
        buy_proceeds_cm: [0u8; 32],
        bus_port_commit: [0u8; 32],
        binding,
    }
    .statements_root()
}

/// `INIT_POOL5` (opcode `96`, exactly `258 B` body). All five verifier
/// digests and an explicit minimum tier are required.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InitPool5Args {
    pub pool_id: [u8; 32],
    pub cluster_genesis: [u8; 32],
    pub verifier_program: [u8; 32],
    pub spend_vk_digest: [u8; 32],
    pub coreceipt_fill_vk_digest: [u8; 32],
    pub payword_vk_digest: [u8; 32],
    /// Verifying-key digest of the gasless `Pool5JoinSplit` circuit (opcode `103`).
    pub joinsplit_vk_digest: [u8; 32],
    /// Verifying-key digest of the association circuit (opcode `121`).
    pub association_vk_digest: [u8; 32],
    pub depth: u8,
    /// Minimum required `PQVERF02` receipt tier (`1` = `Everyday80`, `2` = `Standard128`).
    pub min_security_tier: u8,
}

impl InitPool5Args {
    pub const BODY_LEN: usize = 32 * 8 + 2;

    pub fn to_params(&self, bump: u8) -> Pool5Params {
        Pool5Params {
            pool_id: self.pool_id,
            cluster_genesis: self.cluster_genesis,
            verifier_program: self.verifier_program,
            spend_vk_digest: self.spend_vk_digest,
            coreceipt_fill_vk_digest: self.coreceipt_fill_vk_digest,
            payword_vk_digest: self.payword_vk_digest,
            joinsplit_vk_digest: self.joinsplit_vk_digest,
            association_vk_digest: self.association_vk_digest,
            depth: self.depth,
            bump,
            min_security_tier: self.min_security_tier,
        }
    }

    /// Reject all-zero or non-distinct verifying-key digests
    /// (see [`check_pool5_vk_digests`](crate::pool5::check_pool5_vk_digests)).
    pub fn check_vk_digests(&self) -> Result<(), Pool5Error> {
        crate::pool5::check_pool5_vk_digests(self.to_params(0).vk_digests())
    }

    pub fn encode_bytes(&self) -> [u8; 1 + Self::BODY_LEN] {
        let mut out = [0u8; 1 + Self::BODY_LEN];
        out[0] = ix::INIT_POOL5;
        out[1..33].copy_from_slice(&self.pool_id);
        out[33..65].copy_from_slice(&self.cluster_genesis);
        out[65..97].copy_from_slice(&self.verifier_program);
        out[97..129].copy_from_slice(&self.spend_vk_digest);
        out[129..161].copy_from_slice(&self.coreceipt_fill_vk_digest);
        out[161..193].copy_from_slice(&self.payword_vk_digest);
        out[193..225].copy_from_slice(&self.joinsplit_vk_digest);
        out[225..257].copy_from_slice(&self.association_vk_digest);
        out[257] = self.depth;
        out[258] = self.min_security_tier;
        out
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        let min_security_tier = body[257];
        if min_security_tier != ZK_RECEIPT_TIER && min_security_tier != ZK_RECEIPT_TIER_STANDARD128 {
            return None;
        }
        Some(Self {
            pool_id: *arr32(body, 0),
            cluster_genesis: *arr32(body, 32),
            verifier_program: *arr32(body, 64),
            spend_vk_digest: *arr32(body, 96),
            coreceipt_fill_vk_digest: *arr32(body, 128),
            payword_vk_digest: *arr32(body, 160),
            joinsplit_vk_digest: *arr32(body, 192),
            association_vk_digest: *arr32(body, 224),
            depth: body[256],
            min_security_tier,
        })
    }
}

/// `DEPOSIT_POOL5_NOTE` (opcode `97`, `136 B` body): exact `135 B` note preimage + `decimals (1 B)`.
/// Carrying the `135 B` note preimage lets `dreggference-program` verify `(asset_id, amount)` on-chain
/// and compute `cm = note.commitment()` directly in 1 `Keccak-p[1600,12]` call!
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DepositPool5NoteArgs {
    pub note: DrgPool5Note,
    pub decimals: u8,
}

impl DepositPool5NoteArgs {
    pub const BODY_LEN: usize = 135 + 1;

    pub fn encode_bytes(&self) -> [u8; 1 + Self::BODY_LEN] {
        let mut out = [0u8; 1 + Self::BODY_LEN];
        out[0] = ix::DEPOSIT_POOL5_NOTE;
        out[1..136].copy_from_slice(&self.note.preimage());
        out[136] = self.decimals;
        out
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        let pre: &[u8; 135] = body[0..135].try_into().ok()?;
        let note = DrgPool5Note::from_preimage(pre)?;
        Some(Self {
            note,
            decimals: body[135],
        })
    }
}

/// `SPEND_POOL5_PRIVATE` (opcode `98`, `265 B` body): `2-in / 3-out` `DRGPOOL5` spend statement +
/// `memo_hash (32 B)` + `decimals (1 B)`.
///
/// The `32 B` circuit `binding` is computed **deterministically on-chain** from
/// `(program_id, pool_id, recipient, recipient_tok, decimals, memo_hash)` via
/// [`crate::pool5::pool5_spend_binding`] so a relayer can NEVER hijack `recipient` or `recipient_tok`!
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpendPool5PrivateArgs {
    pub pool_root: [u8; 32],
    pub nf0: [u8; 32],
    pub nf1: [u8; 32],
    pub cm_out: [[u8; 32]; 3],
    pub pub_asset: [u8; 32],
    pub pub_out: u64,
    /// Optional `32 B` memo / envelope hash folded deterministically into `pool5_spend_binding`.
    pub memo_hash: [u8; 32],
    pub decimals: u8,
}

impl SpendPool5PrivateArgs {
    pub const BODY_LEN: usize = 32 * 8 + 8 + 1;

    pub fn to_public(&self, pool_scope: [u8; 32], binding: [u8; 32]) -> Pool5SpendPublic {
        Pool5SpendPublic {
            pool_root: self.pool_root,
            pool_scope,
            nf0: self.nf0,
            nf1: self.nf1,
            cm_out: self.cm_out,
            pub_asset: self.pub_asset,
            pub_out: self.pub_out,
            binding,
        }
    }

    pub fn encode_bytes(&self) -> [u8; 1 + Self::BODY_LEN] {
        let mut out = [0u8; 1 + Self::BODY_LEN];
        out[0] = ix::SPEND_POOL5_PRIVATE;
        out[1..33].copy_from_slice(&self.pool_root);
        out[33..65].copy_from_slice(&self.nf0);
        out[65..97].copy_from_slice(&self.nf1);
        out[97..129].copy_from_slice(&self.cm_out[0]);
        out[129..161].copy_from_slice(&self.cm_out[1]);
        out[161..193].copy_from_slice(&self.cm_out[2]);
        out[193..225].copy_from_slice(&self.pub_asset);
        out[225..233].copy_from_slice(&self.pub_out.to_le_bytes());
        out[233..265].copy_from_slice(&self.memo_hash);
        out[265] = self.decimals;
        out
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        Some(Self {
            pool_root: *arr32(body, 0),
            nf0: *arr32(body, 32),
            nf1: *arr32(body, 64),
            cm_out: [*arr32(body, 96), *arr32(body, 128), *arr32(body, 160)],
            pub_asset: *arr32(body, 192),
            pub_out: u64::from_le_bytes(body[224..232].try_into().ok()?),
            memo_hash: *arr32(body, 232),
            decimals: body[264],
        })
    }
}

/// `FLASH_BEGIN_CORECEIPT_FILL` (opcode `99`): rolling partial-fill flash disbursement + optional
/// `PQMMRA02` multi-ZKP `DRGLINK/BUS/v1` verification + blinded `buy_proceeds_cm` (no cleartext
/// `proceeds_salt` on-chain!).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FlashBeginCoReceiptFillArgs {
    pub pool_root: [u8; 32],
    pub nullifier: [u8; 32],
    pub terms: ShieldedCoReceiptTerms,
    pub rem_sell_before: u64,
    pub sold_amount: u64,
    /// Exact `buy_mint` proceeds amount delivered in `FLASH_SETTLE_CORECEIPT_FILL` (`>= min_buy_required`).
    pub buy_delivered: u64,
    /// Blinded `BuyProceedsNote` commitment ZK-proven inside `coReceiptFillCircuit` under the
    /// in-circuit salt `proceedsSalt5(fill_key, nf)`.
    pub buy_proceeds_cm: [u8; 32],
    /// Rolling `RemainderCoReceiptNote` commitment ZK-proven inside `coReceiptFillCircuit` (`[0; 32]` iff full fill).
    pub remainder_cm: [u8; 32],
    pub bus_port_commit: [u8; 32],
    pub sell_decimals: u8,
    pub mmr_link: Option<LinkedMmrLinkArgs>,
}

impl FlashBeginCoReceiptFillArgs {
    pub const FIXED_BODY_LEN: usize =
        32 + 32 + ShieldedCoReceiptTerms::LEN + 8 + 8 + 8 + 32 + 32 + 32 + 1 + 1;

    #[cfg(feature = "alloc")]
    pub fn encode_vec(&self) -> Option<Vec<u8>> {
        let extra = self.mmr_link.as_ref().map_or(0, LinkedMmrLinkArgs::encoded_len);
        let mut out = alloc::vec![0u8; 1 + Self::FIXED_BODY_LEN + extra];
        let n = self.encode_into(&mut out)?;
        out.truncate(n);
        Some(out)
    }

    pub fn encode_into(&self, dst: &mut [u8]) -> Option<usize> {
        let extra = self.mmr_link.as_ref().map_or(0, LinkedMmrLinkArgs::encoded_len);
        let total = 1 + Self::FIXED_BODY_LEN + extra;
        if dst.len() < total {
            return None;
        }
        let mut p = 0usize;
        dst[p] = ix::FLASH_BEGIN_CORECEIPT_FILL;
        p += 1;
        dst[p..p + 32].copy_from_slice(&self.pool_root);
        p += 32;
        dst[p..p + 32].copy_from_slice(&self.nullifier);
        p += 32;
        dst[p..p + ShieldedCoReceiptTerms::LEN].copy_from_slice(&self.terms.encode());
        p += ShieldedCoReceiptTerms::LEN;
        dst[p..p + 8].copy_from_slice(&self.rem_sell_before.to_le_bytes());
        p += 8;
        dst[p..p + 8].copy_from_slice(&self.sold_amount.to_le_bytes());
        p += 8;
        dst[p..p + 8].copy_from_slice(&self.buy_delivered.to_le_bytes());
        p += 8;
        dst[p..p + 32].copy_from_slice(&self.buy_proceeds_cm);
        p += 32;
        dst[p..p + 32].copy_from_slice(&self.remainder_cm);
        p += 32;
        dst[p..p + 32].copy_from_slice(&self.bus_port_commit);
        p += 32;
        dst[p] = self.sell_decimals;
        p += 1;
        match &self.mmr_link {
            None => {
                dst[p] = 0;
                p += 1;
            }
            Some(link) => {
                dst[p] = 1;
                p += 1;
                let written = link.encode_into(&mut dst[p..])?;
                p += written;
            }
        }
        Some(p)
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() < Self::FIXED_BODY_LEN {
            return None;
        }
        let mut p = 0usize;
        let pool_root = *arr32(body, p);
        p += 32;
        let nullifier = *arr32(body, p);
        p += 32;
        let terms = ShieldedCoReceiptTerms::decode(&body[p..p + ShieldedCoReceiptTerms::LEN])?;
        p += ShieldedCoReceiptTerms::LEN;
        let rem_sell_before = u64::from_le_bytes(body[p..p + 8].try_into().ok()?);
        p += 8;
        let sold_amount = u64::from_le_bytes(body[p..p + 8].try_into().ok()?);
        p += 8;
        let buy_delivered = u64::from_le_bytes(body[p..p + 8].try_into().ok()?);
        p += 8;
        let buy_proceeds_cm = *arr32(body, p);
        p += 32;
        let remainder_cm = *arr32(body, p);
        p += 32;
        let bus_port_commit = *arr32(body, p);
        p += 32;
        let sell_decimals = body[p];
        p += 1;
        let has_mmr = body[p];
        p += 1;
        let mmr_link = match has_mmr {
            0 => {
                if p != body.len() {
                    return None;
                }
                None
            }
            1 => {
                let (link, consumed) = LinkedMmrLinkArgs::decode(&body[p..])?;
                if p + consumed != body.len() {
                    return None;
                }
                Some(link)
            }
            _ => return None,
        };
        Some(Self {
            pool_root,
            nullifier,
            terms,
            rem_sell_before,
            sold_amount,
            buy_delivered,
            buy_proceeds_cm,
            remainder_cm,
            bus_port_commit,
            sell_decimals,
            mmr_link,
        })
    }
}

/// Zero-copy borrowed view over an encoded `FLASH_BEGIN_CORECEIPT_FILL` body (`SBPFv3` stack-safe).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FlashBeginCoReceiptFillHead<'a> {
    pub pool_root: &'a [u8; 32],
    pub nullifier: &'a [u8; 32],
    pub terms_bytes: &'a [u8],
    pub rem_sell_before: u64,
    pub sold_amount: u64,
    pub buy_delivered: u64,
    pub buy_proceeds_cm: &'a [u8; 32],
    pub remainder_cm: &'a [u8; 32],
    pub bus_port_commit: &'a [u8; 32],
    pub sell_decimals: u8,
    pub mmr_raw: Option<&'a [u8]>,
}

impl<'a> FlashBeginCoReceiptFillHead<'a> {
    pub fn parse(body: &'a [u8]) -> Option<Self> {
        if body.len() < FlashBeginCoReceiptFillArgs::FIXED_BODY_LEN {
            return None;
        }
        let mut p = 0usize;
        let pool_root = arr32(body, p);
        p += 32;
        let nullifier = arr32(body, p);
        p += 32;
        let terms_bytes = &body[p..p + ShieldedCoReceiptTerms::LEN];
        p += ShieldedCoReceiptTerms::LEN;
        let rem_sell_before = u64::from_le_bytes(body[p..p + 8].try_into().ok()?);
        p += 8;
        let sold_amount = u64::from_le_bytes(body[p..p + 8].try_into().ok()?);
        p += 8;
        let buy_delivered = u64::from_le_bytes(body[p..p + 8].try_into().ok()?);
        p += 8;
        let buy_proceeds_cm = arr32(body, p);
        p += 32;
        let remainder_cm = arr32(body, p);
        p += 32;
        let bus_port_commit = arr32(body, p);
        p += 32;
        let sell_decimals = body[p];
        p += 1;
        let has_mmr = body[p];
        p += 1;
        let mmr_raw = match has_mmr {
            0 => {
                if p != body.len() {
                    return None;
                }
                None
            }
            1 => {
                let tail = &body[p..];
                if tail.len() < LinkedMmrLinkArgs::FIXED_LEN {
                    return None;
                }
                let ns = usize::from(tail[75]);
                if ns > MAX_MMR_SIBLINGS || tail.len() != LinkedMmrLinkArgs::FIXED_LEN + ns * 32 {
                    return None;
                }
                Some(tail)
            }
            _ => return None,
        };
        Some(Self {
            pool_root,
            nullifier,
            terms_bytes,
            rem_sell_before,
            sold_amount,
            buy_delivered,
            buy_proceeds_cm,
            remainder_cm,
            bus_port_commit,
            sell_decimals,
            mmr_raw,
        })
    }
}

/// `FLASH_SETTLE_CORECEIPT_FILL` (opcode `100`, `9 B` body): solver settles `buy_delivered ==
/// lock.buy_delivered >= lock.min_buy_required`, inserting the ZK-proven blinded `buy_proceeds_cm`
/// (+ `RemainderCoReceiptNote` when partial) and closing `FlashFillLock`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FlashSettleCoReceiptFillArgs {
    pub buy_delivered: u64,
    pub buy_decimals: u8,
}

impl FlashSettleCoReceiptFillArgs {
    pub const BODY_LEN: usize = 8 + 1;

    pub fn encode_bytes(&self) -> [u8; 1 + Self::BODY_LEN] {
        let mut out = [0u8; 1 + Self::BODY_LEN];
        out[0] = ix::FLASH_SETTLE_CORECEIPT_FILL;
        out[1..9].copy_from_slice(&self.buy_delivered.to_le_bytes());
        out[9] = self.buy_decimals;
        out
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        Some(Self {
            buy_delivered: u64::from_le_bytes(body[0..8].try_into().ok()?),
            buy_decimals: body[8],
        })
    }
}

/// `CANCEL_OR_RECLAIM_CORECEIPT` (opcode `101`, `394 B` body): instant private owner cancel
/// (`mode = 0`, `now_slot <= terms.expiry_slot`) or post-expiry owner reclaim (`mode = 1`,
/// `now_slot > terms.expiry_slot`), verified under `meta.coreceipt_fill_vk_digest` using the
/// **same** canonical `fill_key` nullifier as solver fills!
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CancelOrReclaimCoReceiptArgs {
    pub pool_root: [u8; 32],
    pub nullifier: [u8; 32],
    pub terms: ShieldedCoReceiptTerms,
    /// [`CANCEL_MODE_OWNER_CANCEL`] (`0`) or [`CANCEL_MODE_POST_EXPIRY_RECLAIM`] (`1`).
    pub mode: u8,
    pub rem_sell_before: u64,
    /// Optional fresh standard shielded refund note (`[0u8; 32]` iff `public_out == rem_sell_before`).
    pub refund_cm: [u8; 32],
    /// Optional public withdrawal amount (`0` iff purely shielded refund note).
    pub public_out: u64,
    pub decimals: u8,
}

impl CancelOrReclaimCoReceiptArgs {
    pub const BODY_LEN: usize = 32 + 32 + ShieldedCoReceiptTerms::LEN + 1 + 8 + 32 + 8 + 1;

    pub fn encode_bytes(&self) -> [u8; 1 + Self::BODY_LEN] {
        let mut out = [0u8; 1 + Self::BODY_LEN];
        let mut p = 0usize;
        out[p] = ix::CANCEL_OR_RECLAIM_CORECEIPT;
        p += 1;
        out[p..p + 32].copy_from_slice(&self.pool_root);
        p += 32;
        out[p..p + 32].copy_from_slice(&self.nullifier);
        p += 32;
        out[p..p + ShieldedCoReceiptTerms::LEN].copy_from_slice(&self.terms.encode());
        p += ShieldedCoReceiptTerms::LEN;
        out[p] = self.mode;
        p += 1;
        out[p..p + 8].copy_from_slice(&self.rem_sell_before.to_le_bytes());
        p += 8;
        out[p..p + 32].copy_from_slice(&self.refund_cm);
        p += 32;
        out[p..p + 8].copy_from_slice(&self.public_out.to_le_bytes());
        p += 8;
        out[p] = self.decimals;
        out
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        let mut p = 0usize;
        let pool_root = *arr32(body, p);
        p += 32;
        let nullifier = *arr32(body, p);
        p += 32;
        let terms = ShieldedCoReceiptTerms::decode(&body[p..p + ShieldedCoReceiptTerms::LEN])?;
        p += ShieldedCoReceiptTerms::LEN;
        let mode = body[p];
        p += 1;
        if mode != CANCEL_MODE_OWNER_CANCEL && mode != CANCEL_MODE_POST_EXPIRY_RECLAIM {
            return None;
        }
        let rem_sell_before = u64::from_le_bytes(body[p..p + 8].try_into().ok()?);
        p += 8;
        let refund_cm = *arr32(body, p);
        p += 32;
        let public_out = u64::from_le_bytes(body[p..p + 8].try_into().ok()?);
        p += 8;
        let decimals = body[p];
        Some(Self {
            pool_root,
            nullifier,
            terms,
            mode,
            rem_sell_before,
            refund_cm,
            public_out,
            decimals,
        })
    }
}

/// `SETTLE_OR_REFUND_POOL5_PAYWORD` (opcode `102`, `176 B` body): shielded `DRGPAYW/v1` PayWord
/// channel settlement (`settle_mode = 0`, `k > 0`, payee-authenticated) or post-expiry refund
/// (`settle_mode = 1`, `k == 0`, `now_slot >= expiry_slot`, payer-authenticated), verified under
/// `meta.payword_vk_digest` against the `26`-word `Pool5PayWordSettlePublic` statement.
///
/// The `32 B` circuit `binding` (words `22..26`) is recomputed deterministically on-chain via
/// [`crate::pool5_payword::pool5_payword_binding`] over `(program_id, pool_id, pool_scope,
/// expiry_slot, settle_mode, recipient, recipient_tok, memo_hash)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SettleOrRefundPool5PayWordArgs {
    pub pool_root: [u8; 32],
    pub nullifier: [u8; 32],
    pub payee_proceeds_cm: [u8; 32],
    pub payer_refund_cm: [u8; 32],
    pub expiry_slot: u64,
    pub settle_mode: u64,
    pub memo_hash: [u8; 32],
}

impl SettleOrRefundPool5PayWordArgs {
    pub const BODY_LEN: usize = 32 * 5 + 8 * 2;

    pub fn to_public(
        &self,
        pool_scope: [u8; 32],
        binding: [u8; 32],
    ) -> Pool5PayWordSettlePublic {
        Pool5PayWordSettlePublic {
            pool_root: self.pool_root,
            pool_scope,
            nf: self.nullifier,
            payee_proceeds_cm: self.payee_proceeds_cm,
            payer_refund_cm: self.payer_refund_cm,
            expiry_slot: self.expiry_slot,
            settle_mode: self.settle_mode,
            binding,
        }
    }

    pub fn encode_bytes(&self) -> [u8; 1 + Self::BODY_LEN] {
        let mut out = [0u8; 1 + Self::BODY_LEN];
        let mut p = 0usize;
        out[p] = ix::SETTLE_OR_REFUND_POOL5_PAYWORD;
        p += 1;
        out[p..p + 32].copy_from_slice(&self.pool_root);
        p += 32;
        out[p..p + 32].copy_from_slice(&self.nullifier);
        p += 32;
        out[p..p + 32].copy_from_slice(&self.payee_proceeds_cm);
        p += 32;
        out[p..p + 32].copy_from_slice(&self.payer_refund_cm);
        p += 32;
        out[p..p + 8].copy_from_slice(&self.expiry_slot.to_le_bytes());
        p += 8;
        out[p..p + 8].copy_from_slice(&self.settle_mode.to_le_bytes());
        p += 8;
        out[p..p + 32].copy_from_slice(&self.memo_hash);
        out
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        let mut p = 0usize;
        let pool_root = *arr32(body, p);
        p += 32;
        let nullifier = *arr32(body, p);
        p += 32;
        let payee_proceeds_cm = *arr32(body, p);
        p += 32;
        let payer_refund_cm = *arr32(body, p);
        p += 32;
        let expiry_slot = u64::from_le_bytes(body[p..p + 8].try_into().ok()?);
        p += 8;
        let settle_mode = u64::from_le_bytes(body[p..p + 8].try_into().ok()?);
        p += 8;
        if settle_mode != PAYWORD_SETTLE_MODE_TICKS && settle_mode != PAYWORD_SETTLE_MODE_REFUND {
            return None;
        }
        let memo_hash = *arr32(body, p);
        Some(Self {
            pool_root,
            nullifier,
            payee_proceeds_cm,
            payer_refund_cm,
            expiry_slot,
            settle_mode,
            memo_hash,
        })
    }
}

/// Zero-copy borrowed view over an encoded `CANCEL_OR_RECLAIM_CORECEIPT` body (`SBPFv3` stack-safe).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CancelOrReclaimCoReceiptHead<'a> {
    pub pool_root: &'a [u8; 32],
    pub nullifier: &'a [u8; 32],
    pub terms_bytes: &'a [u8],
    pub mode: u8,
    pub rem_sell_before: u64,
    pub refund_cm: &'a [u8; 32],
    pub public_out: u64,
    pub decimals: u8,
}

impl<'a> CancelOrReclaimCoReceiptHead<'a> {
    pub fn parse(body: &'a [u8]) -> Option<Self> {
        if body.len() != CancelOrReclaimCoReceiptArgs::BODY_LEN {
            return None;
        }
        let mut p = 0usize;
        let pool_root = arr32(body, p);
        p += 32;
        let nullifier = arr32(body, p);
        p += 32;
        let terms_bytes = &body[p..p + ShieldedCoReceiptTerms::LEN];
        p += ShieldedCoReceiptTerms::LEN;
        let mode = body[p];
        p += 1;
        if mode != CANCEL_MODE_OWNER_CANCEL && mode != CANCEL_MODE_POST_EXPIRY_RECLAIM {
            return None;
        }
        let rem_sell_before = u64::from_le_bytes(body[p..p + 8].try_into().ok()?);
        p += 8;
        let refund_cm = arr32(body, p);
        p += 32;
        let public_out = u64::from_le_bytes(body[p..p + 8].try_into().ok()?);
        p += 8;
        let decimals = body[p];
        Some(Self {
            pool_root,
            nullifier,
            terms_bytes,
            mode,
            rem_sell_before,
            refund_cm,
            public_out,
            decimals,
        })
    }
}

// -------------------------------------------------------------------------------------------------
// Single-Source `PanZk.Pool.CoReceiptFill.coReceiptFillCircuit` Statement & Witness Builder
// -------------------------------------------------------------------------------------------------

/// Domain tag of the solver-delegable order `FillKey` (`15 B`, `79 B` 1-block preimage).
pub const CORECEIPT_FILL_KEY_TAG: &[u8; 15] = b"DRGCOREC/FKEY/1";

/// Unified `coReceiptFillCircuit` action modes matching `PanZk.Pool.CoReceiptFill`.
pub const CORECEIPT_ACTION_FILL: u64 = 0;
pub const CORECEIPT_ACTION_MAKER_CANCEL: u64 = 1;
pub const CORECEIPT_ACTION_POST_EXPIRY_RECLAIM: u64 = 2;

/// Number of public `u64` words in `PanZk.Pool.CoReceiptFill.coReceiptFillCircuit` (`50` words).
pub const CORECEIPT_FILL_PUB_WORDS: usize = 50;
/// Canonical verifier public-I/O block length for `CORECEIPT_FILL_PUB_WORDS` (`2 + 10 * 50 = 502 B`).
pub const CORECEIPT_FILL_PUB_IO_BYTES: usize = 2 + 10 * CORECEIPT_FILL_PUB_WORDS;

/// Exact witness trace length of `coReceiptFillCircuit(depth)` (`4,379` at `d = 2`; `7,829` at `d = 12`).
pub const fn coreceipt_fill_words(depth: usize) -> usize {
    3_689 + 345 * depth
}

const _: () = {
    assert!(coreceipt_fill_words(2) == 4_379);
    assert!(coreceipt_fill_words(12) == 7_829);
};

/// Solver-delegable order `FillKey` (`79 B <= 135 B`, 1 `TurboSHAKE256` block), matching
/// `PanZk.Pool.CoReceiptFill.coReceiptFillKey`.
pub fn coreceipt_fill_key(app_tag: &[u8; 32], fill_secret: &[u8; 32]) -> [u8; 32] {
    let mut pre = [0u8; 15 + 64];
    pre[0..15].copy_from_slice(CORECEIPT_FILL_KEY_TAG);
    pre[15..47].copy_from_slice(app_tag);
    pre[47..79].copy_from_slice(fill_secret);
    let mut out = [0u8; 32];
    turboshake256(&pre, POOL_HASH_DOMAIN, &mut out);
    out
}

/// Canonical `ShieldedCoReceipt` note `owner_root` (`73 B <= 135 B`, 1 `TurboSHAKE256` block),
/// matching `PanZk.Pool.CoReceiptFill.coReceiptNoteOwnerRoot`:
/// `TurboSHAKE256_0x1F("DRGCRWN/1" || fill_key || maker_owner_root)[0..32]`.
pub fn coreceipt_note_owner_root(fill_key: &[u8; 32], maker_owner_root: &[u8; 32]) -> [u8; 32] {
    let mut pre = [0u8; 9 + 64];
    pre[0..9].copy_from_slice(CORECEIPT_OWNER_TAG);
    pre[9..41].copy_from_slice(fill_key);
    pre[41..73].copy_from_slice(maker_owner_root);
    let mut out = [0u8; 32];
    turboshake256(&pre, POOL_HASH_DOMAIN, &mut out);
    out
}

/// Deterministic in-circuit `24 B` remainder-note salt (`56 B <= 135 B`, 1 `TurboSHAKE256` block),
/// matching `PanZk.Pool.CoReceiptFill.remSalt5`:
/// `TurboSHAKE256_0x1F("DRGCOREC/RSALT/1" || nf || rem_after_le8)[0..24]`.
pub fn coreceipt_remainder_salt_in_circuit(nf: &[u8; 32], rem_after: u64) -> [u8; 24] {
    let mut pre = [0u8; 16 + 32 + 8];
    pre[0..16].copy_from_slice(REMAINDER_SALT_TAG);
    pre[16..48].copy_from_slice(nf);
    pre[48..56].copy_from_slice(&rem_after.to_le_bytes());
    let mut out = [0u8; 24];
    turboshake256(&pre, POOL_HASH_DOMAIN, &mut out);
    out
}

/// Deterministic in-circuit `24 B` `BuyProceedsNote` salt (`80 B <= 135 B`, 1 `TurboSHAKE256`
/// block), matching `PanZk.Pool.CoReceiptFill.proceedsSalt5`:
/// `TurboSHAKE256_0x1F("DRGCOREC/PSALT/1" || fill_key || nf)[0..24]`.
pub fn coreceipt_proceeds_salt_in_circuit(fill_key: &[u8; 32], nf: &[u8; 32]) -> [u8; 24] {
    let mut pre = [0u8; 16 + 64];
    pre[0..16].copy_from_slice(PROCEEDS_SALT_TAG);
    pre[16..48].copy_from_slice(fill_key);
    pre[48..80].copy_from_slice(nf);
    let mut out = [0u8; 24];
    turboshake256(&pre, POOL_HASH_DOMAIN, &mut out);
    out
}

/// Canonical 1-block (`80 B` payload -> `134 B <= 135 B` total) `DRGLINK/BUS/v1` witness payload
/// matching `PanZk.Pool.CoReceiptFill.coReceiptBusWords`:
/// `sell_mint(32) || buy_mint(32) || sold_amount_le8 || min_buy_required_le8`.
pub fn coreceipt_fill_bus_words_80b(
    sell_mint: &[u8; 32],
    buy_mint: &[u8; 32],
    sold_amount: u64,
    min_buy_required: u64,
) -> [u8; 80] {
    let mut out = [0u8; 80];
    out[0..32].copy_from_slice(sell_mint);
    out[32..64].copy_from_slice(buy_mint);
    out[64..72].copy_from_slice(&sold_amount.to_le_bytes());
    out[72..80].copy_from_slice(&min_buy_required.to_le_bytes());
    out
}

/// Public statement (`50` `u64` words) of `PanZk.Pool.CoReceiptFill.coReceiptFillCircuit`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoReceiptFillPublic {
    pub pool_root: [u8; 32],
    pub pool_scope: [u8; 32],
    pub nf: [u8; 32],
    pub app_tag: [u8; 32],
    pub sell_mint: [u8; 32],
    pub action_mode: u64,
    pub rem_sell_before: u64,
    pub out_amount: u64,
    pub remainder_or_refund_cm: [u8; 32],
    pub bus_schema: u64,
    pub buy_mint: [u8; 32],
    pub min_buy_req: u64,
    pub buy_delivered: u64,
    pub receive_precommit: [u8; 32],
    pub buy_proceeds_cm: [u8; 32],
    pub bus_port_commit: [u8; 32],
    pub binding: [u8; 32],
}

impl CoReceiptFillPublic {
    /// Canonical `50` public `u64` words in the exact order of `CoReceiptFillPubWires.toPubIo`.
    pub fn public_words(&self) -> [u64; CORECEIPT_FILL_PUB_WORDS] {
        fn push32(out: &mut [u64; CORECEIPT_FILL_PUB_WORDS], cur: &mut usize, src: &[u8; 32]) {
            for i in 0..4 {
                out[*cur] = u64::from_le_bytes(src[8 * i..8 * i + 8].try_into().unwrap());
                *cur += 1;
            }
        }
        let mut out = [0u64; CORECEIPT_FILL_PUB_WORDS];
        let mut cur = 0usize;
        push32(&mut out, &mut cur, &self.pool_root);
        push32(&mut out, &mut cur, &self.pool_scope);
        push32(&mut out, &mut cur, &self.nf);
        push32(&mut out, &mut cur, &self.app_tag);
        push32(&mut out, &mut cur, &self.sell_mint);
        out[cur] = self.action_mode;
        cur += 1;
        out[cur] = self.rem_sell_before;
        cur += 1;
        out[cur] = self.out_amount;
        cur += 1;
        push32(&mut out, &mut cur, &self.remainder_or_refund_cm);
        out[cur] = self.bus_schema;
        cur += 1;
        push32(&mut out, &mut cur, &self.buy_mint);
        out[cur] = self.min_buy_req;
        cur += 1;
        out[cur] = self.buy_delivered;
        cur += 1;
        push32(&mut out, &mut cur, &self.receive_precommit);
        push32(&mut out, &mut cur, &self.buy_proceeds_cm);
        push32(&mut out, &mut cur, &self.bus_port_commit);
        push32(&mut out, &mut cur, &self.binding);
        debug_assert_eq!(cur, CORECEIPT_FILL_PUB_WORDS);
        out
    }

    /// Canonical verifier public-I/O encoding: `count_le16 || (idx_le16 || val_le64) * 50`.
    pub fn public_io(&self) -> [u8; CORECEIPT_FILL_PUB_IO_BYTES] {
        let words = self.public_words();
        let mut out = [0u8; CORECEIPT_FILL_PUB_IO_BYTES];
        out[0..2].copy_from_slice(&(CORECEIPT_FILL_PUB_WORDS as u16).to_le_bytes());
        for (i, w) in words.iter().enumerate() {
            let at = 2 + 10 * i;
            out[at..at + 2].copy_from_slice(&(i as u16).to_le_bytes());
            out[at + 2..at + 10].copy_from_slice(&w.to_le_bytes());
        }
        out
    }

    /// Verifier `PQVERF02` statements root (`keccak256(1_le16 || keccak256(public_io))`).
    pub fn statements_root(&self) -> [u8; 32] {
        let mut buf = [0u8; 2 + 32];
        buf[0..2].copy_from_slice(&1u16.to_le_bytes());
        buf[2..34].copy_from_slice(&keccak256_hash(&self.public_io()));
        keccak256_hash(&buf)
    }
}

/// Optional salted `DRGLINK/BUS/v1` multi-ZKP bus-port link witness for `CoReceiptFillWitness`.
#[cfg(feature = "alloc")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoReceiptBusLinkWitness {
    pub schema_id: u64,
    pub bus_salt: [u8; 32],
}

/// Unified witness of a `DRGPOOL5` `ShieldedCoReceipt` Fill (`0`), MakerCancel (`1`), or
/// PostExpiryReclaim (`2`) transition matching `PanZk.Pool.CoReceiptFill.coReceiptFillCircuit`.
#[cfg(feature = "alloc")]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoReceiptFillWitness {
    pub depth: usize,
    pub pool_root: [u8; 32],
    pub pool_scope: [u8; 32],
    /// `0` = [`CORECEIPT_ACTION_FILL`], `1` = [`CORECEIPT_ACTION_MAKER_CANCEL`],
    /// `2` = [`CORECEIPT_ACTION_POST_EXPIRY_RECLAIM`].
    pub action_mode: u64,
    pub note_in: DrgPool5Note,
    pub leaf_idx: u64,
    pub maker_owner_root: [u8; 32],
    /// Required for `action_mode ∈ {1, 2}` (`maker_owner_root == pool5_owner_root(pk(sk_spend), guard)`).
    pub sk_spend: [u8; 32],
    pub guardian_policy_root: [u8; 32],
    pub fill_secret: [u8; 32],
    pub path: Vec<QuadStep>,
    /// `sold_amount` (`> 0`) in Fill mode; `public_out` (`0..=rem_before`) in Cancel/Reclaim mode.
    pub out_amount: u64,
    /// Private salt for maker's standard `RefundNote` in Cancel/Reclaim mode (ignored in Fill mode).
    pub refund_salt: [u8; 24],
    /// Fill-only `buy_mint` (must be `[0; 32]` in Cancel/Reclaim).
    pub buy_mint: [u8; 32],
    /// Fill-only `min_buy_required` (`0` in Cancel/Reclaim).
    pub min_buy_required: u64,
    /// Fill-only `buy_delivered >= min_buy_required` (`0` in Cancel/Reclaim).
    pub buy_delivered: u64,
    /// Fill-only maker `receive_precommit` (`[0; 32]` in Cancel/Reclaim).
    pub receive_precommit: [u8; 32],
    pub bus_link: Option<CoReceiptBusLinkWitness>,
    pub binding: [u8; 32],
}

#[cfg(feature = "alloc")]
impl CoReceiptFillWitness {
    /// Preflight the solver's fill against the authenticated order and current
    /// slot before building a trace. Repeat with the latest bank before sending.
    /// The host still enforces time and any required linked evidence.
    pub fn preflight_fill(
        &self,
        terms: &ShieldedCoReceiptTerms,
        now_slot: u64,
    ) -> Result<PartialFillCoReceipt, CoReceiptFlashError> {
        if self.action_mode != CORECEIPT_ACTION_FILL
            || self.note_in.app_tag != terms.app_tag()
            || self.note_in.asset_id != terms.sell_mint
            || self.note_in.owner_root != terms.note_owner_root(&self.fill_secret)
            || self.maker_owner_root != terms.owner_root
            || self.receive_precommit != terms.receive_precommit
            || self.buy_mint != terms.buy_mint
        {
            return Err(CoReceiptFlashError::InvalidTerms);
        }
        let key = coreceipt_fill_key(&self.note_in.app_tag, &self.fill_secret);
        let nf = crate::pool5::pool5_nullifier(
            &key, &self.note_in.commitment(), self.leaf_idx, &self.pool_scope,
        );
        let step = PartialFillCoReceipt::evaluate_step(
            terms, &self.fill_secret, self.note_in.amount, self.out_amount,
            self.buy_delivered, now_slot, &nf,
        )?;
        if self.min_buy_required != step.min_buy_required {
            return Err(CoReceiptFlashError::InvalidTerms);
        }
        Ok(step)
    }

    /// Validate conservation, non-zero `app_tag`, ownership, membership, canonical `fill_key`
    /// nullifier, remainder/refund commitment, blinded `buy_proceeds_cm`, and optional bus-port
    /// link, materializing the exact `SlabM` sequential witness trace with zero magic offsets.
    pub fn build_statement_and_trace(
        &self,
    ) -> Result<(CoReceiptFillPublic, Vec<u64>), CoReceiptFlashError> {
        if self.depth == 0 || self.depth > POOL5_QUAD_DEPTH {
            return Err(Pool5Error::InvalidDepth.into());
        }
        if self.action_mode > CORECEIPT_ACTION_POST_EXPIRY_RECLAIM {
            return Err(CoReceiptFlashError::InvalidTerms);
        }
        if is_zero_32(&self.note_in.app_tag) {
            return Err(CoReceiptFlashError::InvalidTerms);
        }
        if self.path.len() != self.depth {
            return Err(Pool5Error::MerklePathMismatch.into());
        }
        let max_idx = 1u64 << (2 * self.depth);
        if self.leaf_idx >= max_idx {
            return Err(Pool5Error::LeafIndexOutOfRange.into());
        }
        let is_fill = self.action_mode == CORECEIPT_ACTION_FILL;
        let is_cancel = self.action_mode == CORECEIPT_ACTION_MAKER_CANCEL;
        let is_reclaim = self.action_mode == CORECEIPT_ACTION_POST_EXPIRY_RECLAIM;

        let rem_before = self.note_in.amount;
        if rem_before == 0 || self.out_amount > rem_before {
            return Err(CoReceiptFlashError::InvalidFillAmount);
        }
        if is_fill && self.out_amount == 0 {
            return Err(CoReceiptFlashError::InvalidFillAmount);
        }
        let rem_after = rem_before - self.out_amount;

        let fill_key = coreceipt_fill_key(&self.note_in.app_tag, &self.fill_secret);
        let expected_note_owner = coreceipt_note_owner_root(&fill_key, &self.maker_owner_root);
        if !ct_eq_32(&self.note_in.owner_root, &expected_note_owner) {
            return Err(Pool5Error::OwnerRootMismatch.into());
        }
        let pk_prf = pool5_pk_prf(&self.sk_spend);
        let derived_maker_owner = pool5_owner_root(&pk_prf, &self.guardian_policy_root);
        if !is_fill && !ct_eq_32(&self.maker_owner_root, &derived_maker_owner) {
            return Err(Pool5Error::OwnerRootMismatch.into());
        }

        let cm_in = self.note_in.commitment();
        let nf = crate::pool5::pool5_nullifier(&fill_key, &cm_in, self.leaf_idx, &self.pool_scope);

        let rem_salt_det = coreceipt_remainder_salt_in_circuit(&nf, rem_after);
        let proceeds_salt_det = coreceipt_proceeds_salt_in_circuit(&fill_key, &nf);
        let out_owner = if is_fill {
            expected_note_owner
        } else {
            self.maker_owner_root
        };
        let out_tag = if is_fill {
            self.note_in.app_tag
        } else {
            [0u8; 32]
        };
        let out_salt = if is_fill {
            rem_salt_det
        } else {
            self.refund_salt
        };
        let rem_or_ref_note = DrgPool5Note {
            asset_id: self.note_in.asset_id,
            amount: rem_after,
            owner_root: out_owner,
            app_tag: out_tag,
            salt: out_salt,
        };
        let remainder_or_refund_cm = if rem_after > 0 {
            rem_or_ref_note.commitment()
        } else {
            [0u8; 32]
        };

        let (buy_mint, min_buy_req, buy_delivered, receive_precommit, buy_proceeds_cm) = if is_fill
        {
            if self.buy_delivered < self.min_buy_required {
                return Err(CoReceiptFlashError::ShortfallBuyDelivered);
            }
            let proc_note = DrgPool5Note::standard(
                self.buy_mint,
                self.buy_delivered,
                self.receive_precommit,
                proceeds_salt_det,
            );
            (
                self.buy_mint,
                self.min_buy_required,
                self.buy_delivered,
                self.receive_precommit,
                proc_note.commitment(),
            )
        } else {
            if self.bus_link.is_some() {
                return Err(CoReceiptFlashError::InvalidTerms);
            }
            ([0u8; 32], 0u64, 0u64, [0u8; 32], [0u8; 32])
        };

        let (has_bus, bus_schema, bus_salt, bus_port_commit) = match &self.bus_link {
            Some(b) => {
                let payload = coreceipt_fill_bus_words_80b(
                    &self.note_in.asset_id,
                    &buy_mint,
                    self.out_amount,
                    min_buy_req,
                );
                let cm = bus_port_commitment(b.schema_id, &payload, &b.bus_salt)
                    .ok_or(CoReceiptFlashError::InvalidTerms)?;
                (true, b.schema_id, b.bus_salt, cm)
            }
            None => (false, 0u64, [0u8; 32], [0u8; 32]),
        };

        let stmt = CoReceiptFillPublic {
            pool_root: self.pool_root,
            pool_scope: self.pool_scope,
            nf,
            app_tag: self.note_in.app_tag,
            sell_mint: self.note_in.asset_id,
            action_mode: self.action_mode,
            rem_sell_before: rem_before,
            out_amount: self.out_amount,
            remainder_or_refund_cm,
            bus_schema,
            buy_mint,
            min_buy_req,
            buy_delivered,
            receive_precommit,
            buy_proceeds_cm,
            bus_port_commit,
            binding: self.binding,
        };

        // Sequential SlabM cursor — zero hardcoded magic offsets!
        let mut w = Vec::with_capacity(coreceipt_fill_words(self.depth));
        let push32 = |w: &mut Vec<u64>, v: &[u8; 32]| {
            for i in 0..4 {
                w.push(u64::from_le_bytes(v[8 * i..8 * i + 8].try_into().unwrap()));
            }
        };
        let push24 = |w: &mut Vec<u64>, v: &[u8; 24]| {
            for i in 0..3 {
                w.push(u64::from_le_bytes(v[8 * i..8 * i + 8].try_into().unwrap()));
            }
        };
        let push_hash = |w: &mut Vec<u64>, tag: &[u8], body: &[u8]| -> [u8; 32] {
            let mut st: State = absorb_one_block(tag, body);
            w.extend_from_slice(&st);
            for &rc in &RC12 {
                round(&mut st, rc);
                w.extend_from_slice(&st);
            }
            let mut out = [0u8; 32];
            for i in 0..4 {
                out[8 * i..8 * i + 8].copy_from_slice(&st[i].to_le_bytes());
            }
            out
        };
        let nz_carry = |x: u64| -> u64 {
            if x == 0 {
                0
            } else {
                u64::MAX << x.trailing_zeros()
            }
        };
        let add_carries = |a: u64, b: u64, cin: bool| -> u64 {
            let mut c = 0u64;
            let mut carry = cin;
            for bit in 0..64 {
                let ai = ((a >> bit) & 1) != 0;
                let bi = ((b >> bit) & 1) != 0;
                carry = (ai && bi) || (ai && carry) || (bi && carry);
                if carry {
                    c |= 1u64 << bit;
                }
            }
            c
        };

        // 1. Public wires (`50` words):
        w.extend_from_slice(&stmt.public_words());

        // 2. Private primary wires (`37` words):
        w.push(if is_fill { u64::MAX } else { 0 });
        w.push(if is_cancel { u64::MAX } else { 0 });
        w.push(if is_reclaim { u64::MAX } else { 0 });
        w.push(if !is_fill { u64::MAX } else { 0 });
        push32(&mut w, &self.maker_owner_root);
        push32(&mut w, &self.sk_spend);
        push32(&mut w, &self.guardian_policy_root);
        push24(&mut w, &self.note_in.salt);
        w.push(self.leaf_idx);
        push32(&mut w, &self.fill_secret);
        w.push(rem_after);
        push24(&mut w, &self.refund_salt);
        w.extend_from_slice(&[0u64; 4]); // zeroAppTag
        w.push(if has_bus { u64::MAX } else { 0 });
        push32(&mut w, &bus_salt);

        // 3. `assertNonZeroVec4 pub.appTag` (`10` words):
        let mut tag_masks = [0u64; 4];
        for k in 0..4 {
            let word = u64::from_le_bytes(self.note_in.app_tag[8 * k..8 * k + 8].try_into().unwrap());
            w.push(nz_carry(word));
            let m = if word == 0 { 0 } else { u64::MAX };
            tag_masks[k] = m;
            w.push(m);
        }
        w.push((!tag_masks[0]) & (!tag_masks[1]));
        w.push((!tag_masks[2]) & (!tag_masks[3]));

        // 4. `fillKey`, `noteOwnerRoot`, `cmIn`, `nfCalc` 1-block TurboSHAKE256 sponges:
        let mut fk_body = [0u8; 64];
        fk_body[0..32].copy_from_slice(&self.note_in.app_tag);
        fk_body[32..64].copy_from_slice(&self.fill_secret);
        let fk_out = push_hash(&mut w, CORECEIPT_FILL_KEY_TAG, &fk_body);
        debug_assert_eq!(fk_out, fill_key);

        let mut own_body = [0u8; 64];
        own_body[0..32].copy_from_slice(&fill_key);
        own_body[32..64].copy_from_slice(&self.maker_owner_root);
        let own_out = push_hash(&mut w, CORECEIPT_OWNER_TAG, &own_body);
        debug_assert_eq!(own_out, expected_note_owner);

        let cm_out = push_hash(&mut w, POOL5_NOTE_TAG, &self.note_in.body_bytes());
        debug_assert_eq!(cm_out, cm_in);

        let mut nf_body = [0u8; 104];
        nf_body[0..32].copy_from_slice(&fill_key);
        nf_body[32..64].copy_from_slice(&cm_in);
        nf_body[64..72].copy_from_slice(&self.leaf_idx.to_le_bytes());
        nf_body[72..104].copy_from_slice(&self.pool_scope);
        let nf_out = push_hash(&mut w, POOL5_NULLIFIER_TAG, &nf_body);
        debug_assert_eq!(nf_out, nf);

        // 5. Depth-`d` 4-ary Merkle climb (`foldRangeM d`):
        let mut cur = cm_in;
        for (t, step) in self.path.iter().enumerate() {
            let expected_pos = ((self.leaf_idx >> (2 * t)) & 3) as u8;
            if step.position != expected_pos {
                return Err(Pool5Error::MerklePathMismatch.into());
            }
            for p in 0..4u8 {
                w.push(if p == expected_pos { u64::MAX } else { 0 });
            }
            let children = step.children(&cur);
            let mut nd_body = [0u8; 128];
            for (p, child) in children.iter().enumerate() {
                push32(&mut w, child);
                nd_body[32 * p..32 * (p + 1)].copy_from_slice(child);
            }
            cur = push_hash(&mut w, POOL_NODE_TAG, &nd_body);
        }
        if !ct_eq_32(&cur, &self.pool_root) {
            return Err(Pool5Error::MerklePathMismatch.into());
        }

        // 6. Maker ownership sponges (`pkPrf`, `derivedMakerOwner`):
        let pk_out = push_hash(&mut w, POOL5_PK_TAG, &self.sk_spend);
        debug_assert_eq!(pk_out, pk_prf);
        let mut d_own_body = [0u8; 64];
        d_own_body[0..32].copy_from_slice(&pk_prf);
        d_own_body[32..64].copy_from_slice(&self.guardian_policy_root);
        let d_own_out = push_hash(&mut w, POOL5_OWNER_TAG, &d_own_body);
        debug_assert_eq!(d_own_out, derived_maker_owner);

        // 7. Conservation, `remSaltFull`, muxed `(outOwner, outTag, outSalt)`, `remOrRefCmCalc`:
        w.push(nz_carry(rem_before));
        w.push(nz_carry(self.out_amount));
        w.push(if self.out_amount == 0 { 0 } else { u64::MAX });
        w.push(nz_carry(rem_after));
        w.push(if rem_after == 0 { 0 } else { u64::MAX });

        let mut rs_body = [0u8; 40];
        rs_body[0..32].copy_from_slice(&nf);
        rs_body[32..40].copy_from_slice(&rem_after.to_le_bytes());
        let rs_out = push_hash(&mut w, REMAINDER_SALT_TAG, &rs_body);
        debug_assert_eq!(&rs_out[0..24], &rem_salt_det);

        push32(&mut w, &out_owner);
        push32(&mut w, &out_tag);
        push24(&mut w, &out_salt);
        let _ = push_hash(&mut w, POOL5_NOTE_TAG, &rem_or_ref_note.body_bytes());

        // 8. `assertGatedLeW isFill minBuyReq buyDelivered` + `prcsSaltFull` + `buyProcCalc`:
        w.push(add_carries(buy_delivered, !min_buy_req, true));
        let mut ps_body = [0u8; 64];
        ps_body[0..32].copy_from_slice(&fill_key);
        ps_body[32..64].copy_from_slice(&nf);
        let ps_out = push_hash(&mut w, PROCEEDS_SALT_TAG, &ps_body);
        debug_assert_eq!(&ps_out[0..24], &proceeds_salt_det);
        let proc_note_body = DrgPool5Note::standard(
            buy_mint,
            buy_delivered,
            receive_precommit,
            proceeds_salt_det,
        )
        .body_bytes();
        let _ = push_hash(&mut w, POOL5_NOTE_TAG, &proc_note_body);

        // 9. `busCmCalc` (`"DRGLINK/BUS/v1" || schema || sellMint || buyMint || outAmount || minBuyReq || busSalt`):
        let mut bus_body = [0u8; 8 + 80 + 32];
        bus_body[0..8].copy_from_slice(&bus_schema.to_le_bytes());
        bus_body[8..88].copy_from_slice(&coreceipt_fill_bus_words_80b(
            &self.note_in.asset_id,
            &buy_mint,
            self.out_amount,
            min_buy_req,
        ));
        bus_body[88..120].copy_from_slice(&bus_salt);
        let _ = push_hash(&mut w, BUS_PORT_LINK_TAG, &bus_body);

        debug_assert_eq!(w.len(), coreceipt_fill_words(self.depth));
        Ok((stmt, w))
    }
}

/// Synthesize the single-source `PanZk.Pool.CoReceiptFill.coReceiptFillCircuit` public
/// statement and exact `SlabM` sequential witness trace.
#[cfg(feature = "alloc")]
pub fn synthesize_coreceipt_fill_witness(
    wit: &CoReceiptFillWitness,
) -> Result<(CoReceiptFillPublic, Vec<u64>), CoReceiptFlashError> {
    wit.build_statement_and_trace()
}

/// Single-source Lean-emitted depth-2 unified `CoReceiptFill` `WPRG` v1 circuit (`4,379` words, `4,375` rows).
#[cfg(feature = "std")]
pub static CORECEIPT_FILL_D2_WPRG_GZ: &[u8] =
    include_bytes!("../artifacts/coreceipt_fill_d2.wprg.gz");

/// Single-source Lean-emitted depth-12 unified `CoReceiptFill` `WPRG` v1 circuit (`7,829` words, `7,885` rows).
#[cfg(feature = "std")]
pub static CORECEIPT_FILL_D12_WPRG_GZ: &[u8] =
    include_bytes!("../artifacts/coreceipt_fill_d12.wprg.gz");

#[cfg(feature = "std")]
static CORECEIPT_FILL_D2_VK: std::sync::OnceLock<(Vec<u8>, [u8; 32])> = std::sync::OnceLock::new();
#[cfg(feature = "std")]
static CORECEIPT_FILL_D12_VK: std::sync::OnceLock<(Vec<u8>, [u8; 32])> = std::sync::OnceLock::new();

#[cfg(feature = "std")]
fn inflate_coreceipt_vk(gz: &[u8], cap: usize) -> (Vec<u8>, [u8; 32]) {
    use std::io::Read;
    let mut dec = flate2::read::GzDecoder::new(gz);
    let mut wprg = Vec::with_capacity(cap);
    dec.read_to_end(&mut wprg)
        .expect("embedded Lean coreceipt_fill WPRG gzip must decompress");
    dsig_solana_wire::prover::encode_vk_payload(&wprg, &[], &[])
}

/// Lazily decompress and return the cached `(vk_payload, vk_digest)` of `coReceiptFillCircuit 2`.
#[cfg(feature = "std")]
pub fn coreceipt_fill_d2_vk() -> &'static (Vec<u8>, [u8; 32]) {
    CORECEIPT_FILL_D2_VK.get_or_init(|| inflate_coreceipt_vk(CORECEIPT_FILL_D2_WPRG_GZ, 1_000_000))
}

/// Lazily decompress and return the cached `(vk_payload, vk_digest)` of `coReceiptFillCircuit 12`.
#[cfg(feature = "std")]
pub fn coreceipt_fill_d12_vk() -> &'static (Vec<u8>, [u8; 32]) {
    CORECEIPT_FILL_D12_VK.get_or_init(|| inflate_coreceipt_vk(CORECEIPT_FILL_D12_WPRG_GZ, 1_800_000))
}

/// Synthesize a `CoReceiptFillWitness`, generate a `dsig-solana-wire` HVZK proof (`Everyday80` or
/// `Standard128`) against the pinned Lean-emitted `coReceiptFillWprg`, and self-verify it locally.
#[cfg(feature = "std")]
pub fn prove_coreceipt_fill(
    wit: &CoReceiptFillWitness,
    tier: dsig_solana_wire::pcs::SolanaSecurityTier,
    entropy: &[u8; 32],
) -> Result<(CoReceiptFillPublic, dsig_solana_wire::prover::ProvedSlab), CoReceiptFlashError> {
    if is_zero_32(entropy) {
        return Err(CoReceiptFlashError::InvalidTerms);
    }
    let (vk_payload, vk_digest) = match wit.depth {
        2 => coreceipt_fill_d2_vk(),
        POOL5_QUAD_DEPTH => coreceipt_fill_d12_vk(),
        _ => return Err(Pool5Error::InvalidDepth.into()),
    };
    let (stmt, trace) = synthesize_coreceipt_fill_witness(wit)?;
    let pub_raw = stmt.public_words();
    let mut pub_words = [(0u16, 0u64); CORECEIPT_FILL_PUB_WORDS];
    for (i, &word) in pub_raw.iter().enumerate() {
        pub_words[i] = (i as u16, word);
    }
    let proved = dsig_solana_wire::prover::prove_solana_slab_with_tier(
        vk_payload,
        &trace,
        &pub_words,
        tier,
        entropy,
    );
    if proved.vk_digest != *vk_digest || proved.statements_root != stmt.statements_root() {
        return Err(CoReceiptFlashError::InvalidTerms);
    }
    dsig_solana_wire::prover::verify_solana_slab_host_min_tier(vk_payload, &proved, tier)
        .map_err(|_| CoReceiptFlashError::InvalidTerms)?;
    Ok((stmt, proved))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_maker_creds() -> ([u8; 32], [u8; 32], [u8; 32]) {
        let sk = [0x11; 32];
        let guard = [0x22; 32];
        let owner = crate::pool5::pool5_owner_root(&crate::pool5::pool5_pk_prf(&sk), &guard);
        (sk, guard, owner)
    }

    fn sample_terms() -> ShieldedCoReceiptTerms {
        let (_, _, owner_root) = sample_maker_creds();
        ShieldedCoReceiptTerms {
            sell_mint: [0x01; 32],
            buy_mint: [0x02; 32],
            total_sell: 1_000,
            start_min_buy: 2_000,
            end_min_buy: 1_500,
            auction_start_slot: 100,
            auction_end_slot: 200,
            expiry_slot: 300,
            min_lot: 100,
            receive_precommit: owner_root,
            owner_root,
            predicate_vk_digest: [0x0C; 32],
            linked_context_digest: [0x0D; 32],
            nonce: [0x0E; 32],
        }
    }

    #[test]
    fn market_pool_init_requires_five_keys_and_explicit_tier() {
        for min_security_tier in [ZK_RECEIPT_TIER, ZK_RECEIPT_TIER_STANDARD128] {
            let args = InitPool5Args {
                pool_id: [1; 32],
                cluster_genesis: [2; 32],
                verifier_program: [3; 32],
                spend_vk_digest: [4; 32],
                coreceipt_fill_vk_digest: [5; 32],
                payword_vk_digest: [6; 32],
                joinsplit_vk_digest: [7; 32],
                association_vk_digest: [8; 32],
                depth: 12,
                min_security_tier,
            };
            let mut wire = args.encode_bytes();
            assert_eq!(wire.len(), 259);
            assert_eq!(InitPool5Args::decode(&wire[1..]), Some(args));
            assert!(InitPool5Args::decode(&wire).is_none());
            for len in [225, 226, 257] {
                assert!(InitPool5Args::decode(&wire[1..=len]).is_none());
            }
            wire[258] = 0;
            assert!(InitPool5Args::decode(&wire[1..]).is_none());
        }
    }

    #[test]
    fn rolling_partial_fills_conserve_value_and_prevent_rounding_leakage() {
        let terms = sample_terms();
        let fill_secret = [0x77; 32];
        terms.validate().unwrap();
        assert_eq!(ShieldedCoReceiptTerms::decode(&terms.encode()), Some(terms));

        assert_eq!(terms.min_buy_for_fill(1_000, 150).unwrap(), 1_750);
        assert_eq!(
            PartialFillCoReceipt::evaluate_step(&terms, &fill_secret, 1_000, 50, 200, 150, &[0x11; 32]),
            Err(CoReceiptFlashError::BelowMinLot)
        );
        assert_eq!(
            PartialFillCoReceipt::evaluate_step(&terms, &fill_secret, 1_000, 333, 582, 150, &[0x11; 32]),
            Err(CoReceiptFlashError::ShortfallBuyDelivered)
        );

        let nf1 = [0x11; 32];
        let step1 = PartialFillCoReceipt::evaluate_step(
            &terms, &fill_secret, 1_000, 333, 583, 150, &nf1
        )
        .unwrap();
        assert_eq!(step1.rem_after, 667);
        assert_eq!(step1.buy_proceeds_note.amount, 583);
        assert_eq!(step1.buy_proceeds_note.asset_id, terms.buy_mint);
        assert_eq!(step1.buy_proceeds_note.owner_root, terms.receive_precommit);
        let rem1 = step1.remainder_note.expect("partial fill must mint RemainderCoReceiptNote");
        assert_eq!(rem1.amount, 667);
        assert_eq!(rem1.app_tag, terms.app_tag());
        assert_eq!(rem1.owner_root, terms.note_owner_root(&fill_secret));

        let nf2 = [0x22; 32];
        let step2 = PartialFillCoReceipt::evaluate_step(
            &terms, &fill_secret, 667, 600, 1_050, 150, &nf2
        )
        .unwrap();
        assert_eq!(step2.rem_after, 67);
        let rem2 = step2.remainder_note.expect("remainder 67 must mint RemainderCoReceiptNote");
        assert_eq!(rem2.amount, 67);

        let nf3 = [0x33; 32];
        let step3 = PartialFillCoReceipt::evaluate_step(
            &terms, &fill_secret, 67, 67, 118, 150, &nf3
        )
        .unwrap();
        assert_eq!(step3.rem_after, 0);
        assert!(step3.remainder_note.is_none());

        assert!(step1.buy_proceeds_note.amount + step2.buy_proceeds_note.amount + step3.buy_proceeds_note.amount >= 1_750);
        assert_eq!(
            PartialFillCoReceipt::evaluate_step(&terms, &fill_secret, 67, 67, 200, 301, &nf3),
            Err(CoReceiptFlashError::OrderExpired)
        );
    }

    #[test]
    fn bus_port_link_and_mmr_verify_ix_bind_shared_witness_salted() {
        let r_bus = [0x9Au8; 32];
        let r_bus_2 = [0x9Bu8; 32];
        let p1 = coreceipt_fill_bus_words_80b(&[1; 32], &[2; 32], 500, 900);
        let p_diff = coreceipt_fill_bus_words_80b(&[1; 32], &[2; 32], 501, 900);
        let c1 = bus_port_commitment(SCHEMA_CORECEIPT_FILL_V1, &p1, &r_bus).unwrap();
        let c2 = bus_port_commitment(SCHEMA_CORECEIPT_FILL_V1, &p1, &r_bus).unwrap();
        let c_diff_salt = bus_port_commitment(SCHEMA_CORECEIPT_FILL_V1, &p1, &r_bus_2).unwrap();
        let c_diff_amt = bus_port_commitment(SCHEMA_CORECEIPT_FILL_V1, &p_diff, &r_bus).unwrap();
        assert_eq!(c1, c2);
        assert_ne!(c1, c_diff_salt);
        assert_ne!(c1, c_diff_amt);
        assert!(bus_port_commitment(SCHEMA_ZOLEAN_THEOREM_V1, b"x", &[0u8; 32]).is_none());

        let link = LinkedMmrLinkArgs {
            leaf_index: 7,
            vk_digest: [0x42; 32],
            linked_context_digest: [0x55; 32],
            batch_count: 1,
            security_tier: ZK_RECEIPT_TIER,
            num_siblings: 0,
            siblings: [[0u8; 32]; MAX_MMR_SIBLINGS],
        };
        let mut ix_buf = [0u8; 1 + 76 + 32 * MAX_MMR_SIBLINGS];
        let n = link.encode_mmr_verify_ix(&c1, &mut ix_buf).unwrap();
        assert_eq!(n, 77);
        assert_eq!(ix_buf[0], ZK_OP_VERIFY_MMR_INCLUSION);
        assert_eq!(
            &ix_buf[41..73],
            &linked_bus_statements_root(&link.linked_context_digest, &c1)
        );
        assert_ne!(
            linked_bus_statements_root(&link.linked_context_digest, &c1),
            linked_bus_statements_root(&link.linked_context_digest, &c_diff_amt)
        );
    }

    #[test]
    fn flash_lock_and_args_roundtrip() {
        let lock = FlashFillLock {
            pool_id: [1; 32],
            nullifier: [2; 32],
            solver: [3; 32],
            sell_mint: [4; 32],
            buy_mint: [5; 32],
            sold_amount: 500,
            rem_after: 500,
            min_buy_required: 900,
            buy_delivered: 925,
            buy_proceeds_cm: [6; 32],
            remainder_cm: [8; 32],
            bus_port_commit: [9; 32],
            bump: 251,
        };
        let mut buf = [0u8; FlashFillLock::LEN];
        lock.pack(&mut buf).unwrap();
        assert_eq!(FlashFillLock::unpack(&buf), Some(lock));

        let begin = FlashBeginCoReceiptFillArgs {
            pool_root: [0x11; 32],
            nullifier: [0x22; 32],
            terms: sample_terms(),
            rem_sell_before: 1_000,
            sold_amount: 400,
            buy_delivered: 810,
            buy_proceeds_cm: [0x33; 32],
            remainder_cm: [0x34; 32],
            bus_port_commit: [0x44; 32],
            sell_decimals: 6,
            mmr_link: Some(LinkedMmrLinkArgs {
                leaf_index: 3,
                vk_digest: [0x0C; 32],
                linked_context_digest: [0x0D; 32],
                batch_count: 1,
                security_tier: ZK_RECEIPT_TIER,
                num_siblings: 2,
                siblings: {
                    let mut s = [[0u8; 32]; MAX_MMR_SIBLINGS];
                    s[0] = [0xAA; 32];
                    s[1] = [0xBB; 32];
                    s
                },
            }),
        };
        let wire = begin.encode_vec().unwrap();
        assert_eq!(wire[0], ix::FLASH_BEGIN_CORECEIPT_FILL);
        assert_eq!(FlashBeginCoReceiptFillArgs::decode(&wire[1..]), Some(begin));

        let cancel = CancelOrReclaimCoReceiptArgs {
            pool_root: [0x11; 32],
            nullifier: [0x22; 32],
            terms: sample_terms(),
            mode: CANCEL_MODE_OWNER_CANCEL,
            rem_sell_before: 1_000,
            refund_cm: [0x55; 32],
            public_out: 200,
            decimals: 6,
        };
        let c_wire = cancel.encode_bytes();
        assert_eq!(c_wire[0], ix::CANCEL_OR_RECLAIM_CORECEIPT);
        assert_eq!(CancelOrReclaimCoReceiptArgs::decode(&c_wire[1..]), Some(cancel));
        assert!(CancelOrReclaimCoReceiptHead::parse(&c_wire[1..]).is_some());
    }

    #[cfg(feature = "std")]
    fn check_wprg_v1_rows(wprg: &[u8], trace: &[u64]) -> usize {
        assert_eq!(&wprg[0..4], b"WPRG");
        let rd32 = |off: usize| u32::from_le_bytes(wprg[off..off + 4].try_into().unwrap()) as usize;
        assert_eq!(rd32(4), 1);
        let num_words = rd32(8);
        let rows = rd32(24);
        assert_eq!(num_words, trace.len());
        let lins = 3 * rows;
        let const_off = 36;
        let offsets_off = const_off + 8 * lins;
        let terms_off = offsets_off + 4 * (lins + 1);
        let eval_shift = |val: u64, tag: u8, arg: u8| -> u64 {
            match tag {
                0 => val,
                1 => if arg >= 64 { 0 } else { val << arg },
                2 => if arg >= 64 { 0 } else { val >> arg },
                3 => ((val as i64) >> arg.min(63)) as u64,
                5 => val.rotate_right(u32::from(arg % 64)),
                _ => panic!("unexpected WPRG shift op ({tag}, {arg})"),
            }
        };
        let eval_lin = |l: usize| -> u64 {
            let mut acc = u64::from_le_bytes(
                wprg[const_off + 8 * l..const_off + 8 * (l + 1)]
                    .try_into()
                    .unwrap(),
            );
            let start = rd32(offsets_off + 4 * l);
            let end = rd32(offsets_off + 4 * (l + 1));
            for t in start..end {
                let toff = terms_off + 6 * t;
                let idx = rd32(toff);
                let tag = wprg[toff + 4];
                let arg = wprg[toff + 5];
                acc ^= eval_shift(trace[idx], tag, arg);
            }
            acc
        };
        for r in 0..rows {
            let a = eval_lin(3 * r);
            let b = eval_lin(3 * r + 1);
            let c = eval_lin(3 * r + 2);
            assert_eq!(
                (a & b) ^ c,
                0,
                "CoReceiptFill WPRG row {r} failed: a={a:#018x}, b={b:#018x}, c={c:#018x}"
            );
        }
        rows
    }

    #[test]
    fn coreceipt_fill_witness_builder_and_negative_teeth() {
        use crate::pool5::{pool5_scope, SparsePool5Tree};

        let (sk, guard, maker_owner) = sample_maker_creds();
        let terms = sample_terms();
        let fill_secret = [0x77; 32];
        let note_in = terms.initial_note(&fill_secret, [0x42; 24]);
        let scope = pool5_scope(&[0xAA; 32], &[0xBB; 32], &[0xCC; 32]);

        for &depth in &[2usize, POOL5_QUAD_DEPTH] {
            let mut tree = SparsePool5Tree::new(depth).unwrap();
            tree.insert([0x11; 32]).unwrap();
            let (idx, root) = tree.insert(note_in.commitment()).unwrap();
            let (path, _) = tree.opening(idx).unwrap();

            // 1. Partial fill (`sold = 400 < 1000`, `rem_after = 600 > 0`) + active bus-port link:
            let wit_partial = CoReceiptFillWitness {
                depth,
                pool_root: root,
                pool_scope: scope,
                action_mode: CORECEIPT_ACTION_FILL,
                note_in,
                leaf_idx: u64::from(idx),
                maker_owner_root: maker_owner,
                sk_spend: [0u8; 32], // solver does NOT know maker's sk_spend!
                guardian_policy_root: [0u8; 32],
                fill_secret,
                path: path.clone(),
                out_amount: 400,
                refund_salt: [0u8; 24],
                buy_mint: terms.buy_mint,
                min_buy_required: 700,
                buy_delivered: 720,
                receive_precommit: terms.receive_precommit,
                bus_link: Some(CoReceiptBusLinkWitness {
                    schema_id: SCHEMA_CORECEIPT_FILL_V1,
                    bus_salt: [0x9A; 32],
                }),
                binding: [0xEE; 32],
            };
            let step = wit_partial.preflight_fill(&terms, 150).unwrap();
            let mut small = wit_partial.clone();
            small.out_amount = 50;
            assert_eq!(small.preflight_fill(&terms, 150), Err(CoReceiptFlashError::BelowMinLot));
            assert_eq!(wit_partial.preflight_fill(&terms, 301), Err(CoReceiptFlashError::OrderExpired));
            assert_eq!(wit_partial.preflight_fill(&terms, 100), Err(CoReceiptFlashError::ShortfallBuyDelivered));
            assert_eq!(wit_partial.preflight_fill(&terms, 200), Err(CoReceiptFlashError::InvalidTerms));
            let mut changed = terms;
            changed.nonce[0] ^= 1;
            assert_eq!(wit_partial.preflight_fill(&changed, 150), Err(CoReceiptFlashError::InvalidTerms));
            let (stmt_p, trace_p) = wit_partial.build_statement_and_trace().unwrap();
            assert_eq!(stmt_p.buy_proceeds_cm, step.buy_proceeds_note.commitment());
            assert_eq!(stmt_p.remainder_or_refund_cm, step.remainder_note.unwrap().commitment());
            assert_eq!(trace_p.len(), coreceipt_fill_words(depth));
            assert_ne!(stmt_p.remainder_or_refund_cm, [0u8; 32]);
            assert_ne!(stmt_p.buy_proceeds_cm, [0u8; 32]);
            assert_ne!(stmt_p.bus_port_commit, [0u8; 32]);

            // 2. Full fill (`sold = 1000`, `rem_after = 0`) + no bus-port link:
            let wit_full = CoReceiptFillWitness {
                out_amount: 1_000,
                bus_link: None,
                ..wit_partial.clone()
            };
            let (stmt_f, trace_f) = wit_full.build_statement_and_trace().unwrap();
            assert_eq!(trace_f.len(), coreceipt_fill_words(depth));
            assert_eq!(stmt_f.remainder_or_refund_cm, [0u8; 32]);
            assert_eq!(stmt_f.bus_port_commit, [0u8; 32]);

            // 3. Maker cancel (`action_mode = 1`) emits IDENTICAL nullifier as solver fill!
            let wit_cancel = CoReceiptFillWitness {
                action_mode: CORECEIPT_ACTION_MAKER_CANCEL,
                sk_spend: sk,
                guardian_policy_root: guard,
                out_amount: 300,
                refund_salt: [0x88; 24],
                buy_mint: [0u8; 32],
                min_buy_required: 0,
                buy_delivered: 0,
                receive_precommit: [0u8; 32],
                bus_link: None,
                ..wit_partial.clone()
            };
            let (stmt_c, trace_c) = wit_cancel.build_statement_and_trace().unwrap();
            assert_eq!(trace_c.len(), coreceipt_fill_words(depth));
            assert_eq!(stmt_c.nf, stmt_p.nf, "maker cancel MUST collide on exact same fill_key nullifier!");
            assert_eq!(stmt_c.remainder_or_refund_cm, terms.refund_note(700, [0x88; 24]).commitment());

            // 4. Negative teeth: overfill, zero-fill, underpay buy, wrong sk_spend on cancel, standard note!
            assert_eq!(
                CoReceiptFillWitness { out_amount: 1_001, ..wit_partial.clone() }.build_statement_and_trace(),
                Err(CoReceiptFlashError::InvalidFillAmount)
            );
            assert_eq!(
                CoReceiptFillWitness { out_amount: 0, ..wit_partial.clone() }.build_statement_and_trace(),
                Err(CoReceiptFlashError::InvalidFillAmount)
            );
            assert_eq!(
                CoReceiptFillWitness { buy_delivered: 699, ..wit_partial.clone() }.build_statement_and_trace(),
                Err(CoReceiptFlashError::ShortfallBuyDelivered)
            );
            assert_eq!(
                CoReceiptFillWitness { sk_spend: [0xFF; 32], ..wit_cancel }.build_statement_and_trace(),
                Err(Pool5Error::OwnerRootMismatch.into())
            );
        }
    }

    #[cfg(feature = "std")]
    #[test]
    fn embedded_lean_coreceipt_fill_d2_and_d12_wprg_parity_fill_and_cancel_and_statements_root() {
        use crate::pool5::{pool5_scope, SparsePool5Tree};
        use std::io::Read;

        for (gz, depth, expected_rows) in [
            (CORECEIPT_FILL_D2_WPRG_GZ, 2usize, 4_375usize),
            (CORECEIPT_FILL_D12_WPRG_GZ, POOL5_QUAD_DEPTH, 7_885usize),
        ] {
            let mut dec = flate2::read::GzDecoder::new(gz);
            let mut wprg = Vec::new();
            dec.read_to_end(&mut wprg)
                .expect("decompress embedded coreceipt_fill wprg");

            let (sk, guard, maker_owner) = sample_maker_creds();
            let terms = sample_terms();
            let fill_secret = [0x77; 32];
            let note_in = terms.initial_note(&fill_secret, [0x42; 24]);
            let prog = [0xAA; 32];
            let pool_id = [0xCC; 32];
            let scope = pool5_scope(&prog, &[0xBB; 32], &pool_id);

            let mut tree = SparsePool5Tree::new(depth).unwrap();
            tree.insert([0x11; 32]).unwrap();
            let (idx, root) = tree.insert(note_in.commitment()).unwrap();
            let (path_steps, _) = tree.opening(idx).unwrap();

            let fill_key = coreceipt_fill_key(&note_in.app_tag, &fill_secret);
            let nf = crate::pool5::pool5_nullifier(
                &fill_key,
                &note_in.commitment(),
                u64::from(idx),
                &scope,
            );
            let rem_cm = terms.remainder_note(&fill_secret, 600, &nf).commitment();
            // The maker recomputes the proceeds commitment from its own `fill_secret` and the
            // public `nf`; the fill witness carries no proceeds salt.
            let proc_cm = terms.buy_proceeds_note(720, &fill_secret, &nf).commitment();
            let bus_salt = [0x9A; 32];
            let bus_payload =
                coreceipt_fill_bus_words_80b(&terms.sell_mint, &terms.buy_mint, 400, 700);
            let c_bus =
                bus_port_commitment(SCHEMA_CORECEIPT_FILL_V1, &bus_payload, &bus_salt).unwrap();
            let binding = coreceipt_fill_binding(
                &prog,
                &pool_id,
                &scope,
                &note_in.app_tag,
                1_000,
                400,
                &rem_cm,
                &proc_cm,
                &c_bus,
                &[0x5E; 32],
            );
            // The binding commits to the solver: another signer gets a different statement.
            assert_ne!(
                binding,
                coreceipt_fill_binding(
                    &prog,
                    &pool_id,
                    &scope,
                    &note_in.app_tag,
                    1_000,
                    400,
                    &rem_cm,
                    &proc_cm,
                    &c_bus,
                    &[0x5F; 32],
                )
            );

            // 1. Partial fill (`action_mode = 0`) + active salted bus link + blinded buy_proceeds_cm:
            let wit_fill = CoReceiptFillWitness {
                depth,
                pool_root: root,
                pool_scope: scope,
                action_mode: CORECEIPT_ACTION_FILL,
                note_in,
                leaf_idx: u64::from(idx),
                maker_owner_root: maker_owner,
                sk_spend: [0u8; 32],
                guardian_policy_root: [0u8; 32],
                fill_secret,
                path: path_steps.clone(),
                out_amount: 400,
                refund_salt: [0u8; 24],
                buy_mint: terms.buy_mint,
                min_buy_required: 700,
                buy_delivered: 720,
                receive_precommit: terms.receive_precommit,
                bus_link: Some(CoReceiptBusLinkWitness {
                    schema_id: SCHEMA_CORECEIPT_FILL_V1,
                    bus_salt,
                }),
                binding,
            };
            let (stmt_f, trace_f) = synthesize_coreceipt_fill_witness(&wit_fill).unwrap();
            assert_eq!(check_wprg_v1_rows(&wprg, &trace_f), expected_rows);
            assert_eq!(
                stmt_f.statements_root(),
                coreceipt_fill_statements_root(
                    &prog,
                    &pool_id,
                    &scope,
                    &root,
                    &nf,
                    &note_in.app_tag,
                    &terms.sell_mint,
                    1_000,
                    400,
                    &rem_cm,
                    SCHEMA_CORECEIPT_FILL_V1,
                    &terms.buy_mint,
                    700,
                    720,
                    &terms.receive_precommit,
                    &proc_cm,
                    &c_bus,
                    &[0x5E; 32],
                )
            );

            // A solver cannot commit the maker's `BuyProceedsNote` under a salt of its own
            // choosing. Rebuild the proceeds-note sponge consistently for a free salt and publish
            // that commitment: the rows tying the note's salt words to
            // `proceedsSalt5(fill_key, nf)` fail.
            {
                let block = trace_f.len() - 2 * 325;
                let honest_note = terms.buy_proceeds_note(720, &fill_secret, &nf);
                let honest_st: State = absorb_one_block(POOL5_NOTE_TAG, &honest_note.body_bytes());
                assert_eq!(&trace_f[block..block + 25], &honest_st[..]);
                assert_eq!(stmt_f.buy_proceeds_cm, proc_cm);
                assert_eq!(&trace_f[38..42], &stmt_f.public_words()[38..42]);

                let forged_note = DrgPool5Note::standard(
                    terms.buy_mint,
                    720,
                    terms.receive_precommit,
                    [0x61; 24],
                );
                let forged_cm = forged_note.commitment();
                assert_ne!(forged_cm, proc_cm);
                let mut forged = trace_f.clone();
                let mut st: State = absorb_one_block(POOL5_NOTE_TAG, &forged_note.body_bytes());
                forged[block..block + 25].copy_from_slice(&st);
                for (r, &rc) in RC12.iter().enumerate() {
                    round(&mut st, rc);
                    forged[block + 25 * (r + 1)..block + 25 * (r + 2)].copy_from_slice(&st);
                }
                for i in 0..4 {
                    forged[38 + i] =
                        u64::from_le_bytes(forged_cm[8 * i..8 * i + 8].try_into().unwrap());
                }
                assert!(
                    std::panic::catch_unwind(|| check_wprg_v1_rows(&wprg, &forged)).is_err(),
                    "a proceeds commitment under a solver-chosen salt must violate the rows"
                );
            }

            // 2. Maker cancel (`action_mode = 1`) + post-expiry reclaim (`action_mode = 2`):
            let recipient = [0x91; 32];
            let recipient_tok = [0x92; 32];
            let refund_salt = [0x88; 24];
            let refund_cm = terms.refund_note(700, refund_salt).commitment();
            for (mode_u8, act) in [
                (CANCEL_MODE_OWNER_CANCEL, CORECEIPT_ACTION_MAKER_CANCEL),
                (CANCEL_MODE_POST_EXPIRY_RECLAIM, CORECEIPT_ACTION_POST_EXPIRY_RECLAIM),
            ] {
                let c_bind = coreceipt_cancel_binding(
                    &prog,
                    &pool_id,
                    &scope,
                    mode_u8,
                    terms.expiry_slot,
                    &recipient,
                    &recipient_tok,
                    6,
                );
                let wit_c = CoReceiptFillWitness {
                    depth,
                    pool_root: root,
                    pool_scope: scope,
                    action_mode: act,
                    note_in,
                    leaf_idx: u64::from(idx),
                    maker_owner_root: maker_owner,
                    sk_spend: sk,
                    guardian_policy_root: guard,
                    fill_secret,
                    path: path_steps.clone(),
                    out_amount: 300,
                    refund_salt,
                    buy_mint: [0u8; 32],
                    min_buy_required: 0,
                    buy_delivered: 0,
                    receive_precommit: [0u8; 32],
                    bus_link: None,
                    binding: c_bind,
                };
                let (stmt_c, trace_c) = synthesize_coreceipt_fill_witness(&wit_c).unwrap();
                assert_eq!(check_wprg_v1_rows(&wprg, &trace_c), expected_rows);
                assert_eq!(stmt_c.nf, stmt_f.nf);
                assert_eq!(
                    stmt_c.statements_root(),
                    coreceipt_cancel_statements_root(
                        &prog,
                        &pool_id,
                        &scope,
                        &root,
                        &nf,
                        &note_in.app_tag,
                        &terms.sell_mint,
                        mode_u8,
                        terms.expiry_slot,
                        1_000,
                        &refund_cm,
                        300,
                        &recipient,
                        &recipient_tok,
                        6,
                    )
                );
            }

            // 3. Negative tooth: mutating public `min_buy_req` (word 32) or `out_amount` (word 22) violates Lean WPRG!
            let mut forged_bus = trace_f.clone();
            forged_bus[32] = 0; // attempt witness substitution on min_buy_req
            assert!(
                std::panic::catch_unwind(|| check_wprg_v1_rows(&wprg, &forged_bus)).is_err(),
                "Lean CoReceiptFill WPRG must reject forged public min_buy_req"
            );
            let mut forged_over = trace_f;
            forged_over[22] = 1_001; // out_amount > rem_sell_before
            assert!(
                std::panic::catch_unwind(|| check_wprg_v1_rows(&wprg, &forged_over)).is_err(),
                "Lean CoReceiptFill WPRG must reject forged overfill"
            );
        }
    }
}
