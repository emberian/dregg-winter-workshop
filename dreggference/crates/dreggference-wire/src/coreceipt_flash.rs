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
//!    * The solver executes any Solana DEX swap (e.g., Jupiter / Phoenix CLOB / Raydium) or
//!      cross-fills another `CoReceipt` in intermediate instructions of the same transaction.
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

use crate::anon_pool::{keccak256_hash, zk_statements_root, ZK_RECEIPT_TIER};
use crate::pool5::{
    DrgPool5Note, Pool5Error, Pool5Params, Pool5SpendPublic, POOL5_CORECEIPT_APP_DOMAIN,
};
use crate::pool_spend::POOL_HASH_DOMAIN;

/// Instruction opcodes for `DRGPOOL5` & rolling partial-fill `CoReceipt` flash settlement.
pub mod ix {
    /// Initialize a `DRGPOOL5` depth-`12` multi-asset 4-ary pool account (`10,032 B`).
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
}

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
}

/// Ephemeral flash-fill lock PDA discriminator (`8 B`).
pub const FLASH_LOCK_DISC: [u8; 8] = *b"DRGFLSH1";
/// PDA seed prefix for an ephemeral flash-fill lock: `[SEED_CORECEIPT_FLASH, pool_id, nullifier]`.
pub const SEED_CORECEIPT_FLASH: &[u8] = b"coreceipt_flash";

/// Salted `32 B` multi-ZKP bus-port linking domain tag (`14 B`).
pub const BUS_PORT_LINK_TAG: &[u8; 14] = b"DRGLINK/BUS/v1";
/// Deterministic chained remainder-note salt domain tag (`18 B`).
pub const REMAINDER_SALT_DOMAIN: &[u8; 18] = b"DRGCOREC/REMSALT/1";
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

/// Canonical `88 B` bus-port witness payload linking a `CoReceipt` fill to an external `.zolean`
/// theorem or `pqtlsn` oracle proof:
/// `sell_mint(32) || buy_mint(32) || sold_amount_le8 || min_buy_required_le8 || expiry_slot_le8`.
pub fn coreceipt_fill_bus_payload(
    sell_mint: &[u8; 32],
    buy_mint: &[u8; 32],
    sold_amount: u64,
    min_buy_required: u64,
    expiry_slot: u64,
) -> [u8; 88] {
    let mut out = [0u8; 88];
    out[0..32].copy_from_slice(sell_mint);
    out[32..64].copy_from_slice(buy_mint);
    out[64..72].copy_from_slice(&sold_amount.to_le_bytes());
    out[72..80].copy_from_slice(&min_buy_required.to_le_bytes());
    out[80..88].copy_from_slice(&expiry_slot.to_le_bytes());
    out
}

/// Convenience helper: salted `32 B` `DRGLINK/BUS/v1` port commitment for a `CoReceipt` fill.
pub fn coreceipt_fill_bus_port(
    sell_mint: &[u8; 32],
    buy_mint: &[u8; 32],
    sold_amount: u64,
    min_buy_required: u64,
    expiry_slot: u64,
    r_bus: &[u8; 32],
) -> Option<[u8; 32]> {
    let payload =
        coreceipt_fill_bus_payload(sell_mint, buy_mint, sold_amount, min_buy_required, expiry_slot);
    bus_port_commitment(SCHEMA_CORECEIPT_FILL_V1, &payload, r_bus)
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
        if ns > MAX_MMR_SIBLINGS || self.batch_count == 0 || self.security_tier != ZK_RECEIPT_TIER {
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

    /// Initial `135 B` `DRGPOOL5` note representing `100%` (`total_sell`) of the open `CoReceipt`.
    pub fn initial_note(&self, salt: [u8; 24]) -> DrgPool5Note {
        DrgPool5Note {
            asset_id: self.sell_mint,
            amount: self.total_sell,
            owner_root: self.owner_root,
            app_tag: self.app_tag(),
            salt,
        }
    }

    /// Deterministic `24 B` chained salt for a rolling partial-fill remainder note.
    pub fn remainder_salt(prev_nullifier: &[u8; 32], rem_after: u64) -> [u8; 24] {
        let mut buf = [0u8; 18 + 32 + 8];
        buf[0..18].copy_from_slice(REMAINDER_SALT_DOMAIN);
        buf[18..50].copy_from_slice(prev_nullifier);
        buf[50..58].copy_from_slice(&rem_after.to_le_bytes());
        let h = keccak256_hash(&buf);
        h[0..24].try_into().unwrap()
    }

    /// `BuyProceedsNote` minted to `receive_precommit` in `buy_mint` for `buy_delivered`.
    pub fn buy_proceeds_note(&self, buy_delivered: u64, proceeds_salt: [u8; 24]) -> DrgPool5Note {
        DrgPool5Note::standard(self.buy_mint, buy_delivered, self.receive_precommit, proceeds_salt)
    }

    /// `RemainderCoReceiptNote` minted atomically when `sold < rem_sell`, preserving `app_tag` and
    /// `owner_root` so subsequent partial fills, owner cancel, or post-expiry reclaim chain seamlessly.
    pub fn remainder_note(&self, rem_after: u64, prev_nullifier: &[u8; 32]) -> DrgPool5Note {
        DrgPool5Note {
            asset_id: self.sell_mint,
            amount: rem_after,
            owner_root: self.owner_root,
            app_tag: self.app_tag(),
            salt: Self::remainder_salt(prev_nullifier, rem_after),
        }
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
        rem_sell_before: u64,
        sold: u64,
        buy_delivered: u64,
        now_slot: u64,
        prev_nullifier: &[u8; 32],
        proceeds_salt: [u8; 24],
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
        let buy_proceeds_note = terms.buy_proceeds_note(buy_delivered, proceeds_salt);
        let remainder_note = if rem_after > 0 {
            Some(terms.remainder_note(rem_after, prev_nullifier))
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
// Ephemeral On-Chain `FlashFillLock` PDA (`DRGFLSH1`, `320 B`, 0 Permanent Rent)
// -------------------------------------------------------------------------------------------------

/// Ephemeral lock PDA `[b"coreceipt_flash", pool_id, nullifier]` created in
/// `FLASH_BEGIN_CORECEIPT_FILL` and atomically settled & closed back to `solver` in
/// `FLASH_SETTLE_CORECEIPT_FILL` within the SAME transaction.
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
    pub buy_proceeds_owner: [u8; 32],
    pub proceeds_salt: [u8; 24],
    pub remainder_cm: [u8; 32],
    pub bus_port_commit: [u8; 32],
    pub bump: u8,
}

impl FlashFillLock {
    /// Exact packed account length (`320 B`, 8-byte aligned).
    pub const LEN: usize = 8 + 32 * 5 + 8 * 3 + 32 + 24 + 32 + 32 + 1 + 7;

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
        dst[192..224].copy_from_slice(&self.buy_proceeds_owner);
        dst[224..248].copy_from_slice(&self.proceeds_salt);
        dst[248..280].copy_from_slice(&self.remainder_cm);
        dst[280..312].copy_from_slice(&self.bus_port_commit);
        dst[312] = self.bump;
        dst[313..320].fill(0);
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN
            || src[0..8] != FLASH_LOCK_DISC
            || is_zero_32(arr32(src, 8))
            || is_zero_32(arr32(src, 40))
            || src[313..320] != [0u8; 7]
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
            buy_proceeds_owner: *arr32(src, 192),
            proceeds_salt: src[224..248].try_into().ok()?,
            remainder_cm: *arr32(src, 248),
            bus_port_commit: *arr32(src, 280),
            bump: src[312],
        })
    }
}

const _: () = {
    assert!(FlashFillLock::LEN == 320);
};

// -------------------------------------------------------------------------------------------------
// Canonical `PQVERF02` Claim Bindings & Instruction Payloads
// -------------------------------------------------------------------------------------------------

/// Canonical `PQVERF02` statement binding for `FLASH_BEGIN_CORECEIPT_FILL`.
pub fn coreceipt_fill_statements_root(
    program_id: &[u8; 32],
    pool_id: &[u8; 32],
    pool_scope: &[u8; 32],
    pool_root: &[u8; 32],
    nullifier: &[u8; 32],
    app_tag: &[u8; 32],
    rem_sell: u64,
    sold: u64,
    remainder_cm: &[u8; 32],
    bus_port_commit: &[u8; 32],
) -> [u8; 32] {
    let mut buf = [0u8; 16 + 32 * 5 + 8 * 2 + 32];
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
    buf[p..p + 32].copy_from_slice(bus_port_commit);
    let binding = keccak256_hash(&buf);
    zk_statements_root(pool_root, nullifier, &binding)
}

/// Canonical `PQVERF02` statement binding for `CANCEL_OR_RECLAIM_CORECEIPT`.
#[allow(clippy::too_many_arguments)]
pub fn coreceipt_cancel_statements_root(
    program_id: &[u8; 32],
    pool_id: &[u8; 32],
    pool_scope: &[u8; 32],
    pool_root: &[u8; 32],
    nullifier: &[u8; 32],
    mode: u8,
    expiry_slot: u64,
    refund_cm: &[u8; 32],
    public_out: u64,
    public_mint: &[u8; 32],
    recipient: &[u8; 32],
) -> [u8; 32] {
    let mut buf = [0u8; 18 + 32 * 6 + 1 + 8 * 2];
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
    buf[p..p + 32].copy_from_slice(refund_cm);
    p += 32;
    buf[p..p + 8].copy_from_slice(&public_out.to_le_bytes());
    p += 8;
    buf[p..p + 32].copy_from_slice(public_mint);
    p += 32;
    buf[p..p + 32].copy_from_slice(recipient);
    let binding = keccak256_hash(&buf);
    zk_statements_root(pool_root, nullifier, &binding)
}

/// `INIT_POOL5` (opcode `96`, `161 B` body).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InitPool5Args {
    pub pool_id: [u8; 32],
    pub cluster_genesis: [u8; 32],
    pub verifier_program: [u8; 32],
    pub spend_vk_digest: [u8; 32],
    pub coreceipt_fill_vk_digest: [u8; 32],
    pub depth: u8,
}

impl InitPool5Args {
    pub const BODY_LEN: usize = 32 * 5 + 1;

    pub fn to_params(&self, bump: u8) -> Pool5Params {
        Pool5Params {
            pool_id: self.pool_id,
            cluster_genesis: self.cluster_genesis,
            verifier_program: self.verifier_program,
            spend_vk_digest: self.spend_vk_digest,
            coreceipt_fill_vk_digest: self.coreceipt_fill_vk_digest,
            depth: self.depth,
            bump,
        }
    }

    pub fn encode_bytes(&self) -> [u8; 1 + Self::BODY_LEN] {
        let mut out = [0u8; 1 + Self::BODY_LEN];
        out[0] = ix::INIT_POOL5;
        out[1..33].copy_from_slice(&self.pool_id);
        out[33..65].copy_from_slice(&self.cluster_genesis);
        out[65..97].copy_from_slice(&self.verifier_program);
        out[97..129].copy_from_slice(&self.spend_vk_digest);
        out[129..161].copy_from_slice(&self.coreceipt_fill_vk_digest);
        out[161] = self.depth;
        out
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        Some(Self {
            pool_id: *arr32(body, 0),
            cluster_genesis: *arr32(body, 32),
            verifier_program: *arr32(body, 64),
            spend_vk_digest: *arr32(body, 96),
            coreceipt_fill_vk_digest: *arr32(body, 128),
            depth: body[160],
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
/// `decimals (1 B)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpendPool5PrivateArgs {
    pub pool_root: [u8; 32],
    pub nf0: [u8; 32],
    pub nf1: [u8; 32],
    pub cm_out: [[u8; 32]; 3],
    pub pub_asset: [u8; 32],
    pub pub_out: u64,
    pub binding: [u8; 32],
    pub decimals: u8,
}

impl SpendPool5PrivateArgs {
    pub const BODY_LEN: usize = 32 * 8 + 8 + 1;

    pub fn to_public(&self, pool_scope: [u8; 32]) -> Pool5SpendPublic {
        Pool5SpendPublic {
            pool_root: self.pool_root,
            pool_scope,
            nf0: self.nf0,
            nf1: self.nf1,
            cm_out: self.cm_out,
            pub_asset: self.pub_asset,
            pub_out: self.pub_out,
            binding: self.binding,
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
        out[233..265].copy_from_slice(&self.binding);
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
            binding: *arr32(body, 232),
            decimals: body[264],
        })
    }
}

/// `FLASH_BEGIN_CORECEIPT_FILL` (opcode `99`): rolling partial-fill flash disbursement + optional
/// `PQMMRA02` multi-ZKP `DRGLINK/BUS/v1` verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FlashBeginCoReceiptFillArgs {
    pub pool_root: [u8; 32],
    pub nullifier: [u8; 32],
    pub terms: ShieldedCoReceiptTerms,
    pub rem_sell_before: u64,
    pub sold_amount: u64,
    pub proceeds_salt: [u8; 24],
    pub bus_port_commit: [u8; 32],
    pub sell_decimals: u8,
    pub mmr_link: Option<LinkedMmrLinkArgs>,
}

impl FlashBeginCoReceiptFillArgs {
    pub const FIXED_BODY_LEN: usize =
        32 + 32 + ShieldedCoReceiptTerms::LEN + 8 + 8 + 24 + 32 + 1 + 1;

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
        dst[p..p + 24].copy_from_slice(&self.proceeds_salt);
        p += 24;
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
        let proceeds_salt: [u8; 24] = body[p..p + 24].try_into().ok()?;
        p += 24;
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
            proceeds_salt,
            bus_port_commit,
            sell_decimals,
            mmr_link,
        })
    }
}

/// `FLASH_SETTLE_CORECEIPT_FILL` (opcode `100`, `9 B` body): solver settles `buy_delivered >=
/// min_buy_required`, minting `BuyProceedsNote` (+ `RemainderCoReceiptNote` when partial) and
/// closing `FlashFillLock`.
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

/// `CANCEL_OR_RECLAIM_CORECEIPT` (opcode `101`, `146 B` body): instant private owner cancel
/// (`mode = 0`, `now_slot <= expiry_slot`) or post-expiry owner reclaim (`mode = 1`,
/// `now_slot > expiry_slot`), authorized by `owner_root` ZKP (`PQVERF02`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CancelOrReclaimCoReceiptArgs {
    pub pool_root: [u8; 32],
    pub nullifier: [u8; 32],
    /// [`CANCEL_MODE_OWNER_CANCEL`] (`0`) or [`CANCEL_MODE_POST_EXPIRY_RECLAIM`] (`1`).
    pub mode: u8,
    pub expiry_slot: u64,
    /// Optional fresh shielded replacement note (`[0u8; 32]` if purely public withdrawal).
    pub refund_cm: [u8; 32],
    /// Optional public withdrawal amount (`0` if purely shielded cancel/reclaim).
    pub public_out: u64,
    pub public_mint: [u8; 32],
    pub decimals: u8,
}

impl CancelOrReclaimCoReceiptArgs {
    pub const BODY_LEN: usize = 32 + 32 + 1 + 8 + 32 + 8 + 32 + 1;

    pub fn encode_bytes(&self) -> [u8; 1 + Self::BODY_LEN] {
        let mut out = [0u8; 1 + Self::BODY_LEN];
        out[0] = ix::CANCEL_OR_RECLAIM_CORECEIPT;
        out[1..33].copy_from_slice(&self.pool_root);
        out[33..65].copy_from_slice(&self.nullifier);
        out[65] = self.mode;
        out[66..74].copy_from_slice(&self.expiry_slot.to_le_bytes());
        out[74..106].copy_from_slice(&self.refund_cm);
        out[106..114].copy_from_slice(&self.public_out.to_le_bytes());
        out[114..146].copy_from_slice(&self.public_mint);
        out[146] = self.decimals;
        out
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        let mode = body[64];
        if mode != CANCEL_MODE_OWNER_CANCEL && mode != CANCEL_MODE_POST_EXPIRY_RECLAIM {
            return None;
        }
        Some(Self {
            pool_root: *arr32(body, 0),
            nullifier: *arr32(body, 32),
            mode,
            expiry_slot: u64::from_le_bytes(body[65..73].try_into().ok()?),
            refund_cm: *arr32(body, 73),
            public_out: u64::from_le_bytes(body[105..113].try_into().ok()?),
            public_mint: *arr32(body, 113),
            decimals: body[145],
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_terms() -> ShieldedCoReceiptTerms {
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
            receive_precommit: [0x0A; 32],
            owner_root: [0x0B; 32],
            predicate_vk_digest: [0x0C; 32],
            linked_context_digest: [0x0D; 32],
            nonce: [0x0E; 32],
        }
    }

    #[test]
    fn rolling_partial_fills_conserve_value_and_prevent_rounding_leakage() {
        let terms = sample_terms();
        terms.validate().unwrap();
        assert_eq!(ShieldedCoReceiptTerms::decode(&terms.encode()), Some(terms));

        // At midpoint slot 150, full floor is 1,750 for 1,000 sell units.
        assert_eq!(terms.min_buy_for_fill(1_000, 150).unwrap(), 1_750);
        // Dust fill below min_lot rejected while rem_sell > sold.
        assert_eq!(
            PartialFillCoReceipt::evaluate_step(&terms, 1_000, 50, 200, 150, &[0x11; 32], [1; 24]),
            Err(CoReceiptFlashError::BelowMinLot)
        );
        // Shortfall buy_delivered rejected (reverts atomic flash-fill).
        assert_eq!(
            PartialFillCoReceipt::evaluate_step(&terms, 1_000, 333, 582, 150, &[0x11; 32], [1; 24]),
            Err(CoReceiptFlashError::ShortfallBuyDelivered)
        );

        // Partial fill #1: 333 of 1,000 at slot 150 -> ceil(333 * 1750 / 1000) = ceil(582.75) = 583.
        let nf1 = [0x11; 32];
        let step1 =
            PartialFillCoReceipt::evaluate_step(&terms, 1_000, 333, 583, 150, &nf1, [1; 24]).unwrap();
        assert_eq!(step1.rem_after, 667);
        assert_eq!(step1.buy_proceeds_note.amount, 583);
        assert_eq!(step1.buy_proceeds_note.asset_id, terms.buy_mint);
        assert_eq!(step1.buy_proceeds_note.owner_root, terms.receive_precommit);
        let rem1 = step1.remainder_note.expect("partial fill must mint RemainderCoReceiptNote");
        assert_eq!(rem1.amount, 667);
        assert_eq!(rem1.app_tag, terms.app_tag());
        assert_eq!(rem1.owner_root, terms.owner_root);

        // Partial fill #2: 600 of 667 at slot 150 -> ceil(600 * 1750 / 1000) = 1050.
        let nf2 = [0x22; 32];
        let step2 =
            PartialFillCoReceipt::evaluate_step(&terms, 667, 600, 1_050, 150, &nf2, [2; 24]).unwrap();
        assert_eq!(step2.rem_after, 67);
        let rem2 = step2.remainder_note.expect("remainder 67 must mint RemainderCoReceiptNote");
        assert_eq!(rem2.amount, 67);

        // Final tail fill #3: 67 < min_lot (100) IS ALLOWED because sold == rem_sell_before!
        // ceil(67 * 1750 / 1000) = ceil(117.25) = 118.
        let nf3 = [0x33; 32];
        let step3 =
            PartialFillCoReceipt::evaluate_step(&terms, 67, 67, 118, 150, &nf3, [3; 24]).unwrap();
        assert_eq!(step3.rem_after, 0);
        assert!(step3.remainder_note.is_none());

        // Total proceeds across 3 partial fills: 583 + 1050 + 118 = 1751 >= 1750 (never rounds against maker!).
        assert!(step1.buy_proceeds_note.amount + step2.buy_proceeds_note.amount + step3.buy_proceeds_note.amount >= 1_750);

        // Post-expiry fill rejected.
        assert_eq!(
            PartialFillCoReceipt::evaluate_step(&terms, 67, 67, 200, 301, &nf3, [3; 24]),
            Err(CoReceiptFlashError::OrderExpired)
        );
    }

    #[test]
    fn bus_port_link_and_mmr_verify_ix_bind_shared_witness_salted() {
        let r_bus = [0x9Au8; 32];
        let r_bus_2 = [0x9Bu8; 32];
        let c1 = coreceipt_fill_bus_port(&[1; 32], &[2; 32], 500, 900, 300, &r_bus).unwrap();
        let c2 = coreceipt_fill_bus_port(&[1; 32], &[2; 32], 500, 900, 300, &r_bus).unwrap();
        let c_diff_salt = coreceipt_fill_bus_port(&[1; 32], &[2; 32], 500, 900, 300, &r_bus_2).unwrap();
        let c_diff_amt = coreceipt_fill_bus_port(&[1; 32], &[2; 32], 501, 900, 300, &r_bus).unwrap();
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
            num_siblings: 0, // < 1,000 CU recent_ring fast path!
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
        // Different bus_port_commit produces a different statements_root!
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
            buy_proceeds_owner: [6; 32],
            proceeds_salt: [7; 24],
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
            proceeds_salt: [0x33; 24],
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
    }
}
