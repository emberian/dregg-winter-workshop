// SPDX-License-Identifier: AGPL-3.0-or-later
//! Universal frozen-vault escape wire codecs for `boundKey` programs, venues, and LP-tracked pools
//! (`SolanaLift.Shown.EscapeItem.ProgramOut`, `PanZk.Zkvm.FrozenProgram`).
//!
//! One path for every program or venue whose frozen ledger account is keyed under `Closing.boundKey`:
//! * [`PROGRAM_INIT`] (`35`): opens the frozen account record, checks `boundKey(names, terms, asset)`,
//!   resolves `(mint, decimals)` from `regRoot` when `asset >> 48 == 0x351D` (L1-bridged), and
//!   creates the `224`-byte [`ProgramState`] PDA (`[PROGRAM_STATE_SEED, vault, root, k]`).
//!   For `asset == 0` or ledger-only assets (`asset >> 48 != 0x351D`), `mint = [0; 32]` and
//!   `rem_tok = 0` so SOL-only legs still leave cleanly.
//! * [`PROGRAM_LOCK`] (`37`): acquires an optional [`LEASE_SLOTS`]-slot (`900` slots ≈ 6 min) turn
//!   lease with escalating refundable bond (`LEASE_BOND << misses`, slashing any expired unused
//!   bond permanently into `vault` and forbidding immediate re-lock by the expired holder).
//! * [`PROGRAM_LEG`] (`36`): verifies a pinned [`BoundLegStatement`] `VerifiedReceipt` (`status = 2`,
//!   word 20 = [`BOUND_LEG_TAG`], pinned under `vault.v3_vk_hash`), advances [`ProgramState`]
//!   atomically, creates the `104`-byte [`LegVoucher`] PDA, updates per-asset `SSQECNT0` counters
//!   (`k` for SOL, `SSQECNTK` for bridged SPL), and emits 616-byte `EscapeStatementV3` receipt(s).
//! * [`PROGRAM_RECEIPT`] (`38`): crash-safe re-emission of SOL or SPL `EscapeReceipt` from an
//!   existing [`LegVoucher`] PDA without re-proving or recounting.

use super::*;
use crate::bridge_vault::VERIFIED_RECEIPT_V3_MIN_LEN;
use crate::ledger_run::{Crossing, VALUE, compress, owed, token_kind};

pub const PROGRAM_INIT: u8 = 35;
pub const PROGRAM_LEG: u8 = 36;
pub const PROGRAM_LOCK: u8 = 37;
pub const PROGRAM_RECEIPT: u8 = 38;

pub const PROGRAM_STATE_SEED: &[u8; 8] = b"SSQEPRG0";
pub const LEG_VOUCHER_SEED: &[u8; 8] = b"SSQELEG0";
/// Fixed word 20 of [`BoundLegStatement`]: provably disjoint from `Clean.settle` checks 312–313.
pub const BOUND_LEG_TAG: [u8; 8] = *b"SSQBLG01";
pub const BOUND_LEG_TAG_U64: u64 = u64::from_le_bytes(BOUND_LEG_TAG);

pub const PROGRAM_SOL_ITEM_TAG: &[u8; 8] = b"SSQEPRGS";
pub const PROGRAM_TOK_ITEM_TAG: &[u8; 8] = b"SSQEPRGT";
pub const TOKEN_COUNT_NAME_TAG: &[u8; 8] = b"SSQECNTK";

pub const PROGRAM_STATE_LEN: usize = 224;
pub const LEG_VOUCHER_LEN: usize = 104;

pub const LEASE_SLOTS: u64 = 900;
pub const LEASE_BOND: u64 = 10_000_000;
pub const MAX_MISSES: u64 = 10;
pub const L1_ASSET_CLASS: u64 = 0x351D;

/// Transaction-binding mode for [`PROGRAM_LEG`].
pub const MODE_DIRECT_EXIT: u8 = 0;
pub const MODE_LEDGER_HOLDER: u8 = 1;
pub const MODE_LEDGER_ONE_TIME: u8 = 2;

/// `Closing.boundKey(names, terms, asset)`: head `[23, asset, 0, 0]` followed by `names`, `terms`,
/// and 10 tail blocks `[19, 0, 0, 0]`.
pub fn bound_key(names: Dg, terms: Dg, asset: u64) -> Dg {
    let mut blocks = [[19u64, 0, 0, 0]; 12];
    blocks[0] = names;
    blocks[1] = terms;
    chain_from([23, asset, 0, 0], &blocks)
}

/// Registry value `bridgeOf(mint, decimals) = chain H [dg(mint), [19, token_kind(decimals), 0, 0]]`.
pub fn bridge_of(mint: &[u8; 32], decimals: u8) -> Dg {
    chain_from(ZERO, &[dg(mint), [19, token_kind(decimals), 0, 0]])
}

/// Bridged L1 asset ID derived from `(mint, decimals)`: `(bridgeOf[0] & 0xffff_ffff_ffff) | (0x351D << 48)`.
pub fn mint_asset(mint: &[u8; 32], decimals: u8) -> u64 {
    (bridge_of(mint, decimals)[0] & 0x0000_ffff_ffff_ffff) | (L1_ASSET_CLASS << 48)
}

/// Registry key `l1Key(asset) = [0, asset, 1, 0]`.
pub fn l1_key(asset: u64) -> Dg {
    [0, asset, 1, 0]
}

/// Mode 0 (`DirectExit`) transaction digest matching `EscapeProgram.computeDirectTx`,
/// `FrozenProgram.txOf`, and `panzk_zkvm::solana_squared::step::tx_of`.
pub fn direct_tx(
    tx_salt: &Dg,
    k: &Dg,
    to: &[u8; 32],
    mint: &[u8; 32],
    decimals: u8,
    pay_sol: u64,
    pay_tok: u64,
) -> Dg {
    let mut exits = [Crossing { to: ZERO, n: 0, kind: 0, data: ZERO }; 2];
    let mut len = 0usize;
    if pay_sol != 0 {
        exits[len] = Crossing { to: dg(to), n: pay_sol, kind: VALUE, data: ZERO };
        len += 1;
    }
    if pay_tok != 0 {
        exits[len] = Crossing { to: dg(to), n: pay_tok, kind: token_kind(decimals), data: dg(mint) };
        len += 1;
    }
    let due = owed(&exits[..len]);
    let inner = compress(tx_salt, &due);
    let head = compress(&ZERO, &inner);
    compress(&head, k)
}

/// Mode 1 (`LedgerHolder`) transaction digest matching `EscapeProgram.verifyLedgerHolderTx`:
/// `chain_from(compress(ZERO, compress(tx_salt, ZERO)), [k, holder])`.
pub fn ledger_holder_tx(tx_salt: &Dg, k: &Dg, holder: &Dg) -> Dg {
    let inner = compress(tx_salt, &ZERO);
    let head = compress(&ZERO, &inner);
    let mid = compress(&head, k);
    compress(&mid, holder)
}

/// Escape item ID for a program leg's native SOL payout: `Keccak256("SSQEPRGS" || k || nonce_le8)`.
pub fn sol_item_id(h: &impl Keccak256Oracle, k: &Dg, nonce: u64) -> Digest {
    h.keccak256_slices(&[PROGRAM_SOL_ITEM_TAG, bytes(k), &nonce.to_le_bytes()])
}

/// Escape item ID for a program leg's bridged SPL payout:
/// `Keccak256("SSQEPRGT" || k || nonce_le8 || mint)`.
pub fn tok_item_id(h: &impl Keccak256Oracle, k: &Dg, nonce: u64, mint: &[u8; 32]) -> Digest {
    h.keccak256_slices(&[PROGRAM_TOK_ITEM_TAG, bytes(k), &nonce.to_le_bytes(), mint])
}

/// Per-asset `SSQECNT0` counter seed name for bridged SPL tokens:
/// `Keccak256("SSQECNTK" || k || mint)`.
pub fn token_count_name(h: &impl Keccak256Oracle, k: &Dg, mint: &[u8; 32]) -> Digest {
    h.keccak256_slices(&[TOKEN_COUNT_NAME_TAG, bytes(k), mint])
}

/// 32-word (`256`-byte) verified statement slice `[136..392)` inside `VerifiedReceipt` for
/// [`PROGRAM_LEG`]. Word 20 is fixed to [`BOUND_LEG_TAG_U64`], making it provably disjoint from
/// `Clean.settle` (`SettleStatementV3`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BoundLegStatement {
    pub inst: [u8; 32],
    pub account: [u8; 32],
    pub vk: [u8; 32],
    pub before: [u8; 32],
    pub after: [u8; 32],
    pub nonce: u64,
    pub tx: [u8; 32],
    pub slot: u64,
    pub pay_sol: u64,
    pub asset: u64,
    pub pay_tok: u64,
}

impl BoundLegStatement {
    pub fn to_bytes(&self) -> [u8; 256] {
        let mut out = [0u8; 256];
        out[0..32].copy_from_slice(&self.inst);
        out[32..64].copy_from_slice(&self.account);
        out[64..96].copy_from_slice(&self.vk);
        out[96..128].copy_from_slice(&self.before);
        out[128..160].copy_from_slice(&self.after);
        out[160..168].copy_from_slice(&BOUND_LEG_TAG);
        out[168..176].copy_from_slice(&self.nonce.to_le_bytes());
        out[176..208].copy_from_slice(&self.tx);
        out[208..216].copy_from_slice(&self.slot.to_le_bytes());
        out[216..224].copy_from_slice(&self.pay_sol.to_le_bytes());
        out[224..232].copy_from_slice(&self.asset.to_le_bytes());
        out[232..240].copy_from_slice(&self.pay_tok.to_le_bytes());
        // [240..256] remain zero.
        out
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() < 256 || b[160..168] != BOUND_LEG_TAG || b[240..256] != [0u8; 16] {
            return None;
        }
        let arr32 = |o: usize| -> [u8; 32] { b[o..o + 32].try_into().unwrap() };
        let u64le = |o: usize| -> u64 { u64::from_le_bytes(b[o..o + 8].try_into().unwrap()) };
        Some(Self {
            inst: arr32(0),
            account: arr32(32),
            vk: arr32(64),
            before: arr32(96),
            after: arr32(128),
            nonce: u64le(168),
            tx: arr32(176),
            slot: u64le(208),
            pay_sol: u64le(216),
            asset: u64le(224),
            pay_tok: u64le(232),
        })
    }

    pub fn to_verified_receipt(
        &self,
        circuit_or_key_id: &[u8; 32],
        proof_account: &[u8; 32],
        proof_sha256: &[u8; 32],
        opener: &[u8; 32],
    ) -> [u8; VERIFIED_RECEIPT_V3_MIN_LEN] {
        let mut out = [0u8; VERIFIED_RECEIPT_V3_MIN_LEN];
        out[0..8].copy_from_slice(&crate::semvm::last_proof::CHECKED.to_le_bytes());
        out[8..40].copy_from_slice(circuit_or_key_id);
        out[40..72].copy_from_slice(proof_account);
        out[72..104].copy_from_slice(proof_sha256);
        out[104..136].copy_from_slice(opener);
        out[136..392].copy_from_slice(&self.to_bytes());
        out
    }
}

/// On-chain `224`-byte `SSQEPRG0` state PDA layout (`EscapeProgram.ps*`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProgramState {
    pub vk: [u8; 32],
    pub cm: [u8; 32],
    pub nonce: u64,
    pub frozen_slot: u64,
    pub rem_sol: u64,
    pub asset: u64,
    pub rem_tok: u64,
    pub paid_sol: u64,
    pub paid_tok: u64,
    pub mint: [u8; 32],
    pub decimals: u64,
    pub lock_payer: [u8; 32],
    pub lock_until: u64,
    pub lock_bond: u64,
    pub misses: u64,
}

impl ProgramState {
    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != PROGRAM_STATE_LEN || &b[0..8] != PROGRAM_STATE_SEED {
            return None;
        }
        let arr32 = |o: usize| -> [u8; 32] { b[o..o + 32].try_into().unwrap() };
        let u64le = |o: usize| -> u64 { u64::from_le_bytes(b[o..o + 8].try_into().unwrap()) };
        Some(Self {
            vk: arr32(8),
            cm: arr32(40),
            nonce: u64le(72),
            frozen_slot: u64le(80),
            rem_sol: u64le(88),
            asset: u64le(96),
            rem_tok: u64le(104),
            paid_sol: u64le(112),
            paid_tok: u64le(120),
            mint: arr32(128),
            decimals: u64le(160),
            lock_payer: arr32(168),
            lock_until: u64le(200),
            lock_bond: u64le(208),
            misses: u64le(216),
        })
    }
}

/// On-chain `104`-byte `SSQELEG0` voucher PDA layout (`EscapeProgram.lv*`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LegVoucher {
    pub to: [u8; 32],
    pub pay_sol: u64,
    pub pay_tok: u64,
    pub mint: [u8; 32],
    pub decimals: u64,
    pub flags: u64,
}

impl LegVoucher {
    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != LEG_VOUCHER_LEN || &b[0..8] != LEG_VOUCHER_SEED {
            return None;
        }
        let arr32 = |o: usize| -> [u8; 32] { b[o..o + 32].try_into().unwrap() };
        let u64le = |o: usize| -> u64 { u64::from_le_bytes(b[o..o + 8].try_into().unwrap()) };
        Some(Self {
            to: arr32(8),
            pay_sol: u64le(40),
            pay_tok: u64le(48),
            mint: arr32(56),
            decimals: u64le(88),
            flags: u64le(96),
        })
    }
}

/// Encode the brought payload for [`PROGRAM_INIT`]:
/// `[account_opening, names (32), terms (32), asset (8), (if bridged: mint (32), decimals (1), reg_opening)]`.
#[cfg(feature = "std")]
pub fn init_stream(
    account_opening: &[u8],
    names: &Dg,
    terms: &Dg,
    asset: u64,
    bridged: Option<(&[u8; 32], u8, &[u8])>,
) -> Vec<u8> {
    let mut out = Vec::with_capacity(account_opening.len() + 72 + 128);
    out.extend_from_slice(account_opening);
    out.extend_from_slice(bytes(names));
    out.extend_from_slice(bytes(terms));
    out.extend_from_slice(&asset.to_le_bytes());
    if let Some((mint, decimals, reg_opening)) = bridged {
        out.extend_from_slice(mint);
        out.push(decimals);
        out.extend_from_slice(reg_opening);
    }
    out
}

/// Encode instruction data for [`PROGRAM_INIT`] (`35`).
/// `brought` is `[0, stream...]` for inline or [`buffered(len)`] when carried in a buffer account.
#[cfg(feature = "std")]
pub fn init_data(inbox: u64, pins: &[u8; PINS], brought: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(1 + 8 + PINS + brought.len());
    out.push(PROGRAM_INIT);
    out.extend_from_slice(&inbox.to_le_bytes());
    out.extend_from_slice(pins);
    out.extend_from_slice(brought);
    out
}

/// Encode instruction data for [`PROGRAM_LOCK`] (`37`): `[37, k (32)]` (`33` bytes).
#[cfg(feature = "std")]
pub fn lock_data(k: &Dg) -> [u8; 33] {
    let mut out = [0u8; 33];
    out[0] = PROGRAM_LOCK;
    out[1..33].copy_from_slice(bytes(k));
    out
}

/// Encode instruction data for [`PROGRAM_LEG`] (`36`).
#[cfg(feature = "std")]
#[allow(clippy::too_many_arguments)]
pub fn leg_data(
    salt_sol: u64,
    salt_tok: u64,
    pins: &[u8; PINS],
    k: &Dg,
    to: &[u8; 32],
    l1_slot: u64,
    tx_salt: &Dg,
    mode: u8,
    vk_path: Option<(u64, &[[u8; 32]; 3])>,
    holder_brought: Option<&[u8]>,
) -> Vec<u8> {
    let mut out = Vec::with_capacity(291 + 104 + holder_brought.map_or(0, <[u8]>::len));
    out.push(PROGRAM_LEG);
    out.extend_from_slice(&salt_sol.to_le_bytes());
    out.extend_from_slice(&salt_tok.to_le_bytes());
    out.extend_from_slice(pins);
    out.extend_from_slice(bytes(k));
    out.extend_from_slice(to);
    out.extend_from_slice(&l1_slot.to_le_bytes());
    out.extend_from_slice(bytes(tx_salt));
    out.push(mode);
    out.push(u8::from(vk_path.is_some()));
    if let Some((idx, sibs)) = vk_path {
        out.extend_from_slice(&idx.to_le_bytes());
        for s in sibs {
            out.extend_from_slice(s);
        }
    }
    if let Some(hb) = holder_brought {
        out.extend_from_slice(hb);
    }
    out
}

/// Encode instruction data for [`PROGRAM_RECEIPT`] (`38`): `218` bytes.
#[cfg(feature = "std")]
pub fn receipt_data(salt: u64, pins: &[u8; PINS], k: &Dg, nonce: u64, is_token: bool) -> [u8; 218] {
    let mut out = [0u8; 218];
    out[0] = PROGRAM_RECEIPT;
    out[1..9].copy_from_slice(&salt.to_le_bytes());
    out[9..177].copy_from_slice(pins);
    out[177..209].copy_from_slice(bytes(k));
    out[209..217].copy_from_slice(&nonce.to_le_bytes());
    out[217] = u8::from(is_token);
    out
}
