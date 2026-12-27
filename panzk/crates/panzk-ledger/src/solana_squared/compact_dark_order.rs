// SPDX-License-Identifier: AGPL-3.0-or-later
//! CompactDarkOrder: `< 2 KB` PQ Threshold/TIBE-Sealed Limit Orders Over `Pool5Spend` & `ClosingBook`
//! (Lean `PanZk.Pool.CompactDarkOrder`).
//!
//! Replaces `88.2 KB` Rank-25 Hint-MLWE flow ciphertexts + `320 KB` `FLAD` admission proofs
//! (`408.2 KB`, `2.05 s`, `26,626` dynamic weights, `15–64` child rooms) with a constant-size
//! `~1.63–1.95 KB` (`1,634 B` compact / `1,826 B` with full view-only keeper mint capability at
//! `CompactProfile::K4`; `1,954 B` / `2,146 B` at quantum-parity `CompactProfile::K5` — constant
//! `O(1)` independent of committee size `N` up to `2,048` seats!) threshold/TIBE-sealed order
//! envelope + verifiable `GF(Q1)` Shamir shares bound directly to a single `Pool5Spend`
//! (`177,696 B`, `192.5 ms` in WASM, verified in **1** `Transparent320` hiding receiver room).
//!
//! ## Architecture & Trust Boundaries
//! 1. **Bit-Exact Lean `OrderTerms` & `intentCommitment`**:
//!    - `intentCommitment(m, o)` is a 1-block-per-node `TurboSHAKE256` (domain `0x1f`) tree over
//!      `(market, side, limit_tick, lots, collateral_per_lot, escrow_amount, fee_cm,
//!      capabilities_digest, blinding)`, matching `PanZk.Pool.CompactDarkOrder.intentCommitment`.
//!    - Carried in the `DRGPOOL5` escrow note's `app_tag` (zero spend key in the view-only
//!      [`KeeperMintCap`]).
//! 2. **`GF(Q1)` Order Packing & Verifiable `(t, N)` Shamir Shares (`Q1 = 2^61 - 139263`)**:
//!    - Packs `(side, limit_tick, lots)` injectively into a single 39-bit scalar `< Q1`
//!      (the exact prime of `FlowZeroLeakClearing`).
//!    - Supports general `(t, N)` (`1 <= t <= N <= 2048`) Shamir sharing with per-seat hash
//!      commitments and degree-`< t` consistency verification.
//! 3. **Constant-Size `< 2 KB` PQ Threshold Envelope ([`CompactThresholdKem`]) + `SSQTIBE1` Adapter**:
//!    - Module-LWE over `R_q = Z_q[X]/(X^256 + 1)` at `pqtr-tske` prime `q = 737,281`
//!      (`CompactProfile::K4`: rank 4, `>= 130`-bit classical Core-SVP; `CompactProfile::K5`:
//!      rank 5, `>= 152`-bit quantum / `168`-bit classical Core-SVP), compressed `(du=10, dv=5)`
//!      with Fujisaki–Okamoto deterministic re-encryption, key-committing `TurboSHAKE256` DEM,
//!      and zero-sum Shamir smudging shares for threshold partial decryption.
//!    - Also provides [`CompactOrderPayload::to_tibe_seal_job`] / [`open_payload_with_tibe_key`]
//!      for direct interoperability with erasure-free `LatticeTibe` (`SSQTIBE1`, zero `.reg` files).
//! 4. **Deterministic Malformed-Share Refund Fallback & 100%-Corrupt-Committee Non-Custodial Safety**:
//!    - Any order whose envelope fails FO re-encryption, fails `GF(Q1)` Shamir verification,
//!      mismatches `intentCommitment` / `escrowNote`, or is underfunded deterministically maps to
//!      [`OrderStatus::Malformed`] (`0`-fill full principal refund in the original escrow asset,
//!      bounded spoiler fee charged solely from `fee_deposit`).
//!    - [`verify_compact_dark_batch_cert`] mirrors Lean `checkBatchConservation`: it enforces
//!      distinct `escrow_cm`s (blocking duplicate-entry double-minting), fixed-width Rust array
//!      parity with Lean `OrderTerms.Shaped`, limit-price improvement, fill bounds, exact note
//!      commitments, and whole-batch money/goods/border/fee conservation. The outer `ClosingBook`
//!      / `Pool5Spend` layer pins `(market, ladder, spoiler_fee, border)` and matches the locked
//!      spent `escrow_cm` + `fee_deposit` multiset one-to-one. Even if **100%** of the committee
//!      is corrupt, zero principal can be stolen or settled worse than `limit_tick` (preventing
//!      arbitrary `spoiler_fee` griefing out of `fee_deposit` relies on `> 2/3`-honest
//!      classification or an in-circuit FO+Shamir proof).
//!    - **Cross-batch global single-spend boundary**: [`verify_compact_dark_batch_cert`] enforces
//!      unique `escrow_cm` within each batch (`DuplicateEscrowCommitment`), preventing fill+refund
//!      double return inside one batch. Preventing replay of the same `escrow_cm` across *two
//!      separate batches* is enforced by the outer `Pool5Spend` / `ClosingBook` global nullifier
//!      set (mandatory integration gate before network activation).
//!    - **Pre-lock vs. post-lock boundary**: `combine_and_open_envelope` is a pure cryptographic
//!      combiner; enforcing that honest seats release decryption partials only *after* `> 2/3`
//!      batch lock is performed by the outer consensus guard (`LatticeTibeMempool.LockGuard`).
//!      Even an all-keys coalition holding every committee share NEVER obtains any trader's
//!      `sk_spend` (zero spend keys appear in [`OrderTerms`] or [`KeeperMintCap`]).
//!    - Exact wire sizes (constant `O(1)` in `N` up to `2,048` seats):
//!      `K4` compact = `1,634 B`, `K4+KeeperCap` = `1,826 B` (both `< 2 KB`);
//!      `K5` compact = `1,954 B` (`< 2 KB`), `K5+KeeperCap` = `2,146 B` (`2.10 KB`).
//!
//! 100% `no_std`/`alloc`-only (`#![forbid(unsafe_code)]`) — intentionally excluded from
//! `wallet.wasm` (`0 B` added to `wallet.wasm.br`).

#![forbid(unsafe_code)]

extern crate alloc;

use alloc::collections::BTreeSet;
use alloc::vec;
use alloc::vec::Vec;

use dreggference_wire::pool5::DrgPool5Note;
use dsig_field::keccak::TurboShake256;
use zeroize::{Zeroize, Zeroizing};

use super::flow_curve::{AggregateExcessDemand, FLOW_TICKS, FlowSide, Q1, add_mod, mul_mod, sub_mod};
use super::flow_keeper::{FlowClear, FlowLadder, GRAINS, clearing_tick};
use super::lattice_tibe::ntt::{Ntt62, Zq62};
use super::lattice_tibe::pack::{pack_bits, unpack_bits};
use super::lattice_tibe::protocol::{DEM_OVERHEAD, dem_open, dem_seal};
use super::lattice_tibe::{
    C1Error, Ciphertext as TibeCiphertext, IdentityKey as TibeIdentityKey, KeyBounds, MasterPubKey,
    Mpk, RingCtx, TibeBatchId, TibeSealJob, decrypt as tibe_decrypt,
};

pub type Hash = [u8; 32];

/// Constant-time byte-slice equality (matches `panzk_tibe::solana_squared::lattice_tibe::gauss::ct_eq`).
#[inline(never)]
fn ct_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= core::hint::black_box(x ^ y);
    }
    core::hint::black_box(diff) == 0
}

// ============================================================================
// 1. Domain Tags & Constants (Bit-Exact with Lean `PanZk.Pool.CompactDarkOrder`)
// ============================================================================

/// Lean `marketTagBytes` (`11 B`).
pub const MARKET_TAG: &[u8; 11] = b"DRGCDOMK/v1";
/// Lean `payoutTagBytes` (`11 B`).
pub const PAYOUT_TAG: &[u8; 11] = b"DRGCDOPO/v1";
/// Lean `capTagBytes` (`12 B`).
pub const CAP_TAG: &[u8; 12] = b"DRGCDOCAP/v1";
/// Lean `termsCoreTagBytes` (`11 B`).
pub const TERMS_CORE_TAG: &[u8; 11] = b"DRGCDOTM/v1";
/// Lean `intentTagBytes` (`11 B`).
pub const INTENT_TAG: &[u8; 11] = b"DRGCDOIN/v1";

const SHARE_LEAF_TAG: &[u8; 11] = b"DRGCDOSH/v1";
const SHARE_ROOT_TAG: &[u8; 11] = b"DRGCDOSR/v1";
const ENVELOPE_MAGIC: &[u8; 8] = b"DRGCDO01";

/// Maximum lots per compact dark order (Lean `maxOrderLots = 2^30`).
pub const MAX_ORDER_LOTS: u64 = 1u64 << 30;

/// Exact byte length of [`OrderWitness`] (`48 B`).
pub const ORDER_WITNESS_BYTES: usize = 48;
/// Exact byte length of [`KeeperMintCap`] (`192 B`).
pub const KEEPER_MINT_CAP_BYTES: usize = 192;
/// Compact payload (`48 B` witness + `32 B` `share_root` = `80 B`).
pub const COMPACT_PAYLOAD_BYTES: usize = ORDER_WITNESS_BYTES + 32;
/// Full keeper-settlement payload (`80 B` + `192 B` `KeeperMintCap` = `272 B`).
pub const FULL_PAYLOAD_BYTES: usize = COMPACT_PAYLOAD_BYTES + KEEPER_MINT_CAP_BYTES;

/// `pqtr-tske` NTT-friendly modulus `q = 737,281 = 45 * 2^14 + 1` (`512 | q - 1`).
pub const Q_KEM: u64 = 737_281;
/// Primitive 512th root of unity modulo [`Q_KEM`] (`540_076^256 ≡ -1 mod 737_281`).
pub const PSI_KEM: u64 = 540_076;
/// Ring degree `d = 256` (`R_q = Z_q[X]/(X^256 + 1)`).
pub const KEM_DEGREE: usize = 256;
/// Compressed bits per coefficient of `u` (`10` bits -> `1,280 B` at `k = 4`, `1,600 B` at `k = 5`).
pub const KEM_DU: u32 = 10;
/// Compressed bits per coefficient of `v` (`5` bits -> `160 B`).
pub const KEM_DV: u32 = 5;
/// Maximum committee seats supported (`2,048 << Q_KEM` and `<< Q1`).
pub const MAX_COMMITTEE_SEATS: usize = 2048;

/// Fixed envelope header bytes: `magic(8) + profile(1) + mode(1) + epoch(8) + pk_digest(32) = 50 B`.
pub const ENVELOPE_HEADER_BYTES: usize = 8 + 1 + 1 + 8 + 32;
/// Compressed `v` ciphertext bytes (`256 * 5 / 8 = 160 B`).
pub const KEM_V_BYTES: usize = (KEM_DEGREE * KEM_DV as usize) / 8;

/// Error type for `CompactDarkOrder` sealing, sharing, opening, and batch verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CompactDarkError {
    InvalidParameters,
    InvalidTick,
    InvalidLots,
    InvalidMarket,
    UnderfundedEscrow,
    MalformedWire,
    MalformedShamirShare,
    DuplicateSeat,
    InsufficientShares,
    KeyMismatch,
    FoReencryptionMismatch,
    DemAuthFailed,
    IntentCommitmentMismatch,
    EscrowCommitmentMismatch,
    DuplicateEscrowCommitment,
    OutputCommitmentMismatch,
    InvalidClearParameters,
    MalleableBorder,
    PinnedParameterMismatch,
    LimitPriceViolation,
    FillBoundsViolation,
    PayoutMismatch,
    MalformedOrderMustRefund,
    FeeAccountingViolation,
    BatchConservationViolation,
    Overflow,
    TibeError(C1Error),
}

// ============================================================================
// 2. Lean-Exact `OrderTerms`, `intentCommitment`, `OrderWitness`, `KeeperMintCap`
// ============================================================================

/// Trading market `(venue, money, goods)` matching Lean `FlowKeeperSettle.Market`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CompactMarket {
    pub venue: Hash,
    pub money: Hash,
    pub goods: Hash,
}

impl CompactMarket {
    pub fn check(&self) -> Result<(), CompactDarkError> {
        if self.money == self.goods {
            return Err(CompactDarkError::InvalidMarket);
        }
        Ok(())
    }

    pub const fn pick(&self, side: FlowSide) -> Hash {
        match side {
            FlowSide::Buy => self.money,
            FlowSide::Sell => self.goods,
        }
    }

    /// 1-block `TurboSHAKE256` digest matching Lean `marketDigest`.
    pub fn digest(&self) -> Hash {
        let mut h = TurboShake256::new(0x1f);
        h.absorb(MARKET_TAG)
            .absorb(&self.venue)
            .absorb(&self.money)
            .absorb(&self.goods);
        let mut out = [0u8; 32];
        h.squeeze(&mut out);
        out
    }
}

/// Compact **48-byte** order clearing witness `(side, limit_tick, lots, blinding)`.
#[derive(Clone, PartialEq, Eq)]
pub struct OrderWitness {
    pub side: FlowSide,
    pub limit_tick: u8,
    pub flags: u16,
    pub lots: u64,
    pub blinding: Hash,
}

impl core::fmt::Debug for OrderWitness {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("OrderWitness(..)")
    }
}

impl Drop for OrderWitness {
    fn drop(&mut self) {
        self.limit_tick.zeroize();
        self.flags.zeroize();
        self.lots.zeroize();
        self.blinding.zeroize();
    }
}

impl OrderWitness {
    pub fn check(&self) -> Result<(), CompactDarkError> {
        if usize::from(self.limit_tick) >= FLOW_TICKS {
            return Err(CompactDarkError::InvalidTick);
        }
        // Flags are reserved-zero to maintain 1-to-1 commitment parity with Lean `OrderTerms`.
        if self.flags != 0 {
            return Err(CompactDarkError::MalformedWire);
        }
        if self.lots == 0 || self.lots > MAX_ORDER_LOTS {
            return Err(CompactDarkError::InvalidLots);
        }
        Ok(())
    }

    /// Canonical 48-byte wire encoding:
    /// `side(1) || limit_tick(1) || flags(2 LE) || reserved(4=0) || lots(8 LE) || blinding(32)`.
    pub fn to_bytes(&self) -> [u8; ORDER_WITNESS_BYTES] {
        let mut out = [0u8; ORDER_WITNESS_BYTES];
        out[0] = match self.side {
            FlowSide::Buy => 0,
            FlowSide::Sell => 1,
        };
        out[1] = self.limit_tick;
        out[2..4].copy_from_slice(&self.flags.to_le_bytes());
        // out[4..8] stays 0 (reserved)
        out[8..16].copy_from_slice(&self.lots.to_le_bytes());
        out[16..48].copy_from_slice(&self.blinding);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, CompactDarkError> {
        if bytes.len() != ORDER_WITNESS_BYTES {
            return Err(CompactDarkError::MalformedWire);
        }
        let side = match bytes[0] {
            0 => FlowSide::Buy,
            1 => FlowSide::Sell,
            _ => return Err(CompactDarkError::MalformedWire),
        };
        let limit_tick = bytes[1];
        if usize::from(limit_tick) >= FLOW_TICKS {
            return Err(CompactDarkError::InvalidTick);
        }
        let flags = u16::from_le_bytes([bytes[2], bytes[3]]);
        if bytes[4..8] != [0u8; 4] {
            return Err(CompactDarkError::MalformedWire);
        }
        let lots = u64::from_le_bytes(bytes[8..16].try_into().unwrap());
        let mut blinding = [0u8; 32];
        blinding.copy_from_slice(&bytes[16..48]);
        let w = Self { side, limit_tick, flags, lots, blinding };
        w.check()?;
        Ok(w)
    }
}

/// View-only keeper mint capability (`192 B`, contains **NO** spend key!).
/// Enables `ClosingBook` / keepers to mint the two uniform output `DRGPOOL5` notes
/// `(out_money, out_goods)` payable strictly to `(money_owner, goods_owner)` with `salt_out`.
#[derive(Clone, PartialEq, Eq)]
pub struct KeeperMintCap {
    pub collateral_per_lot: u64,
    pub escrow_amount: u64,
    pub fee_cm: Hash,
    pub money_owner: Hash,
    pub goods_owner: Hash,
    pub salt_out: [u8; 24],
    pub escrow_owner: Hash,
    pub salt_in: [u8; 24],
}

impl core::fmt::Debug for KeeperMintCap {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("KeeperMintCap(..)")
    }
}

impl Drop for KeeperMintCap {
    fn drop(&mut self) {
        self.collateral_per_lot.zeroize();
        self.escrow_amount.zeroize();
        self.salt_out.zeroize();
        self.salt_in.zeroize();
    }
}

impl KeeperMintCap {
    pub fn to_bytes(&self) -> [u8; KEEPER_MINT_CAP_BYTES] {
        let mut out = [0u8; KEEPER_MINT_CAP_BYTES];
        out[0..8].copy_from_slice(&self.collateral_per_lot.to_le_bytes());
        out[8..16].copy_from_slice(&self.escrow_amount.to_le_bytes());
        out[16..48].copy_from_slice(&self.fee_cm);
        out[48..80].copy_from_slice(&self.money_owner);
        out[80..112].copy_from_slice(&self.goods_owner);
        out[112..136].copy_from_slice(&self.salt_out);
        out[136..168].copy_from_slice(&self.escrow_owner);
        out[168..192].copy_from_slice(&self.salt_in);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, CompactDarkError> {
        if bytes.len() != KEEPER_MINT_CAP_BYTES {
            return Err(CompactDarkError::MalformedWire);
        }
        Ok(Self {
            collateral_per_lot: u64::from_le_bytes(bytes[0..8].try_into().unwrap()),
            escrow_amount: u64::from_le_bytes(bytes[8..16].try_into().unwrap()),
            fee_cm: bytes[16..48].try_into().unwrap(),
            money_owner: bytes[48..80].try_into().unwrap(),
            goods_owner: bytes[80..112].try_into().unwrap(),
            salt_out: bytes[112..136].try_into().unwrap(),
            escrow_owner: bytes[136..168].try_into().unwrap(),
            salt_in: bytes[168..192].try_into().unwrap(),
        })
    }

    /// 1-block digest matching Lean `OrderTerms.payoutCap`.
    pub fn payout_cap(&self) -> Hash {
        let mut h = TurboShake256::new(0x1f);
        h.absorb(PAYOUT_TAG)
            .absorb(&self.money_owner)
            .absorb(&self.goods_owner)
            .absorb(&self.salt_out);
        let mut out = [0u8; 32];
        h.squeeze(&mut out);
        out
    }

    /// 1-block digest matching Lean `OrderTerms.capabilitiesDigest`.
    pub fn capabilities_digest(&self) -> Hash {
        let po = self.payout_cap();
        let mut h = TurboShake256::new(0x1f);
        h.absorb(CAP_TAG)
            .absorb(&po)
            .absorb(&self.escrow_owner)
            .absorb(&self.salt_in);
        let mut out = [0u8; 32];
        h.squeeze(&mut out);
        out
    }
}

/// Complete `OrderTerms` mirroring Lean `PanZk.Pool.CompactDarkOrder.OrderTerms`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OrderTerms {
    pub witness: OrderWitness,
    pub cap: KeeperMintCap,
}

impl OrderTerms {
    pub fn capabilities_digest(&self) -> Hash {
        self.cap.capabilities_digest()
    }

    /// 1-block digest matching Lean `OrderTerms.termsCore`.
    pub fn terms_core(&self) -> Hash {
        let sell_mask = match self.witness.side {
            FlowSide::Buy => 0u64,
            FlowSide::Sell => u64::MAX,
        };
        let cap_digest = self.capabilities_digest();
        let mut h = TurboShake256::new(0x1f);
        h.absorb(TERMS_CORE_TAG)
            .absorb_u64(sell_mask)
            .absorb_u64(u64::from(self.witness.limit_tick))
            .absorb_u64(self.witness.lots)
            .absorb_u64(self.cap.collateral_per_lot)
            .absorb_u64(self.cap.escrow_amount)
            .absorb(&self.cap.fee_cm)
            .absorb(&cap_digest);
        let mut out = [0u8; 32];
        h.squeeze(&mut out);
        out
    }

    /// 1-block digest matching Lean `PanZk.Pool.CompactDarkOrder.intentCommitment`.
    pub fn intent_commitment(&self, market: &CompactMarket) -> Hash {
        let mk = market.digest();
        let core = self.terms_core();
        let mut h = TurboShake256::new(0x1f);
        h.absorb(INTENT_TAG)
            .absorb(&mk)
            .absorb(&core)
            .absorb(&self.witness.blinding);
        let mut out = [0u8; 32];
        h.squeeze(&mut out);
        out
    }

    /// Escrow `DRGPOOL5` note created by the trader's `Pool5Spend` (`app_tag = intentCommitment`).
    pub fn escrow_note(&self, market: &CompactMarket) -> DrgPool5Note {
        DrgPool5Note {
            asset_id: market.pick(self.witness.side),
            amount: self.cap.escrow_amount,
            owner_root: self.cap.escrow_owner,
            app_tag: self.intent_commitment(market),
            salt: self.cap.salt_in,
        }
    }

    /// Standard money output `DRGPOOL5` note (`app_tag = 0`).
    pub fn money_note(&self, market: &CompactMarket, amount: u64) -> DrgPool5Note {
        DrgPool5Note::standard(market.money, amount, self.cap.money_owner, self.cap.salt_out)
    }

    /// Standard goods output `DRGPOOL5` note (`app_tag = 0`).
    pub fn goods_note(&self, market: &CompactMarket, amount: u64) -> DrgPool5Note {
        DrgPool5Note::standard(market.goods, amount, self.cap.goods_owner, self.cap.salt_out)
    }

    /// Check Lean `OrderTerms.WellFunded`.
    pub fn check_well_funded(&self, ladder: &FlowLadder, max_lots: u64) -> Result<(), CompactDarkError> {
        self.witness.check()?;
        if self.witness.lots > max_lots {
            return Err(CompactDarkError::InvalidLots);
        }
        let min_col = ladder
            .collateral(self.witness.side, self.witness.limit_tick)
            .ok_or(CompactDarkError::InvalidParameters)?;
        if self.cap.collateral_per_lot < min_col {
            return Err(CompactDarkError::UnderfundedEscrow);
        }
        let needed = u128::from(self.witness.lots) * u128::from(self.cap.collateral_per_lot);
        if needed > u128::from(self.cap.escrow_amount) {
            return Err(CompactDarkError::UnderfundedEscrow);
        }
        Ok(())
    }

    /// Deterministic grain share per lot (Lean `OrderTerms.grainShare`).
    pub fn grain_share(&self, clear: &FlowClear, status: OrderStatus) -> u64 {
        match status {
            OrderStatus::Malformed => 0,
            OrderStatus::Active => match self.witness.side {
                FlowSide::Sell => {
                    if self.witness.limit_tick < clear.tick {
                        GRAINS
                    } else if self.witness.limit_tick == clear.tick {
                        clear.k_sell
                    } else {
                        0
                    }
                }
                FlowSide::Buy => {
                    if clear.tick < self.witness.limit_tick {
                        GRAINS
                    } else if clear.tick == self.witness.limit_tick {
                        clear.k_buy
                    } else {
                        0
                    }
                }
            },
        }
    }

    /// Deterministic fill in grains and `(out_money, out_goods)` amounts (Lean `OrderTerms.mintNotes`).
    pub fn compute_settlement(
        &self,
        clear: &FlowClear,
        status: OrderStatus,
    ) -> Result<(u64, u64, u64), CompactDarkError> {
        let share = self.grain_share(clear, status);
        let fill = self
            .witness
            .lots
            .checked_mul(share)
            .ok_or(CompactDarkError::Overflow)?;
        let (unit_gives, unit_gets) = match self.witness.side {
            FlowSide::Buy => (clear.price, clear.size),
            FlowSide::Sell => (clear.size, clear.price),
        };
        let spent = u128::from(fill) * u128::from(unit_gives);
        let got = u128::from(fill) * u128::from(unit_gets);
        if spent > u128::from(self.cap.escrow_amount) {
            return Err(CompactDarkError::UnderfundedEscrow);
        }
        let left = (u128::from(self.cap.escrow_amount) - spent) as u64;
        let got_u64 = u64::try_from(got).map_err(|_| CompactDarkError::Overflow)?;
        let (out_money, out_goods) = match self.witness.side {
            FlowSide::Buy => (left, got_u64),
            FlowSide::Sell => (got_u64, left),
        };
        Ok((fill, out_money, out_goods))
    }
}

// ============================================================================
// 3. `GF(Q1)` Order Packing & General `(t, N)` Verifiable Shamir Shares
// ============================================================================

/// Pack `(side, limit_tick, lots)` injectively into a 39-bit element `< Q1`
/// (Lean `PanZk.Pool.CompactDarkOrder.packOrderQ1`).
pub fn pack_order_q1(side: FlowSide, limit_tick: u8, lots: u64) -> Result<u64, CompactDarkError> {
    if usize::from(limit_tick) >= FLOW_TICKS {
        return Err(CompactDarkError::InvalidTick);
    }
    if lots == 0 || lots > MAX_ORDER_LOTS {
        return Err(CompactDarkError::InvalidLots);
    }
    let side_bit = match side {
        FlowSide::Buy => 0u64,
        FlowSide::Sell => 128u64,
    };
    let val = (lots << 8) | side_bit | u64::from(limit_tick);
    debug_assert!(val < Q1);
    Ok(val)
}

/// Unpack a 39-bit `GF(Q1)` scalar back into `(side, limit_tick, lots)`
/// (Lean `PanZk.Pool.CompactDarkOrder.unpackOrderQ1`).
pub fn unpack_order_q1(val: u64) -> Result<(FlowSide, u8, u64), CompactDarkError> {
    if val >= Q1 {
        return Err(CompactDarkError::MalformedShamirShare);
    }
    let lots = val >> 8;
    let side = if (val & 128) != 0 { FlowSide::Sell } else { FlowSide::Buy };
    let limit_tick = (val & 127) as u8;
    if lots == 0 || lots > MAX_ORDER_LOTS {
        return Err(CompactDarkError::InvalidLots);
    }
    Ok((side, limit_tick, lots))
}

/// Reduce a 32-byte blinding scalar deterministically into `GF(Q1)`.
pub fn blinding_to_q1(blinding: &Hash) -> u64 {
    let mut h = TurboShake256::new(0x1f);
    h.absorb(b"DRGCDOBL/v1").absorb(blinding);
    let mut b = [0u8; 16];
    h.squeeze(&mut b);
    (u128::from_le_bytes(b) % u128::from(Q1)) as u64
}

/// One seat's verifiable `GF(Q1)` Shamir share of `(packed_order, blinding_q1)`.
#[derive(Clone, PartialEq, Eq)]
pub struct ShamirShareQ1 {
    /// 1-based evaluation point `seat ∈ 1..=N`.
    pub seat: u16,
    pub order_share: u64,
    pub blind_share: u64,
}

impl core::fmt::Debug for ShamirShareQ1 {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("ShamirShareQ1")
            .field("seat", &self.seat)
            .finish_non_exhaustive()
    }
}

impl Drop for ShamirShareQ1 {
    fn drop(&mut self) {
        self.order_share.zeroize();
        self.blind_share.zeroize();
    }
}

impl ShamirShareQ1 {
    /// Per-seat salted leaf digest `H("DRGCDOSH/v1" || batch_id || seat || order_share || blind_share)`.
    pub fn leaf_commitment(&self, batch_id: &Hash) -> Hash {
        let mut h = TurboShake256::new(0x1f);
        h.absorb(SHARE_LEAF_TAG)
            .absorb(batch_id)
            .absorb(&self.seat.to_le_bytes())
            .absorb_u64(self.order_share)
            .absorb_u64(self.blind_share);
        let mut out = [0u8; 32];
        h.squeeze(&mut out);
        out
    }
}

/// Canonical seat-sorted root binding all `N` seat leaf commitments for `batch_id`
/// (order-independent across permutations of `shares`).
pub fn compute_share_root(batch_id: &Hash, shares: &[ShamirShareQ1]) -> Hash {
    let mut order: Vec<usize> = (0..shares.len()).collect();
    order.sort_unstable_by_key(|&i| shares[i].seat);
    let mut h = TurboShake256::new(0x1f);
    h.absorb(SHARE_ROOT_TAG)
        .absorb(batch_id)
        .absorb_u64(shares.len() as u64);
    for idx in order {
        h.absorb(&shares[idx].leaf_commitment(batch_id));
    }
    let mut out = [0u8; 32];
    h.squeeze(&mut out);
    out
}

fn pow_mod_q(mut base: u64, mut exp: u64, q: u64) -> u64 {
    let mut acc = 1u64 % q;
    base %= q;
    while exp != 0 {
        if exp & 1 == 1 {
            acc = mul_mod(acc, base, q);
        }
        base = mul_mod(base, base, q);
        exp >>= 1;
    }
    acc
}

fn inv_mod_q(a: u64, q: u64) -> Option<u64> {
    let a = a % q;
    if a == 0 {
        None
    } else {
        Some(pow_mod_q(a, q - 2, q))
    }
}

fn eval_poly_mod(coeffs: &[u64], x: u64, q: u64) -> u64 {
    let mut acc = 0u64;
    for &c in coeffs.iter().rev() {
        acc = add_mod(mul_mod(acc, x, q), c, q);
    }
    acc
}

fn sample_q1(xof: &mut TurboShake256) -> u64 {
    let mask = (1u64 << 61) - 1;
    let mut buf = [0u8; 8];
    loop {
        xof.squeeze(&mut buf);
        let v = u64::from_le_bytes(buf) & mask;
        if v < Q1 {
            return v;
        }
    }
}

/// Deal verifiable degree-`(threshold - 1)` Shamir shares over `GF(Q1)` for general `(t, N)`.
/// `seed` MUST be secret per-dealer entropy; absorbing `witness.to_bytes()` (which carries the
/// fresh 256-bit `blinding`) prevents cross-order coefficient reuse even if `seed` is repeated.
pub fn deal_shamir_q1(
    witness: &OrderWitness,
    threshold: usize,
    num_seats: usize,
    batch_id: &Hash,
    seed: &Hash,
) -> Result<(Vec<ShamirShareQ1>, Hash), CompactDarkError> {
    if threshold == 0 || threshold > num_seats || num_seats > MAX_COMMITTEE_SEATS {
        return Err(CompactDarkError::InvalidParameters);
    }
    witness.check()?;
    let secret = pack_order_q1(witness.side, witness.limit_tick, witness.lots)?;
    let blind = blinding_to_q1(&witness.blinding);
    let w_bytes = Zeroizing::new(witness.to_bytes());
    let mut xof = TurboShake256::new(0x1f);
    xof.absorb(b"DRGCDO/shamir-q1/v1")
        .absorb(seed)
        .absorb(batch_id)
        .absorb(&*w_bytes)
        .absorb_u64(threshold as u64)
        .absorb_u64(num_seats as u64);

    let mut f_coeffs = Zeroizing::new(Vec::with_capacity(threshold));
    let mut g_coeffs = Zeroizing::new(Vec::with_capacity(threshold));
    f_coeffs.push(secret);
    g_coeffs.push(blind);
    for _ in 1..threshold {
        f_coeffs.push(sample_q1(&mut xof));
        g_coeffs.push(sample_q1(&mut xof));
    }

    let mut shares = Vec::with_capacity(num_seats);
    for i in 1..=num_seats {
        let x = i as u64;
        shares.push(ShamirShareQ1 {
            seat: i as u16,
            order_share: eval_poly_mod(&f_coeffs, x, Q1),
            blind_share: eval_poly_mod(&g_coeffs, x, Q1),
        });
    }
    let root = compute_share_root(batch_id, &shares);
    Ok((shares, root))
}

/// Lagrange evaluation at `target_x` modulo prime `q` from distinct points `xs` and values `ys`.
fn lagrange_eval_at(xs: &[u64], ys: &[u64], target_x: u64, q: u64) -> Result<u64, CompactDarkError> {
    let t = xs.len();
    if t == 0 || t != ys.len() {
        return Err(CompactDarkError::InvalidParameters);
    }
    let mut acc = 0u64;
    for i in 0..t {
        let xi = xs[i];
        let mut num = 1u64;
        let mut den = 1u64;
        for j in 0..t {
            if i == j {
                continue;
            }
            let xj = xs[j];
            if xi == xj {
                return Err(CompactDarkError::DuplicateSeat);
            }
            num = mul_mod(num, sub_mod(target_x, xj, q), q);
            den = mul_mod(den, sub_mod(xi, xj, q), q);
        }
        let inv_den = inv_mod_q(den, q).ok_or(CompactDarkError::DuplicateSeat)?;
        let lambda = mul_mod(num, inv_den, q);
        acc = add_mod(acc, mul_mod(ys[i], lambda, q), q);
    }
    Ok(acc)
}

/// Reconstruct `(packed_order, blinding_q1)` from `>= threshold` shares over `GF(Q1)`,
/// checking that every seat lies in `1..=num_seats` with no duplicates and that ALL provided
/// shares beyond `threshold` lie on the exact degree-`< threshold` polynomials.
pub fn reconstruct_shamir_q1(
    threshold: usize,
    num_seats: usize,
    shares: &[ShamirShareQ1],
) -> Result<(u64, u64), CompactDarkError> {
    if threshold == 0 || threshold > num_seats || num_seats > MAX_COMMITTEE_SEATS {
        return Err(CompactDarkError::InvalidParameters);
    }
    if shares.len() < threshold || shares.len() > num_seats {
        return Err(CompactDarkError::InsufficientShares);
    }
    // Validate ranges & uniqueness across all provided shares.
    for (idx, s) in shares.iter().enumerate() {
        if s.seat == 0 || usize::from(s.seat) > num_seats || s.order_share >= Q1 || s.blind_share >= Q1 {
            return Err(CompactDarkError::MalformedShamirShare);
        }
        for other in &shares[..idx] {
            if other.seat == s.seat {
                return Err(CompactDarkError::DuplicateSeat);
            }
        }
    }
    let xs: Vec<u64> = shares[..threshold].iter().map(|s| u64::from(s.seat)).collect();
    let ys_ord: Vec<u64> = shares[..threshold].iter().map(|s| s.order_share).collect();
    let ys_bld: Vec<u64> = shares[..threshold].iter().map(|s| s.blind_share).collect();

    // Verify consistency of every extra share against the unique degree < threshold polynomial.
    for extra in &shares[threshold..] {
        let x = u64::from(extra.seat);
        let exp_ord = lagrange_eval_at(&xs, &ys_ord, x, Q1)?;
        let exp_bld = lagrange_eval_at(&xs, &ys_bld, x, Q1)?;
        if exp_ord != extra.order_share || exp_bld != extra.blind_share {
            return Err(CompactDarkError::MalformedShamirShare);
        }
    }

    let order_val = lagrange_eval_at(&xs, &ys_ord, 0, Q1)?;
    let blind_val = lagrange_eval_at(&xs, &ys_bld, 0, Q1)?;
    Ok((order_val, blind_val))
}

// ============================================================================
// 4. Constant-Size `< 2 KB` PQ Threshold Envelope (`CompactThresholdKem`)
//    + `LatticeTibe` (`SSQTIBE1`) Interoperability
// ============================================================================

/// PQ Module-LWE security profile over `R_q = Z_q[X]/(X^256 + 1)`, `q = 737,281` (`pqtr-tske`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum CompactProfile {
    /// Rank `k = 4` (`n = 1,024`, `>= 130`-bit classical Core-SVP):
    /// `1,634 B` compact wire size (`1,826 B` with full `KeeperMintCap`), constant `O(1)` in `N`.
    K4 = 1,
    /// Rank `k = 5` (`n = 1,280`, `>= 152`-bit quantum / `168`-bit classical Core-SVP, ML-KEM-768
    /// quantum parity): `1,954 B` compact wire size (`2,146 B` with full `KeeperMintCap`), `O(1)` in `N`.
    K5 = 2,
}

impl CompactProfile {
    pub const fn rank(self) -> usize {
        match self {
            Self::K4 => 4,
            Self::K5 => 5,
        }
    }

    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::K4),
            2 => Some(Self::K5),
            _ => None,
        }
    }

    pub const fn u_bytes(self) -> usize {
        (self.rank() * KEM_DEGREE * KEM_DU as usize) / 8
    }

    pub const fn kem_bytes(self) -> usize {
        self.u_bytes() + KEM_V_BYTES
    }

    pub const fn wire_bytes(self, payload_len: usize) -> usize {
        ENVELOPE_HEADER_BYTES + self.kem_bytes() + DEM_OVERHEAD + payload_len
    }
}

const _: () = {
    assert!(CompactProfile::K4.wire_bytes(COMPACT_PAYLOAD_BYTES) == 1_634);
    assert!(CompactProfile::K4.wire_bytes(FULL_PAYLOAD_BYTES) == 1_826);
    assert!(CompactProfile::K5.wire_bytes(COMPACT_PAYLOAD_BYTES) == 1_954);
    assert!(CompactProfile::K5.wire_bytes(FULL_PAYLOAD_BYTES) == 2_146);
    assert!(CompactProfile::K4.wire_bytes(FULL_PAYLOAD_BYTES) < 2_000);
    assert!(CompactProfile::K5.wire_bytes(COMPACT_PAYLOAD_BYTES) < 2_000);
};

/// Payload mode carried inside the key-committing DEM body.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum PayloadMode {
    /// `48 B` [`OrderWitness`] + `32 B` `share_root` (`80 B` plaintext; paired with owner `FlowSelfSettle`).
    CompactWitnessOnly = 1,
    /// `48 B` [`OrderWitness`] + `32 B` `share_root` + `192 B` [`KeeperMintCap`] (`272 B` plaintext;
    /// enables 1-block `ClosingBook` keeper settlement with zero owner interaction!).
    WithKeeperCap = 2,
}

impl PayloadMode {
    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::CompactWitnessOnly),
            2 => Some(Self::WithKeeperCap),
            _ => None,
        }
    }

    pub const fn plaintext_len(self) -> usize {
        match self {
            Self::CompactWitnessOnly => COMPACT_PAYLOAD_BYTES,
            Self::WithKeeperCap => FULL_PAYLOAD_BYTES,
        }
    }
}

/// Plaintext payload sealed inside a [`CompactDarkOrderEnvelope`] or [`TibeSealJob`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompactOrderPayload {
    pub witness: OrderWitness,
    pub share_root: Hash,
    pub keeper_cap: Option<KeeperMintCap>,
}

impl CompactOrderPayload {
    pub fn mode(&self) -> PayloadMode {
        if self.keeper_cap.is_some() {
            PayloadMode::WithKeeperCap
        } else {
            PayloadMode::CompactWitnessOnly
        }
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.mode().plaintext_len());
        out.extend_from_slice(&self.witness.to_bytes());
        out.extend_from_slice(&self.share_root);
        if let Some(cap) = &self.keeper_cap {
            out.extend_from_slice(&cap.to_bytes());
        }
        out
    }

    pub fn from_bytes(mode: PayloadMode, bytes: &[u8]) -> Result<Self, CompactDarkError> {
        if bytes.len() != mode.plaintext_len() {
            return Err(CompactDarkError::MalformedWire);
        }
        let witness = OrderWitness::from_bytes(&bytes[..ORDER_WITNESS_BYTES])?;
        let share_root: Hash = bytes[ORDER_WITNESS_BYTES..COMPACT_PAYLOAD_BYTES]
            .try_into()
            .unwrap();
        let keeper_cap = match mode {
            PayloadMode::CompactWitnessOnly => None,
            PayloadMode::WithKeeperCap => {
                Some(KeeperMintCap::from_bytes(&bytes[COMPACT_PAYLOAD_BYTES..])?)
            }
        };
        Ok(Self { witness, share_root, keeper_cap })
    }

    /// Build a zero-round-trip `prover-wasm` [`TibeSealJob`] (`SSQTIBE1`) sealing this exact
    /// payload to an unbounded `LatticeTibe` [`MasterPubKey`] (zero `.reg` files).
    pub fn to_tibe_seal_job(
        &self,
        mpk: &MasterPubKey,
        batch_id: &TibeBatchId,
        intent_cm: &Hash,
        seed: Hash,
    ) -> TibeSealJob {
        let mut aad = Vec::with_capacity(33);
        aad.push(self.mode() as u8);
        aad.extend_from_slice(intent_cm);
        TibeSealJob {
            mpk_bytes: mpk.to_bytes(),
            expected_mpk_digest: mpk.digest(),
            id_bytes: batch_id.to_identity_bytes().to_vec(),
            aad,
            seed,
            plaintext: self.to_bytes(),
        }
    }
}

/// Open a `LatticeTibe` (`SSQTIBE1`) ciphertext back into a verified [`CompactOrderPayload`].
pub fn open_payload_with_tibe_key(
    ring: &RingCtx,
    mpk: &Mpk,
    bounds: &KeyBounds,
    batch_id: &TibeBatchId,
    key: &TibeIdentityKey,
    mode: PayloadMode,
    intent_cm: &Hash,
    ct: &TibeCiphertext,
) -> Result<CompactOrderPayload, CompactDarkError> {
    let mut aad = Vec::with_capacity(33);
    aad.push(mode as u8);
    aad.extend_from_slice(intent_cm);
    let pt = tibe_decrypt(ring, mpk, bounds, &batch_id.to_identity_bytes(), key, ct, &aad)
        .map_err(CompactDarkError::TibeError)?;
    CompactOrderPayload::from_bytes(mode, &pt)
}

/// Public epoch threshold key for [`CompactThresholdKem`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompactThresholdPubKey {
    pub profile: CompactProfile,
    pub epoch: u64,
    pub threshold: u16,
    pub num_seats: u16,
    pub rho_a: Hash,
    /// `k` public polynomials `b = A s + e mod Q_KEM` (each `256` coeffs in `[0, Q_KEM)`).
    pub b: Vec<[u64; KEM_DEGREE]>,
}

impl CompactThresholdPubKey {
    /// Validate key shape, committee parameters, and coefficient ranges (`< Q_KEM`).
    pub fn validate(&self) -> Result<(), CompactDarkError> {
        let t = usize::from(self.threshold);
        let n = usize::from(self.num_seats);
        if t == 0 || t > n || n > MAX_COMMITTEE_SEATS {
            return Err(CompactDarkError::InvalidParameters);
        }
        if self.b.len() != self.profile.rank() {
            return Err(CompactDarkError::InvalidParameters);
        }
        for poly in &self.b {
            if poly.iter().any(|&c| c >= Q_KEM) {
                return Err(CompactDarkError::InvalidParameters);
            }
        }
        Ok(())
    }

    pub fn digest(&self) -> Hash {
        let mut h = TurboShake256::new(0x1f);
        h.absorb(b"DRGCDO/pk/v1")
            .absorb(&[self.profile as u8])
            .absorb_u64(self.epoch)
            .absorb_u64(u64::from(self.threshold))
            .absorb_u64(u64::from(self.num_seats))
            .absorb(&self.rho_a);
        for poly in &self.b {
            for &c in poly {
                h.absorb_u64(c);
            }
        }
        let mut out = [0u8; 32];
        h.squeeze(&mut out);
        out
    }
}

/// One seat's Shamir share of the threshold secret vector `s` over `R_{Q_KEM}`.
#[derive(Clone)]
pub struct CompactSeatSecret {
    pub seat: u16,
    pub pk_digest: Hash,
    /// `k` secret polynomials in `R_{Q_KEM}` (`s_i = P_s(seat) mod Q_KEM`).
    pub s_share: Vec<[u64; KEM_DEGREE]>,
}

impl core::fmt::Debug for CompactSeatSecret {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("CompactSeatSecret")
            .field("seat", &self.seat)
            .finish_non_exhaustive()
    }
}

impl Drop for CompactSeatSecret {
    fn drop(&mut self) {
        for poly in &mut self.s_share {
            poly.zeroize();
        }
    }
}

/// Single-use zero-sum Shamir smudging share `z_i` (`P_z(0) = 0 mod Q_KEM`) hiding each seat's
/// partial decryption `d_i = <s_i, u> + z_i mod Q_KEM` without adding decryption noise.
#[derive(Clone)]
pub struct SmudgeShare {
    pub seat: u16,
    pub z: [u64; KEM_DEGREE],
}

impl Drop for SmudgeShare {
    fn drop(&mut self) {
        self.z.zeroize();
    }
}

/// One seat's threshold partial decryption share for one envelope.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PartialDecryption {
    pub seat: u16,
    pub d: [u64; KEM_DEGREE],
}

/// Wire-ready `< 2 KB` [`CompactDarkOrderEnvelope`] (constant size `O(1)` independent of `N`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompactDarkOrderEnvelope {
    pub profile: CompactProfile,
    pub mode: PayloadMode,
    pub epoch: u64,
    pub pk_digest: Hash,
    pub u_bytes: Vec<u8>,
    pub v_bytes: [u8; KEM_V_BYTES],
    pub body: Vec<u8>,
}

impl CompactDarkOrderEnvelope {
    pub fn wire_len(&self) -> usize {
        ENVELOPE_HEADER_BYTES + self.u_bytes.len() + KEM_V_BYTES + self.body.len()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.wire_len());
        out.extend_from_slice(ENVELOPE_MAGIC);
        out.push(self.profile as u8);
        out.push(self.mode as u8);
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&self.pk_digest);
        out.extend_from_slice(&self.u_bytes);
        out.extend_from_slice(&self.v_bytes);
        out.extend_from_slice(&self.body);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, CompactDarkError> {
        if bytes.len() < ENVELOPE_HEADER_BYTES + KEM_V_BYTES {
            return Err(CompactDarkError::MalformedWire);
        }
        if &bytes[..8] != ENVELOPE_MAGIC {
            return Err(CompactDarkError::MalformedWire);
        }
        let profile = CompactProfile::from_tag(bytes[8]).ok_or(CompactDarkError::MalformedWire)?;
        let mode = PayloadMode::from_tag(bytes[9]).ok_or(CompactDarkError::MalformedWire)?;
        let expected_len = profile.wire_bytes(mode.plaintext_len());
        if bytes.len() != expected_len {
            return Err(CompactDarkError::MalformedWire);
        }
        let epoch = u64::from_le_bytes(bytes[10..18].try_into().unwrap());
        let pk_digest: Hash = bytes[18..50].try_into().unwrap();
        let u_end = 50 + profile.u_bytes();
        let v_end = u_end + KEM_V_BYTES;
        let u_bytes = bytes[50..u_end].to_vec();
        let v_bytes: [u8; KEM_V_BYTES] = bytes[u_end..v_end].try_into().unwrap();
        let body = bytes[v_end..].to_vec();
        Ok(Self { profile, mode, epoch, pk_digest, u_bytes, v_bytes, body })
    }
}

#[inline]
fn compress_coeff(x: u64, bits: u32) -> u64 {
    let q = u128::from(Q_KEM);
    let y = ((u128::from(x % Q_KEM) << bits) + (q / 2)) / q;
    (y as u64) & ((1u64 << bits) - 1)
}

#[inline]
fn decompress_coeff(c: u64, bits: u32) -> u64 {
    let q = u128::from(Q_KEM);
    (((u128::from(c) * q) + (1u128 << (bits - 1))) >> bits) as u64
}

fn kem_ntt() -> (Zq62, Ntt62) {
    (Zq62::new(Q_KEM), Ntt62::new(Q_KEM, KEM_DEGREE, PSI_KEM))
}

fn sample_q_kem(xof: &mut TurboShake256) -> u64 {
    let mask = (1u64 << 20) - 1;
    let mut buf = [0u8; 4];
    loop {
        xof.squeeze(&mut buf);
        let v = u64::from(u32::from_le_bytes(buf)) & mask;
        if v < Q_KEM {
            return v;
        }
    }
}

/// Sample centered-binomial `CBD(1)` ternary polynomial (`P(0) = 1/2`, `P(±1) = 1/4`,
/// variance `1/2`, giving `~35σ` decoding headroom against `Q_KEM / 4` at `du = 10, dv = 5`).
fn sample_ternary_poly(xof: &mut TurboShake256) -> [u64; KEM_DEGREE] {
    let mut bytes = [0u8; KEM_DEGREE];
    xof.squeeze(&mut bytes);
    let mut out = [0u64; KEM_DEGREE];
    for (dst, &b) in out.iter_mut().zip(&bytes) {
        let pos = u64::from(b & 1);
        let neg = u64::from((b >> 1) & 1);
        *dst = if pos >= neg {
            pos - neg
        } else {
            Q_KEM - 1
        };
    }
    bytes.zeroize();
    out
}

fn expand_matrix_ntt(rho_a: &Hash, k: usize) -> Vec<Vec<[u64; KEM_DEGREE]>> {
    let mut mat = Vec::with_capacity(k);
    for i in 0..k {
        let mut row = Vec::with_capacity(k);
        for j in 0..k {
            let mut xof = TurboShake256::new(0x1f);
            xof.absorb(b"DRGCDO/mat-a/v1")
                .absorb(rho_a)
                .absorb(&[i as u8, j as u8]);
            let mut poly = [0u64; KEM_DEGREE];
            for c in &mut poly {
                *c = sample_q_kem(&mut xof);
            }
            row.push(poly);
        }
        mat.push(row);
    }
    mat
}

fn poly_mul_acc_ntt(zq: Zq62, acc: &mut [u64; KEM_DEGREE], a_ntt: &[u64; KEM_DEGREE], b_ntt: &[u64; KEM_DEGREE]) {
    for c in 0..KEM_DEGREE {
        let p = zq.mul(a_ntt[c], b_ntt[c]);
        acc[c] = add_mod(acc[c], p, Q_KEM);
    }
}

/// Generate a `(threshold, num_seats)` PQ threshold KEM keypair (`CompactThresholdPubKey` +
/// `num_seats` Shamir secret shares over `R_{Q_KEM}`).
pub fn keygen_threshold_kem(
    profile: CompactProfile,
    epoch: u64,
    threshold: usize,
    num_seats: usize,
    seed: &Hash,
) -> Result<(CompactThresholdPubKey, Vec<CompactSeatSecret>), CompactDarkError> {
    if threshold == 0 || threshold > num_seats || num_seats > MAX_COMMITTEE_SEATS {
        return Err(CompactDarkError::InvalidParameters);
    }
    let k = profile.rank();
    let (zq, ntt) = kem_ntt();
    let mut xof = TurboShake256::new(0x1f);
    xof.absorb(b"DRGCDO/keygen/v1")
        .absorb(&[profile as u8])
        .absorb_u64(epoch)
        .absorb_u64(threshold as u64)
        .absorb_u64(num_seats as u64)
        .absorb(seed);

    let mut rho_a = [0u8; 32];
    xof.squeeze(&mut rho_a);
    let a_mat = expand_matrix_ntt(&rho_a, k);

    let mut s_vec = Zeroizing::new(Vec::with_capacity(k));
    let mut s_ntt = Zeroizing::new(Vec::with_capacity(k));
    let mut e_vec = Zeroizing::new(Vec::with_capacity(k));
    for _ in 0..k {
        let sp = sample_ternary_poly(&mut xof);
        let mut sh = sp;
        ntt.forward(&mut sh);
        s_vec.push(sp);
        s_ntt.push(sh);
        e_vec.push(sample_ternary_poly(&mut xof));
    }

    let mut b_vec = Vec::with_capacity(k);
    for i in 0..k {
        let mut acc = [0u64; KEM_DEGREE];
        for j in 0..k {
            poly_mul_acc_ntt(zq, &mut acc, &a_mat[i][j], &s_ntt[j]);
        }
        ntt.inverse(&mut acc);
        for c in 0..KEM_DEGREE {
            acc[c] = add_mod(acc[c], e_vec[i][c], Q_KEM);
        }
        b_vec.push(acc);
    }

    let pk = CompactThresholdPubKey {
        profile,
        epoch,
        threshold: threshold as u16,
        num_seats: num_seats as u16,
        rho_a,
        b: b_vec,
    };
    let pk_digest = pk.digest();

    // Shamir-share every coefficient of `s` at `x = 1..=num_seats` with degree `threshold - 1`.
    let mut shares_per_seat: Vec<Vec<[u64; KEM_DEGREE]>> = (0..num_seats)
        .map(|_| vec![[0u64; KEM_DEGREE]; k])
        .collect();
    let mut coeffs = Zeroizing::new(vec![0u64; threshold]);
    for j in 0..k {
        for c in 0..KEM_DEGREE {
            coeffs[0] = s_vec[j][c];
            for r in 1..threshold {
                coeffs[r] = sample_q_kem(&mut xof);
            }
            for seat_idx in 0..num_seats {
                let x = (seat_idx + 1) as u64;
                shares_per_seat[seat_idx][j][c] = eval_poly_mod(&coeffs, x, Q_KEM);
            }
        }
    }

    let secrets = shares_per_seat
        .into_iter()
        .enumerate()
        .map(|(idx, s_share)| CompactSeatSecret {
            seat: (idx + 1) as u16,
            pk_digest,
            s_share,
        })
        .collect();
    Ok((pk, secrets))
}

/// Deal single-use zero-sum Shamir smudging shares `z_i` (`P_z(0) = 0 mod Q_KEM`, degree `t - 1`)
/// domain-bound strictly to `(pk_digest, batch_id, intent_cm, threshold, num_seats, order_idx,
/// u_bytes, v_bytes)` so two distinct envelopes NEVER reuse a smudge polynomial.
#[allow(clippy::too_many_arguments)]
pub fn deal_zero_sum_smudge(
    pk_digest: &Hash,
    threshold: usize,
    num_seats: usize,
    batch_id: &Hash,
    intent_cm: &Hash,
    order_idx: u32,
    env: &CompactDarkOrderEnvelope,
    seed: &Hash,
) -> Result<Vec<SmudgeShare>, CompactDarkError> {
    if threshold == 0 || threshold > num_seats || num_seats > MAX_COMMITTEE_SEATS {
        return Err(CompactDarkError::InvalidParameters);
    }
    let mut xof = TurboShake256::new(0x1f);
    xof.absorb(b"DRGCDO/smudge/v2")
        .absorb(seed)
        .absorb(pk_digest)
        .absorb(batch_id)
        .absorb(intent_cm)
        .absorb_u64(threshold as u64)
        .absorb_u64(num_seats as u64)
        .absorb(&order_idx.to_le_bytes())
        .absorb(&env.u_bytes)
        .absorb(&env.v_bytes);

    let mut out: Vec<SmudgeShare> = (1..=num_seats)
        .map(|s| SmudgeShare { seat: s as u16, z: [0u64; KEM_DEGREE] })
        .collect();
    let mut coeffs = Zeroizing::new(vec![0u64; threshold]);
    coeffs[0] = 0; // Zero constant term => Lagrange sum at 0 is identically 0 mod Q_KEM!
    for c in 0..KEM_DEGREE {
        for r in 1..threshold {
            coeffs[r] = sample_q_kem(&mut xof);
        }
        for seat_idx in 0..num_seats {
            out[seat_idx].z[c] = eval_poly_mod(&coeffs, (seat_idx + 1) as u64, Q_KEM);
        }
    }
    Ok(out)
}

fn fo_derive(pk_digest: &Hash, batch_id: &Hash, intent_cm: &Hash, kem_seed: &Hash) -> (Hash, Hash) {
    let mut xof = TurboShake256::new(0x1f);
    xof.absorb(b"DRGCDO/fo-expand/v1")
        .absorb(pk_digest)
        .absorb(batch_id)
        .absorb(intent_cm)
        .absorb(kem_seed);
    let mut dem_key = [0u8; 32];
    let mut fo_coins = [0u8; 32];
    xof.squeeze(&mut dem_key);
    xof.squeeze(&mut fo_coins);
    (dem_key, fo_coins)
}

fn kem_encapsulate_deterministic(
    pk: &CompactThresholdPubKey,
    kem_seed: &Hash,
    fo_coins: &Hash,
) -> (Vec<u8>, [u8; KEM_V_BYTES]) {
    let k = pk.profile.rank();
    let (zq, ntt) = kem_ntt();
    let a_mat = expand_matrix_ntt(&pk.rho_a, k);

    let mut xof = TurboShake256::new(0x1f);
    xof.absorb(b"DRGCDO/kem-coins/v1").absorb(fo_coins);

    let mut r_ntt = Zeroizing::new(Vec::with_capacity(k));
    let mut e1 = Zeroizing::new(Vec::with_capacity(k));
    for _ in 0..k {
        let mut rp = sample_ternary_poly(&mut xof);
        ntt.forward(&mut rp);
        r_ntt.push(rp);
        e1.push(sample_ternary_poly(&mut xof));
    }
    let e2 = Zeroizing::new(sample_ternary_poly(&mut xof));

    // u = A^T r + e1
    let mut u_comp = Vec::with_capacity(k * KEM_DEGREE);
    for j in 0..k {
        let mut acc = [0u64; KEM_DEGREE];
        for i in 0..k {
            poly_mul_acc_ntt(zq, &mut acc, &a_mat[i][j], &r_ntt[i]);
        }
        ntt.inverse(&mut acc);
        for c in 0..KEM_DEGREE {
            let val = add_mod(acc[c], e1[j][c], Q_KEM);
            u_comp.push(compress_coeff(val, KEM_DU));
        }
    }
    let mut u_bytes = Vec::with_capacity(pk.profile.u_bytes());
    pack_bits(&u_comp, KEM_DU, &mut u_bytes);

    // v = b^T r + e2 + round(q/2) * m
    let mut v_acc = [0u64; KEM_DEGREE];
    for i in 0..k {
        let mut bi_ntt = pk.b[i];
        ntt.forward(&mut bi_ntt);
        poly_mul_acc_ntt(zq, &mut v_acc, &bi_ntt, &r_ntt[i]);
    }
    ntt.inverse(&mut v_acc);
    let half_q = Q_KEM.div_ceil(2);
    let mut v_comp = Vec::with_capacity(KEM_DEGREE);
    for c in 0..KEM_DEGREE {
        let bit = u64::from((kem_seed[c / 8] >> (c % 8)) & 1);
        let msg = if bit == 1 { half_q } else { 0 };
        let val = add_mod(add_mod(v_acc[c], e2[c], Q_KEM), msg, Q_KEM);
        v_comp.push(compress_coeff(val, KEM_DV));
    }
    let mut v_vec = Vec::with_capacity(KEM_V_BYTES);
    pack_bits(&v_comp, KEM_DV, &mut v_vec);
    let mut v_bytes = [0u8; KEM_V_BYTES];
    v_bytes.copy_from_slice(&v_vec);
    (u_bytes, v_bytes)
}

fn envelope_dem_ctx(
    pk_digest: &Hash,
    batch_id: &Hash,
    intent_cm: &Hash,
    mode: PayloadMode,
    u_bytes: &[u8],
    v_bytes: &[u8; KEM_V_BYTES],
) -> Vec<u8> {
    let mut ctx = Vec::with_capacity(12 + 96 + 1 + u_bytes.len() + KEM_V_BYTES);
    ctx.extend_from_slice(b"DRGCDO/dem1:");
    ctx.extend_from_slice(pk_digest);
    ctx.extend_from_slice(batch_id);
    ctx.extend_from_slice(intent_cm);
    ctx.push(mode as u8);
    ctx.extend_from_slice(u_bytes);
    ctx.extend_from_slice(v_bytes);
    ctx
}

/// Seal a [`CompactOrderPayload`] into a constant-size `< 2 KB` [`CompactDarkOrderEnvelope`]
/// bound via FO re-encryption to `(pk, batch_id, intent_cm)`.
pub fn seal_compact_dark_order(
    pk: &CompactThresholdPubKey,
    batch_id: &Hash,
    intent_cm: &Hash,
    payload: &CompactOrderPayload,
    seed: &Hash,
) -> Result<CompactDarkOrderEnvelope, CompactDarkError> {
    pk.validate()?;
    payload.witness.check()?;
    let pk_digest = pk.digest();
    let mode = payload.mode();
    let pt = Zeroizing::new(payload.to_bytes());
    let mut seed_h = TurboShake256::new(0x1f);
    seed_h
        .absorb(b"DRGCDO/kem-seed/v1")
        .absorb(seed)
        .absorb(&pk_digest)
        .absorb(batch_id)
        .absorb(intent_cm)
        .absorb(&pt);
    let mut kem_seed = Zeroizing::new([0u8; 32]);
    seed_h.squeeze(&mut *kem_seed);

    let (dem_key, fo_coins) = fo_derive(&pk_digest, batch_id, intent_cm, &kem_seed);
    let dem_key = Zeroizing::new(dem_key);
    let fo_coins = Zeroizing::new(fo_coins);
    let (u_bytes, v_bytes) = kem_encapsulate_deterministic(pk, &kem_seed, &fo_coins);
    let ctx = envelope_dem_ctx(&pk_digest, batch_id, intent_cm, mode, &u_bytes, &v_bytes);
    let body = dem_seal(&dem_key, &ctx, &pt);

    Ok(CompactDarkOrderEnvelope {
        profile: pk.profile,
        mode,
        epoch: pk.epoch,
        pk_digest,
        u_bytes,
        v_bytes,
        body,
    })
}

fn unpack_u_polys(profile: CompactProfile, u_bytes: &[u8]) -> Result<Vec<[u64; KEM_DEGREE]>, CompactDarkError> {
    let k = profile.rank();
    let raw = unpack_bits(u_bytes, k * KEM_DEGREE, KEM_DU, 1u64 << KEM_DU)
        .ok_or(CompactDarkError::MalformedWire)?;
    let mut polys = Vec::with_capacity(k);
    for j in 0..k {
        let mut p = [0u64; KEM_DEGREE];
        for c in 0..KEM_DEGREE {
            p[c] = decompress_coeff(raw[j * KEM_DEGREE + c], KEM_DU);
        }
        polys.push(p);
    }
    Ok(polys)
}

/// Compute one seat's masked partial decryption `d_i = <s_i, u_decomp> + z_i mod Q_KEM`.
pub fn partial_decrypt_envelope(
    secret: &CompactSeatSecret,
    env: &CompactDarkOrderEnvelope,
    smudge: Option<&SmudgeShare>,
) -> Result<PartialDecryption, CompactDarkError> {
    if secret.pk_digest != env.pk_digest {
        return Err(CompactDarkError::KeyMismatch);
    }
    let k = env.profile.rank();
    if secret.s_share.len() != k {
        return Err(CompactDarkError::KeyMismatch);
    }
    if let Some(sm) = smudge {
        if sm.seat != secret.seat {
            return Err(CompactDarkError::KeyMismatch);
        }
    }
    let (zq, ntt) = kem_ntt();
    let u_polys = unpack_u_polys(env.profile, &env.u_bytes)?;
    let mut acc = [0u64; KEM_DEGREE];
    for j in 0..k {
        let mut uj_ntt = u_polys[j];
        let mut sj_ntt = Zeroizing::new(secret.s_share[j]);
        ntt.forward(&mut uj_ntt);
        ntt.forward(&mut *sj_ntt);
        poly_mul_acc_ntt(zq, &mut acc, &uj_ntt, &sj_ntt);
    }
    ntt.inverse(&mut acc);
    if let Some(sm) = smudge {
        for c in 0..KEM_DEGREE {
            acc[c] = add_mod(acc[c], sm.z[c], Q_KEM);
        }
    }
    Ok(PartialDecryption { seat: secret.seat, d: acc })
}

/// Combine `>= threshold` partial decryptions, recover the KEM seed, enforce constant-time
/// Fujisaki–Okamoto re-encryption, and open the key-committing DEM payload.
pub fn combine_and_open_envelope(
    pk: &CompactThresholdPubKey,
    batch_id: &Hash,
    intent_cm: &Hash,
    env: &CompactDarkOrderEnvelope,
    partials: &[PartialDecryption],
) -> Result<CompactOrderPayload, CompactDarkError> {
    pk.validate()?;
    let pk_digest = pk.digest();
    if env.profile != pk.profile || env.epoch != pk.epoch || env.pk_digest != pk_digest {
        return Err(CompactDarkError::KeyMismatch);
    }
    let t = usize::from(pk.threshold);
    if partials.len() < t || partials.len() > usize::from(pk.num_seats) {
        return Err(CompactDarkError::InsufficientShares);
    }
    // Validate seat bounds, uniqueness, and coefficient range across ALL provided partials.
    for (idx, p) in partials.iter().enumerate() {
        if p.seat == 0 || p.seat > pk.num_seats || p.d.iter().any(|&c| c >= Q_KEM) {
            return Err(CompactDarkError::KeyMismatch);
        }
        for other in &partials[..idx] {
            if other.seat == p.seat {
                return Err(CompactDarkError::DuplicateSeat);
            }
        }
    }
    let xs: Vec<u64> = partials[..t].iter().map(|p| u64::from(p.seat)).collect();
    // Verify any extra partial beyond `t` lies on the exact degree-`< t` polynomial mod Q_KEM.
    for extra in &partials[t..] {
        let target_x = u64::from(extra.seat);
        let mut weights_x = Vec::with_capacity(t);
        for i in 0..t {
            let xi = xs[i];
            let mut num = 1u64;
            let mut den = 1u64;
            for j in 0..t {
                if i == j {
                    continue;
                }
                let xj = xs[j];
                num = mul_mod(num, sub_mod(target_x, xj, Q_KEM), Q_KEM);
                den = mul_mod(den, sub_mod(xi, xj, Q_KEM), Q_KEM);
            }
            let inv_den = inv_mod_q(den, Q_KEM).ok_or(CompactDarkError::DuplicateSeat)?;
            weights_x.push(mul_mod(num, inv_den, Q_KEM));
        }
        for c in 0..KEM_DEGREE {
            let mut exp_c = 0u64;
            for i in 0..t {
                exp_c = add_mod(exp_c, mul_mod(weights_x[i], partials[i].d[c], Q_KEM), Q_KEM);
            }
            if exp_c != extra.d[c] {
                return Err(CompactDarkError::MalformedShamirShare);
            }
        }
    }
    // Precompute Lagrange weights at 0 mod Q_KEM.
    let mut lambdas = Vec::with_capacity(t);
    for i in 0..t {
        let xi = xs[i];
        let mut num = 1u64;
        let mut den = 1u64;
        for j in 0..t {
            if i == j {
                continue;
            }
            let xj = xs[j];
            num = mul_mod(num, sub_mod(0, xj, Q_KEM), Q_KEM);
            den = mul_mod(den, sub_mod(xi, xj, Q_KEM), Q_KEM);
        }
        let inv_den = inv_mod_q(den, Q_KEM).ok_or(CompactDarkError::DuplicateSeat)?;
        lambdas.push(mul_mod(num, inv_den, Q_KEM));
    }

    let v_raw = unpack_bits(&env.v_bytes, KEM_DEGREE, KEM_DV, 1u64 << KEM_DV)
        .ok_or(CompactDarkError::MalformedWire)?;
    let q_quarter = Q_KEM / 4;
    let q_three_quarter = 3 * Q_KEM / 4;
    let mut kem_seed = Zeroizing::new([0u8; 32]);
    for c in 0..KEM_DEGREE {
        let mut su = 0u64;
        for i in 0..t {
            su = add_mod(su, mul_mod(lambdas[i], partials[i].d[c], Q_KEM), Q_KEM);
        }
        let v_dec = decompress_coeff(v_raw[c], KEM_DV);
        let diff = sub_mod(v_dec, su, Q_KEM);
        let bit = u8::from((diff >= q_quarter) & (diff < q_three_quarter));
        kem_seed[c / 8] |= bit << (c % 8);
    }

    // Non-short-circuit Fujisaki–Okamoto re-encryption check (subset-independent verdict!).
    let (dem_key, fo_coins) = fo_derive(&pk_digest, batch_id, intent_cm, &kem_seed);
    let dem_key = Zeroizing::new(dem_key);
    let fo_coins = Zeroizing::new(fo_coins);
    let (exp_u, exp_v) = kem_encapsulate_deterministic(pk, &kem_seed, &fo_coins);
    let fo_ok = ct_eq(&exp_u, &env.u_bytes) & ct_eq(&exp_v, &env.v_bytes);
    if !fo_ok {
        return Err(CompactDarkError::FoReencryptionMismatch);
    }

    let ctx = envelope_dem_ctx(&pk_digest, batch_id, intent_cm, env.mode, &env.u_bytes, &env.v_bytes);
    let pt = Zeroizing::new(
        dem_open(&dem_key, &ctx, &env.body).map_err(|_| CompactDarkError::DemAuthFailed)?,
    );
    CompactOrderPayload::from_bytes(env.mode, &pt)
}

// ============================================================================
// 5. Batch Clearing, Refund Fallback & `ClosingBook` Verifier (`CompactDarkBatchCert`)
// ============================================================================

/// Post-lock deterministic status of a submitted order (Lean `OrderStatus`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OrderStatus {
    Active,
    Malformed,
}

/// AMM / ladder grain residual crossing the batch border (Lean `FlowKeeperSettle.Border`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct BatchBorder {
    pub into: u64,
    pub out: u64,
}

/// One submitted compact dark order awaiting batch clearing.
#[derive(Clone, Debug)]
pub struct SubmittedCompactOrder {
    pub intent_cm: Hash,
    pub escrow_cm: Hash,
    pub fee_deposit: u64,
    pub envelope: CompactDarkOrderEnvelope,
    /// Full terms known on-chain/keeper fallback if malformed (for refund proof construction).
    pub fallback_terms: OrderTerms,
    /// Verifiable `GF(Q1)` Shamir shares held by committee seats for this order.
    pub shamir_shares: Vec<ShamirShareQ1>,
}

/// One settled slot inside [`CompactDarkBatchCert`] (Lean `BatchEntry`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompactDarkBatchEntry {
    pub terms: OrderTerms,
    pub status: OrderStatus,
    pub filled_grains: u64,
    pub out_money_amount: u64,
    pub out_goods_amount: u64,
    pub escrow_cm: Hash,
    pub out_money_cm: Hash,
    pub out_goods_cm: Hash,
    pub fee_deposit: u64,
    pub fee_charged: u64,
    pub fee_refund: u64,
}

/// Deterministic batch clearing certificate proved inside `ClosingBook`
/// (Lean `BatchConservation`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompactDarkBatchCert {
    pub batch_id: Hash,
    pub market: CompactMarket,
    pub ladder: FlowLadder,
    pub max_lots: u64,
    pub clear: FlowClear,
    pub border: BatchBorder,
    pub spoiler_fee: u64,
    pub total_bought_grains: u64,
    pub total_sold_grains: u64,
    /// Deterministic 7-bit binary search path derived solely from `clear.tick`
    /// (compatible with `FlowZeroLeakClearing.tickSearchBits`).
    pub tick_search_bits: [(u8, bool); 7],
    pub entries: Vec<CompactDarkBatchEntry>,
}

/// Deterministic 7-bit search trace of `tick` (matches `FlowZeroLeakClearing.tickSearchBits`).
pub fn tick_search_bits(tick: u8) -> [(u8, bool); 7] {
    let (mut lo, mut hi) = (0u8, (FLOW_TICKS - 1) as u8);
    let mut out = [(0u8, false); 7];
    for slot in &mut out {
        let m = lo + (hi - lo) / 2;
        let go_right = m < tick;
        *slot = (m, go_right);
        if go_right {
            lo = m + 1;
        } else {
            hi = m;
        }
    }
    out
}

/// Open a batch of [`SubmittedCompactOrder`]s using `>= threshold` committee partials,
/// verify each order's FO envelope + `GF(Q1)` Shamir shares + `intentCommitment` + `escrowNote` +
/// funding (falling back deterministically to [`OrderStatus::Malformed`] on any check failure),
/// compute uniform-price clearing, and emit the [`CompactDarkBatchCert`].
pub fn clear_and_build_batch_cert(
    batch_id: Hash,
    market: CompactMarket,
    ladder: FlowLadder,
    max_lots: u64,
    spoiler_fee: u64,
    pk: &CompactThresholdPubKey,
    orders: &[SubmittedCompactOrder],
    partials_per_order: &[Vec<PartialDecryption>],
) -> Result<CompactDarkBatchCert, CompactDarkError> {
    market.check()?;
    if orders.len() != partials_per_order.len() || max_lots == 0 || max_lots > MAX_ORDER_LOTS {
        return Err(CompactDarkError::InvalidParameters);
    }

    let threshold = usize::from(pk.threshold);
    let num_seats = usize::from(pk.num_seats);
    let mut resolved: Vec<(OrderTerms, OrderStatus, u64)> = Vec::with_capacity(orders.len());

    for (ord, partials) in orders.iter().zip(partials_per_order.iter()) {
        let opened = combine_and_open_envelope(pk, &batch_id, &ord.intent_cm, &ord.envelope, partials)
            .and_then(|payload| {
                // Unconditionally require the canonical N-seat share vector matching `payload.share_root`
                // and verify degree-`< t` Shamir polynomial consistency over `GF(Q1)`.
                if ord.shamir_shares.len() != num_seats {
                    return Err(CompactDarkError::MalformedShamirShare);
                }
                let (packed_q1, blind_q1) =
                    reconstruct_shamir_q1(threshold, num_seats, &ord.shamir_shares)?;
                let (s_side, s_tick, s_lots) = unpack_order_q1(packed_q1)?;
                if s_side != payload.witness.side
                    || s_tick != payload.witness.limit_tick
                    || s_lots != payload.witness.lots
                    || blind_q1 != blinding_to_q1(&payload.witness.blinding)
                {
                    return Err(CompactDarkError::MalformedShamirShare);
                }
                if compute_share_root(&batch_id, &ord.shamir_shares) != payload.share_root {
                    return Err(CompactDarkError::MalformedShamirShare);
                }
                let cap = payload
                    .keeper_cap
                    .unwrap_or_else(|| ord.fallback_terms.cap.clone());
                let terms = OrderTerms { witness: payload.witness, cap };
                if terms.intent_commitment(&market) != ord.intent_cm {
                    return Err(CompactDarkError::IntentCommitmentMismatch);
                }
                if terms.escrow_note(&market).commitment() != ord.escrow_cm {
                    return Err(CompactDarkError::EscrowCommitmentMismatch);
                }
                terms.check_well_funded(&ladder, max_lots)?;
                Ok(terms)
            });

        match opened {
            Ok(terms) => resolved.push((terms, OrderStatus::Active, ord.fee_deposit)),
            Err(_) => {
                // Deterministic malformed-share fallback: 0-fill full principal refund!
                if ord.fallback_terms.escrow_note(&market).commitment() != ord.escrow_cm {
                    return Err(CompactDarkError::EscrowCommitmentMismatch);
                }
                resolved.push((ord.fallback_terms.clone(), OrderStatus::Malformed, ord.fee_deposit));
            }
        }
    }

    // Aggregate ONLY active verified orders into the excess-demand curves.
    let mut buy_demand = [0u64; FLOW_TICKS];
    let mut sell_supply = [0u64; FLOW_TICKS];
    for (terms, status, _) in &resolved {
        if *status != OrderStatus::Active {
            continue;
        }
        let lim = usize::from(terms.witness.limit_tick);
        let qty = terms.witness.lots;
        match terms.witness.side {
            FlowSide::Buy => {
                for slot in &mut buy_demand[..=lim] {
                    *slot = slot.checked_add(qty).ok_or(CompactDarkError::Overflow)?;
                }
            }
            FlowSide::Sell => {
                for slot in &mut sell_supply[lim..] {
                    *slot = slot.checked_add(qty).ok_or(CompactDarkError::Overflow)?;
                }
            }
        }
    }
    let agg = AggregateExcessDemand {
        venue_id: market.venue,
        log_seq: 0,
        buy_demand_by_tick: buy_demand,
        sell_supply_by_tick: sell_supply,
    };

    let clear = FlowClear::clearings(&ladder, &agg)
        .into_iter()
        .next()
        .or_else(|| FlowClear::new(&ladder, clearing_tick(&agg), 0, 0))
        .ok_or(CompactDarkError::InvalidClearParameters)?;

    let mut entries = Vec::with_capacity(resolved.len());
    let mut total_bought: u64 = 0;
    let mut total_sold: u64 = 0;

    for (terms, status, fee_deposit) in resolved {
        let (filled_grains, out_money_amount, out_goods_amount) =
            terms.compute_settlement(&clear, status)?;
        let escrow_cm = terms.escrow_note(&market).commitment();
        let out_money_cm = terms.money_note(&market, out_money_amount).commitment();
        let out_goods_cm = terms.goods_note(&market, out_goods_amount).commitment();
        let fee_charged = match status {
            OrderStatus::Active => 0,
            OrderStatus::Malformed => spoiler_fee.min(fee_deposit),
        };
        let fee_refund = fee_deposit - fee_charged;
        match terms.witness.side {
            FlowSide::Buy => {
                total_bought = total_bought
                    .checked_add(filled_grains)
                    .ok_or(CompactDarkError::Overflow)?;
            }
            FlowSide::Sell => {
                total_sold = total_sold
                    .checked_add(filled_grains)
                    .ok_or(CompactDarkError::Overflow)?;
            }
        }
        entries.push(CompactDarkBatchEntry {
            terms,
            status,
            filled_grains,
            out_money_amount,
            out_goods_amount,
            escrow_cm,
            out_money_cm,
            out_goods_cm,
            fee_deposit,
            fee_charged,
            fee_refund,
        });
    }

    let border = if total_bought >= total_sold {
        BatchBorder { into: total_bought - total_sold, out: 0 }
    } else {
        BatchBorder { into: 0, out: total_sold - total_bought }
    };

    let cert = CompactDarkBatchCert {
        batch_id,
        market,
        ladder,
        max_lots,
        clear,
        border,
        spoiler_fee,
        total_bought_grains: total_bought,
        total_sold_grains: total_sold,
        tick_search_bits: tick_search_bits(clear.tick),
        entries,
    };
    verify_compact_dark_batch_cert(&cert)?;
    Ok(cert)
}

/// Verify a [`CompactDarkBatchCert`] against externally pinned protocol parameters
/// `(expected_batch_id, expected_market, expected_ladder, expected_max_lots, expected_spoiler_fee)`
/// so an untrusted certificate producer can never forge the batch domain, ladder, or spoiler fee.
pub fn verify_compact_dark_batch_cert_pinned(
    expected_batch_id: &Hash,
    expected_market: &CompactMarket,
    expected_ladder: &FlowLadder,
    expected_max_lots: u64,
    expected_spoiler_fee: u64,
    cert: &CompactDarkBatchCert,
) -> Result<(), CompactDarkError> {
    if cert.batch_id != *expected_batch_id
        || cert.market != *expected_market
        || cert.ladder != *expected_ladder
        || cert.max_lots != expected_max_lots
        || cert.spoiler_fee != expected_spoiler_fee
    {
        return Err(CompactDarkError::PinnedParameterMismatch);
    }
    verify_compact_dark_batch_cert(cert)
}

/// **`ClosingBook` Batch Verifier (Lean `checkBatchConservation`)**:
/// Independently checks EVERY order's `intentCommitment -> (out_money_cm, out_goods_cm)`,
/// canonical one-sided border (`into == 0 || out == 0`), distinct `escrow_cm`s, exact clearing
/// optimality over active orders, limit-price improvement, fill bounds, deterministic malformed
/// refund fallback, fee conservation, and whole-batch money/goods/border conservation.
/// Rejects ANY malicious tampering even when 100% of the committee is corrupt!
pub fn verify_compact_dark_batch_cert(cert: &CompactDarkBatchCert) -> Result<(), CompactDarkError> {
    cert.market.check()?;
    if cert.max_lots == 0 || cert.max_lots > MAX_ORDER_LOTS {
        return Err(CompactDarkError::InvalidParameters);
    }
    if cert.border.into != 0 && cert.border.out != 0 {
        return Err(CompactDarkError::MalleableBorder);
    }
    if !cert.clear.well_formed() {
        return Err(CompactDarkError::InvalidClearParameters);
    }
    let exp_price = cert
        .ladder
        .price(cert.clear.tick)
        .ok_or(CompactDarkError::InvalidClearParameters)?;
    if cert.clear.price != exp_price || cert.clear.size != cert.ladder.size {
        return Err(CompactDarkError::InvalidClearParameters);
    }
    if cert.tick_search_bits != tick_search_bits(cert.clear.tick) {
        return Err(CompactDarkError::InvalidClearParameters);
    }

    let mut seen_escrows: BTreeSet<Hash> = BTreeSet::new();
    let mut buy_demand = [0u64; FLOW_TICKS];
    let mut sell_supply = [0u64; FLOW_TICKS];
    let mut sum_buy_grains: u128 = 0;
    let mut sum_sell_grains: u128 = 0;
    let mut sum_money_in: u128 = 0;
    let mut sum_goods_in: u128 = 0;
    let mut sum_money_out: u128 = 0;
    let mut sum_goods_out: u128 = 0;
    let mut sum_fee_dep: u128 = 0;
    let mut sum_fee_chg: u128 = 0;
    let mut sum_fee_ref: u128 = 0;

    for e in &cert.entries {
        if !seen_escrows.insert(e.escrow_cm) {
            return Err(CompactDarkError::DuplicateEscrowCommitment);
        }
        // Reserved flags must be zero for 1-to-1 commitment parity with Lean `OrderTerms`.
        if e.terms.witness.flags != 0 {
            return Err(CompactDarkError::MalformedWire);
        }
        if e.status == OrderStatus::Active {
            e.terms.check_well_funded(&cert.ladder, cert.max_lots)?;
            let lim = usize::from(e.terms.witness.limit_tick);
            let qty = e.terms.witness.lots;
            match e.terms.witness.side {
                FlowSide::Buy => {
                    for slot in &mut buy_demand[..=lim] {
                        *slot = slot.checked_add(qty).ok_or(CompactDarkError::Overflow)?;
                    }
                }
                FlowSide::Sell => {
                    for slot in &mut sell_supply[lim..] {
                        *slot = slot.checked_add(qty).ok_or(CompactDarkError::Overflow)?;
                    }
                }
            }
        }
        let max_fill = u128::from(e.terms.witness.lots) * u128::from(GRAINS);
        if u128::from(e.filled_grains) > max_fill {
            return Err(CompactDarkError::FillBoundsViolation);
        }
        if e.filled_grains > 0 {
            if e.status == OrderStatus::Malformed {
                return Err(CompactDarkError::MalformedOrderMustRefund);
            }
            match e.terms.witness.side {
                FlowSide::Buy if cert.clear.tick > e.terms.witness.limit_tick => {
                    return Err(CompactDarkError::LimitPriceViolation);
                }
                FlowSide::Sell if e.terms.witness.limit_tick > cert.clear.tick => {
                    return Err(CompactDarkError::LimitPriceViolation);
                }
                _ => {}
            }
        }
        let (exp_fill, exp_money, exp_goods) = e.terms.compute_settlement(&cert.clear, e.status)?;
        if e.filled_grains != exp_fill {
            return Err(CompactDarkError::FillBoundsViolation);
        }
        if e.out_money_amount != exp_money || e.out_goods_amount != exp_goods {
            return Err(CompactDarkError::PayoutMismatch);
        }
        if e.status == OrderStatus::Malformed {
            let (ref_m, ref_g) = match e.terms.witness.side {
                FlowSide::Buy => (e.terms.cap.escrow_amount, 0),
                FlowSide::Sell => (0, e.terms.cap.escrow_amount),
            };
            if e.filled_grains != 0 || e.out_money_amount != ref_m || e.out_goods_amount != ref_g {
                return Err(CompactDarkError::MalformedOrderMustRefund);
            }
        }
        if e.escrow_cm != e.terms.escrow_note(&cert.market).commitment() {
            return Err(CompactDarkError::EscrowCommitmentMismatch);
        }
        if e.out_money_cm != e.terms.money_note(&cert.market, e.out_money_amount).commitment()
            || e.out_goods_cm != e.terms.goods_note(&cert.market, e.out_goods_amount).commitment()
        {
            return Err(CompactDarkError::OutputCommitmentMismatch);
        }
        let exp_fee = match e.status {
            OrderStatus::Active => 0,
            OrderStatus::Malformed => cert.spoiler_fee.min(e.fee_deposit),
        };
        if e.fee_charged != exp_fee || e.fee_refund != e.fee_deposit - exp_fee {
            return Err(CompactDarkError::FeeAccountingViolation);
        }

        match e.terms.witness.side {
            FlowSide::Buy => {
                sum_buy_grains += u128::from(e.filled_grains);
                sum_money_in += u128::from(e.terms.cap.escrow_amount);
            }
            FlowSide::Sell => {
                sum_sell_grains += u128::from(e.filled_grains);
                sum_goods_in += u128::from(e.terms.cap.escrow_amount);
            }
        }
        sum_money_out += u128::from(e.out_money_amount);
        sum_goods_out += u128::from(e.out_goods_amount);
        sum_fee_dep += u128::from(e.fee_deposit);
        sum_fee_chg += u128::from(e.fee_charged);
        sum_fee_ref += u128::from(e.fee_refund);
    }

    // Verify `cert.clear` is a canonical clearing candidate (or the exact zero-fill fallback when
    // `FlowClear::clearings` is empty) for the verified active orders.
    let agg = AggregateExcessDemand {
        venue_id: cert.market.venue,
        log_seq: 0,
        buy_demand_by_tick: buy_demand,
        sell_supply_by_tick: sell_supply,
    };
    let valid_clearings = FlowClear::clearings(&cert.ladder, &agg);
    let matches_clearing = if valid_clearings.is_empty() {
        FlowClear::new(&cert.ladder, clearing_tick(&agg), 0, 0) == Some(cert.clear)
    } else {
        valid_clearings.contains(&cert.clear)
    };
    if !matches_clearing {
        return Err(CompactDarkError::InvalidClearParameters);
    }

    if sum_buy_grains != u128::from(cert.total_bought_grains)
        || sum_sell_grains != u128::from(cert.total_sold_grains)
    {
        return Err(CompactDarkError::BatchConservationViolation);
    }
    if sum_buy_grains + u128::from(cert.border.out) != sum_sell_grains + u128::from(cert.border.into) {
        return Err(CompactDarkError::BatchConservationViolation);
    }
    if sum_money_out + u128::from(cert.border.into) * u128::from(cert.clear.price)
        != sum_money_in + u128::from(cert.border.out) * u128::from(cert.clear.price)
    {
        return Err(CompactDarkError::BatchConservationViolation);
    }
    if sum_goods_out + u128::from(cert.border.out) * u128::from(cert.clear.size)
        != sum_goods_in + u128::from(cert.border.into) * u128::from(cert.clear.size)
    {
        return Err(CompactDarkError::BatchConservationViolation);
    }
    if sum_fee_chg + sum_fee_ref != sum_fee_dep {
        return Err(CompactDarkError::FeeAccountingViolation);
    }
    Ok(())
}

// ============================================================================
// 6. Wire & Proving Comparison Constants (FAP1 vs FLAD vs CompactDarkOrder)
// ============================================================================

/// Reference comparison row for legacy `FAP1`, `FLAD`, and `CompactDarkOrder`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OrderProtocolMetric {
    pub name: &'static str,
    pub order_envelope_bytes: usize,
    pub admission_proof_bytes: usize,
    pub pool5_spend_bytes: usize,
    pub total_wire_bytes: usize,
    pub client_prove_ms_tenths: u32,
    pub closing_child_rooms: u16,
}

/// Exact measured/pinned `Pool5Spend` (`Transparent320`, `56cc1ce238`) size & WASM prove latency.
pub const POOL5_SPEND_WIRE_BYTES: usize = 177_696;
pub const POOL5_SPEND_WASM_MS_TENTHS: u32 = 1_925; // 192.5 ms

/// Protocol comparison table (all sizes exact for `N = 128` committee seats).
pub const PROTOCOL_BENCHMARK_TABLE: [OrderProtocolMetric; 4] = [
    OrderProtocolMetric {
        name: "Legacy FAP1 (Hint-MLWE + integer admit)",
        order_envelope_bytes: 88_200,
        admission_proof_bytes: 1_231_800,
        pool5_spend_bytes: POOL5_SPEND_WIRE_BYTES,
        total_wire_bytes: 88_200 + 1_231_800 + POOL5_SPEND_WIRE_BYTES,
        client_prove_ms_tenths: 810_000, // ~81.0 s
        closing_child_rooms: 64,
    },
    OrderProtocolMetric {
        name: "FLAD (88.2 KB Hint-MLWE + 320 KB SumRow)",
        order_envelope_bytes: 88_200,
        admission_proof_bytes: 320_000,
        pool5_spend_bytes: POOL5_SPEND_WIRE_BYTES,
        total_wire_bytes: 88_200 + 320_000 + POOL5_SPEND_WIRE_BYTES,
        client_prove_ms_tenths: 20_500, // 2.05 s
        closing_child_rooms: 15,
    },
    OrderProtocolMetric {
        name: "CompactDarkOrder K4 (130b PQ, 80B compact)",
        order_envelope_bytes: CompactProfile::K4.wire_bytes(COMPACT_PAYLOAD_BYTES), // 1,634 B
        admission_proof_bytes: 0,
        pool5_spend_bytes: POOL5_SPEND_WIRE_BYTES,
        total_wire_bytes: CompactProfile::K4.wire_bytes(COMPACT_PAYLOAD_BYTES) + POOL5_SPEND_WIRE_BYTES, // 179,330 B
        client_prove_ms_tenths: POOL5_SPEND_WASM_MS_TENTHS, // 192.5 ms (+ <1 ms seal)
        closing_child_rooms: 1,
    },
    OrderProtocolMetric {
        name: "CompactDarkOrder K4+KeeperCap (1-block settle)",
        order_envelope_bytes: CompactProfile::K4.wire_bytes(FULL_PAYLOAD_BYTES), // 1,826 B
        admission_proof_bytes: 0,
        pool5_spend_bytes: POOL5_SPEND_WIRE_BYTES,
        total_wire_bytes: CompactProfile::K4.wire_bytes(FULL_PAYLOAD_BYTES) + POOL5_SPEND_WIRE_BYTES, // 179,522 B
        client_prove_ms_tenths: POOL5_SPEND_WASM_MS_TENTHS, // 192.5 ms (+ <1 ms seal)
        closing_child_rooms: 1,
    },
];

// ============================================================================
// 7. Comprehensive Tests & Live Benchmarks
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::flow_curve::FlowOrderCiphertext;
    use super::super::lattice_tibe::{
        DealerPoolPackage, Hash32, Hasher, PoolSampler, PoolShare, PreShare, RelShare, ShamirCtx,
        TibeProfile, TibeSetup, certify_omega, combine_zeta, dealer_deal_pool, public_epoch_seeds,
        receive_pool_share, run_epoch_dkg,
    };
    use std::time::Instant;

    const MARKET: CompactMarket = CompactMarket {
        venue: [9u8; 32],
        money: [1u8; 32],
        goods: [2u8; 32],
    };
    const LADDER: FlowLadder = FlowLadder { base: 10, step: 1, size: 10 };

    fn mk_terms(side: FlowSide, limit_tick: u8, lots: u64, over_escrow: u64, id: u8) -> OrderTerms {
        let collateral_per_lot = LADDER.collateral(side, limit_tick).unwrap();
        let escrow_amount = lots * collateral_per_lot + over_escrow;
        OrderTerms {
            witness: OrderWitness {
                side,
                limit_tick,
                flags: 0,
                lots,
                blinding: [id.wrapping_add(0x10); 32],
            },
            cap: KeeperMintCap {
                collateral_per_lot,
                escrow_amount,
                fee_cm: [id.wrapping_add(0x20); 32],
                money_owner: [id.wrapping_add(0x30); 32],
                goods_owner: [id.wrapping_add(0x40); 32],
                salt_out: [id.wrapping_add(0x50); 24],
                escrow_owner: [id.wrapping_add(0x60); 32],
                salt_in: [id.wrapping_add(0x70); 24],
            },
        }
    }

    #[test]
    fn order_witness_and_gf_q1_packing_round_trip() {
        for (side, tick, lots) in [
            (FlowSide::Buy, 0u8, 1u64),
            (FlowSide::Buy, 127, MAX_ORDER_LOTS),
            (FlowSide::Sell, 60, 42_000),
            (FlowSide::Sell, 127, 1),
        ] {
            let w = OrderWitness { side, limit_tick: tick, flags: 0, lots, blinding: [0xaa; 32] };
            let raw = w.to_bytes();
            assert_eq!(raw.len(), 48);
            assert_eq!(OrderWitness::from_bytes(&raw).unwrap(), w);

            let packed = pack_order_q1(side, tick, lots).unwrap();
            assert!(packed < Q1);
            assert_eq!(unpack_order_q1(packed).unwrap(), (side, tick, lots));
        }
        // Reserved flags must be zero.
        let bad_flags = OrderWitness { side: FlowSide::Buy, limit_tick: 10, flags: 1, lots: 5, blinding: [0xaa; 32] };
        assert_eq!(bad_flags.check(), Err(CompactDarkError::MalformedWire));
        assert_eq!(OrderWitness::from_bytes(&bad_flags.to_bytes()), Err(CompactDarkError::MalformedWire));
        assert_eq!(pack_order_q1(FlowSide::Buy, 128, 1), Err(CompactDarkError::InvalidTick));
        assert_eq!(pack_order_q1(FlowSide::Buy, 10, 0), Err(CompactDarkError::InvalidLots));
        assert_eq!(
            pack_order_q1(FlowSide::Sell, 10, MAX_ORDER_LOTS + 1),
            Err(CompactDarkError::InvalidLots)
        );
    }

    #[test]
    fn verifiable_shamir_q1_general_t_n_and_tamper_detection() {
        let batch_id = [0x42u8; 32];
        let w = OrderWitness {
            side: FlowSide::Buy,
            limit_tick: 73,
            flags: 0,
            lots: 12_345,
            blinding: [0x99; 32],
        };
        for &(t, n) in &[(3usize, 4usize), (5, 7), (22, 32), (86, 128)] {
            let (shares, root) = deal_shamir_q1(&w, t, n, &batch_id, &[0x55; 32]).unwrap();
            assert_eq!(shares.len(), n);
            assert_eq!(compute_share_root(&batch_id, &shares), root);
            // Order-independent share root: reversed share order gives exact same canonical root!
            let mut rev_shares = shares.clone();
            rev_shares.reverse();
            assert_eq!(compute_share_root(&batch_id, &rev_shares), root);

            // Reconstruct from first `t` seats and from last `t` seats.
            let (p1, b1) = reconstruct_shamir_q1(t, n, &shares[..t]).unwrap();
            let (p2, b2) = reconstruct_shamir_q1(t, n, &shares[n - t..]).unwrap();
            assert_eq!((p1, b1), (p2, b2));
            assert_eq!(unpack_order_q1(p1).unwrap(), (w.side, w.limit_tick, w.lots));
            assert_eq!(b1, blinding_to_q1(&w.blinding));

            // Full set passes degree-<t check.
            assert_eq!(reconstruct_shamir_q1(t, n, &shares).unwrap(), (p1, b1));

            // Corrupting a single share beyond `t` is immediately caught.
            let mut bad = shares.clone();
            bad[t].order_share = add_mod(bad[t].order_share, 1, Q1);
            assert_eq!(reconstruct_shamir_q1(t, n, &bad), Err(CompactDarkError::MalformedShamirShare));
            assert_ne!(compute_share_root(&batch_id, &bad), root);

            // Fewer than `t` shares rejected.
            assert_eq!(reconstruct_shamir_q1(t, n, &shares[..t - 1]), Err(CompactDarkError::InsufficientShares));
        }

        // Cross-order independence even if caller reuses `(seed, batch_id)`: differences MUST NOT cancel!
        let w2 = OrderWitness { lots: 12_346, blinding: [0x9a; 32], ..w.clone() };
        let (s1, _) = deal_shamir_q1(&w, 3, 4, &batch_id, &[0x55; 32]).unwrap();
        let (s2, _) = deal_shamir_q1(&w2, 3, 4, &batch_id, &[0x55; 32]).unwrap();
        let p1 = pack_order_q1(w.side, w.limit_tick, w.lots).unwrap();
        let p2 = pack_order_q1(w2.side, w2.limit_tick, w2.lots).unwrap();
        assert_ne!(sub_mod(s1[0].order_share, s2[0].order_share, Q1), sub_mod(p1, p2, Q1));
    }

    #[test]
    fn threshold_kem_sub_2kb_at_128_seats_and_subset_independent_fo() {
        let batch_id = [0x11u8; 32];
        let terms = mk_terms(FlowSide::Buy, 70, 5, 100, 1);
        let intent_cm = terms.intent_commitment(&MARKET);

        for (profile, mode, max_bytes) in [
            (CompactProfile::K4, PayloadMode::CompactWitnessOnly, 1_650usize),
            (CompactProfile::K4, PayloadMode::WithKeeperCap, 1_850),
            (CompactProfile::K5, PayloadMode::CompactWitnessOnly, 1_960),
            (CompactProfile::K5, PayloadMode::WithKeeperCap, 2_160),
        ] {
            // General (t=86, N=128) committee (> 2/3 stake!).
            let (t, n) = (86usize, 128usize);
            let (pk, secrets) = keygen_threshold_kem(profile, 7, t, n, &[0x22; 32]).unwrap();
            let (_shares, share_root) =
                deal_shamir_q1(&terms.witness, t, n, &batch_id, &[0x33; 32]).unwrap();
            let payload = CompactOrderPayload {
                witness: terms.witness.clone(),
                share_root,
                keeper_cap: if mode == PayloadMode::WithKeeperCap {
                    Some(terms.cap.clone())
                } else {
                    None
                },
            };

            let env = seal_compact_dark_order(&pk, &batch_id, &intent_cm, &payload, &[0x44; 32]).unwrap();
            let wire = env.to_bytes();
            assert!(
                wire.len() <= max_bytes,
                "{profile:?}/{mode:?} wire {} > {max_bytes}",
                wire.len()
            );
            assert_eq!(CompactDarkOrderEnvelope::from_bytes(&wire).unwrap(), env);

            // Zero-sum Shamir smudging hides each individual seat's partial decryption!
            let pk_digest = pk.digest();
            let smudges = deal_zero_sum_smudge(
                &pk_digest, t, n, &batch_id, &intent_cm, 0, &env, &[0x77; 32],
            )
            .unwrap();

            // Subset A: seats 0..86
            let partials_a: Vec<_> = (0..t)
                .map(|i| partial_decrypt_envelope(&secrets[i], &env, Some(&smudges[i])).unwrap())
                .collect();
            // Subset B: seats 42..128 (distinct >2/3 quorum!)
            let partials_b: Vec<_> = (n - t..n)
                .map(|i| partial_decrypt_envelope(&secrets[i], &env, Some(&smudges[i])).unwrap())
                .collect();

            let opened_a = combine_and_open_envelope(&pk, &batch_id, &intent_cm, &env, &partials_a).unwrap();
            let opened_b = combine_and_open_envelope(&pk, &batch_id, &intent_cm, &env, &partials_b).unwrap();
            assert_eq!(opened_a, payload);
            assert_eq!(opened_b, payload);

            // Appending an invalid tail partial beyond `t` MUST be rejected (not silently ignored!).
            let mut bad_tail = partials_a.clone();
            bad_tail.push(PartialDecryption { seat: 0, d: [0; KEM_DEGREE] });
            assert_eq!(
                combine_and_open_envelope(&pk, &batch_id, &intent_cm, &env, &bad_tail),
                Err(CompactDarkError::KeyMismatch)
            );
            let mut bad_poly_tail = partials_a.clone();
            let mut extra_valid = partial_decrypt_envelope(&secrets[t], &env, Some(&smudges[t])).unwrap();
            extra_valid.d[0] = add_mod(extra_valid.d[0], 1, Q_KEM);
            bad_poly_tail.push(extra_valid);
            assert_eq!(
                combine_and_open_envelope(&pk, &batch_id, &intent_cm, &env, &bad_poly_tail),
                Err(CompactDarkError::MalformedShamirShare)
            );

            // Malformed empty public key returns Err(InvalidParameters) cleanly without panicking.
            let bad_pk = CompactThresholdPubKey { b: Vec::new(), ..pk.clone() };
            assert_eq!(
                seal_compact_dark_order(&bad_pk, &batch_id, &intent_cm, &payload, &[0x44; 32]),
                Err(CompactDarkError::InvalidParameters)
            );

            // Flipping 1 bit in u_bytes or v_bytes or body MUST fail FO / DEM authentication!
            let mut bad_u = env.clone();
            bad_u.u_bytes[17] ^= 0x01;
            let bad_partials: Vec<_> = (0..t)
                .map(|i| partial_decrypt_envelope(&secrets[i], &bad_u, Some(&smudges[i])).unwrap())
                .collect();
            assert_eq!(
                combine_and_open_envelope(&pk, &batch_id, &intent_cm, &bad_u, &bad_partials),
                Err(CompactDarkError::FoReencryptionMismatch)
            );

            let mut bad_body = env.clone();
            bad_body.body[0] ^= 0x80;
            assert_eq!(
                combine_and_open_envelope(&pk, &batch_id, &intent_cm, &bad_body, &partials_a),
                Err(CompactDarkError::DemAuthFailed)
            );

            // Wrong intent_cm binding MUST fail FO re-encryption!
            let mut wrong_cm = intent_cm;
            wrong_cm[0] ^= 1;
            assert_eq!(
                combine_and_open_envelope(&pk, &batch_id, &wrong_cm, &env, &partials_a),
                Err(CompactDarkError::FoReencryptionMismatch)
            );
        }
    }

    #[test]
    fn tibe_ssqtibe1_adapter_round_trip() {
        // Exercise the exact `SSQTIBE1` `TibeSealJob` bridge over `D256Test` mechanics profile.
        let params = TibeProfile::D256Test.params();
        let setup = TibeSetup::try_new(params, 4, 1).unwrap();
        let ring = RingCtx::new(params);
        let shamir = ShamirCtx::new(params.q, setup.n);
        let sampler = PoolSampler::new(&params);
        let (rho_a, rho_t) = public_epoch_seeds(&MARKET.venue, 1, &[0x66; 32]);
        let dkg_dealers: Vec<(usize, Hash32)> = (0..4).map(|i| (i, [0x10 + i as u8; 32])).collect();
        let dkg = run_epoch_dkg(&setup, &ring, &shamir, &sampler, rho_a, rho_t, &dkg_dealers).unwrap();
        let mpk = Mpk::new(&ring, dkg.mpk.clone());

        let pw = |j: usize, i: usize| {
            Hasher::new(b"test/cdo-tibe-pw")
                .u64(j as u64)
                .u64(i as u64)
                .finish()
        };
        let pool = 512u64;
        let pkgs: Vec<DealerPoolPackage> = (0..3)
            .map(|j| {
                let roots: Vec<Hash32> = (0..4).map(|i| pw(j, i)).collect();
                dealer_deal_pool(&setup, &ring, &shamir, &sampler, pool, j, &[0x20 + j as u8; 32], &roots)
            })
            .collect();
        let pool_shares: Vec<PoolShare> = (0..4)
            .map(|seat| {
                let refs: Vec<(&DealerPoolPackage, Hash32)> =
                    pkgs.iter().map(|p| (p, pw(p.dealer, seat))).collect();
                receive_pool_share(&setup, &ring, pool, seat, &refs).unwrap()
            })
            .collect();

        let batch = TibeBatchId {
            instance: MARKET.venue,
            epoch: 1,
            seq: pool,
            batch_id: [0xab; 32],
        };
        let terms = mk_terms(FlowSide::Sell, 55, 10, 0, 9);
        let intent_cm = terms.intent_commitment(&MARKET);
        let (_shares, share_root) =
            deal_shamir_q1(&terms.witness, 3, 4, &batch.batch_id, &[0x39; 32]).unwrap();
        let payload = CompactOrderPayload {
            witness: terms.witness.clone(),
            share_root,
            keeper_cap: Some(terms.cap.clone()),
        };

        let job = payload.to_tibe_seal_job(&dkg.mpk, &batch, &intent_cm, [0x49; 32]);
        let job_bytes = job.to_bytes();
        assert!(job_bytes.starts_with(b"SSQTIBE1"));
        let ct_bytes = TibeSealJob::from_bytes(&job_bytes).unwrap().execute().unwrap();
        let ct = TibeCiphertext::from_bytes(&params, &ct_bytes).unwrap();

        // Post-lock committee extraction (3-of-4 seats).
        let id_bytes = batch.to_identity_bytes();
        let omegas: Vec<PreShare> = (0..3)
            .map(|i| PreShare::compute(&ring, &mpk, &id_bytes, i, pool, &pool_shares[i]))
            .collect();
        let cert_w = certify_omega(&setup, &shamir, pool, &id_bytes, &omegas, &[0x33; 32]).unwrap();
        let zetas: Vec<RelShare> = (0..3)
            .map(|i| {
                RelShare::compute(
                    &ring,
                    &mpk,
                    pool,
                    cert_w.w_digest,
                    &cert_w.w,
                    &dkg.seat_shares[i],
                    &pool_shares[i],
                )
            })
            .collect();
        let combined =
            combine_zeta(&setup, &ring, &shamir, &mpk, pool, &id_bytes, &cert_w.w, &zetas, &[0x44; 32])
                .unwrap();

        let opened = open_payload_with_tibe_key(
            &ring,
            &mpk,
            &setup.key_bounds(),
            &batch,
            &combined.key,
            PayloadMode::WithKeeperCap,
            &intent_cm,
            &ct,
        )
        .unwrap();
        assert_eq!(opened, payload);
    }

    #[test]
    fn mixed_batch_clearing_malformed_refund_and_dishonest_committee_tamper_rejection() {
        let batch_id = [0x88u8; 32];
        let (t, n) = (3usize, 4usize);
        let (pk, secrets) = keygen_threshold_kem(CompactProfile::K4, 3, t, n, &[0x01; 32]).unwrap();

        let buy_full = mk_terms(FlowSide::Buy, 70, 1, 0, 1);
        let buy_part = mk_terms(FlowSide::Buy, 60, 2, 0, 2);
        let sell_full = mk_terms(FlowSide::Sell, 50, 2, 0, 3);
        let buy_miss = mk_terms(FlowSide::Buy, 40, 1, 0, 4);
        let sell_malformed = mk_terms(FlowSide::Sell, 50, 3, 0, 5);

        let all_terms = [
            buy_full.clone(),
            buy_part.clone(),
            sell_full.clone(),
            buy_miss.clone(),
            sell_malformed.clone(),
        ];
        let mut submitted = Vec::new();
        let mut partials_per_order = Vec::new();

        for (idx, terms) in all_terms.iter().enumerate() {
            let intent_cm = terms.intent_commitment(&MARKET);
            let escrow_cm = terms.escrow_note(&MARKET).commitment();
            let (mut shamir_shares, share_root) =
                deal_shamir_q1(&terms.witness, t, n, &batch_id, &[(idx as u8) + 10; 32]).unwrap();
            let payload = CompactOrderPayload {
                witness: terms.witness.clone(),
                share_root,
                keeper_cap: Some(terms.cap.clone()),
            };
            let env = seal_compact_dark_order(
                &pk,
                &batch_id,
                &intent_cm,
                &payload,
                &[(idx as u8) + 20; 32],
            )
            .unwrap();
            // Sabotage the 5th order's Shamir share -> MUST deterministically refund 100% principal!
            if idx == 4 {
                shamir_shares[3].order_share = add_mod(shamir_shares[3].order_share, 7, Q1);
            }
            let pk_digest = pk.digest();
            let smudges = deal_zero_sum_smudge(
                &pk_digest, t, n, &batch_id, &intent_cm, idx as u32, &env, &[(idx as u8) + 30; 32],
            )
            .unwrap();
            let partials: Vec<_> = (0..t)
                .map(|i| partial_decrypt_envelope(&secrets[i], &env, Some(&smudges[i])).unwrap())
                .collect();
            submitted.push(SubmittedCompactOrder {
                intent_cm,
                escrow_cm,
                fee_deposit: 1_000,
                envelope: env,
                fallback_terms: terms.clone(),
                shamir_shares,
            });
            partials_per_order.push(partials);
        }

        let cert = clear_and_build_batch_cert(
            batch_id,
            MARKET,
            LADDER,
            1_000,
            500,
            &pk,
            &submitted,
            &partials_per_order,
        )
        .unwrap();

        assert_eq!(cert.clear.tick, 60);
        assert_eq!(cert.clear.k_buy, 128);
        assert_eq!(cert.clear.k_sell, 256);
        assert_eq!(cert.total_bought_grains, 512);
        assert_eq!(cert.total_sold_grains, 512);
        assert_eq!(cert.border, BatchBorder { into: 0, out: 0 });
        assert_eq!(cert.entries[0].status, OrderStatus::Active);
        assert_eq!(cert.entries[0].filled_grains, 256); // Buy @70 filled at tick 60!
        assert_eq!(cert.entries[1].filled_grains, 256); // Buy 2 @60 -> 50% fill
        assert_eq!(cert.entries[2].filled_grains, 512); // Sell 2 @50 -> full fill
        assert_eq!(cert.entries[3].filled_grains, 0); // Buy @40 -> unfilled full refund
        assert_eq!(cert.entries[3].out_money_amount, buy_miss.cap.escrow_amount);
        assert_eq!(cert.entries[4].status, OrderStatus::Malformed);
        assert_eq!(cert.entries[4].filled_grains, 0);
        assert_eq!(cert.entries[4].out_money_amount, 0);
        assert_eq!(cert.entries[4].out_goods_amount, sell_malformed.cap.escrow_amount);
        assert_eq!(cert.entries[4].fee_charged, 500);
        assert_eq!(cert.entries[4].fee_refund, 500);

        // --- CORRUPT COMMITTEE ATTACK 1: Fill buy_miss (limit 40) at tick 60 (worse price!) ---
        let mut atk1 = cert.clone();
        atk1.entries[3].filled_grains = 256;
        atk1.entries[3].out_money_amount = 0;
        atk1.entries[3].out_goods_amount = 2_560;
        atk1.entries[3].out_money_cm = buy_miss.money_note(&MARKET, 0).commitment();
        atk1.entries[3].out_goods_cm = buy_miss.goods_note(&MARKET, 2_560).commitment();
        atk1.total_bought_grains += 256;
        atk1.border.into += 256;
        assert_eq!(
            verify_compact_dark_batch_cert(&atk1),
            Err(CompactDarkError::LimitPriceViolation)
        );

        // --- CORRUPT COMMITTEE ATTACK 2: Skim 1 atom from malformed order's refund ---
        let mut atk2 = cert.clone();
        atk2.entries[4].out_goods_amount -= 1;
        atk2.entries[4].out_goods_cm = sell_malformed
            .goods_note(&MARKET, atk2.entries[4].out_goods_amount)
            .commitment();
        assert_eq!(
            verify_compact_dark_batch_cert(&atk2),
            Err(CompactDarkError::PayoutMismatch)
        );

        // --- CORRUPT COMMITTEE ATTACK 3: Redirect honest trader's output note to attacker key ---
        let mut atk3 = cert.clone();
        let stolen_note = DrgPool5Note::standard(
            MARKET.goods,
            atk3.entries[0].out_goods_amount,
            [0xee; 32], // attacker owner!
            buy_full.cap.salt_out,
        );
        atk3.entries[0].out_goods_cm = stolen_note.commitment();
        assert_eq!(
            verify_compact_dark_batch_cert(&atk3),
            Err(CompactDarkError::OutputCommitmentMismatch)
        );

        // --- CORRUPT COMMITTEE ATTACK 4: Force a fill on a malformed order ---
        let mut atk4 = cert.clone();
        atk4.entries[4].filled_grains = 1;
        assert_eq!(
            verify_compact_dark_batch_cert(&atk4),
            Err(CompactDarkError::MalformedOrderMustRefund)
        );

        // --- CORRUPT COMMITTEE ATTACK 5: Inflate border/total_bought without matching fill ---
        let mut atk5 = cert.clone();
        atk5.border.into = 1;
        assert_eq!(
            verify_compact_dark_batch_cert(&atk5),
            Err(CompactDarkError::BatchConservationViolation)
        );

        // --- CORRUPT COMMITTEE ATTACK 6: Charge spoiler fee to an honest active order ---
        let mut atk6 = cert.clone();
        atk6.entries[0].fee_charged = 500;
        atk6.entries[0].fee_refund = 500;
        assert_eq!(
            verify_compact_dark_batch_cert(&atk6),
            Err(CompactDarkError::FeeAccountingViolation)
        );

        // --- CORRUPT COMMITTEE ATTACK 7: Duplicate a 0-fill malformed entry to double-mint refund ---
        let mut atk7 = cert.clone();
        let dup_malformed = atk7.entries[4].clone();
        atk7.entries.push(dup_malformed);
        assert_eq!(
            verify_compact_dark_batch_cert(&atk7),
            Err(CompactDarkError::DuplicateEscrowCommitment)
        );

        // --- CORRUPT COMMITTEE ATTACK 8: Malleable two-sided border shift (into+1, out+1) ---
        let mut atk8 = cert.clone();
        atk8.border.into += 1;
        atk8.border.out += 1;
        assert_eq!(
            verify_compact_dark_batch_cert(&atk8),
            Err(CompactDarkError::MalleableBorder)
        );

        // --- CORRUPT COMMITTEE ATTACK 9: Forged self-declared spoiler_fee or batch_id ---
        verify_compact_dark_batch_cert_pinned(&batch_id, &MARKET, &LADDER, 1_000, 500, &cert).unwrap();
        let mut atk9 = cert.clone();
        atk9.spoiler_fee = 1_000;
        atk9.entries[4].fee_charged = 1_000;
        atk9.entries[4].fee_refund = 0;
        assert_eq!(
            verify_compact_dark_batch_cert_pinned(&batch_id, &MARKET, &LADDER, 1_000, 500, &atk9),
            Err(CompactDarkError::PinnedParameterMismatch)
        );

        // --- CORRUPT COMMITTEE ATTACK 10: Mutating uncommitted reserved flags ---
        let mut atk10 = cert.clone();
        atk10.entries[0].terms.witness.flags = 1;
        assert_eq!(
            verify_compact_dark_batch_cert(&atk10),
            Err(CompactDarkError::MalformedWire)
        );
    }

    #[test]
    fn benchmark_wire_size_and_seal_latency_vs_fap1_and_flad() {
        // Verify exact Hint-MLWE ciphertext baseline from `flow_curve.rs` (`88,200 B`).
        assert_eq!(FlowOrderCiphertext::WIRE_BYTES, 88_200);

        let batch_id = [0xcd; 32];
        let terms = mk_terms(FlowSide::Buy, 64, 10, 0, 7);
        let intent_cm = terms.intent_commitment(&MARKET);
        let (t, n) = (86usize, 128usize);
        let (pk, secrets) = keygen_threshold_kem(CompactProfile::K4, 1, t, n, &[0xaa; 32]).unwrap();
        let (shares, share_root) =
            deal_shamir_q1(&terms.witness, t, n, &batch_id, &[0xbb; 32]).unwrap();
        let payload = CompactOrderPayload {
            witness: terms.witness.clone(),
            share_root,
            keeper_cap: Some(terms.cap.clone()),
        };

        let t0 = Instant::now();
        let env = seal_compact_dark_order(&pk, &batch_id, &intent_cm, &payload, &[0xcc; 32]).unwrap();
        let seal_us = t0.elapsed().as_micros();
        let wire_bytes = env.to_bytes().len();

        let t1 = Instant::now();
        let partials: Vec<_> = (0..t)
            .map(|i| partial_decrypt_envelope(&secrets[i], &env, None).unwrap())
            .collect();
        let opened = combine_and_open_envelope(&pk, &batch_id, &intent_cm, &env, &partials).unwrap();
        let (packed, _) = reconstruct_shamir_q1(t, n, &shares[..t]).unwrap();
        let open_us = t1.elapsed().as_micros();

        assert_eq!(opened, payload);
        assert_eq!(unpack_order_q1(packed).unwrap(), (FlowSide::Buy, 64, 10));
        assert_eq!(wire_bytes, 1_826);

        // Verify reduction ratios vs Hint-MLWE (88,200 B) and FLAD (408,200 B).
        assert!(FlowOrderCiphertext::WIRE_BYTES / CompactProfile::K4.wire_bytes(COMPACT_PAYLOAD_BYTES) >= 53);
        assert!(FlowOrderCiphertext::WIRE_BYTES / wire_bytes >= 48);
        assert_eq!(PROTOCOL_BENCHMARK_TABLE[2].order_envelope_bytes, 1_634);
        assert_eq!(PROTOCOL_BENCHMARK_TABLE[2].total_wire_bytes, 179_330);
        assert_eq!(PROTOCOL_BENCHMARK_TABLE[3].order_envelope_bytes, 1_826);
        assert_eq!(PROTOCOL_BENCHMARK_TABLE[3].total_wire_bytes, 179_522);

        println!("=== CompactDarkOrder vs FLAD vs Legacy FAP1 (N=128 seats, t=86) ===");
        for row in PROTOCOL_BENCHMARK_TABLE {
            println!(
                "{:<48} | env={:>7} B | admit={:>9} B | spend={:>7} B | total={:>9} B | prove={:>5}.{} ms | rooms={}",
                row.name,
                row.order_envelope_bytes,
                row.admission_proof_bytes,
                row.pool5_spend_bytes,
                row.total_wire_bytes,
                row.client_prove_ms_tenths / 10,
                row.client_prove_ms_tenths % 10,
                row.closing_child_rooms,
            );
        }
        println!(
            "Measured K4+KeeperCap (N=128, t=86): wire={wire_bytes} B ({:.1}x smaller than 88.2 KB Hint-MLWE, {:.1}x smaller than 408.2 KB FLAD), seal={seal_us} us, 86-seat open+Shamir={open_us} us",
            88_200.0 / wire_bytes as f64,
            408_200.0 / wire_bytes as f64,
        );
    }

    #[test]
    fn all_malformed_batch_refunds_cleanly_on_zero_fill_fallback() {
        let batch_id = [0xefu8; 32];
        let (t, n) = (3usize, 4usize);
        let (pk, secrets) = keygen_threshold_kem(CompactProfile::K4, 5, t, n, &[0x12; 32]).unwrap();
        let terms = mk_terms(FlowSide::Buy, 60, 4, 50, 11);
        let intent_cm = terms.intent_commitment(&MARKET);
        let escrow_cm = terms.escrow_note(&MARKET).commitment();
        let (mut shamir_shares, share_root) =
            deal_shamir_q1(&terms.witness, t, n, &batch_id, &[0x13; 32]).unwrap();
        let payload = CompactOrderPayload {
            witness: terms.witness.clone(),
            share_root,
            keeper_cap: Some(terms.cap.clone()),
        };
        let env = seal_compact_dark_order(&pk, &batch_id, &intent_cm, &payload, &[0x14; 32]).unwrap();
        // Force malformed via corrupted Shamir share so zero active orders remain.
        shamir_shares[0].order_share = add_mod(shamir_shares[0].order_share, 1, Q1);
        let partials: Vec<_> = (0..t)
            .map(|i| partial_decrypt_envelope(&secrets[i], &env, None).unwrap())
            .collect();
        let submitted = [SubmittedCompactOrder {
            intent_cm,
            escrow_cm,
            fee_deposit: 250,
            envelope: env,
            fallback_terms: terms.clone(),
            shamir_shares,
        }];
        let cert = clear_and_build_batch_cert(
            batch_id,
            MARKET,
            LADDER,
            1_000,
            500,
            &pk,
            &submitted,
            &[partials],
        )
        .unwrap();
        verify_compact_dark_batch_cert_pinned(&batch_id, &MARKET, &LADDER, 1_000, 500, &cert).unwrap();
        assert_eq!(cert.total_bought_grains, 0);
        assert_eq!(cert.total_sold_grains, 0);
        assert_eq!(cert.entries[0].status, OrderStatus::Malformed);
        assert_eq!(cert.entries[0].out_money_amount, terms.cap.escrow_amount);
        assert_eq!(cert.entries[0].out_goods_amount, 0);
        assert_eq!(cert.entries[0].fee_charged, 250); // bounded by fee_deposit < spoiler_fee
        assert_eq!(cert.entries[0].fee_refund, 0);
    }

    #[test]
    fn lean_example_buyfull_and_sellfull_preimage_and_kat_parity() {
        // Construct exact Lean `PanZk.Pool.CompactDarkOrder.Example` values (`tag4`, `salt3`,
        // `market`, `buyFull`, `sellFull`, `clear60`) and verify every single 1-block TurboSHAKE256
        // preimage matches Lean `hash32Lo` / `note5Commit` byte-for-byte.
        let tag4 = |n: u64| -> Hash {
            let mut out = [0u8; 32];
            for i in 0..4 {
                out[8 * i..8 * (i + 1)].copy_from_slice(&n.to_le_bytes());
            }
            out
        };
        let salt3 = |n: u64| -> [u8; 24] {
            let mut out = [0u8; 24];
            for i in 0..3 {
                out[8 * i..8 * (i + 1)].copy_from_slice(&n.to_le_bytes());
            }
            out
        };
        let lean_hash32 = |tag: &[u8], words: &[u64]| -> Hash {
            assert!(tag.len() + 8 * words.len() <= 135, "1-block bound");
            let mut h = TurboShake256::new(0x1f);
            h.absorb(tag);
            for &w in words {
                h.absorb(&w.to_le_bytes());
            }
            let mut out = [0u8; 32];
            h.squeeze(&mut out);
            out
        };
        let to_words4 = |h: &Hash| -> [u64; 4] {
            core::array::from_fn(|i| u64::from_le_bytes(h[8 * i..8 * (i + 1)].try_into().unwrap()))
        };
        let to_words3 = |s: &[u8; 24]| -> [u64; 3] {
            core::array::from_fn(|i| u64::from_le_bytes(s[8 * i..8 * (i + 1)].try_into().unwrap()))
        };

        let m = CompactMarket { venue: tag4(9), money: tag4(1), goods: tag4(2) };
        let mk_lean = {
            let mut ws = Vec::new();
            ws.extend_from_slice(&to_words4(&m.venue));
            ws.extend_from_slice(&to_words4(&m.money));
            ws.extend_from_slice(&to_words4(&m.goods));
            assert_eq!(MARKET_TAG.len() + 8 * ws.len(), 107);
            lean_hash32(MARKET_TAG, &ws)
        };
        assert_eq!(m.digest(), mk_lean);

        let mk_example = |side: FlowSide, tick: u8, lots: u64, escrow: u64, id: u64| -> OrderTerms {
            let unit = match side {
                FlowSide::Sell => 10u64,
                FlowSide::Buy => 10u64 + u64::from(tick),
            };
            OrderTerms {
                witness: OrderWitness { side, limit_tick: tick, flags: 0, lots, blinding: tag4(700 + id) },
                cap: KeeperMintCap {
                    collateral_per_lot: GRAINS * unit,
                    escrow_amount: escrow,
                    fee_cm: tag4(100 + id),
                    money_owner: tag4(200 + id),
                    goods_owner: tag4(300 + id),
                    salt_out: salt3(400 + id),
                    escrow_owner: tag4(500 + id),
                    salt_in: salt3(600 + id),
                },
            }
        };

        let buy_full = mk_example(FlowSide::Buy, 70, 1, 256 * 80, 1);
        let sell_full = mk_example(FlowSide::Sell, 50, 2, 2 * 256 * 10, 3);

        for (o, sell_mask) in [(&buy_full, 0u64), (&sell_full, u64::MAX)] {
            let mut po_w = Vec::new();
            po_w.extend_from_slice(&to_words4(&o.cap.money_owner));
            po_w.extend_from_slice(&to_words4(&o.cap.goods_owner));
            po_w.extend_from_slice(&to_words3(&o.cap.salt_out));
            assert_eq!(PAYOUT_TAG.len() + 8 * po_w.len(), 99);
            let po = lean_hash32(PAYOUT_TAG, &po_w);
            assert_eq!(o.cap.payout_cap(), po);

            let mut cap_w = Vec::new();
            cap_w.extend_from_slice(&to_words4(&po));
            cap_w.extend_from_slice(&to_words4(&o.cap.escrow_owner));
            cap_w.extend_from_slice(&to_words3(&o.cap.salt_in));
            assert_eq!(CAP_TAG.len() + 8 * cap_w.len(), 100);
            let cap = lean_hash32(CAP_TAG, &cap_w);
            assert_eq!(o.capabilities_digest(), cap);

            let mut tc_w = vec![
                sell_mask,
                u64::from(o.witness.limit_tick),
                o.witness.lots,
                o.cap.collateral_per_lot,
                o.cap.escrow_amount,
            ];
            tc_w.extend_from_slice(&to_words4(&o.cap.fee_cm));
            tc_w.extend_from_slice(&to_words4(&cap));
            assert_eq!(TERMS_CORE_TAG.len() + 8 * tc_w.len(), 115);
            let tc = lean_hash32(TERMS_CORE_TAG, &tc_w);
            assert_eq!(o.terms_core(), tc);

            let mut ic_w = Vec::new();
            ic_w.extend_from_slice(&to_words4(&mk_lean));
            ic_w.extend_from_slice(&to_words4(&tc));
            ic_w.extend_from_slice(&to_words4(&o.witness.blinding));
            assert_eq!(INTENT_TAG.len() + 8 * ic_w.len(), 107);
            let ic = lean_hash32(INTENT_TAG, &ic_w);
            assert_eq!(o.intent_commitment(&m), ic);

            // DRGPOOL5 note5Commit exact 135-byte 1-block commitment parity.
            let mut n_w = Vec::new();
            n_w.extend_from_slice(&to_words4(&m.pick(o.witness.side)));
            n_w.push(o.cap.escrow_amount);
            n_w.extend_from_slice(&to_words4(&o.cap.escrow_owner));
            n_w.extend_from_slice(&to_words4(&ic));
            n_w.extend_from_slice(&to_words3(&o.cap.salt_in));
            assert_eq!(7 + 8 * n_w.len(), 135);
            let esc = lean_hash32(b"DRGPN5\x01", &n_w);
            assert_eq!(o.escrow_note(&m).commitment(), esc);
        }

        // Cross-check buyFull settlement amounts against Lean `Example.clear60` (tick 60, price 70, size 10).
        let clear60 = FlowClear { tick: 60, price: 70, size: 10, k_buy: 128, k_sell: 256 };
        let (fill, out_m, out_g) = buy_full.compute_settlement(&clear60, OrderStatus::Active).unwrap();
        assert_eq!((fill, out_m, out_g), (256, 256 * 10, 256 * 10));
        assert_ne!(buy_full.intent_commitment(&m), sell_full.intent_commitment(&m));
        assert_ne!(buy_full.escrow_note(&m).commitment(), sell_full.escrow_note(&m).commitment());
    }
}
