//! `SolanaKeccakBaseFold`: Disjoint-Coset Interleaved Zero-Knowledge BaseFold over
//! the Wiedemann binary tower `(GF(2^64), Ext3 = GF(2^192))` with `32 B` `sol_keccak256`
//! Octopus-deduplicated Merkle trees and `[HKKTW26]` pre-query proof-of-work grinding.
//!
//! # Folding: the affine combiner `[CWYZ26]`
//! The mask joins the committed word as `m + (gamma + delta Y) omega` ([`mask_join`]) and every fold
//! round folds a pair `(lo, hi)` at the points `(x, x + 1)` to `lo + (x + alpha + beta y)(lo + hi)`
//! ([`affine_fold_pair`], `y` the next step's coordinate): the affine combiner of Chiesa,
//! Weissenberg, Yogev and Zheng (arXiv 2611.15128), whose proximity gaps reach the Johnson radius
//! with an error over `|E|^2`. A fold round sends `(c0, c2)` and `(e0, e1)` (the weight against
//! `low(Y p_o)`, [`times_y_odd`]); the mask join sends `<omega, w>` and `<low(Y omega), w>`; the
//! coefficients past the end of every `Y p` add up to one high coefficient, sent after the final
//! polynomial, whose basis polynomial is the coordinate of step `code_word_vars`.
//!
//! # Security
//! Every tier's rows are `dsig-v2/lean/Dsig/ConcreteSecurity/SolanaOpening.lean` (`rows_check`,
//! kernel-checked: each count meets its tier's target and one query fewer does not), and
//! `tests/lean_sol_open.rs` requires [`BaseFoldParams::for_tier`] to be those rows. The accounting is
//! `BinPcsAffine`'s proximity analysis with `w = code_word_vars + 1` (the mask join is the affine
//! fold of the interleaved word from a virtual step below), Theorem 4.10's numerator at the tier's
//! field, and the ring switch's degree `63`. QROM errors are `[CDHZ25]`'s with half the grinding
//! credited; classical errors credit all of it.
//!
//! | tier | target | rate | grinding | queries, even / odd `code_word_vars` |
//! |---|---|---|---|---|
//! | `Everyday80` | QROM `<= 2^-80` at `2^40` queries, classical `<= 2^-104` at `2^64` | `1/16` | `16` | `98` / `109` |
//! | `Standard128` | QROM `<= 2^-128` at `2^64` queries, classical `<= 2^-210` at `2^64` | `1/8` | `20` | `223` / `255` |
//! | `EvmUnique80` | `Everyday80`'s | `1/16` | `20` | `97` / `108` |
//! | `EvmJohnson128` | round-by-round classical `<= 2^-128` | `1/16` | `20` | `66` / `74` |
//! | `EvmJohnson106` | round-by-round classical `<= 2^-106` | `1/16` | `22` | `52` / `57` |
//! | `SettleCommon128` | `EvmJohnson128`'s | `2^-min(6, 20 - m)` | `22` | `44` / `41`; `56` at `m = 15`, `65` at `m = 16` |
//! | `SettleEveryday80` | `Everyday80`'s | `2^-min(6, 20 - m)` | `20` | `66` / `62`; `83` at `m = 15`, `97` at `m = 16` |
//!
//! An even `code_word_vars` ends at `final_vars = 3`, an odd one at `2`. `Standard128` works over
//! `Ext5 = GF(2^320)` with `48 B` digests; the others over `Ext3` with `32 B` digests, and the three
//! EVM tiers keep `Everyday80`'s field, hashes, salts, transcript, wire format and fold shapes.
//! The two settlement tiers keep them too and lower the rate to `1/64` (`1/32` at `m = 15`, `1/16`
//! at `m = 16`, so that the domain stays within `MAX_COSET_D = 20` variables): a proof checked once
//! per batch of transactions, where the prover's fourfold larger code costs less than the bytes and
//! the verifier's work the queries it saves.
//! `EvmUnique80` is `Everyday80`'s claim with four more grinding bits, which save one query. The two
//! round-by-round targets have no query budget and make no post-quantum claim: this is the notion
//! of "128-bit" and "106-bit" FRI/STARK deployments, not `Everyday80`'s.
//!
//! [`SolanaSecurityTier::satisfies`] accepts another tier only where its target dominates on every
//! axis; `EvmUnique80` and `Everyday80` have one target but different parameters, and a receipt
//! pinned to either refuses the other.

use crate::field::{
    EXT3_BYTES, EXT5_BYTES, Ext3, Ext5, GF2_64, PreMulExt3, SlabExt, eq_at_index,
};
use crate::keccak::{DIGEST32_BYTES, DIGEST48_BYTES, Digest, Digest48, Keccak256Oracle};

/// Security tier ID stored in receipts, `StageBuffer` headers, and MMR leaves.
pub const TIER_EVERYDAY80: u8 = 1;
/// `Standard128` security tier ID (`Ext5 = GF(2^320)`, `48 B` double-Keccak digests, rate `1/8`).
pub const TIER_STANDARD128: u8 = 2;
/// `EvmUnique80` security tier ID (`Everyday80`'s target at `20` PoW bits).
pub const TIER_EVM_UNIQUE80: u8 = 3;
/// `EvmJohnson128` security tier ID (round-by-round classical error `<= 2^-128`).
pub const TIER_EVM_JOHNSON128: u8 = 4;
/// `EvmJohnson106` comparison tier ID (round-by-round classical error `<= 2^-106`, the level of
/// `~106`-bit STARK deployments).
pub const TIER_EVM_JOHNSON106: u8 = 5;
/// `SettleCommon128` security tier ID (`EvmJohnson128`'s target at the settlement rates).
pub const TIER_SETTLE_COMMON128: u8 = 6;
/// `SettleEveryday80` security tier ID (`Everyday80`'s target at the settlement rates).
pub const TIER_SETTLE_EVERYDAY80: u8 = 7;

/// Explicit security tier for on-chain `SolanaKeccakSlab` proofs, receipts, and MMR leaves.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum SolanaSecurityTier {
    /// `Ext3 = GF(2^192)`, `32 B` Keccak-256 Merkle digests, `16 B` salts, rate `1/16`, `98` or `109`
    /// queries, `16` PoW bits: QROM error `<= 2^-80` at `2^40` queries, classical `<= 2^-104` at
    /// `2^64` (`SolanaOpening.lean`).
    Everyday80 = TIER_EVERYDAY80,
    /// `Ext5 = GF(2^320)`, `48 B` (`384`-bit) domain-separated double-Keccak-256 Merkle digests,
    /// `32 B` salts, rate `1/8`, `223` or `255` queries, `20` PoW bits: QROM error `<= 2^-128` and
    /// classical `<= 2^-210`, both at `2^64` queries.
    Standard128 = TIER_STANDARD128,
    /// `Everyday80`'s target and layout at `20` PoW bits, `97` or `108` queries.
    EvmUnique80 = TIER_EVM_UNIQUE80,
    /// `Everyday80`'s layout, `66` or `74` queries, `20` PoW bits: round-by-round classical error
    /// `<= 2^-128`.
    EvmJohnson128 = TIER_EVM_JOHNSON128,
    /// `Everyday80`'s layout, `52` or `57` queries, `22` PoW bits: round-by-round classical error
    /// `<= 2^-106`.
    EvmJohnson106 = TIER_EVM_JOHNSON106,
    /// `EvmJohnson128`'s target and layout at rate `2^-min(6, 20 - m)` and `22` PoW bits: `44` or
    /// `41` queries up to `m = 14`, `56` at `m = 15`, `65` at `m = 16`.
    SettleCommon128 = TIER_SETTLE_COMMON128,
    /// `Everyday80`'s target and layout at rate `2^-min(6, 20 - m)` and `20` PoW bits: `66` or `62`
    /// queries up to `m = 14`, `83` at `m = 15`, `97` at `m = 16`.
    SettleEveryday80 = TIER_SETTLE_EVERYDAY80,
}

impl SolanaSecurityTier {
    #[inline]
    pub const fn tag(self) -> u8 {
        self as u8
    }

    #[inline]
    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            TIER_EVERYDAY80 => Some(Self::Everyday80),
            TIER_STANDARD128 => Some(Self::Standard128),
            TIER_EVM_UNIQUE80 => Some(Self::EvmUnique80),
            TIER_EVM_JOHNSON128 => Some(Self::EvmJohnson128),
            TIER_EVM_JOHNSON106 => Some(Self::EvmJohnson106),
            TIER_SETTLE_COMMON128 => Some(Self::SettleCommon128),
            TIER_SETTLE_EVERYDAY80 => Some(Self::SettleEveryday80),
            _ => None,
        }
    }

    /// Canonical profile name.
    #[inline]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Everyday80 => "Everyday80",
            Self::Standard128 => "Standard128",
            Self::EvmUnique80 => "EvmUnique80",
            Self::EvmJohnson128 => "EvmJohnson128",
            Self::EvmJohnson106 => "EvmJohnson106",
            Self::SettleCommon128 => "SettleCommon128",
            Self::SettleEveryday80 => "SettleEveryday80",
        }
    }

    /// Returns `true` iff a proof at `self` may stand in where `min_required` is demanded: every
    /// tier satisfies itself, `Standard128` satisfies `Everyday80`, and `EvmJohnson128` and
    /// `SettleCommon128` satisfy `EvmJohnson106` (they dominate on every axis). Tiers of one target
    /// and different parameters refuse each other: a receipt or Stage PDA pinned to `Everyday80`
    /// refuses every EVM and settlement profile.
    #[inline]
    pub const fn satisfies(self, min_required: Self) -> bool {
        matches!(
            (self, min_required),
            (Self::Everyday80, Self::Everyday80)
                | (Self::Standard128, Self::Everyday80 | Self::Standard128)
                | (Self::EvmUnique80, Self::EvmUnique80)
                | (Self::EvmJohnson128, Self::EvmJohnson128 | Self::EvmJohnson106)
                | (Self::EvmJohnson106, Self::EvmJohnson106)
                | (Self::SettleCommon128, Self::SettleCommon128 | Self::EvmJohnson106)
                | (Self::SettleEveryday80, Self::SettleEveryday80)
        )
    }

    /// `true` for the tiers on the `Ext3 = GF(2^192)` / `32 B` digest / `16 B` salt layout.
    #[inline]
    pub const fn is_ext3_layout(self) -> bool {
        !matches!(self, Self::Standard128)
    }

    /// `true` for a wire tag of a tier on the `Ext3` layout ([`Self::is_ext3_layout`]).
    #[inline]
    pub const fn is_ext3_tag(tier: u8) -> bool {
        match Self::from_tag(tier) {
            Some(t) => t.is_ext3_layout(),
            None => false,
        }
    }

    #[inline]
    pub const fn digest_bytes(self) -> usize {
        if self.is_ext3_layout() { DIGEST32_BYTES } else { DIGEST48_BYTES }
    }

    #[inline]
    pub const fn salt_bytes(self) -> usize {
        if self.is_ext3_layout() { STAGE0_SALT_BYTES } else { STAGE0_SALT_BYTES_S128 }
    }

    #[inline]
    pub const fn ext_bytes(self) -> usize {
        if self.is_ext3_layout() { EXT3_BYTES } else { EXT5_BYTES }
    }

    /// The most queries of the tier's shapes (an odd `code_word_vars`; [`BaseFoldParams`]
    /// carries each shape's count).
    #[inline]
    pub const fn queries(self) -> usize {
        match self {
            Self::Everyday80 => NUM_QUERIES_ODD,
            Self::Standard128 => NUM_QUERIES_S128_ODD,
            Self::EvmUnique80 => NUM_QUERIES_EVM_UNIQUE80_ODD,
            Self::EvmJohnson128 => NUM_QUERIES_EVM_JOHNSON128_ODD,
            Self::EvmJohnson106 => NUM_QUERIES_EVM_JOHNSON106_ODD,
            Self::SettleCommon128 => NUM_QUERIES_SETTLE_C128[5],
            Self::SettleEveryday80 => NUM_QUERIES_SETTLE_E80[5],
        }
    }

    #[inline]
    pub const fn pow_bits(self) -> u32 {
        match self {
            Self::Everyday80 => POW_BITS,
            Self::Standard128 => POW_BITS_S128,
            Self::EvmUnique80 | Self::EvmJohnson128 => POW_BITS_EVM,
            Self::EvmJohnson106 => POW_BITS_EVM_JOHNSON106,
            Self::SettleCommon128 => POW_BITS_SETTLE_C128,
            Self::SettleEveryday80 => POW_BITS_SETTLE_E80,
        }
    }

    /// `log2(1 / rho)` at code size `m = code_word_vars`: one rate a tier, but for the settlement
    /// tiers' `min(6, 20 - m)` ([`LOG_INV_RATE_SETTLE`]).
    #[inline]
    pub const fn log_inv_rate(self, m: usize) -> usize {
        match self {
            Self::Standard128 => LOG_INV_RATE,
            Self::Everyday80 => LOG_INV_RATE_E80,
            Self::EvmUnique80 | Self::EvmJohnson128 | Self::EvmJohnson106 => LOG_INV_RATE_EVM,
            Self::SettleCommon128 | Self::SettleEveryday80 => {
                let room = crate::field::MAX_COSET_D - m;
                if room < LOG_INV_RATE_SETTLE { room } else { LOG_INV_RATE_SETTLE }
            }
        }
    }
}

/// The counts and grinding below are the rows of `dsig-v2/lean/Dsig/ConcreteSecurity/SolanaOpening.lean`
/// (`rows_check`; `tests/lean_sol_open.rs` requires them). `Everyday80`: rate `1/16`, `16` grinding
/// bits, `98` queries at an even `code_word_vars` (final `3`) and `109` at an odd one (final `2`).
pub const LOG_INV_RATE_E80: usize = 4; // rho = 1/16
pub const POW_BITS: u32 = 16;
pub const NUM_QUERIES: usize = 98;
pub const NUM_QUERIES_ODD: usize = 109;
/// `Standard128`'s rate.
pub const LOG_INV_RATE: usize = 3; // rho = 1/8
pub const MAX_QUERIES: usize = 196;
pub const STAGE0_SALT_BYTES: usize = 16;

/// Canonical `Standard128` BaseFold constants (`Ext5 = GF(2^320)`, `48 B` digests, `32 B` salts).
pub const POW_BITS_S128: u32 = 20;
pub const NUM_QUERIES_S128: usize = 223;
pub const NUM_QUERIES_S128_ODD: usize = 255;
pub const MAX_QUERIES_S128: usize = 312;
pub const STAGE0_SALT_BYTES_S128: usize = 32;

/// Ethereum L1 profile constants (`Ext3`, `32 B` digests, `16 B` salts, `Everyday80` shapes).
pub const LOG_INV_RATE_EVM: usize = 4; // rho = 1/16
pub const POW_BITS_EVM: u32 = 20;
pub const NUM_QUERIES_EVM_UNIQUE80: usize = 97;
pub const NUM_QUERIES_EVM_UNIQUE80_ODD: usize = 108;
pub const NUM_QUERIES_EVM_JOHNSON128: usize = 66;
pub const NUM_QUERIES_EVM_JOHNSON128_ODD: usize = 74;
pub const POW_BITS_EVM_JOHNSON106: u32 = 22;
pub const NUM_QUERIES_EVM_JOHNSON106: usize = 52;
pub const NUM_QUERIES_EVM_JOHNSON106_ODD: usize = 57;

/// The settlement tiers' rate at the sizes it fits (`rho = 1/64`; [`SolanaSecurityTier::log_inv_rate`]).
pub const LOG_INV_RATE_SETTLE: usize = 6;
pub const POW_BITS_SETTLE_C128: u32 = 22;
pub const POW_BITS_SETTLE_E80: u32 = 20;
/// Queries at `code_word_vars = 11 ..= 16` (Lean `settleCommon128Rows`, `settleEveryday80Rows`).
pub const NUM_QUERIES_SETTLE_C128: [usize; 6] = [44, 41, 44, 41, 56, 65];
pub const NUM_QUERIES_SETTLE_E80: [usize; 6] = [66, 62, 66, 62, 83, 97];

pub const MAX_TREES: usize = 7;
pub const MAX_FINAL_COEFFS: usize = 8;

/// Merkle domain separators.
pub const DOMAIN_LEAF0: u8 = 0x00;
pub const DOMAIN_LEAF_INNER: u8 = 0x01;
pub const DOMAIN_NODE: u8 = 0x02;

/// Canonical BaseFold dimensions for `word_vars_total in 8..=13` (`code_word_vars in 11..=15`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BaseFoldParams {
    pub security_tier: u8,
    pub word_vars: usize,
    pub code_word_vars: usize,
    pub pad_vars: usize,
    pub log_inv_rate: usize,
    pub final_vars: usize,
    pub num_trees: usize,
    pub fold_schedule: [usize; MAX_TREES],
    pub queries: usize,
    pub pow_bits: u32,
}

impl BaseFoldParams {
    /// Construct canonical `Everyday80` BaseFold parameters for `word_vars in 8..=14`.
    pub const fn everyday80(word_vars: usize) -> Option<Self> {
        match word_vars {
            // `m = 10` would leave no room for the HVZK mask block next to `512` M words and
            // `512` pads, so `word_vars = 8` commits in the `m = 11` code of `word_vars = 9`.
            8 => Some(Self {
                security_tier: TIER_EVERYDAY80,
                word_vars: 8,
                code_word_vars: 11, // 512 M words + 512 mask slots + 512 pads <= 2,048
                pad_vars: 9,
                log_inv_rate: LOG_INV_RATE_E80,
                final_vars: 2, // 4 final coeffs, d_final = 5 (32 pts)
                num_trees: 5,
                fold_schedule: [1, 2, 2, 2, 2, 0, 0], // sum = 9 = 11 - 2
                queries: NUM_QUERIES_ODD,
                pow_bits: POW_BITS,
            }),
            9 => Some(Self {
                security_tier: TIER_EVERYDAY80,
                word_vars: 9,
                code_word_vars: 11, // 1,024 M words + 512 pads <= 2,048
                pad_vars: 9,
                log_inv_rate: LOG_INV_RATE_E80,
                final_vars: 2, // 4 final coeffs, d_final = 5 (32 pts)
                num_trees: 5,
                fold_schedule: [1, 2, 2, 2, 2, 0, 0], // sum = 9 = 11 - 2
                queries: NUM_QUERIES_ODD,
                pow_bits: POW_BITS,
            }),
            10 => Some(Self {
                security_tier: TIER_EVERYDAY80,
                word_vars: 10,
                code_word_vars: 12, // 2,048 M words + 512 pads <= 4,096
                pad_vars: 9,
                log_inv_rate: LOG_INV_RATE_E80,
                final_vars: 3, // 8 final coeffs, d_final = 6 (64 pts)
                num_trees: 5,
                fold_schedule: [1, 2, 2, 2, 2, 0, 0], // sum = 9 = 12 - 3
                queries: NUM_QUERIES,
                pow_bits: POW_BITS,
            }),
            11 => Some(Self {
                security_tier: TIER_EVERYDAY80,
                word_vars: 11,
                code_word_vars: 13, // 4,096 M words + 512 pads <= 8,192
                pad_vars: 9,
                log_inv_rate: LOG_INV_RATE_E80,
                final_vars: 2, // 4 final coeffs, d_final = 5 (32 pts)
                num_trees: 6,
                fold_schedule: [1, 2, 2, 2, 2, 2, 0], // sum = 11 = 13 - 2
                queries: NUM_QUERIES_ODD,
                pow_bits: POW_BITS,
            }),
            12 => Some(Self {
                security_tier: TIER_EVERYDAY80,
                word_vars: 12,
                code_word_vars: 14, // 8,192 M words + 512 pads <= 16,384
                pad_vars: 9,
                log_inv_rate: LOG_INV_RATE_E80,
                final_vars: 3, // 8 final coeffs, d_final = 6 (64 pts)
                num_trees: 6,
                fold_schedule: [1, 2, 2, 2, 2, 2, 0], // sum = 11 = 14 - 3
                queries: NUM_QUERIES,
                pow_bits: POW_BITS,
            }),
            13 => Some(Self {
                security_tier: TIER_EVERYDAY80,
                word_vars: 13,
                code_word_vars: 15, // 16,384 M words + 512 pads <= 32,768
                pad_vars: 9,
                log_inv_rate: LOG_INV_RATE_E80,
                final_vars: 2, // 4 final coeffs, d_final = 5 (32 pts)
                num_trees: 7,
                fold_schedule: [1, 2, 2, 2, 2, 2, 2], // sum = 13 = 15 - 2
                queries: NUM_QUERIES_ODD,
                pow_bits: POW_BITS,
            }),
            14 => Some(Self {
                security_tier: TIER_EVERYDAY80,
                word_vars: 14,
                code_word_vars: 16, // 32,768 M words + 192 mask + 512 pads <= 65,536
                pad_vars: 9,
                log_inv_rate: LOG_INV_RATE_E80,
                final_vars: 3, // 8 final coeffs, d_final = 6 (64 pts)
                num_trees: 7,
                fold_schedule: [1, 2, 2, 2, 2, 2, 2], // sum = 13 = 16 - 3
                queries: NUM_QUERIES,
                pow_bits: POW_BITS,
            }),
            _ => None,
        }
    }

    /// Construct canonical `Standard128` BaseFold parameters for `word_vars in 9..=14`
    /// (`Ext5 = GF(2^320)`, `48 B` double-Keccak-256 Merkle digests, `32 B` salts, `223` queries at
    /// an even `code_word_vars` and `255` at an odd one, `20` PoW bits, `1,024` upper-subcube pads).
    /// `word_vars <= 8` is refused because `2^8 = 256` blind bits cannot
    /// information-theoretically mask a `320`-bit `Ext5` ring-switch `s[u]`.
    pub const fn standard128(word_vars: usize) -> Option<Self> {
        match word_vars {
            // `pad_vars = 10` (1,024 pads) + 320 Ext5 mask slots need `m >= 12` (`2^11 + 320 <= 3,072`).
            9 | 10 => Some(Self {
                security_tier: TIER_STANDARD128,
                word_vars,
                code_word_vars: 12,
                pad_vars: 10,
                log_inv_rate: LOG_INV_RATE,
                final_vars: 3, // 8 final coeffs, d_final = 6 (64 pts)
                num_trees: 5,
                fold_schedule: [1, 2, 2, 2, 2, 0, 0], // sum = 9 = 12 - 3
                queries: NUM_QUERIES_S128,
                pow_bits: POW_BITS_S128,
            }),
            11 => Some(Self {
                security_tier: TIER_STANDARD128,
                word_vars: 11,
                code_word_vars: 13,
                pad_vars: 10,
                log_inv_rate: LOG_INV_RATE,
                final_vars: 2,
                num_trees: 6,
                fold_schedule: [1, 2, 2, 2, 2, 2, 0], // sum = 11 = 13 - 2
                queries: NUM_QUERIES_S128_ODD,
                pow_bits: POW_BITS_S128,
            }),
            12 => Some(Self {
                security_tier: TIER_STANDARD128,
                word_vars: 12,
                code_word_vars: 14,
                pad_vars: 10,
                log_inv_rate: LOG_INV_RATE,
                final_vars: 3,
                num_trees: 6,
                fold_schedule: [1, 2, 2, 2, 2, 2, 0], // sum = 11 = 14 - 3
                queries: NUM_QUERIES_S128,
                pow_bits: POW_BITS_S128,
            }),
            13 => Some(Self {
                security_tier: TIER_STANDARD128,
                word_vars: 13,
                code_word_vars: 15,
                pad_vars: 10,
                log_inv_rate: LOG_INV_RATE,
                final_vars: 2,
                num_trees: 7,
                fold_schedule: [1, 2, 2, 2, 2, 2, 2], // sum = 13 = 15 - 2
                queries: NUM_QUERIES_S128_ODD,
                pow_bits: POW_BITS_S128,
            }),
            14 => Some(Self {
                security_tier: TIER_STANDARD128,
                word_vars: 14,
                code_word_vars: 16,
                pad_vars: 10,
                log_inv_rate: LOG_INV_RATE,
                final_vars: 3,
                num_trees: 7,
                fold_schedule: [1, 2, 2, 2, 2, 2, 2], // sum = 13 = 16 - 3
                queries: NUM_QUERIES_S128,
                pow_bits: POW_BITS_S128,
            }),
            _ => None,
        }
    }

    /// Construct canonical Ethereum L1 parameters (`EvmUnique80`, `EvmJohnson128`, `EvmJohnson106`)
    /// for `word_vars in 8..=14`: the `Everyday80` shape (code size, pads, final size, trees, fold
    /// schedule) at `rho = 1/16` (`d0 = m + 4 <= 20`) with the tier's PoW bits and its query count
    /// at that size.
    pub const fn evm(tier: SolanaSecurityTier, word_vars: usize) -> Option<Self> {
        let even = match tier {
            SolanaSecurityTier::EvmUnique80 => NUM_QUERIES_EVM_UNIQUE80,
            SolanaSecurityTier::EvmJohnson128 => NUM_QUERIES_EVM_JOHNSON128,
            SolanaSecurityTier::EvmJohnson106 => NUM_QUERIES_EVM_JOHNSON106,
            _ => return None,
        };
        match Self::everyday80(word_vars) {
            Some(p) => Some(Self {
                security_tier: tier.tag(),
                log_inv_rate: LOG_INV_RATE_EVM,
                queries: if p.code_word_vars % 2 == 0 { even } else { tier.queries() },
                pow_bits: tier.pow_bits(),
                ..p
            }),
            None => None,
        }
    }

    /// Construct the settlement tiers' parameters (`SettleCommon128`, `SettleEveryday80`) for
    /// `word_vars in 8..=14`: the `Everyday80` shape at rate `2^-min(6, 20 - m)`
    /// ([`SolanaSecurityTier::log_inv_rate`]) with the tier's PoW bits and its query count at that
    /// size.
    pub const fn settle(tier: SolanaSecurityTier, word_vars: usize) -> Option<Self> {
        let counts = match tier {
            SolanaSecurityTier::SettleCommon128 => NUM_QUERIES_SETTLE_C128,
            SolanaSecurityTier::SettleEveryday80 => NUM_QUERIES_SETTLE_E80,
            _ => return None,
        };
        match Self::everyday80(word_vars) {
            Some(p) => Some(Self {
                security_tier: tier.tag(),
                log_inv_rate: tier.log_inv_rate(p.code_word_vars),
                queries: counts[p.code_word_vars - 11],
                pow_bits: tier.pow_bits(),
                ..p
            }),
            None => None,
        }
    }

    /// Construct canonical BaseFold parameters for `tier` and `word_vars in 8..=14`.
    #[inline]
    pub const fn for_tier(tier: SolanaSecurityTier, word_vars: usize) -> Option<Self> {
        match tier {
            SolanaSecurityTier::Everyday80 => Self::everyday80(word_vars),
            SolanaSecurityTier::Standard128 => Self::standard128(word_vars),
            SolanaSecurityTier::EvmUnique80
            | SolanaSecurityTier::EvmJohnson128
            | SolanaSecurityTier::EvmJohnson106 => Self::evm(tier, word_vars),
            SolanaSecurityTier::SettleCommon128 | SolanaSecurityTier::SettleEveryday80 => Self::settle(tier, word_vars),
        }
    }

    /// Construct canonical BaseFold parameters for a raw wire `tier` tag and `word_vars`.
    #[inline]
    pub const fn for_tier_tag(tier: u8, word_vars: usize) -> Option<Self> {
        match SolanaSecurityTier::from_tag(tier) {
            Some(t) => Self::for_tier(t, word_vars),
            None => None,
        }
    }

    #[inline]
    pub const fn tier(&self) -> SolanaSecurityTier {
        match SolanaSecurityTier::from_tag(self.security_tier) {
            Some(t) => t,
            None => panic!("BaseFoldParams carries an unknown security tier"),
        }
    }

    #[inline]
    pub const fn digest_bytes(&self) -> usize {
        self.tier().digest_bytes()
    }

    #[inline]
    pub const fn salt_bytes(&self) -> usize {
        self.tier().salt_bytes()
    }

    #[inline]
    pub const fn d0(&self) -> usize {
        self.code_word_vars + self.log_inv_rate
    }

    #[inline]
    pub const fn total_folds(&self) -> usize {
        self.code_word_vars - self.final_vars
    }

    #[inline]
    pub const fn d_final(&self) -> usize {
        self.final_vars + self.log_inv_rate
    }

    #[inline]
    pub const fn stage0_leaves(&self) -> usize {
        1usize << (self.d0() - self.fold_schedule[0])
    }

    /// Canonical 16-byte parameter descriptor bound into the Fiat–Shamir transcript. It carries
    /// the first six fold-schedule entries; a seventh tree exists only for `word_vars = 13`,
    /// always folds by `2`, and is covered by the `word_vars` and `num_trees` bytes.
    pub const fn descriptor(&self) -> [u8; 16] {
        [
            self.security_tier,
            self.word_vars as u8,
            self.code_word_vars as u8,
            self.pad_vars as u8,
            self.log_inv_rate as u8,
            self.final_vars as u8,
            self.num_trees as u8,
            self.fold_schedule[0] as u8,
            self.fold_schedule[1] as u8,
            self.fold_schedule[2] as u8,
            self.fold_schedule[3] as u8,
            self.fold_schedule[4] as u8,
            self.fold_schedule[5] as u8,
            (self.queries & 0xFF) as u8,
            ((self.queries >> 8) & 0xFF) as u8,
            self.pow_bits as u8,
        ]
    }
}

/// Hash one Stage-0 leaf `(fiber_m: [GF2_64; 2], fiber_omega: [Ext3; 2], salt: [u8; 16])`
/// in ONE contiguous `81`-byte `sol_keccak256` (`k = 1`) call.
#[inline]
pub fn hash_stage0_leaf<H: Keccak256Oracle>(
    h: &H,
    m0: GF2_64,
    m1: GF2_64,
    w0: Ext3,
    w1: Ext3,
    salt: &[u8; STAGE0_SALT_BYTES],
) -> Digest {
    let mut buf = [0u8; 1 + 16 + 48 + STAGE0_SALT_BYTES];
    buf[0] = DOMAIN_LEAF0;
    buf[1..9].copy_from_slice(&m0.to_bytes());
    buf[9..17].copy_from_slice(&m1.to_bytes());
    buf[17..41].copy_from_slice(&w0.to_bytes());
    buf[41..65].copy_from_slice(&w1.to_bytes());
    buf[65..81].copy_from_slice(salt);
    h.keccak256(&buf)
}

/// Hash one inner stage leaf (`fold = 2`, 4 `Ext3` elements = `96 B`) in ONE contiguous `97`-byte
/// `sol_keccak256` (`k = 1`) call.
#[inline]
pub fn hash_inner_leaf_4<H: Keccak256Oracle>(h: &H, vals: &[Ext3; 4]) -> Digest {
    let mut buf = [0u8; 1 + 4 * EXT3_BYTES];
    buf[0] = DOMAIN_LEAF_INNER;
    for i in 0..4 {
        buf[1 + i * EXT3_BYTES..1 + (i + 1) * EXT3_BYTES].copy_from_slice(&vals[i].to_bytes());
    }
    h.keccak256(&buf)
}

/// Hash one Merkle internal node in ONE contiguous `70`-byte `sol_keccak256` (`k = 1`) call.
#[inline]
pub fn hash_merkle_node<H: Keccak256Oracle>(
    h: &H,
    level: u8,
    parent_idx: u32,
    left: &Digest,
    right: &Digest,
) -> Digest {
    let mut buf = [0u8; 1 + 1 + 4 + 32 + 32];
    buf[0] = DOMAIN_NODE;
    buf[1] = level;
    buf[2..6].copy_from_slice(&parent_idx.to_le_bytes());
    buf[6..38].copy_from_slice(left);
    buf[38..70].copy_from_slice(right);
    h.keccak256(&buf)
}

// Keep the branch byte adjacent to the common preimage. This gives
// sol_keccak256 a single slice for each limb, preserving keccak384 framing.
#[inline(always)]
fn hash_prefixed_384<H: Keccak256Oracle>(h: &H, framed: &mut [u8]) -> Digest48 {
    framed[0] = 0;
    let lo = h.keccak256(framed);
    framed[0] = 1;
    let hi = h.keccak256(framed);
    let mut digest = [0; DIGEST48_BYTES];
    digest[..32].copy_from_slice(&lo);
    digest[32..].copy_from_slice(&hi[..16]);
    digest
}

/// Hash one `Standard128` Stage-0 leaf `(fiber_m: [GF2_64; 2], fiber_omega: [Ext5; 2], salt: [u8; 32])`
/// into a `48 B` (`384`-bit) domain-separated double-Keccak-256 digest (`129 B` input).
#[inline]
pub fn hash_stage0_leaf_s128<H: Keccak256Oracle>(
    h: &H,
    m0: GF2_64,
    m1: GF2_64,
    w0: Ext5,
    w1: Ext5,
    salt: &[u8; STAGE0_SALT_BYTES_S128],
) -> Digest48 {
    let mut framed = [0u8; 2 + 16 + 2 * EXT5_BYTES + STAGE0_SALT_BYTES_S128];
    let buf = &mut framed[1..];
    buf[0] = DOMAIN_LEAF0;
    buf[1..9].copy_from_slice(&m0.to_bytes());
    buf[9..17].copy_from_slice(&m1.to_bytes());
    buf[17..57].copy_from_slice(&w0.to_bytes());
    buf[57..97].copy_from_slice(&w1.to_bytes());
    buf[97..129].copy_from_slice(salt);
    hash_prefixed_384(h, &mut framed)
}

/// Hash one `Standard128` inner stage leaf (`fold = 2`, 4 `Ext5` elements = `160 B`) into `48 B`.
#[inline]
pub fn hash_inner_leaf_4_s128<H: Keccak256Oracle>(h: &H, vals: &[Ext5; 4]) -> Digest48 {
    let mut framed = [0u8; 2 + 4 * EXT5_BYTES];
    let buf = &mut framed[1..];
    buf[0] = DOMAIN_LEAF_INNER;
    for i in 0..4 {
        buf[1 + i * EXT5_BYTES..1 + (i + 1) * EXT5_BYTES].copy_from_slice(&vals[i].to_bytes());
    }
    hash_prefixed_384(h, &mut framed)
}

/// Hash one `Standard128` Merkle internal node (`48 B` left, `48 B` right -> `48 B`).
#[inline]
pub fn hash_merkle_node_s128<H: Keccak256Oracle>(
    h: &H,
    level: u8,
    parent_idx: u32,
    left: &Digest48,
    right: &Digest48,
) -> Digest48 {
    let mut framed = [0u8; 2 + 1 + 4 + DIGEST48_BYTES + DIGEST48_BYTES];
    let buf = &mut framed[1..];
    buf[0] = DOMAIN_NODE;
    buf[1] = level;
    buf[2..6].copy_from_slice(&parent_idx.to_le_bytes());
    buf[6..54].copy_from_slice(left);
    buf[54..102].copy_from_slice(right);
    hash_prefixed_384(h, &mut framed)
}

/// Generic `eval_phi(alpha, x) = sum_{i=0}^{63} alpha^i * x^{2^i}` over [`SlabExt`].
pub fn eval_phi_f<F: SlabExt>(alpha: F, mut x: F) -> F {
    let pre_alpha = alpha.pre_mul();
    let mut acc = F::ZERO;
    let mut ap = F::ONE;
    for _ in 0..64 {
        acc ^= ap * x;
        ap = F::pre_mul_apply(&pre_alpha, ap);
        x = x.square();
    }
    acc
}

/// Zero-alloc in-place Octopus-deduplicated Merkle opening verifier.
pub fn verify_octopus_merkle<H: Keccak256Oracle>(
    h: &H,
    expected_root: &Digest,
    height: usize,
    mut count: usize,
    indices: &mut [u16],
    hashes: &mut [Digest],
    siblings: &[u8],
    sib_cursor: &mut usize,
) -> bool {
    if count == 0 {
        return false;
    }
    for lvl in 0..height {
        let mut out_len = 0usize;
        let mut i = 0usize;
        while i < count {
            let idx = indices[i] as usize;
            let parent = idx >> 1;
            if (idx & 1) == 0 && i + 1 < count && (indices[i + 1] as usize) == idx + 1 {
                let h_node = hash_merkle_node(h, lvl as u8, parent as u32, &hashes[i], &hashes[i + 1]);
                indices[out_len] = parent as u16;
                hashes[out_len] = h_node;
                out_len += 1;
                i += 2;
            } else {
                let Some(sib_slice) = siblings.get(*sib_cursor..*sib_cursor + 32) else {
                    return false;
                };
                *sib_cursor += 32;
                let sib: &[u8; 32] = sib_slice.try_into().unwrap();
                let h_node = if (idx & 1) == 0 {
                    hash_merkle_node(h, lvl as u8, parent as u32, &hashes[i], sib)
                } else {
                    hash_merkle_node(h, lvl as u8, parent as u32, sib, &hashes[i])
                };
                indices[out_len] = parent as u16;
                hashes[out_len] = h_node;
                out_len += 1;
                i += 1;
            }
        }
        count = out_len;
    }
    count == 1 && indices[0] == 0 && hashes[0] == *expected_root
}

/// The affine fold `[CWYZ26]` of one pair: the step's codeword holds `lo, hi` at the points
/// `x = tw, x + 1`; the fold `A + (alpha + beta Y) B` (`B = lo + hi`, `A = lo + x B`) lands on the
/// next step's point with coordinate `y`: `lo + (tw + alpha + beta y)(lo + hi)`, one product with
/// the pair's coefficient [`affine_coeff`] (`y` a coset coordinate, `< 2^32`).
#[inline(always)]
pub fn affine_fold_pair<F: SlabExt>(alpha: F, beta: F, lo: F, hi: F, tw: GF2_64, y: GF2_64) -> F {
    F::fold_pair_direct(lo, hi, tw, affine_coeff(alpha, beta, y))
}

/// `alpha + beta y`, the affine fold's coefficient at the next step's coordinate `y` (`< 2^32`); the
/// pair at `y + 1` has this plus `beta`.
#[inline(always)]
pub fn affine_coeff<F: SlabExt>(alpha: F, beta: F, y: GF2_64) -> F {
    alpha ^ beta.mul_twiddle(y.0 as u32)
}

/// The committed word and the mask at one stage-0 pair, joined by the affine combiner: `m` and
/// `w` hold their symbols at the points `tw, tw + 1` of the step-0 domain, and the pair becomes
/// `m + (gamma + delta Y) w` at those points (`Y = tw`, then `tw + 1`).
#[inline(always)]
pub fn mask_join<F: SlabExt>(gamma: F, delta: F, m: [GF2_64; 2], w: [F; 2], tw: GF2_64) -> [F; 2] {
    let g0 = gamma ^ delta.mul_twiddle(tw.0 as u32);
    let g1 = g0 ^ delta;
    [F::from_gf64(m[0]) ^ (g0 * w[0]), F::from_gf64(m[1]) ^ (g1 * w[1])]
}

/// Coefficient `x` of `low(Y p)` for the `2^m` novel-basis coefficients `p` of a polynomial on a
/// step's domain, `Y` that step's coordinate and `scales = A_0..A_m`
/// ([`crate::field::CosetDomain::times_y_scales`]): for `x = 2^r y`, `y` odd, `A_r (p[x - 1] + p[x + 2^r - 1])`,
/// and `0` at `x = 0`. (From `Y X_c = sum_(i < t) A_i X_(c with its low i bits cleared) +
/// A_t X_(c + 1)`, `t` the trailing ones of `c`.) The coefficient past the end is `A_m p[2^m - 1]`.
#[inline(always)]
pub fn times_y<F: SlabExt>(p: &[F], x: usize, scales: &[GF2_64]) -> F {
    if x == 0 {
        return F::ZERO;
    }
    let r = x.trailing_zeros() as usize;
    let s = p[x - 1] ^ p[x + (1 << r) - 1];
    if r == 0 { s } else { s.mul_gf64(scales[r]) }
}

/// [`times_y`] of the odd half `p_o[x] = p[2x + 1]` of `p`, read in place.
#[inline(always)]
pub fn times_y_odd<F: SlabExt>(p: &[F], x: usize, scales: &[GF2_64]) -> F {
    if x == 0 {
        return F::ZERO;
    }
    let r = x.trailing_zeros() as usize;
    let s = p[2 * x - 1] ^ p[2 * (x + (1 << r) - 1) + 1];
    if r == 0 { s } else { s.mul_gf64(scales[r]) }
}

/// Exact 6-step Wiedemann tower basis inner product `sum_{u=0}^{63} beta_u * s[u]`,
/// where `beta_u = GF2_64(1 << u) = prod_{k=0}^5 X_k^{(u >> k) & 1}`.
/// Uses ZERO table loads (pure bit-level `mul_x0..mul_x5`) and only `768 B` temp buffer!
#[inline(never)]
pub fn tower_basis_dot_64(s: &[Ext3; 64]) -> Ext3 {
    let mut t = [Ext3::ZERO; 32];
    for k in 0..32 {
        t[k] = s[2 * k] ^ s[2 * k + 1].mul_x0();
    }
    for k in 0..16 {
        t[k] = t[2 * k] ^ t[2 * k + 1].mul_x1();
    }
    for k in 0..8 {
        t[k] = t[2 * k] ^ t[2 * k + 1].mul_x2();
    }
    for k in 0..4 {
        t[k] = t[2 * k] ^ t[2 * k + 1].mul_x3();
    }
    for k in 0..2 {
        t[k] = t[2 * k] ^ t[2 * k + 1].mul_x4();
    }
    t[0] ^ t[1].mul_x5()
}

/// Galois–Vandermonde Ring-Switching map `phi(x) = sum_{i=0}^{63} alpha^i * x^{2^i}` over the
/// Wiedemann tower basis `beta_u = GF2_64(1 << u)`.
///
/// Computes `LHS = sum_{u=0}^{63} beta_u * phi(s[u])` in-place on `s_work`.
pub fn ring_switch_lhs_in_place(s_work: &mut [Ext3; 64], alpha: Ext3) -> Ext3 {
    let pre_alpha = PreMulExt3::new(alpha);
    let mut acc = Ext3::ZERO;
    let mut alpha_pow = Ext3::ONE;
    for _i in 0..64 {
        let inner = tower_basis_dot_64(s_work);
        acc ^= alpha_pow * inner;
        alpha_pow = pre_alpha.mul(alpha_pow);
        for slot in s_work.iter_mut() {
            *slot = slot.square();
        }
    }
    acc
}

/// Evaluate `W_rs(r_fold, u)` for all `u in 0..(1 << final_vars)` at the end of BaseFold sumcheck,
/// where `M` occupies the lower half `y_{m-1} == 0` of `P_M[0..2^m]` and `z_hi` has length `m - 1`.
#[inline(never)]
pub fn ring_switch_w_final(
    alpha: Ext3,
    r_fold: &[Ext3],
    z_hi: &[Ext3],
    final_vars: usize,
    w_final: &mut [Ext3],
) {
    let tf = r_fold.len();
    let tail_vars = final_vars - 1;
    let active_u = 1usize << tail_vars;
    debug_assert_eq!(z_hi.len(), tf + tail_vars);
    debug_assert!(w_final.len() >= (1usize << final_vars));
    for slot in &mut w_final[..(1usize << final_vars)] {
        *slot = Ext3::ZERO;
    }

    let mut one_plus_r = [Ext3::ZERO; 16];
    for t in 0..tf {
        one_plus_r[t] = Ext3::ONE ^ r_fold[t];
    }
    let mut z_cur = [Ext3::ZERO; 16];
    let z_len = z_hi.len();
    z_cur[..z_len].copy_from_slice(z_hi);

    let pre_alpha = PreMulExt3::new(alpha);
    let mut alpha_pow = Ext3::ONE;
    for _i in 0..64 {
        let mut prod = alpha_pow;
        for t in 0..tf {
            prod *= one_plus_r[t] ^ z_cur[t];
        }
        for u in 0..active_u {
            w_final[u] ^= prod * eq_at_index(&z_cur[tf..z_len], u);
        }
        alpha_pow = pre_alpha.mul(alpha_pow);
        for t in 0..z_len {
            z_cur[t] = z_cur[t].square();
        }
    }
}

/// Evaluate `phi(x) = sum_{i=0}^{63} alpha^i * x^{2^i}` for a single `Ext3` element (used by host prover).
pub fn eval_phi(alpha: Ext3, mut x: Ext3) -> Ext3 {
    let pre_alpha = PreMulExt3::new(alpha);
    let mut acc = Ext3::ZERO;
    let mut ap = Ext3::ONE;
    for _ in 0..64 {
        acc ^= ap * x;
        ap = pre_alpha.mul(ap);
        x = x.square();
    }
    acc
}

#[cfg(test)]
mod tests {
    extern crate std;
    use std::{vec, vec::Vec};

    use super::*;
    use crate::field::{CosetDomain, coset_additive_fft_small, fill_eq_table, xor_transform_ext3};

    /// Two affine folds of a codeword, pair by pair as the verifier folds opened fibers, are the
    /// code of `p_e + alpha p_o + beta low(Y p_o)` plus the high coefficient times the coordinate of
    /// step `m`, as the prover sends them: the identity the final check relies on.
    #[test]
    fn affine_folds_of_a_codeword_are_the_code_of_the_folded_polynomial() {
        let mut st = 0x0AFF_1E5E_ED00_0001u64;
        let mut next = || {
            st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            st
        };
        let mut ext = || Ext3([next(), next(), next()]);
        let (m, rate) = (5usize, 3usize);
        let d = m + rate;
        let dom = CosetDomain::disjoint(d, m + 1);
        let encode = |c: &[Ext3], step: usize| {
            let n = 1usize << (d - step);
            let (mut out, mut tmp) = (vec![Ext3::ZERO; n], vec![Ext3::ZERO; n]);
            coset_additive_fft_small(c, d - step, &dom, step, &mut out, &mut tmp);
            out
        };
        // The mask join: `m + (gamma + delta Y) w` pair by pair is the code of
        // `m + gamma w + delta low(Y w)` plus `delta A_m w[2^m - 1]` times the step-`m` coordinate.
        let m_coeffs: Vec<Ext3> = (0..1usize << m).map(|_| Ext3::from_gf64(GF2_64(ext().0[0]))).collect();
        let w_coeffs: Vec<Ext3> = (0..1usize << m).map(|_| ext()).collect();
        let (code_m, code_w) = (encode(&m_coeffs, 0), encode(&w_coeffs, 0));
        let (gamma, delta) = (ext(), ext());
        let mut code: Vec<Ext3> = (0..code_m.len() / 2)
            .flat_map(|j| {
                let m_pair = [GF2_64(code_m[2 * j].0[0]), GF2_64(code_m[2 * j + 1].0[0])];
                mask_join(gamma, delta, m_pair, [code_w[2 * j], code_w[2 * j + 1]], dom.twiddle(0, j))
            })
            .collect();
        let scales = dom.times_y_scales(0, m);
        let mut high = delta * w_coeffs[w_coeffs.len() - 1].mul_gf64(scales[m]);
        let mut coeffs: Vec<Ext3> = (0..1usize << m)
            .map(|x| m_coeffs[x] ^ (gamma * w_coeffs[x]) ^ (delta * times_y(&w_coeffs, x, &scales[..=m])))
            .collect();
        let want = encode(&coeffs, 0);
        for (j, (&got, &low)) in code.iter().zip(&want).enumerate() {
            assert_eq!(got, low ^ high.mul_gf64(dom.point(m, j >> m)), "mask join, point {j}");
        }
        for step in 0..2 {
            let (alpha, beta) = (ext(), ext());
                        code = (0..code.len() / 2)
                .map(|j| {
                    affine_fold_pair::<Ext3>(alpha, beta, code[2 * j], code[2 * j + 1], dom.twiddle(step, j), dom.point(step + 1, j))
                })
                .collect();
            let after = m - step - 1;
            let scales = dom.times_y_scales(step + 1, after);
            high ^= beta * coeffs[coeffs.len() - 1].mul_gf64(scales[after]);
            coeffs = (0..coeffs.len() / 2)
                .map(|x| coeffs[2 * x] ^ (alpha * coeffs[2 * x + 1]) ^ (beta * times_y_odd(&coeffs, x, &scales[..=after])))
                .collect();
            let want = encode(&coeffs, step + 1);
            for (j, (&got, &low)) in code.iter().zip(&want).enumerate() {
                assert_eq!(got, low ^ high.mul_gf64(dom.point(m, j >> after)), "step {step}, point {j}");
            }
        }
    }

    /// The settlement tiers keep every `Everyday80` shape but the rate, which is `1/64` while the
    /// domain fits `MAX_COSET_D` and the largest that fits after; their queries are fewer than their
    /// rate-`1/16` twins' at every size, and receipts of one target and other parameters refuse them.
    #[test]
    fn settlement_tiers_lower_the_rate_and_the_queries() {
        use SolanaSecurityTier::*;
        for wv in 8..=14 {
            let e = BaseFoldParams::everyday80(wv).unwrap();
            for (tier, twin) in [(SettleCommon128, EvmJohnson128), (SettleEveryday80, Everyday80)] {
                let p = BaseFoldParams::for_tier(tier, wv).unwrap();
                let t = BaseFoldParams::for_tier(twin, wv).unwrap();
                assert_eq!(p.tier(), tier);
                assert_eq!(
                    (p.code_word_vars, p.pad_vars, p.final_vars, p.num_trees, p.fold_schedule),
                    (e.code_word_vars, e.pad_vars, e.final_vars, e.num_trees, e.fold_schedule),
                );
                assert_eq!(p.log_inv_rate, LOG_INV_RATE_SETTLE.min(crate::field::MAX_COSET_D - p.code_word_vars));
                assert!(p.d0() <= crate::field::MAX_COSET_D);
                assert!(p.log_inv_rate >= t.log_inv_rate && p.queries < t.queries, "{tier:?} {wv}");
                assert!(2 * p.queries < (1usize << p.pad_vars));
                assert!(p.queries <= tier.queries() && tier.queries() <= MAX_QUERIES);
                assert_ne!(p.descriptor(), t.descriptor());
            }
        }
        for t in [SettleCommon128, SettleEveryday80] {
            assert_eq!(SolanaSecurityTier::from_tag(t.tag()), Some(t));
            assert!(SolanaSecurityTier::is_ext3_tag(t.tag()));
            assert!(t.satisfies(t) && !t.satisfies(Everyday80) && !t.satisfies(Standard128));
        }
        assert!(SettleCommon128.satisfies(EvmJohnson106) && !SettleCommon128.satisfies(EvmJohnson128));
        assert!(!EvmJohnson128.satisfies(SettleCommon128) && !Everyday80.satisfies(SettleEveryday80));
        assert!(!SolanaSecurityTier::is_ext3_tag(TIER_STANDARD128) && !SolanaSecurityTier::is_ext3_tag(0));
    }

    #[test]
    fn evm_tiers_keep_the_everyday80_shapes_and_the_tier_order() {
        use SolanaSecurityTier::*;
        for wv in 8..=14 {
            let e = BaseFoldParams::everyday80(wv).unwrap();
            for tier in [EvmUnique80, EvmJohnson128, EvmJohnson106] {
                let p = BaseFoldParams::for_tier(tier, wv).unwrap();
                assert_eq!(p.tier(), tier);
                assert_eq!(
                    (p.code_word_vars, p.pad_vars, p.final_vars, p.num_trees, p.fold_schedule, p.log_inv_rate),
                    (e.code_word_vars, e.pad_vars, e.final_vars, e.num_trees, e.fold_schedule, e.log_inv_rate),
                );
                assert!(2 * p.queries < (1usize << p.pad_vars));
                assert!(p.queries <= tier.queries() && tier.queries() <= MAX_QUERIES);
                assert_ne!(p.descriptor(), e.descriptor());
            }
        }
        for t in [Everyday80, Standard128, EvmUnique80, EvmJohnson128, EvmJohnson106] {
            assert_eq!(SolanaSecurityTier::from_tag(t.tag()), Some(t));
            assert!(t.satisfies(t));
        }
        for t in [EvmUnique80, EvmJohnson128, EvmJohnson106] {
            assert!(!t.satisfies(Everyday80) && !t.satisfies(Standard128));
            assert!(!Everyday80.satisfies(t) && !Standard128.satisfies(t));
            assert_eq!((t.digest_bytes(), t.salt_bytes(), t.ext_bytes()), (32, 16, 24));
        }
        assert!(!EvmUnique80.satisfies(EvmJohnson128) && !EvmJohnson128.satisfies(EvmUnique80));
        assert!(EvmJohnson128.satisfies(EvmJohnson106) && !EvmJohnson106.satisfies(EvmJohnson128));
        assert!(!EvmJohnson106.satisfies(EvmUnique80) && !EvmUnique80.satisfies(EvmJohnson106));
        assert_eq!(SolanaSecurityTier::from_tag(TIER_SETTLE_EVERYDAY80 + 1), None);
    }

    #[test]
    fn tower_basis_dot_and_ring_switching_match_dense_sum() {
        let mut st = 0x1234_5678_9ABC_DEF0u64;
        let mut next = || {
            st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            st
        };
        let mut words = [0u64; 32];
        for w in &mut words {
            *w = next();
        }
        let mut ext = || Ext3([next(), next(), next()]);

        // Direct check: 6-step tower_basis_dot_64 == dense sum_u s[u] * GF2_64(1 << u).
        let s_rand: [Ext3; 64] = core::array::from_fn(|_| ext());
        let fast_dot = tower_basis_dot_64(&s_rand);
        let mut dense_dot = Ext3::ZERO;
        for u in 0..64 {
            dense_dot ^= s_rand[u].mul_gf64(GF2_64(1u64 << u));
        }
        assert_eq!(fast_dot, dense_dot, "6-step tower basis fold must match dense basis sum");

        // Small table: m = 5 (`m_vars = 4`, 16 packed u64 words in lower half, 16 pads in upper half).
        let final_vars = 2usize;
        let z_hi: [Ext3; 4] = core::array::from_fn(|_| ext());
        let r_fold: [Ext3; 3] = core::array::from_fn(|_| ext());
        let alpha = ext();

        let mut eq_z = [Ext3::ZERO; 16];
        fill_eq_table(&z_hi, &mut eq_z);
        let mut s = [Ext3::ZERO; 64];
        for y in 0..16 {
            let w = words[y];
            for u in 0..64 {
                if ((w >> u) & 1) == 1 {
                    s[u] ^= eq_z[y];
                }
            }
        }
        let mut s_work = s;
        let lhs = ring_switch_lhs_in_place(&mut s_work, alpha);

        // Dense RHS = sum_{y=0..16} P_M[y] * phi(eq(z_hi, y)).
        let mut w_dense = [Ext3::ZERO; 32];
        let mut rhs = Ext3::ZERO;
        for y in 0..16 {
            w_dense[y] = eval_phi(alpha, eq_z[y]);
            rhs ^= w_dense[y].mul_gf64(GF2_64(words[y]));
        }
        assert_eq!(lhs, rhs, "Ring-switching LHS == <P_M, W_rs>");

        // Check `ring_switch_w_final` equals dense folding of `w_dense` by `r_fold`.
        let mut cur_w = w_dense;
        let mut len = 32usize;
        for &r in &r_fold {
            for i in 0..(len / 2) {
                cur_w[i] = cur_w[2 * i] ^ (r * (cur_w[2 * i] ^ cur_w[2 * i + 1]));
            }
            len /= 2;
        }
        let mut w_final = [Ext3::ZERO; 4];
        ring_switch_w_final(alpha, &r_fold, &z_hi, final_vars, &mut w_final);
        assert_eq!(&w_final[..], &cur_w[..4], "ring_switch_w_final must match dense fold");

        // Check BaseFoldParams::everyday80 for all word_vars 8..=14.
        for wv in 8..=14 {
            let p = BaseFoldParams::everyday80(wv).unwrap();
            let sum_f: usize = p.fold_schedule[..p.num_trees].iter().sum();
            assert_eq!(sum_f, p.total_folds());
            assert_eq!(p.code_word_vars, (wv + 2).max(11));
            // The HVZK mask block (both masks' coefficients) sits at the bottom of the upper half,
            // below the pads, and every fold but the last binds one of its low variables or its
            // half-select bit.
            let mask_end = crate::slab::zk_mask_offset(p.code_word_vars) + crate::slab::zk_mask_block_slots::<Ext3>();
            assert!(p.total_folds() > 6 + <Ext3 as SlabExt>::MASK_LIMB_VARS);
            assert!(1usize << (wv + 1) <= crate::slab::zk_mask_offset(p.code_word_vars));
            assert!(mask_end <= (1usize << p.code_word_vars) - (1usize << p.pad_vars));
            assert!(p.fold_schedule[1..p.num_trees].iter().all(|&f| f == 2));
            assert!(p.total_folds() <= crate::slab::MAX_TOTAL_FOLDS);
            assert!(p.d0() <= crate::field::MAX_COSET_D);
            // Two symbols a leaf: half the domain, at most `2^19` leaves at rate `1/16`.
            assert_eq!(p.stage0_leaves(), 1usize << (p.d0() - 1));
            assert!(p.stage0_leaves() <= 1usize << (crate::field::MAX_COSET_D - 1));
            // Two symbols a query: the Stage-0 openings stay below the 512 uniform pads.
            assert!(2 * p.queries < (1usize << p.pad_vars));
        }
        assert!(BaseFoldParams::everyday80(15).is_none());

        // Check xor_transform involution.
        let mut p = w_final;
        xor_transform_ext3(&mut p);
        xor_transform_ext3(&mut p);
        assert_eq!(p, w_final);
    }

    #[test]
    fn standard128_shapes_fit_their_layout_and_pads() {
        for wv in 9..=14 {
            let p = BaseFoldParams::standard128(wv).unwrap();
            assert_eq!(p.security_tier, TIER_STANDARD128);
            assert!(p.queries <= SolanaSecurityTier::Standard128.queries());
            assert!(SolanaSecurityTier::Standard128.queries() <= MAX_QUERIES_S128);
            assert_eq!(p.digest_bytes(), DIGEST48_BYTES);
            assert_eq!(p.salt_bytes(), STAGE0_SALT_BYTES_S128);
            let sum_f: usize = p.fold_schedule[..p.num_trees].iter().sum();
            assert_eq!(sum_f, p.total_folds());
            assert!(p.total_folds() >= 9, "all 9 low variables of a half of the mask block must fold");
            assert!(p.total_folds() <= crate::slab::MAX_TOTAL_FOLDS);
            assert!(p.d0() <= crate::field::MAX_COSET_D);
            assert!(2 * p.queries < (1usize << p.pad_vars));
            // The mask block's two halves (1,024 slots) fit below the 1,024 upper-subcube pads.
            let mask_off = crate::slab::zk_mask_offset(p.code_word_vars);
            assert!(1usize << (wv + 1) <= mask_off);
            assert!(mask_off + crate::slab::zk_mask_block_slots::<Ext5>() <= (1usize << p.code_word_vars) - (1usize << p.pad_vars));
        }
        assert!(BaseFoldParams::standard128(8).is_none());
        assert!(BaseFoldParams::standard128(15).is_none());
        assert!(SolanaSecurityTier::Standard128.satisfies(SolanaSecurityTier::Everyday80));
        assert!(SolanaSecurityTier::Standard128.satisfies(SolanaSecurityTier::Standard128));
        assert!(SolanaSecurityTier::Everyday80.satisfies(SolanaSecurityTier::Everyday80));
        assert!(!SolanaSecurityTier::Everyday80.satisfies(SolanaSecurityTier::Standard128));
    }
}
