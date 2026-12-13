//! `SolanaKeccakBaseFold`: Disjoint-Coset Interleaved Zero-Knowledge BaseFold over
//! the Wiedemann binary tower `(GF(2^64), Ext3 = GF(2^192))` with `32 B` `sol_keccak256`
//! Octopus-deduplicated Merkle trees and `[HKKTW26]` pre-query proof-of-work grinding.
//!
//! # Security Regime (`Everyday80`, `word_vars in 8..=13`, `m in 11..=15`, `d0 in 14..=18`)
//! * Analyzed strictly at the Unique Decoding Radius `delta = (1 - rho) / 2` (`rho = 1/8`,
//!   `delta = 7/16`, `per_query = -log2(9/16) = 0.830075` bits/query), where `[BCIKS20]` Thm 1.4
//!   holds unconditionally on additive domains over proper subfields (`GF(2^64) ⊂ GF(2^192)`).
//! * `32 B` (`256`-bit) `sol_keccak256` Merkle commitments (`123.36` bits QROM at `t = 2^40`,
//!   `126.0` bits classical at `t = 2^64`).
//! * `pow_bits = 16` (`8.0` bits Grover-halved QROM, `16.0` bits classical), `q = 195` queries.
//!   Rebalancing from `(q = 190, pow_bits = 24)` to `(q = 195, pow_bits = 16)` cuts single-thread
//!   browser `wasm32` PoW grinding `256x` (`16.78M -> 65.5K` hashes = `< 4 ms`) while strictly
//!   *raising* `[CDHZ25]` QROM soundness (`+0.15` bits)! The exact `[BCIKS20]` unique-decoding MCA
//!   term is `192 - d0`; it, not query count alone, caps classical ROM security at the largest
//!   dimensions. `[CDHZ25]` is evaluated at `t = 2^40` quantum queries and `t = 2^64` classical
//!   queries (no extrapolation):
//!   * `m = 11`: `qrom = 81.514503`, `classical = 112.930557`, `rbr_classical = 176.930725`
//!   * `m = 12`: `qrom = 81.509400`, `classical = 112.368373`, `rbr_classical = 176.368487`
//!   * `m = 13`: `qrom = 81.499246`, `classical = 111.649892`, `rbr_classical = 175.649962`
//!   * `m = 14`: `qrom = 81.479152`, `classical = 110.814352`, `rbr_classical = 174.814391`
//!   * `m = 15`: `qrom = 81.439783`, `classical = 109.904192`, `rbr_classical = 173.904212`
//!   * `m = 16`: `qrom = 81.364129`, `classical = 108.951301`, `rbr_classical = 172.951311`
//!   Everyday80 is `>= 81.36` QROM bits at `2^40` and `>= 108.95` classical ROM bits at
//!   `2^64`. The separate host QROM-128 profile uses `Ext5 = GF(2^320)` at `t = 2^64`.

use crate::field::{
    CosetDomain, EXT3_BYTES, EXT5_BYTES, Ext3, Ext5, GF2_64, PreMulExt3, SlabExt, eq_at_index,
};
use crate::keccak::{DIGEST32_BYTES, DIGEST48_BYTES, Digest, Digest48, Keccak256Oracle};

/// Security tier ID stored in receipts, `StageBuffer` headers, and MMR leaves.
pub const TIER_EVERYDAY80: u8 = 1;
/// `Standard128` security tier ID (`Ext5 = GF(2^320)`, `48 B` double-Keccak digests, `307`
/// queries, `20` PoW bits -> `>= 128.48` `[CDHZ25]` QROM bits at `t = 2^64`, `>= 210.83` classical
/// ROM bits at `t = 2^64`).
pub const TIER_STANDARD128: u8 = 2;

/// Explicit security tier for on-chain `SolanaKeccakSlab` proofs, receipts, and MMR leaves.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum SolanaSecurityTier {
    /// `Ext3 = GF(2^192)`, `32 B` Keccak-256 Merkle digests, `16 B` salts, `195` queries, `16`
    /// PoW bits: `>= 81.36` `[CDHZ25]` QROM bits at `t = 2^40`, `>= 108.95` classical ROM at `2^64`.
    Everyday80 = TIER_EVERYDAY80,
    /// `Ext5 = GF(2^320)`, `48 B` (`384`-bit) domain-separated double-Keccak-256 Merkle digests,
    /// `32 B` salts, `307` queries, `20` PoW bits: `>= 128.48` `[CDHZ25]` QROM bits at `t = 2^64`,
    /// `>= 210.83` classical ROM bits at `t = 2^64`.
    Standard128 = TIER_STANDARD128,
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
            _ => None,
        }
    }

    /// Returns `true` iff `self` meets or exceeds `min_required` (refuses `Everyday80 -> Standard128`
    /// downgrade while allowing `Standard128` proofs where `Everyday80` is sufficient).
    #[inline]
    pub const fn satisfies(self, min_required: Self) -> bool {
        self.tag() >= min_required.tag()
    }

    #[inline]
    pub const fn digest_bytes(self) -> usize {
        match self {
            Self::Everyday80 => DIGEST32_BYTES,
            Self::Standard128 => DIGEST48_BYTES,
        }
    }

    #[inline]
    pub const fn salt_bytes(self) -> usize {
        match self {
            Self::Everyday80 => STAGE0_SALT_BYTES,
            Self::Standard128 => STAGE0_SALT_BYTES_S128,
        }
    }

    #[inline]
    pub const fn ext_bytes(self) -> usize {
        match self {
            Self::Everyday80 => EXT3_BYTES,
            Self::Standard128 => EXT5_BYTES,
        }
    }

    #[inline]
    pub const fn queries(self) -> usize {
        match self {
            Self::Everyday80 => NUM_QUERIES,
            Self::Standard128 => NUM_QUERIES_S128,
        }
    }

    #[inline]
    pub const fn pow_bits(self) -> u32 {
        match self {
            Self::Everyday80 => POW_BITS,
            Self::Standard128 => POW_BITS_S128,
        }
    }
}

/// Canonical `Everyday80` BaseFold constants (enforced identically on host and on-chain).
pub const LOG_INV_RATE: usize = 3; // rho = 1/8
pub const POW_BITS: u32 = 16;
pub const NUM_QUERIES: usize = 195;
pub const MAX_QUERIES: usize = 196;
pub const STAGE0_SALT_BYTES: usize = 16;

/// Canonical `Standard128` BaseFold constants (`Ext5 = GF(2^320)`, `48 B` digests, `32 B` salts).
pub const POW_BITS_S128: u32 = 20;
pub const NUM_QUERIES_S128: usize = 307;
pub const MAX_QUERIES_S128: usize = 312;
pub const STAGE0_SALT_BYTES_S128: usize = 32;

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
                code_word_vars: 11, // 512 M words + 192 mask slots + 512 pads <= 2,048
                pad_vars: 9,
                log_inv_rate: LOG_INV_RATE,
                final_vars: 2, // 4 final coeffs, d_final = 5 (32 pts)
                num_trees: 5,
                fold_schedule: [1, 2, 2, 2, 2, 0, 0], // sum = 9 = 11 - 2
                queries: NUM_QUERIES,
                pow_bits: POW_BITS,
            }),
            9 => Some(Self {
                security_tier: TIER_EVERYDAY80,
                word_vars: 9,
                code_word_vars: 11, // 1,024 M words + 512 pads <= 2,048
                pad_vars: 9,
                log_inv_rate: LOG_INV_RATE,
                final_vars: 2, // 4 final coeffs, d_final = 5 (32 pts)
                num_trees: 5,
                fold_schedule: [1, 2, 2, 2, 2, 0, 0], // sum = 9 = 11 - 2
                queries: NUM_QUERIES,
                pow_bits: POW_BITS,
            }),
            10 => Some(Self {
                security_tier: TIER_EVERYDAY80,
                word_vars: 10,
                code_word_vars: 12, // 2,048 M words + 512 pads <= 4,096
                pad_vars: 9,
                log_inv_rate: LOG_INV_RATE,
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
                log_inv_rate: LOG_INV_RATE,
                final_vars: 2, // 4 final coeffs, d_final = 5 (32 pts)
                num_trees: 6,
                fold_schedule: [1, 2, 2, 2, 2, 2, 0], // sum = 11 = 13 - 2
                queries: NUM_QUERIES,
                pow_bits: POW_BITS,
            }),
            12 => Some(Self {
                security_tier: TIER_EVERYDAY80,
                word_vars: 12,
                code_word_vars: 14, // 8,192 M words + 512 pads <= 16,384
                pad_vars: 9,
                log_inv_rate: LOG_INV_RATE,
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
                log_inv_rate: LOG_INV_RATE,
                final_vars: 2, // 4 final coeffs, d_final = 5 (32 pts)
                num_trees: 7,
                fold_schedule: [1, 2, 2, 2, 2, 2, 2], // sum = 13 = 15 - 2
                queries: NUM_QUERIES,
                pow_bits: POW_BITS,
            }),
            14 => Some(Self {
                security_tier: TIER_EVERYDAY80,
                word_vars: 14,
                code_word_vars: 16, // 32,768 M words + 192 mask + 512 pads <= 65,536
                pad_vars: 9,
                log_inv_rate: LOG_INV_RATE,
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
    /// (`Ext5 = GF(2^320)`, `48 B` double-Keccak-256 Merkle digests, `32 B` salts, `307` queries,
    /// `20` PoW bits, `1,024` upper-subcube pads). `word_vars <= 8` is refused because `2^8 = 256`
    /// blind bits cannot information-theoretically mask a `320`-bit `Ext5` ring-switch `s[u]`.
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
                queries: NUM_QUERIES_S128,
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
                queries: NUM_QUERIES_S128,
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

    /// Construct canonical BaseFold parameters for `tier` and `word_vars in 8..=14`.
    #[inline]
    pub const fn for_tier(tier: SolanaSecurityTier, word_vars: usize) -> Option<Self> {
        match tier {
            SolanaSecurityTier::Everyday80 => Self::everyday80(word_vars),
            SolanaSecurityTier::Standard128 => Self::standard128(word_vars),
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
        match self.security_tier {
            TIER_STANDARD128 => SolanaSecurityTier::Standard128,
            _ => SolanaSecurityTier::Everyday80,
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
    let mut buf = [0u8; 1 + 16 + 2 * EXT5_BYTES + STAGE0_SALT_BYTES_S128];
    buf[0] = DOMAIN_LEAF0;
    buf[1..9].copy_from_slice(&m0.to_bytes());
    buf[9..17].copy_from_slice(&m1.to_bytes());
    buf[17..57].copy_from_slice(&w0.to_bytes());
    buf[57..97].copy_from_slice(&w1.to_bytes());
    buf[97..129].copy_from_slice(salt);
    h.keccak384(&buf)
}

/// Hash one `Standard128` inner stage leaf (`fold = 2`, 4 `Ext5` elements = `160 B`) into `48 B`.
#[inline]
pub fn hash_inner_leaf_4_s128<H: Keccak256Oracle>(h: &H, vals: &[Ext5; 4]) -> Digest48 {
    let mut buf = [0u8; 1 + 4 * EXT5_BYTES];
    buf[0] = DOMAIN_LEAF_INNER;
    for i in 0..4 {
        buf[1 + i * EXT5_BYTES..1 + (i + 1) * EXT5_BYTES].copy_from_slice(&vals[i].to_bytes());
    }
    h.keccak384(&buf)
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
    let mut buf = [0u8; 1 + 1 + 4 + DIGEST48_BYTES + DIGEST48_BYTES];
    buf[0] = DOMAIN_NODE;
    buf[1] = level;
    buf[2..6].copy_from_slice(&parent_idx.to_le_bytes());
    buf[6..54].copy_from_slice(left);
    buf[54..102].copy_from_slice(right);
    h.keccak384(&buf)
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

/// Fold a single pair `(lo, hi)` at domain pair index `j` and BaseFold step `step` with challenge `r`.
#[inline(always)]
pub fn fold_pair(lo: Ext3, hi: Ext3, tw: GF2_64, r: Ext3) -> Ext3 {
    let coeff = Ext3([r.0[0] ^ tw.0, r.0[1], r.0[2]]);
    lo ^ (coeff * (lo ^ hi))
}

/// Fold a 4-element `fold = 2` fiber at fiber index `q` starting at `step0` with `(r0, r1)` in
/// ONLY 3 `Ext3` multiplications.
#[inline]
pub fn fold_fiber_4(
    vals: &[Ext3; 4],
    q: usize,
    step0: usize,
    r0: Ext3,
    r1: Ext3,
    dom: &CosetDomain,
) -> Ext3 {
    let base_j = q << 1;
    let tw0 = dom.twiddle(step0, base_j);
    let tw1 = dom.twiddle(step0, base_j + 1);
    let u0 = fold_pair(vals[0], vals[1], tw0, r0);
    let u1 = fold_pair(vals[2], vals[3], tw1, r0);
    let tw_hi = dom.twiddle(step0 + 1, q);
    fold_pair(u0, u1, tw_hi, r1)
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
    use super::*;
    use crate::field::{fill_eq_table, xor_transform_ext3};

    #[test]
    fn everyday80_security_is_recomputed_not_extrapolated() {
        fn sum_bits(a: f64, b: f64) -> f64 {
            let (lo, hi) = if a < b { (a, b) } else { (b, a) };
            lo - (1.0 + (lo - hi).exp2()).log2()
        }
        fn security(p: &BaseFoldParams) -> (f64, f64, f64) {
            let per_query = -(9.0f64 / 16.0).log2();
            let mca = 192.0 - p.d0() as f64;
            let rounds = 6 + p.code_word_vars + p.num_trees + 1;
            let pair = 80.0
                + (2 * rounds + 1) as f64 * (-40.0f64).exp2() * core::f64::consts::LOG2_E;
            let rbr_qrom = sum_bits(p.queries as f64 * per_query + 0.5 * p.pow_bits as f64, mca);
            let qrom = sum_bits(rbr_qrom - 8.322 - pair, 123.36) - 0.023;
            let rbr_classical = sum_bits(p.queries as f64 * per_query + p.pow_bits as f64, mca);
            let classical = sum_bits(rbr_classical - 64.0, 126.0);
            (qrom, classical, rbr_classical)
        }

        let expected = [
            (81.514_503_050_517, 112.930_557_230_359, 176.930_725_074_235),
            (81.514_503_050_517, 112.930_557_230_359, 176.930_725_074_235),
            (81.509_399_500_322, 112.368_372_933_519, 176.368_486_608_008),
            (81.499_246_244_281, 111.649_892_436_986, 175.649_961_520_134),
            (81.479_151_616_816, 110.814_351_836_092, 174.814_390_548_017),
            (81.439_783_024_667, 109.904_191_790_552, 173.904_212_390_046),
            (81.364_129_181_696, 108.951_300_723_177, 172.951_311_364_761),
        ];
        for (wv, &(eq, ec, er)) in (8..=14).zip(expected.iter()) {
            let p = BaseFoldParams::everyday80(wv).unwrap();
            assert_eq!((p.queries, p.pow_bits), (195, 16));
            let (q, c, r) = security(&p);
            assert!((q - eq).abs() < 1e-9, "m={} qrom {q} != {eq}", p.code_word_vars);
            assert!((c - ec).abs() < 1e-9, "m={} classical {c} != {ec}", p.code_word_vars);
            assert!((r - er).abs() < 1e-9, "m={} RBR {r} != {er}", p.code_word_vars);
            assert!(q >= 81.36 && c >= 108.95 && r >= 172.95);
            if p.code_word_vars >= 14 {
                assert!(q >= 81.36, "m={} QROM floor regressed", p.code_word_vars);
            }
        }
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
            // The HVZK mask block sits at the bottom of the upper half, below the pads.
            let mask_end = crate::slab::zk_mask_offset(p.code_word_vars) + crate::slab::ZK_MASK_SLOTS;
            assert!(1usize << (wv + 1) <= crate::slab::zk_mask_offset(p.code_word_vars));
            assert!(mask_end <= (1usize << p.code_word_vars) - (1usize << p.pad_vars));
            assert!(p.fold_schedule[1..p.num_trees].iter().all(|&f| f == 2));
            assert!(p.total_folds() <= crate::slab::MAX_TOTAL_FOLDS);
            assert!(p.d0() <= crate::field::MAX_COSET_D);
            assert!(p.stage0_leaves() <= 262_144);
            // 190 two-symbol Stage-0 openings stay below the 512 uniform pads.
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
    fn standard128_security_is_recomputed_not_extrapolated() {
        fn sum_bits(a: f64, b: f64) -> f64 {
            let (lo, hi) = if a < b { (a, b) } else { (b, a) };
            lo - (1.0 + (lo - hi).exp2()).log2()
        }
        fn security_s128(p: &BaseFoldParams) -> (f64, f64, f64) {
            let per_query = -(9.0f64 / 16.0).log2();
            let mca = 320.0 - p.d0() as f64;
            let rounds = 6 + p.code_word_vars + p.num_trees + 1;
            let pair64 = 128.0
                + (2 * rounds + 1) as f64 * (-64.0f64).exp2() * core::f64::consts::LOG2_E;
            let rbr_qrom = sum_bits(p.queries as f64 * per_query + 0.5 * p.pow_bits as f64, mca);
            let merkle_qrom = 384.0 - 12.640 - 192.0; // 179.36 bits at t = 2^64
            let qrom = sum_bits(rbr_qrom - 8.322 - pair64, merkle_qrom) - 0.023;
            let rbr_classical = sum_bits(p.queries as f64 * per_query + p.pow_bits as f64, mca);
            let merkle_classical = 384.0 - 2.0 - 128.0; // 254.0 bits at t = 2^64
            let classical = sum_bits(rbr_classical - 64.0, merkle_classical);
            (qrom, classical, rbr_classical)
        }

        for wv in 9..=14 {
            let p = BaseFoldParams::standard128(wv).unwrap();
            assert_eq!(p.security_tier, TIER_STANDARD128);
            assert_eq!((p.queries, p.pow_bits), (NUM_QUERIES_S128, POW_BITS_S128));
            assert_eq!(p.digest_bytes(), DIGEST48_BYTES);
            assert_eq!(p.salt_bytes(), STAGE0_SALT_BYTES_S128);
            let sum_f: usize = p.fold_schedule[..p.num_trees].iter().sum();
            assert_eq!(sum_f, p.total_folds());
            assert!(p.total_folds() >= 9, "all 9 mask low variables must fold");
            assert!(p.total_folds() <= crate::slab::MAX_TOTAL_FOLDS);
            assert!(p.d0() <= crate::field::MAX_COSET_D);
            assert!(2 * p.queries < (1usize << p.pad_vars));
            // 5 limbs * 64 = 320 Ext5 mask slots fit cleanly below the 1,024 upper-subcube pads.
            let mask_off = crate::slab::zk_mask_offset(p.code_word_vars);
            assert!(1usize << (wv + 1) <= mask_off);
            assert!(mask_off + 5 * crate::slab::ZK_MASK_MAX_COEFFS <= (1usize << p.code_word_vars) - (1usize << p.pad_vars));

            let (q, c, r) = security_s128(&p);
            assert!(q >= 128.48, "wv={wv} S128 QROM@2^64 {q} < 128.48");
            assert!(c >= 210.83, "wv={wv} S128 classical@2^64 {c} < 210.83");
            assert!(r >= 274.83, "wv={wv} S128 RBR {r} < 274.83");
        }
        assert!(BaseFoldParams::standard128(8).is_none());
        assert!(BaseFoldParams::standard128(15).is_none());
        assert!(SolanaSecurityTier::Standard128.satisfies(SolanaSecurityTier::Everyday80));
        assert!(SolanaSecurityTier::Standard128.satisfies(SolanaSecurityTier::Standard128));
        assert!(SolanaSecurityTier::Everyday80.satisfies(SolanaSecurityTier::Everyday80));
        assert!(!SolanaSecurityTier::Everyday80.satisfies(SolanaSecurityTier::Standard128));
    }
}
