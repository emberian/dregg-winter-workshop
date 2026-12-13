//! 1-Level `ZK-Ligero(GF2^64)` with masked partial row sumcheck, unconditional Lagrange MDS
//! blinding, and subfield-committed Frigo–shelat (`ePrint 2026/2770`) trace bit-packing.
//!
//! # Security profiles (unique decoding radius `delta = (1 - rho) / 2`)
//!
//! Every profile encodes rows over `GF(2^64)` at rate `rho = 1/8` (`log_inv_rate = 3`), analysed
//! at the unique decoding radius `delta = 7/16` (`-log2(9/16) ≈ 0.830075` bits a query), where
//! `[BCIKS20]` Theorem 1.4 holds on additive domains over every field. The query count of a
//! profile is the least the shared accounting admits for its target
//! ([`crate::accounting::least_hiding_queries`] at [`LIGERO_MCA_LOG`] and [`LIGERO_ROUNDS`]), with
//! the transparent table's crediting rule: the 20 grinding bits count in full classically and as
//! 10 in the QROM. `Dsig.ConcreteSecurity.BinZkShipped` proves both rows.
//!
//! * [`BinZkProfile::Everyday80`] (default): 32-byte `TurboSHAKE256` Octopus Merkle digests,
//!   20 grinding bits, 191 queries: 80.20 bits `[CDHZ25]` QROM at `t = 2^40` (target 80), 114.5
//!   bits classical ROM at `t = 2^64` (target 104).
//! * [`BinZkProfile::Standard128`]: 50-byte digests, 20 grinding bits, 307 queries: 128.49 bits
//!   QROM at `t = 2^64` (target 128), 210.8 bits classical (target 200).
//!
//! # Construction
//!
//! 1. **Unconditional Lagrange MDS blinding**: every committed row (the message rows
//!    `M_0 .. M_{msg_rows-1}` that hold payload, the row-sumcheck mask `M_g`, and the 5 `GF(2^64)`
//!    limbs of `omega`; the rows `msg_rows .. 2^log_r` are zero and are not committed) places
//!    `queries` uniform random `GF2_64` pads in the lowest `queries` Lin–Chung–Han novel-basis
//!    coefficients `0..queries`. Since `span(W_0, ..., W_{q-1}) = GF(2^64)[X]_{< q}`, evaluation at any `q`
//!    distinct points of the additive domain `U` (including `0`) is an unconditional Lagrange
//!    bijection, so opened columns are exact uniform random values independent of the payload.
//! 2. **Masked partial row sumcheck + bivariate `(tau, beta)` zero-extra-row check**:
//!    `M_0 .. M_{R-1}` hold payload words in `queries .. queries + data_cols` and `0` in
//!    `queries + data_cols .. row_cols`; `M_g` holds `0` in `queries .. queries + data_cols` and
//!    the `5 * (1 + 2 * log_r)` `GF2_64` limbs of the characteristic-2 row-sumcheck mask `g` in
//!    `queries + data_cols .. row_cols`. After the masked `log_r`-round sumcheck yields
//!    `(r_row, v_sc)` and `tau` is drawn, the prover sends a single blinded inner product
//!    `s_omega = <omega, w_col + tau * lambda_sc * w_g>`, receives `beta`, and sends one folded
//!    row `z_blind = tau * (eq(r_row)^T M) + M_g + beta * omega`. Disjointness of `w_col` and
//!    `w_g` enforces both zero-support invariants and the sumcheck final value via a degree-2
//!    Schwartz–Zippel check in `tau` (`<= 2^-319` error) while keeping exact HVZK (neither
//!    `<M_fold, w_col>` nor `g(r_row)` is ever unmasked).
//! 3. **Frigo–shelat trace bit-packing ([`ZkTraceBitPcs`])**: commits packed bit-table words,
//!    an optional sparse `b = 1` blinding prefix, 320 uniform trace masks `t[0..320]`, `(r, b = r^2)`,
//!    one-time pad `p_otp`, and `MaskBank` coefficients in ONE single `ZkLigero` Merkle tree,
//!    discharging a blinded multilinear bit-table evaluation `m~(z) + p_otp = mu_blind` together
//!    with arbitrary linear queries on `(p_otp, mask_bank)` in ONE `ZkLigero` opening.
//! 4. **Salted leaves**: each Merkle leaf hashes its encoded column followed by a fresh
//!    [`BinZkProfile::salt_bytes`] salt, revealed only for the opened columns. An Octopus opening
//!    shows the digests of unopened columns beside the opened ones, and the transcript pins every
//!    other random value once a candidate message is fixed (the pads by the opened values, the row
//!    mask by the sumcheck messages, `omega` by `z_blind`), so without the salt a verifier with a
//!    candidate list could rebuild the tree and learn which message was committed.

use crate::merkle::{BIN_DIGEST_BYTES, BinDigest, BinMerkleTree, bin_root_from_opening};
use std::collections::BTreeSet;
use std::sync::OnceLock;

use dsig_field::keccak::pow::{grind_pow, pow_ok};
use dsig_field::keccak::{
    DIGEST32_BYTES, DOMAIN_LEAF, Digest32, Sponge, State, keccak_p12_batch,
};
#[cfg(test)]
use dsig_field::keccak::DOMAIN_NODE;
use dsig_field::par;
use dsig_field::rng::XofRng;

use crate::accounting::{self, HidingTarget};
use crate::ext::{BIN_EXT_BYTES, BinExt, dot, dot_gf64, fold_pair_gf64_slice, fold_pair_slice, mul_add_slice, pair_dot_diff, pair_dot_diff_gf64, scale_slice};
use crate::merkle::{MerkleTree32, bit_reverse, root_from_opening32};
#[cfg(test)]
use crate::merkle::hash_node32;
use crate::gf64::{GF2_64, dual_basis, trace_one_elem};
use crate::pcs::PhiLut;
use crate::poly::{StreamingEq, eq_table};
use crate::transcript::BinTranscript;
use crate::zk_masks::SparseQuery;

/// Inverse rate exponent (`rho = 2^-3 = 1/8`).
pub const LIGERO_LOG_INV_RATE: usize = 3;
/// Maximum codeword length `8 * row_cols <= 2^20`.
const MAX_LOG_CODE_COLS: usize = 20;
/// The proximity term `2^LIGERO_MCA_LOG / |E|` the accounting charges: the combination
/// `tau eq(r_row) M + M_g + beta omega` is of degree at most `log_r + 2 <= 26 < 2^5` in the
/// verifier's challenges, on codewords of at most `2^MAX_LOG_CODE_COLS` symbols.
pub const LIGERO_MCA_LOG: u64 = MAX_LOG_CODE_COLS as u64 + 5;
/// The challenge rounds the QROM envelope charges, a bound for every shape: at most 24 row
/// sum-check rounds, `lambda_sc`, `tau`, `beta`, grinding and the column challenge, and the trace
/// layer's batching, `delta` and `eta` challenges.
pub const LIGERO_ROUNDS: usize = 64;
/// Maximum `row_cols` exponent (`log_c <= 17`).
const MAX_LOG_ROW_COLS: usize = MAX_LOG_CODE_COLS - LIGERO_LOG_INV_RATE;

/// Security profile of the hiding openings (ZK-Ligero and coset ZK-BaseFold): its target, digest
/// width and grinding are [`crate::accounting::HidingTarget`]'s.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum BinZkProfile {
    /// 80 bits `[CDHZ25]` QROM at `t = 2^40`, 104 bits classical ROM at `t = 2^64`; 32-byte
    /// digests, 20 grinding bits ([`crate::accounting::EVERYDAY80`]).
    #[default]
    Everyday80,
    /// 128 bits QROM at `t = 2^64`, 200 bits classical ROM; 50-byte digests, 20 grinding bits
    /// ([`crate::accounting::STANDARD128`]).
    Standard128,
}

const _: () = assert!(
    accounting::EVERYDAY80.digest_bits == 8 * DIGEST32_BYTES as u64 && accounting::STANDARD128.digest_bits == 8 * BIN_DIGEST_BYTES as u64
);

impl BinZkProfile {
    /// The profile's target in the shared accounting.
    #[inline]
    pub const fn target(self) -> HidingTarget {
        match self {
            Self::Everyday80 => accounting::EVERYDAY80,
            Self::Standard128 => accounting::STANDARD128,
        }
    }

    #[inline]
    pub const fn log_inv_rate(self) -> usize {
        LIGERO_LOG_INV_RATE
    }

    #[inline]
    pub const fn digest_bytes(self) -> usize {
        (self.target().digest_bits / 8) as usize
    }

    /// Width of the fresh salt hashed into every Merkle leaf of both hiding openings (`16` bytes
    /// for `Everyday80`, `32` for `Standard128`), a multiple of 8 so it absorbs as whole lanes.
    /// An unopened leaf's digest is then a commitment hiding its column independently of whatever
    /// else the transcript pins.
    #[inline]
    pub const fn salt_bytes(self) -> usize {
        match self {
            Self::Everyday80 => 16,
            Self::Standard128 => 32,
        }
    }

    #[inline]
    pub const fn grind_bits(self) -> u32 {
        self.target().pow_bits
    }

    /// ZK-Ligero's query count: the least [`crate::accounting::hiding_meets`] admits for the
    /// profile's target at rate `1/8`, its grinding, [`LIGERO_MCA_LOG`] and [`LIGERO_ROUNDS`].
    pub fn queries(self) -> usize {
        static COUNTS: [OnceLock<usize>; 2] = [OnceLock::new(), OnceLock::new()];
        *COUNTS[self.id() as usize].get_or_init(|| {
            let t = self.target();
            accounting::least_hiding_queries(&t, LIGERO_LOG_INV_RATE, t.pow_bits, LIGERO_MCA_LOG, LIGERO_ROUNDS)
                .expect("a hiding profile is reachable at rate 1/8")
        })
    }

    #[inline]
    pub const fn id(self) -> u8 {
        match self {
            Self::Everyday80 => 0,
            Self::Standard128 => 1,
        }
    }

    #[inline]
    pub const fn from_id(id: u8) -> Option<Self> {
        match id {
            0 => Some(Self::Everyday80),
            1 => Some(Self::Standard128),
            _ => None,
        }
    }

    /// ZK-Ligero's `[CDHZ25]` QROM bits at the profile's query budget (`f64`, for reports), with
    /// half the grinding credited.
    pub fn qrom_bits(self) -> f64 {
        let t = self.target();
        let rbr = accounting::rbr_bits(self.queries(), LIGERO_LOG_INV_RATE, (t.pow_bits / 2) as f64, LIGERO_MCA_LOG as usize);
        accounting::qrom_bits(rbr, LIGERO_ROUNDS, t.log_qrom_queries as f64, t.digest_bits as f64)
    }

    /// ZK-Ligero's classical ROM bits at `2^64` queries (`f64`, for reports), all grinding credited.
    pub fn classical_bits(self) -> f64 {
        let t = self.target();
        let rbr = accounting::rbr_bits(self.queries(), LIGERO_LOG_INV_RATE, t.pow_bits as f64, LIGERO_MCA_LOG as usize);
        accounting::classical_bits(rbr, t.digest_bits as f64)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZkLigeroError {
    Size,
    Shape,
    ProfileMismatch,
    Pow,
    InnerProduct,
    CodewordConsistency,
    Merkle,
    TraceNonZero,
}

// ================================================================================================
// Variable-digest (32B / 50B) TurboSHAKE256 Octopus Merkle tree
// ================================================================================================

/// Fixed-width Merkle root matching [`BinZkProfile`] (`32 B` for `Everyday80`, `48 B` for `Standard128`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LigeroRoot {
    D32(Digest32),
    D48(BinDigest),
}

impl LigeroRoot {
    /// Absorb the root as the digest it is (`Standard128` a binary-system digest, `Everyday80`
    /// 32 bytes).
    #[inline]
    pub fn absorb_into(&self, t: &mut BinTranscript, label: &[u8]) {
        match self {
            Self::D32(d) => t.absorb_digest32(label, d),
            Self::D48(d) => t.absorb_digest(label, d),
        }
    }

    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        match self {
            Self::D32(d) => d,
            Self::D48(d) => d,
        }
    }

    #[inline]
    pub const fn profile(&self) -> BinZkProfile {
        match self {
            Self::D32(_) => BinZkProfile::Everyday80,
            Self::D48(_) => BinZkProfile::Standard128,
        }
    }

    #[inline]
    pub const fn byte_len(&self) -> usize {
        match self {
            Self::D32(_) => DIGEST32_BYTES,
            Self::D48(_) => BIN_DIGEST_BYTES,
        }
    }
}

/// Hash a `GF2_64` column and its salt into a 32-byte `TurboSHAKE256` leaf digest (`DOMAIN_LEAF`):
/// the column's words little-endian, then the salt bytes.
#[inline]
fn hash_leaf_gf64_32(values: &[GF2_64], salt: &[u8]) -> Digest32 {
    let mut sponge = Sponge::new(12);
    for v in values {
        sponge.absorb(&v.to_bytes());
    }
    sponge.absorb(salt);
    let mut out = [0u8; DIGEST32_BYTES];
    sponge.finalize_into(DOMAIN_LEAF, &mut out);
    out
}

/// [`hash_leaf_gf64_32`] at the binary system's addressed digest width ([`BIN_DIGEST_BYTES`],
/// stage `tree = 0`, column `col_idx`), `Standard128`'s.
#[inline]
fn hash_leaf_gf64_bin(col_idx: u64, values: &[GF2_64], salt: &[u8]) -> BinDigest {
    let mut sponge = Sponge::new(12);
    for v in values {
        sponge.absorb(&v.to_bytes());
    }
    sponge.absorb(salt);
    sponge.absorb_u64(crate::merkle::bin_leaf_addr(0, col_idx));
    let mut out = [0u8; BIN_DIGEST_BYTES];
    sponge.finalize_into(DOMAIN_LEAF, &mut out);
    out
}

enum LigeroMerkle {
    M32(MerkleTree32),
    M48(BinMerkleTree),
}

/// Absorb a horizontal strip of `take <= 16` columns of `code_rows`, each followed by its salt
/// (`salt_bytes / 8` lanes from `salts`) and, for `Standard128`, its trailing leaf-address word,
/// simultaneously with SIMD `keccak_p12_batch`, reading rows sequentially in cache with zero heap
/// allocations. Equal to [`hash_leaf_gf64_32`] / [`hash_leaf_gf64_bin`] column by column.
fn hash_columns_states(
    profile: BinZkProfile,
    code_rows: &[Vec<GF2_64>],
    salts: &[u8],
    salt_bytes: usize,
    col_off: usize,
    states: &mut [State],
) {
    const RATE_LANES: usize = 17; // 136 bytes / 8 bytes per u64 lane
    debug_assert!(salt_bytes.is_multiple_of(8));
    let n_rows = code_rows.len();
    let salt_words = salt_bytes / 8;
    let addr_words = usize::from(profile == BinZkProfile::Standard128);
    let total = n_rows + salt_words + addr_words;
    let take = states.len();
    for st in states.iter_mut() {
        *st = [0u64; 25];
    }
    // Word `idx` of the leaf input: a code row, then the salt's lanes, then (Standard128) the leaf address.
    let absorb_lane = |states: &mut [State], lane: usize, idx: usize| {
        if idx < n_rows {
            let row = &code_rows[idx][col_off..col_off + take];
            for k in 0..take {
                states[k][lane] ^= row[k].0;
            }
        } else if idx < n_rows + salt_words {
            let s = 8 * (idx - n_rows);
            for k in 0..take {
                let off = (col_off + k) * salt_bytes + s;
                states[k][lane] ^= u64::from_le_bytes(salts[off..off + 8].try_into().unwrap());
            }
        } else {
            for k in 0..take {
                states[k][lane] ^= crate::merkle::bin_leaf_addr(0, (col_off + k) as u64);
            }
        }
    };
    let mut r = 0usize;
    while r + RATE_LANES <= total {
        for lane in 0..RATE_LANES {
            absorb_lane(states, lane, r + lane);
        }
        keccak_p12_batch(states);
        r += RATE_LANES;
    }
    let rem = total - r;
    for lane in 0..rem {
        absorb_lane(states, lane, r + lane);
    }
    for st in states.iter_mut() {
        st[rem] ^= DOMAIN_LEAF as u64;
        st[RATE_LANES - 1] ^= 0x8000_0000_0000_0000;
    }
    keccak_p12_batch(states);
}

impl LigeroMerkle {
    fn from_columns(profile: BinZkProfile, code_rows: &[Vec<GF2_64>], code_cols: usize, salts: &[u8]) -> Self {
        const CHUNK: usize = 16;
        let salt_bytes = profile.salt_bytes();
        debug_assert_eq!(salts.len(), code_cols * salt_bytes);
        match profile {
            BinZkProfile::Everyday80 => {
                let mut nodes = vec![[0u8; DIGEST32_BYTES]; 2 * code_cols];
                par::for_each_chunk_mut(&mut nodes[code_cols..], 256, |off, chunk| {
                    let mut states = [[0u64; 25]; CHUNK];
                    let mut i = 0usize;
                    while i < chunk.len() {
                        let take = CHUNK.min(chunk.len() - i);
                        hash_columns_states(profile, code_rows, salts, salt_bytes, off + i, &mut states[..take]);
                        for k in 0..take {
                            for lane in 0..4 {
                                chunk[i + k][8 * lane..8 * lane + 8]
                                    .copy_from_slice(&states[k][lane].to_le_bytes());
                            }
                        }
                        i += take;
                    }
                });
                Self::M32(MerkleTree32::from_heap_nodes(nodes))
            }
            BinZkProfile::Standard128 => {
                let mut nodes = vec![[0u8; BIN_DIGEST_BYTES]; 2 * code_cols];
                par::for_each_chunk_mut(&mut nodes[code_cols..], 256, |off, chunk| {
                    let mut states = [[0u64; 25]; CHUNK];
                    let mut i = 0usize;
                    while i < chunk.len() {
                        let take = CHUNK.min(chunk.len() - i);
                        hash_columns_states(profile, code_rows, salts, salt_bytes, off + i, &mut states[..take]);
                        for k in 0..take {
                            crate::merkle::squeeze_bin_digest(&states[k], &mut chunk[i + k]);
                        }
                        i += take;
                    }
                });
                Self::M48(BinMerkleTree::from_heap_nodes(0, nodes))
            }
        }
    }

    fn root(&self) -> LigeroRoot {
        match self {
            Self::M32(t) => LigeroRoot::D32(t.root()),
            Self::M48(t) => LigeroRoot::D48(t.root()),
        }
    }

    fn open(&self, indices: &[usize]) -> Vec<u8> {
        match self {
            Self::M32(t) => t.open(indices),
            Self::M48(t) => {
                let sibs = t.open(indices);
                let mut out = Vec::with_capacity(sibs.len() * BIN_DIGEST_BYTES);
                for d in sibs {
                    out.extend_from_slice(&d);
                }
                out
            }
        }
    }
}

/// Authenticate the opened columns (column-major, `col_len` words each) and their salts
/// (`salt_bytes` each, in the same order) against `expected_root`.
fn verify_merkle_columns(
    expected_root: LigeroRoot,
    height: usize,
    indices: &[usize],
    opened_cols: &[GF2_64],
    col_len: usize,
    opened_salts: &[u8],
    salt_bytes: usize,
    siblings: &[u8],
) -> bool {
    if opened_cols.len() != indices.len() * col_len || opened_salts.len() != indices.len() * salt_bytes {
        return false;
    }
    let col = |k: usize| &opened_cols[k * col_len..(k + 1) * col_len];
    let salt = |k: usize| &opened_salts[k * salt_bytes..(k + 1) * salt_bytes];
    match expected_root {
        LigeroRoot::D32(root) => {
            let leaves: Vec<(usize, Digest32)> =
                indices.iter().enumerate().map(|(k, &j)| (j, hash_leaf_gf64_32(col(k), salt(k)))).collect();
            root_from_opening32(height, &leaves, siblings) == Some(root)
        }
        LigeroRoot::D48(root) => {
            if !siblings.len().is_multiple_of(BIN_DIGEST_BYTES) {
                return false;
            }
            let leaves: Vec<(usize, BinDigest)> =
                indices.iter().enumerate().map(|(k, &j)| (j, hash_leaf_gf64_bin(j as u64, col(k), salt(k)))).collect();
            let sibs: Vec<BinDigest> = siblings
                .chunks_exact(BIN_DIGEST_BYTES)
                .map(|c| c.try_into().unwrap())
                .collect();
            bin_root_from_opening(0, height, &leaves, &sibs) == Some(root)
        }
    }
}

// ================================================================================================
// Lin–Chung–Han Additive NTT over `GF2_64` and `BinExt`
// ================================================================================================

struct LchSubspaces {
    luts: Vec<[[GF2_64; 256]; 4]>,
}

impl LchSubspaces {
    fn new(d: usize, m: usize) -> Self {
        assert!(d >= m && d < 64);
        let mut basis: Vec<GF2_64> = (0..d).map(|i| GF2_64(1u64 << i)).collect();
        let mut luts = Vec::with_capacity(m);
        for _ in 0..m {
            let g0_inv = basis[0].inverse();
            let tw: Vec<GF2_64> = basis[1..].iter().map(|&b| b * g0_inv).collect();
            let next: Vec<GF2_64> = tw.iter().map(|&w| w.square() ^ w).collect();
            let mut lut = [[GF2_64::ZERO; 256]; 4];
            for b in 0..4 {
                for mask in 1usize..256 {
                    let bit = mask.trailing_zeros() as usize;
                    let idx = 8 * b + bit;
                    lut[b][mask] = lut[b][mask & (mask - 1)] ^ if idx < tw.len() { tw[idx] } else { GF2_64::ZERO };
                }
            }
            luts.push(lut);
            basis = next;
        }
        Self { luts }
    }
}

/// Return the exact Lin–Chung–Han stage twiddles for `m` stages over domain size `2^d`:
/// `twiddles[s][j]` (`s in 0..m`, `j in 0..2^(d - s - 1)`) matches `LchSubspaces::new(d, m)`.
pub fn lch_stage_twiddles(d: usize, m: usize) -> Vec<Vec<GF2_64>> {
    assert!(d >= m && d < 64);
    let subs = LchSubspaces::new(d, m);
    (0..m)
        .map(|s| {
            let half = 1usize << (d - s - 1);
            let lut = &subs.luts[s];
            (0..half)
                .map(|j| {
                    let jb = (j as u32).to_le_bytes();
                    lut[0][jb[0] as usize]
                        ^ lut[1][jb[1] as usize]
                        ^ lut[2][jb[2] as usize]
                        ^ lut[3][jb[3] as usize]
                })
                .collect()
        })
        .collect()
}

/// Encode a batch of equal-length power-of-two `GF2_64` rows onto `U^(0)` of size `2^d` on CPU.
pub fn encode_ligero_rows_cpu(rows: &[&[GF2_64]], d: usize) -> Vec<Vec<GF2_64>> {
    if rows.is_empty() {
        return Vec::new();
    }
    let row_cols = rows[0].len();
    assert!(row_cols.is_power_of_two() && row_cols >= 1);
    let m = row_cols.trailing_zeros() as usize;
    assert!(d >= m && d < 64);
    assert!(rows.iter().all(|r| r.len() == row_cols));
    let subs = LchSubspaces::new(d, m);
    par::map_range(rows.len(), 1, |idx| additive_fft_gf64_seq(rows[idx], d, &subs))
}

/// Evaluate `2^m` LCH novel-basis coefficients over `GF2_64` on `U^(0)` of size `2^d` (sequential).
fn additive_fft_gf64_seq(coeffs: &[GF2_64], d: usize, subs: &LchSubspaces) -> Vec<GF2_64> {
    let m = coeffs.len().trailing_zeros() as usize;
    debug_assert_eq!(coeffs.len(), 1 << m);
    debug_assert!(d >= m);
    let n = 1usize << d;
    let mut cur = vec![GF2_64::ZERO; n];
    for (k, slot) in cur.iter_mut().enumerate() {
        *slot = coeffs[bit_reverse(k >> (d - m), m)];
    }
    if m == 0 {
        return cur;
    }
    let mut next = vec![GF2_64::ZERO; n];
    for s in (0..m).rev() {
        let half_bits = d - s - 1;
        let half = 1usize << half_bits;
        let half_mask = half - 1;
        let block = half << 1;
        crate::clmul::additive_fft_chunk(&cur, &mut next, 0, half_bits, half, half_mask, block, &subs.luts[s]);
        core::mem::swap(&mut cur, &mut next);
    }
    cur
}

/// Evaluate `2^m` LCH novel-basis coefficients over `BinExt` on `U^(0)` of size `2^d` by encoding
/// the 5 `GF2_64` limbs via SIMD `additive_fft_chunk`.
fn additive_fft_ext(coeffs: &[BinExt], d: usize, subs: &LchSubspaces) -> Vec<BinExt> {
    let m_len = coeffs.len();
    let n = 1usize << d;
    let limb_codes: Vec<Vec<GF2_64>> = par::map_range(5, 1, |limb| {
        let mut limb_in = Vec::with_capacity(m_len);
        for c in coeffs {
            limb_in.push(c.0[limb]);
        }
        additive_fft_gf64_seq(&limb_in, d, subs)
    });
    let mut out = vec![BinExt::ZERO; n];
    for j in 0..n {
        out[j] = BinExt([
            limb_codes[0][j],
            limb_codes[1][j],
            limb_codes[2][j],
            limb_codes[3][j],
            limb_codes[4][j],
        ]);
    }
    out
}

// ================================================================================================
// Fast `BinExt` helpers (`* Y`, `* X`)
// ================================================================================================

/// Multiply by `Y` in `GF(2^64)[Y] / (Y^5 + Y^2 + 1)` (1 XOR, zero carries).
#[inline(always)]
fn mul_y(a: BinExt) -> BinExt {
    BinExt([a.0[4], a.0[0], a.0[1] ^ a.0[4], a.0[2], a.0[3]])
}

/// Multiply a `GF2_64` element by `X` modulo `X^64 + X^4 + X^3 + X + 1`.
#[inline(always)]
fn mul_x_gf64(a: GF2_64) -> GF2_64 {
    let hi = a.0 >> 63;
    GF2_64((a.0 << 1) ^ (0u64.wrapping_sub(hi) & crate::gf64::MOD_POLY_LOW))
}

/// Multiply every limb of a `BinExt` element by `X` in `GF(2^64)`.
#[inline(always)]
fn mul_x_ext(a: BinExt) -> BinExt {
    BinExt([
        mul_x_gf64(a.0[0]),
        mul_x_gf64(a.0[1]),
        mul_x_gf64(a.0[2]),
        mul_x_gf64(a.0[3]),
        mul_x_gf64(a.0[4]),
    ])
}

/// Emit `[weight, weight*Y, weight*Y^2, weight*Y^3, weight*Y^4]` into `dst[..5]` via XOR.
#[inline(always)]
fn accumulate_ext_limbs(dst: &mut [BinExt], mut weight: BinExt) {
    debug_assert_eq!(dst.len(), 5);
    for slot in dst.iter_mut() {
        *slot ^= weight;
        weight = mul_y(weight);
    }
}

// ================================================================================================
// Compact row-sumcheck characteristic-2 mask `g` (`1 + 2 * log_r` `BinExt` coeffs)
// ================================================================================================

/// Compact degree-2 characteristic-2 mask over `{0, 1}^{log_r}`:
/// `g(x) = c_top * prod_j x_j + sum_{k=0..log_r-1} (a0[k] + a2[k] * x_k^2) * prod_{j != k} x_j`.
///
/// Stored in `M_g[queries + data_cols .. row_cols]` as `5 * (1 + 2 * log_r)` `GF2_64` words.
#[derive(Clone, Debug)]
struct RowSumcheckMask {
    c_top: BinExt,
    a0: Vec<BinExt>,
    a2: Vec<BinExt>,
}

impl RowSumcheckMask {
    fn random(log_r: usize, rng: &mut XofRng) -> Self {
        let mut next_ext = || BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())));
        let c_top = next_ext();
        let a0 = (0..log_r).map(|_| next_ext()).collect();
        let a2 = (0..log_r).map(|_| next_ext()).collect();
        Self { c_top, a0, a2 }
    }

    #[inline]
    fn words_needed(log_r: usize) -> usize {
        5 * (1 + 2 * log_r)
    }

    /// Hypercube sum `H_g = sum_{x in {0,1}^log_r} g(x) = c_top + sum_k a2[k]`.
    fn hypercube_sum(&self) -> BinExt {
        self.a2.iter().fold(self.c_top, |acc, &x| acc ^ x)
    }

    /// Pack the `1 + 2 * log_r` `BinExt` coefficients as `5 * (1 + 2 * log_r)` `GF2_64` limbs.
    fn write_into_row(&self, dst: &mut [GF2_64]) {
        debug_assert_eq!(dst.len(), Self::words_needed(self.a0.len()));
        dst[0..5].copy_from_slice(&self.c_top.0);
        for k in 0..self.a0.len() {
            let off = 5 * (1 + 2 * k);
            dst[off..off + 5].copy_from_slice(&self.a0[k].0);
            dst[off + 5..off + 10].copy_from_slice(&self.a2[k].0);
        }
    }

    /// Build the verifier weight vector `w_g` (placed at `dst[0 .. 5 * (1 + 2 * log_r)]`)
    /// satisfying `<M_g[g_off..row_cols], w_g> == g(r_row)`.
    fn eval_weights(r_row: &[BinExt], dst: &mut [BinExt]) {
        let ell = r_row.len();
        debug_assert_eq!(dst.len(), Self::words_needed(ell));
        let mut suffix = vec![BinExt::ONE; ell + 1];
        for k in (0..ell).rev() {
            suffix[k] = suffix[k + 1] * r_row[k];
        }
        // Slot 0: c_top * prod_j r_j.
        accumulate_ext_limbs(&mut dst[0..5], suffix[0]);
        let mut prefix = BinExt::ONE;
        for k in 0..ell {
            let prod_ne_k = prefix * suffix[k + 1];
            let off = 5 * (1 + 2 * k);
            accumulate_ext_limbs(&mut dst[off..off + 5], prod_ne_k);
            accumulate_ext_limbs(&mut dst[off + 5..off + 10], prod_ne_k * r_row[k].square());
            prefix *= r_row[k];
        }
    }
}

// ================================================================================================
// 20-bit PoW Grinding (`dsig_field::keccak::pow`)
// ================================================================================================

fn squeeze_pow_seed(t: &mut BinTranscript) -> [u64; 4] {
    [t.draw_word(), t.draw_word(), t.draw_word(), t.draw_word()]
}

// ================================================================================================
// 1-Level `ZK-Ligero(GF2^64)`
// ================================================================================================

/// Exact expected Octopus-deduplicated Merkle sibling bytes for `queries` random leaves in a
/// tree of `code_cols` leaves.
fn octopus_est_bytes(code_cols: usize, queries: usize, digest_bytes: usize) -> f64 {
    let n = code_cols as f64;
    let q = queries as f64;
    let height = code_cols.trailing_zeros() as usize;
    let mut siblings = 0.0f64;
    for k in 0..height {
        let s = (1usize << k) as f64;
        let p_none_one = (1.0 - s / n).powf(q);
        let p_none_both = (1.0 - (2.0 * s) / n).max(0.0).powf(q);
        siblings += (n / s) * (p_none_one - p_none_both);
    }
    siblings * digest_bytes as f64
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkLigeroParams {
    pub profile: BinZkProfile,
    /// Number of payload `GF2_64` words committed.
    pub msg_len: usize,
    /// `log2(num_rows)` (`>= 1`).
    pub log_r: usize,
    /// `num_rows = 2^log_r`.
    pub num_rows: usize,
    /// `log2(row_cols)`.
    pub log_c: usize,
    /// Message row width `2^log_c`.
    pub row_cols: usize,
    /// Committed message rows, `ceil(msg_len / data_cols) <= num_rows`. Rows `msg_rows..num_rows`
    /// would hold no payload; they are zero and are neither committed nor opened.
    pub msg_rows: usize,
    /// Encoded row width `8 * row_cols = 2^(log_c + 3)`.
    pub code_cols: usize,
    /// Payload columns per row: `row_cols - queries - g_words`.
    pub data_cols: usize,
    /// Reserved columns in `M_g` for the row-sumcheck mask: `5 * (1 + 2 * log_r)`.
    pub g_words: usize,
    pub queries: usize,
    pub grind_bits: u32,
    pub digest_bytes: usize,
    /// Per-leaf salt width ([`BinZkProfile::salt_bytes`]).
    pub salt_bytes: usize,
}

impl ZkLigeroParams {
    /// Choose the power-of-two matrix geometry `(num_rows, row_cols)` minimizing estimated proof
    /// wire size subject to `num_rows * data_cols >= msg_len` and `8 * row_cols <= 2^20`; only the
    /// `msg_rows` rows that hold payload are committed.
    pub fn new(msg_len: usize, profile: BinZkProfile) -> Result<Self, ZkLigeroError> {
        let queries = profile.queries();
        let grind_bits = profile.grind_bits();
        let digest_bytes = profile.digest_bytes();
        let salt_bytes = profile.salt_bytes();
        let need = msg_len.max(1);
        let mut best: Option<(f64, Self)> = None;

        for log_r in 1..=24usize {
            let num_rows = 1usize << log_r;
            let g_words = RowSumcheckMask::words_needed(log_r);
            let min_row_cols = queries + 64 + g_words;
            for log_c in 1..=MAX_LOG_ROW_COLS {
                let row_cols = 1usize << log_c;
                if row_cols < min_row_cols {
                    continue;
                }
                let data_cols = row_cols - queries - g_words;
                let msg_rows = need.div_ceil(data_cols);
                if msg_rows > num_rows {
                    continue;
                }
                let code_cols = row_cols << LIGERO_LOG_INV_RATE;
                // In `f64`: `queries * num_rows * 8` overflows a 32-bit `usize` (`wasm32`) at the
                // top of the `log_r` range, which silently picked a geometry of gigabytes.
                let est = (row_cols * BIN_EXT_BYTES) as f64
                    + queries as f64 * ((msg_rows + 1 + 5) * GF2_64::BYTES + salt_bytes) as f64
                    + octopus_est_bytes(code_cols, queries, digest_bytes);
                let cand = Self {
                    profile,
                    msg_len,
                    log_r,
                    num_rows,
                    log_c,
                    row_cols,
                    msg_rows,
                    code_cols,
                    data_cols,
                    g_words,
                    queries,
                    grind_bits,
                    digest_bytes,
                    salt_bytes,
                };
                if best.as_ref().is_none_or(|(b_est, _)| est < *b_est) {
                    best = Some((est, cand));
                }
            }
        }
        best.map(|(_, p)| p).ok_or(ZkLigeroError::Size)
    }

    #[inline]
    pub const fn total_rows(&self) -> usize {
        self.msg_rows + 1 + 5
    }

    #[inline]
    pub const fn log_code_cols(&self) -> usize {
        self.log_c + LIGERO_LOG_INV_RATE
    }

    pub fn descriptor(&self) -> Vec<u8> {
        let mut out = b"dsig-zkligero/v3".to_vec();
        out.push(self.profile.id());
        for x in [
            self.msg_len,
            self.log_r,
            self.log_c,
            self.msg_rows,
            self.data_cols,
            self.queries,
            self.grind_bits as usize,
            self.digest_bytes,
            self.salt_bytes,
        ] {
            out.extend_from_slice(&(x as u64).to_le_bytes());
        }
        out
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZkLigeroCommitment {
    pub profile: BinZkProfile,
    pub root: LigeroRoot,
}

impl ZkLigeroCommitment {
    #[inline]
    pub fn root_bytes(&self) -> &[u8] {
        self.root.as_bytes()
    }
}

pub struct ZkLigeroState {
    params: ZkLigeroParams,
    commitment: ZkLigeroCommitment,
    /// `num_rows` message rows (each length `row_cols`, pads in `0..queries`, data in
    /// `queries..queries+data_cols`); rows `msg_rows..num_rows` are zero and not committed.
    m_rows: Vec<Vec<GF2_64>>,
    /// Row-sumcheck mask row `M_g` (length `row_cols`, pads in `0..queries`, mask in `queries+data_cols..row_cols`).
    m_g: Vec<GF2_64>,
    row_mask: RowSumcheckMask,
    /// Blinding row `omega` (length `row_cols`, committed as 5 `GF2_64` rows).
    omega: Vec<BinExt>,
    /// Encoded rows `Enc(M_0..M_{msg_rows-1}), Enc(M_g), Enc(omega_0..omega_4)` (`total_rows` rows of
    /// length `code_cols`).
    code_rows: Vec<Vec<GF2_64>>,
    /// One fresh `salt_bytes` salt per encoded column, hashed after the column into its leaf and
    /// revealed only for opened columns.
    salts: Vec<u8>,
    tree: LigeroMerkle,
}

impl ZkLigeroState {
    #[inline]
    pub fn params(&self) -> &ZkLigeroParams {
        &self.params
    }

    #[inline]
    pub fn commitment(&self) -> ZkLigeroCommitment {
        self.commitment
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkLigeroProof {
    /// `H_g = sum_x g(x)` sent before `lambda_sc`.
    pub mask_sum: BinExt,
    /// `log_r` rounds of degree-2 row sumcheck (`[c0, c2]` per round).
    pub row_sumcheck: Vec<[BinExt; 2]>,
    /// `s_omega = <omega, w_col + tau * lambda_sc * w_g>`.
    pub s_omega: BinExt,
    /// Single folded row `z_blind = tau * (eq(r_row)^T M) + M_g + beta * omega`.
    pub z_blind: Vec<BinExt>,
    /// 20-bit PoW grinding nonce.
    pub pow_nonce: u64,
    /// Opened column payloads (`queries * (msg_rows + 1 + 5)` `GF2_64` words, column-major).
    pub opened_cols: Vec<GF2_64>,
    /// The opened columns' leaf salts (`queries * salt_bytes` bytes, in `opened_cols` order).
    pub opened_salts: Vec<u8>,
    /// BinDigest width in bytes (`32` for `Everyday80`, `50` for `Standard128`).
    pub digest_bytes: u8,
    /// Octopus-deduplicated Merkle siblings (`num_siblings * digest_bytes` flat bytes).
    pub siblings: Vec<u8>,
}

impl ZkLigeroProof {
    const WIRE_TAG: &'static [u8; 4] = b"ZKL2";

    pub fn byte_len(&self) -> usize {
        Self::WIRE_TAG.len()
            + BIN_EXT_BYTES
            + 4
            + self.row_sumcheck.len() * (2 * BIN_EXT_BYTES)
            + BIN_EXT_BYTES
            + 4
            + self.z_blind.len() * BIN_EXT_BYTES
            + 8
            + 4
            + self.opened_cols.len() * GF2_64::BYTES
            + 4
            + self.opened_salts.len()
            + 1
            + 4
            + self.siblings.len()
    }

    pub fn write_into(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(Self::WIRE_TAG);
        out.extend_from_slice(&self.mask_sum.to_bytes());
        out.extend_from_slice(&(self.row_sumcheck.len() as u32).to_le_bytes());
        for [c0, c2] in &self.row_sumcheck {
            out.extend_from_slice(&c0.to_bytes());
            out.extend_from_slice(&c2.to_bytes());
        }
        out.extend_from_slice(&self.s_omega.to_bytes());
        out.extend_from_slice(&(self.z_blind.len() as u32).to_le_bytes());
        for e in &self.z_blind {
            out.extend_from_slice(&e.to_bytes());
        }
        out.extend_from_slice(&self.pow_nonce.to_le_bytes());
        out.extend_from_slice(&(self.opened_cols.len() as u32).to_le_bytes());
        for w in &self.opened_cols {
            out.extend_from_slice(&w.to_bytes());
        }
        out.extend_from_slice(&(self.opened_salts.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.opened_salts);
        out.push(self.digest_bytes);
        let db = self.digest_bytes.max(1) as usize;
        let num_sibs = self.siblings.len() / db;
        out.extend_from_slice(&(num_sibs as u32).to_le_bytes());
        out.extend_from_slice(&self.siblings);
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.byte_len());
        self.write_into(&mut out);
        out
    }

    pub fn read_from(input: &mut &[u8]) -> Option<Self> {
        fn take<'a>(inp: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
            let (head, tail) = inp.split_at_checked(n)?;
            *inp = tail;
            Some(head)
        }
        fn take_u32(inp: &mut &[u8]) -> Option<usize> {
            Some(u32::from_le_bytes(take(inp, 4)?.try_into().ok()?) as usize)
        }
        fn take_ext(inp: &mut &[u8]) -> Option<BinExt> {
            Some(BinExt::from_bytes(take(inp, BIN_EXT_BYTES)?.try_into().ok()?))
        }
        fn checked_count(inp: &mut &[u8], limit: usize, item_bytes: usize) -> Option<usize> {
            let n = take_u32(inp)?;
            (n <= limit && n <= inp.len() / item_bytes).then_some(n)
        }

        if take(input, 4)? != Self::WIRE_TAG {
            return None;
        }
        let mask_sum = take_ext(input)?;
        let n_sc = checked_count(input, 64, 2 * BIN_EXT_BYTES)?;
        let mut row_sumcheck = Vec::with_capacity(n_sc);
        for _ in 0..n_sc {
            row_sumcheck.push([take_ext(input)?, take_ext(input)?]);
        }
        let s_omega = take_ext(input)?;
        let n_z = checked_count(input, 1 << MAX_LOG_ROW_COLS, BIN_EXT_BYTES)?;
        let mut z_blind = Vec::with_capacity(n_z);
        for _ in 0..n_z {
            z_blind.push(take_ext(input)?);
        }
        let pow_nonce = u64::from_le_bytes(take(input, 8)?.try_into().ok()?);
        let n_cols = checked_count(input, 1 << 24, GF2_64::BYTES)?;
        let mut opened_cols = Vec::with_capacity(n_cols);
        for _ in 0..n_cols {
            opened_cols.push(GF2_64::from_bytes(take(input, GF2_64::BYTES)?.try_into().ok()?));
        }
        let n_salt = checked_count(input, 1 << 24, 1)?;
        let opened_salts = take(input, n_salt)?.to_vec();
        let digest_bytes = take(input, 1)?[0];
        if digest_bytes != DIGEST32_BYTES as u8 && digest_bytes != BIN_DIGEST_BYTES as u8 {
            return None;
        }
        let db = digest_bytes as usize;
        let n_sibs = checked_count(input, 1 << 20, db)?;
        let siblings = take(input, n_sibs * db)?.to_vec();
        Some(Self {
            mask_sum,
            row_sumcheck,
            s_omega,
            z_blind,
            pow_nonce,
            opened_cols,
            opened_salts,
            digest_bytes,
            siblings,
        })
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut inp = bytes;
        let proof = Self::read_from(&mut inp)?;
        inp.is_empty().then_some(proof)
    }
}

/// Commit a `GF2_64` vector `msg` into a single 1-level `ZK-Ligero(GF2^64)` Octopus Merkle tree,
/// delegating batched LCH row encoding (`total_rows` rows of length `row_cols` -> `2^d` codewords)
/// to `encode_rows` (e.g. a hardware Vulkan WMMA encoder).
pub fn commit_ligero_with_encoder<E, F>(
    params: &ZkLigeroParams,
    msg: &[GF2_64],
    rng: &mut XofRng,
    encode_rows: F,
) -> Result<(ZkLigeroCommitment, ZkLigeroState), E>
where
    E: From<ZkLigeroError>,
    F: FnOnce(&[&[GF2_64]], usize) -> Result<Vec<Vec<GF2_64>>, E>,
{
    commit_ligero_salted(params, msg, rng, encode_rows, LeafSalt::Fresh)
}

/// Where the leaf salts come from: fresh from the prover's generator, or (tests only) all zero,
/// which is the unsalted construction the salt exists to repair.
#[derive(Clone, Copy, PartialEq, Eq)]
enum LeafSalt {
    Fresh,
    #[cfg(test)]
    Zero,
}

fn commit_ligero_salted<E, F>(
    params: &ZkLigeroParams,
    msg: &[GF2_64],
    rng: &mut XofRng,
    encode_rows: F,
    salt_source: LeafSalt,
) -> Result<(ZkLigeroCommitment, ZkLigeroState), E>
where
    E: From<ZkLigeroError>,
    F: FnOnce(&[&[GF2_64]], usize) -> Result<Vec<Vec<GF2_64>>, E>,
{
    if msg.len() != params.msg_len {
        return Err(ZkLigeroError::Shape.into());
    }
    let q = params.queries;
    let row_cols = params.row_cols;
    let data_cols = params.data_cols;
    let g_off = q + data_cols;

    let mut m_rows = Vec::with_capacity(params.num_rows);
    for r in 0..params.num_rows {
        let mut row = vec![GF2_64::ZERO; row_cols];
        if r >= params.msg_rows {
            m_rows.push(row);
            continue;
        }
        for slot in &mut row[..q] {
            *slot = GF2_64(rng.next_u64());
        }
        let start = r * data_cols;
        if start < msg.len() {
            let take = data_cols.min(msg.len() - start);
            row[q..q + take].copy_from_slice(&msg[start..start + take]);
        }
        m_rows.push(row);
    }

    let row_mask = RowSumcheckMask::random(params.log_r, rng);
    let mut m_g = vec![GF2_64::ZERO; row_cols];
    for slot in &mut m_g[..q] {
        *slot = GF2_64(rng.next_u64());
    }
    row_mask.write_into_row(&mut m_g[g_off..row_cols]);

    let omega: Vec<BinExt> = (0..row_cols)
        .map(|_| BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64()))))
        .collect();
    let mut omega_limbs = vec![vec![GF2_64::ZERO; row_cols]; 5];
    for (c, w) in omega.iter().enumerate() {
        for limb in 0..5 {
            omega_limbs[limb][c] = w.0[limb];
        }
    }
    if params.salt_bytes != params.profile.salt_bytes() {
        return Err(ZkLigeroError::Shape.into());
    }
    let mut salts = vec![0u8; params.code_cols * params.salt_bytes];
    if salt_source == LeafSalt::Fresh {
        rng.fill(&mut salts);
    }

    let d = params.log_code_cols();
    let total_rows = params.total_rows();
    let mut row_refs: Vec<&[GF2_64]> = Vec::with_capacity(total_rows);
    for row in &m_rows[..params.msg_rows] {
        row_refs.push(row.as_slice());
    }
    row_refs.push(m_g.as_slice());
    for limb in &omega_limbs {
        row_refs.push(limb.as_slice());
    }
    let code_rows = encode_rows(&row_refs, d)?;
    if code_rows.len() != total_rows || code_rows.iter().any(|r| r.len() != params.code_cols) {
        return Err(ZkLigeroError::Shape.into());
    }

    let tree = LigeroMerkle::from_columns(params.profile, &code_rows, params.code_cols, &salts);
    let commitment = ZkLigeroCommitment { profile: params.profile, root: tree.root() };
    let state = ZkLigeroState {
        params: params.clone(),
        commitment,
        m_rows,
        m_g,
        row_mask,
        omega,
        code_rows,
        salts,
        tree,
    };
    Ok((commitment, state))
}

/// Commit a `GF2_64` vector `msg` into a single 1-level `ZK-Ligero(GF2^64)` Octopus Merkle tree.
pub fn commit_ligero(
    params: &ZkLigeroParams,
    msg: &[GF2_64],
    rng: &mut XofRng,
) -> Result<(ZkLigeroCommitment, ZkLigeroState), ZkLigeroError> {
    commit_ligero_with_encoder(params, msg, rng, |rows, d| Ok(encode_ligero_rows_cpu(rows, d)))
}

fn bind_ligero_header(
    params: &ZkLigeroParams,
    commitment: &ZkLigeroCommitment,
    claim: BinExt,
    t: &mut BinTranscript,
) {
    t.absorb_header(b"zkligero/params", &params.descriptor());
    commitment.root.absorb_into(t, b"zkligero/root");
    t.absorb_ext(b"zkligero/claim", &[claim]);
}

fn sample_column_indices(params: &ZkLigeroParams, t: &mut BinTranscript) -> Vec<usize> {
    let bits = params.log_code_cols();
    debug_assert!(params.queries <= params.code_cols);
    let mut seen = BTreeSet::new();
    while seen.len() < params.queries {
        seen.insert(t.challenge_index(bits));
    }
    seen.into_iter().collect()
}

/// Build `w_col` (supported on `queries .. queries + data_cols`) by folding `weights` with `eq_r`.
fn build_w_col(params: &ZkLigeroParams, weights: &[BinExt], eq_r: &[BinExt]) -> Vec<BinExt> {
    let mut w_col = vec![BinExt::ZERO; params.row_cols];
    let q = params.queries;
    let data_cols = params.data_cols;
    for (r, &er) in eq_r.iter().enumerate() {
        if er == BinExt::ZERO {
            continue;
        }
        let start = r * data_cols;
        if start >= weights.len() {
            break;
        }
        let take = data_cols.min(weights.len() - start);
        mul_add_slice(er, &weights[start..start + take], &mut w_col[q..q + take]);
    }
    w_col
}

/// Open `<msg, weights> = claim` where `weights` has already been bound to `t` by the caller
/// (e.g. [`ZkTraceBitPcs`]). Consumes `state` so a commitment is opened at most once.
pub(crate) fn open_ligero_bound(
    state: ZkLigeroState,
    weights: &[BinExt],
    claim: BinExt,
    t: &mut BinTranscript,
) -> Result<ZkLigeroProof, ZkLigeroError> {
    let params = state.params;
    if weights.len() != params.msg_len {
        return Err(ZkLigeroError::Shape);
    }
    bind_ligero_header(&params, &state.commitment, claim, t);

    let q = params.queries;
    let data_cols = params.data_cols;
    let g_off = q + data_cols;

    // 1. Masked partial row sumcheck over `x in {0, 1}^{log_r}` on `<M~(x), W~(x)> + lambda_sc * g(x)`.
    let mask_sum = state.row_mask.hypercube_sum();
    t.absorb_ext(b"zkligero/mask-sum", &[mask_sum]);
    let lambda_sc = t.challenge_ext();
    let mut running = claim ^ (lambda_sc * mask_sum);

    // Prepare row-wise `W` slices (length `num_rows` x `data_cols`).
    let mut w_rows: Vec<Vec<BinExt>> = (0..params.num_rows)
        .map(|r| {
            let mut row = vec![BinExt::ZERO; data_cols];
            let start = r * data_cols;
            if start < weights.len() {
                let take = data_cols.min(weights.len() - start);
                row[..take].copy_from_slice(&weights[start..start + take]);
            }
            row
        })
        .collect();

    let mut row_sumcheck = Vec::with_capacity(params.log_r);
    let mut r_row = Vec::with_capacity(params.log_r);
    let mut prefix = BinExt::ONE;

    // Round 0: `m_rows` is in `GF2_64` (zero-alloc SIMD `pair_dot_diff_gf64`).
    let [c0_0, c2_0] = {
        let half = params.num_rows / 2;
        par::fold_range(
            half,
            4,
            || [BinExt::ZERO; 2],
            |[a0, a2], j| {
                let m0 = &state.m_rows[2 * j][q..q + data_cols];
                let m1 = &state.m_rows[2 * j + 1][q..q + data_cols];
                let [p0, p2] = pair_dot_diff_gf64(&w_rows[2 * j], &w_rows[2 * j + 1], m0, m1);
                [a0 ^ p0, a2 ^ p2]
            },
            |[x0, x2], [y0, y2]| [x0 ^ y0, x2 ^ y2],
        )
    };
    let c0_0 = c0_0 ^ (lambda_sc * prefix * state.row_mask.a0[0]);
    let c2_0 = c2_0 ^ (lambda_sc * prefix * state.row_mask.a2[0]);
    t.absorb_ext(b"zkligero/row-sc", &[c0_0, c2_0]);
    let r0 = t.challenge_ext();
    let c1_0 = running ^ c2_0;
    running = c0_0 ^ (r0 * (c1_0 ^ (r0 * c2_0)));
    row_sumcheck.push([c0_0, c2_0]);
    r_row.push(r0);
    prefix *= r0;

    // Fold round 0 into `BinExt` rows using fused SIMD slice kernels.
    let mut m_cur: Vec<Vec<BinExt>> = par::map_range(params.num_rows / 2, 2, |j| {
        let mut out = vec![BinExt::ZERO; data_cols];
        fold_pair_gf64_slice(
            &state.m_rows[2 * j][q..q + data_cols],
            &state.m_rows[2 * j + 1][q..q + data_cols],
            r0,
            &mut out,
        );
        out
    });
    w_rows = par::map_range(params.num_rows / 2, 2, |j| {
        let mut out = vec![BinExt::ZERO; data_cols];
        fold_pair_slice(&w_rows[2 * j], &w_rows[2 * j + 1], r0, &mut out);
        out
    });

    for k in 1..params.log_r {
        let half = m_cur.len() / 2;
        let [mut c0, mut c2] = par::fold_range(
            half,
            4,
            || [BinExt::ZERO; 2],
            |[a0, a2], j| {
                let [p0, p2] = pair_dot_diff(&w_rows[2 * j], &w_rows[2 * j + 1], &m_cur[2 * j], &m_cur[2 * j + 1]);
                [a0 ^ p0, a2 ^ p2]
            },
            |[x0, x2], [y0, y2]| [x0 ^ y0, x2 ^ y2],
        );
        c0 ^= lambda_sc * prefix * state.row_mask.a0[k];
        c2 ^= lambda_sc * prefix * state.row_mask.a2[k];
        t.absorb_ext(b"zkligero/row-sc", &[c0, c2]);
        let rk = t.challenge_ext();
        let c1 = running ^ c2;
        running = c0 ^ (rk * (c1 ^ (rk * c2)));
        row_sumcheck.push([c0, c2]);
        r_row.push(rk);
        prefix *= rk;

        m_cur = par::map_range(half, 2, |j| {
            let mut out = vec![BinExt::ZERO; data_cols];
            fold_pair_slice(&m_cur[2 * j], &m_cur[2 * j + 1], rk, &mut out);
            out
        });
        w_rows = par::map_range(half, 2, |j| {
            let mut out = vec![BinExt::ZERO; data_cols];
            fold_pair_slice(&w_rows[2 * j], &w_rows[2 * j + 1], rk, &mut out);
            out
        });
    }
    let _v_sc = running;
    let eq_r = eq_table(&r_row);

    // 2. Bivariate `(tau, beta)` zero-extra-row check (exact HVZK: `tau` before `s_omega`, then `beta`).
    let tau = t.challenge_ext();
    let mut w_comb = vec![BinExt::ZERO; params.row_cols];
    w_comb[q..g_off].copy_from_slice(&w_rows[0]);
    RowSumcheckMask::eval_weights(&r_row, &mut w_comb[g_off..params.row_cols]);
    let tau_lambda = tau * lambda_sc;
    for slot in &mut w_comb[g_off..params.row_cols] {
        *slot *= tau_lambda;
    }

    let s_omega = dot(&state.omega, &w_comb);
    t.absorb_ext(b"zkligero/s-omega", &[s_omega]);
    let beta = t.challenge_ext();

    // `z_blind = tau * (eq(r_row)^T M) + M_g + beta * omega` across all `row_cols`.
    let mut z_blind = vec![BinExt::ZERO; params.row_cols];
    // Pad columns `0..q`: compute `eq(r_row)^T M` directly from `m_rows`.
    for (r, &er) in eq_r.iter().enumerate() {
        let ter = tau * er;
        for c in 0..q {
            z_blind[c] ^= ter.mul_gf64(state.m_rows[r][c]);
        }
    }
    // Data columns `q..g_off`: reuse folded `m_cur[0]`.
    for c in 0..data_cols {
        z_blind[q + c] = tau * m_cur[0][c];
    }
    // Add `M_g` and `beta * omega` across every column.
    for c in 0..params.row_cols {
        z_blind[c] ^= BinExt::from_gf64(state.m_g[c]) ^ (beta * state.omega[c]);
    }
    debug_assert_eq!(dot(&z_blind, &w_comb), (tau * _v_sc) ^ (beta * s_omega));

    t.absorb_ext(b"zkligero/z-blind", &z_blind);

    // 3. 20-bit PoW grinding, then sample `queries` distinct columns and open Merkle tree.
    let pow_seed = squeeze_pow_seed(t);
    let pow_nonce = grind_pow(&pow_seed, params.grind_bits);
    t.absorb_word(b"zkligero/pow-nonce", pow_nonce);

    let indices = sample_column_indices(&params, t);
    let total_rows = params.total_rows();
    let mut opened_cols = Vec::with_capacity(indices.len() * total_rows);
    for &j in &indices {
        for row in &state.code_rows {
            opened_cols.push(row[j]);
        }
    }
    let sb = params.salt_bytes;
    let mut opened_salts = Vec::with_capacity(indices.len() * sb);
    for &j in &indices {
        opened_salts.extend_from_slice(&state.salts[j * sb..(j + 1) * sb]);
    }
    let siblings = state.tree.open(&indices);
    Ok(ZkLigeroProof {
        mask_sum,
        row_sumcheck,
        s_omega,
        z_blind,
        pow_nonce,
        opened_cols,
        opened_salts,
        digest_bytes: params.digest_bytes as u8,
        siblings,
    })
}

/// Standalone `ZkLigero` opening: binds `weights` to the transcript before invoking [`open_ligero_bound`].
pub fn open_ligero(
    state: ZkLigeroState,
    weights: &[BinExt],
    claim: BinExt,
    t: &mut BinTranscript,
) -> Result<ZkLigeroProof, ZkLigeroError> {
    if weights.len() != state.params.msg_len {
        return Err(ZkLigeroError::Shape);
    }
    t.absorb_ext(b"zkligero/weights", weights);
    open_ligero_bound(state, weights, claim, t)
}

/// Verify a `ZkLigero` opening where the caller already bound `weights` to `t`.
pub(crate) fn verify_ligero_bound(
    params: &ZkLigeroParams,
    commitment: &ZkLigeroCommitment,
    weights: &[BinExt],
    claim: BinExt,
    proof: &ZkLigeroProof,
    t: &mut BinTranscript,
) -> Result<(), ZkLigeroError> {
    if commitment.profile != params.profile || commitment.root.profile() != params.profile {
        return Err(ZkLigeroError::ProfileMismatch);
    }
    if weights.len() != params.msg_len
        || proof.row_sumcheck.len() != params.log_r
        || proof.z_blind.len() != params.row_cols
        || proof.opened_cols.len() != params.queries * params.total_rows()
        || params.salt_bytes != params.profile.salt_bytes()
        || proof.opened_salts.len() != params.queries * params.salt_bytes
        || proof.digest_bytes as usize != params.digest_bytes
    {
        return Err(ZkLigeroError::Shape);
    }
    bind_ligero_header(params, commitment, claim, t);

    // 1. Replay masked partial row sumcheck.
    t.absorb_ext(b"zkligero/mask-sum", &[proof.mask_sum]);
    let lambda_sc = t.challenge_ext();
    let mut running = claim ^ (lambda_sc * proof.mask_sum);
    let mut r_row = Vec::with_capacity(params.log_r);
    for &[c0, c2] in &proof.row_sumcheck {
        t.absorb_ext(b"zkligero/row-sc", &[c0, c2]);
        let r = t.challenge_ext();
        let c1 = running ^ c2;
        running = c0 ^ (r * (c1 ^ (r * c2)));
        r_row.push(r);
    }
    let v_sc = running;
    let eq_r = eq_table(&r_row);

    // 2. Bivariate `(tau, beta)` inner-product check.
    let tau = t.challenge_ext();
    t.absorb_ext(b"zkligero/s-omega", &[proof.s_omega]);
    let beta = t.challenge_ext();
    t.absorb_ext(b"zkligero/z-blind", &proof.z_blind);

    let pow_seed = squeeze_pow_seed(t);
    if !pow_ok(&pow_seed, proof.pow_nonce, params.grind_bits) {
        return Err(ZkLigeroError::Pow);
    }
    t.absorb_word(b"zkligero/pow-nonce", proof.pow_nonce);

    let mut w_comb = build_w_col(params, weights, &eq_r);
    let g_off = params.queries + params.data_cols;
    RowSumcheckMask::eval_weights(&r_row, &mut w_comb[g_off..params.row_cols]);
    let tau_lambda = tau * lambda_sc;
    for slot in &mut w_comb[g_off..params.row_cols] {
        *slot *= tau_lambda;
    }

    if dot(&proof.z_blind, &w_comb) != ((tau * v_sc) ^ (beta * proof.s_omega)) {
        return Err(ZkLigeroError::InnerProduct);
    }

    // 3. Encode `z_blind` and verify proximity + Merkle authentication on `queries` distinct columns.
    let indices = sample_column_indices(params, t);
    let d = params.log_code_cols();
    let subs = LchSubspaces::new(d, params.log_c);
    let enc_z = additive_fft_ext(&proof.z_blind, d, &subs);

    let total_rows = params.total_rows();
    for (k, &j) in indices.iter().enumerate() {
        let col = &proof.opened_cols[k * total_rows..(k + 1) * total_rows];
        let rows = params.msg_rows;
        let m_fold_j = dot_gf64(&eq_r[..rows], &col[..rows]);
        let m_g_j = BinExt::from_gf64(col[rows]);
        let omega_j = BinExt([col[rows + 1], col[rows + 2], col[rows + 3], col[rows + 4], col[rows + 5]]);
        let rhs = (tau * m_fold_j) ^ m_g_j ^ (beta * omega_j);
        if enc_z[j] != rhs {
            return Err(ZkLigeroError::CodewordConsistency);
        }
    }

    if !verify_merkle_columns(
        commitment.root,
        d,
        &indices,
        &proof.opened_cols,
        total_rows,
        &proof.opened_salts,
        params.salt_bytes,
        &proof.siblings,
    ) {
        return Err(ZkLigeroError::Merkle);
    }
    Ok(())
}

/// Standalone `ZkLigero` verification matching [`open_ligero`].
pub fn verify_ligero(
    params: &ZkLigeroParams,
    commitment: &ZkLigeroCommitment,
    weights: &[BinExt],
    claim: BinExt,
    proof: &ZkLigeroProof,
    t: &mut BinTranscript,
) -> Result<(), ZkLigeroError> {
    if weights.len() != params.msg_len {
        return Err(ZkLigeroError::Shape);
    }
    t.absorb_ext(b"zkligero/weights", weights);
    verify_ligero_bound(params, commitment, weights, claim, proof, t)
}

// ================================================================================================
// Subfield-Committed `GF(2^64)` Frigo–shelat (`ePrint 2026/2770`) Trace Bit-Packing (`ZkTraceBitPcs`)
// ================================================================================================

/// Linear query combining `p_otp` (optional scalar coefficient) and `MaskBank` slots:
/// `p_otp_coeff * p_otp + sum_{(slot, coeff)} coeff * mask_bank[slot] = value`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraceLinearQuery {
    pub p_otp_coeff: BinExt,
    pub mask_terms: Vec<(usize, BinExt)>,
    pub value: BinExt,
}

impl From<SparseQuery> for TraceLinearQuery {
    fn from(q: SparseQuery) -> Self {
        Self { p_otp_coeff: BinExt::ZERO, mask_terms: q.terms, value: q.value }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkTraceParams {
    pub profile: BinZkProfile,
    /// Number of data bit variables (`>= 6`, so `data_words = 2^(bit_vars - 6)`).
    pub bit_vars: usize,
    /// Number of sparse `b = 1` blinding prefix words (`0 <= blind_words <= data_words`).
    pub blind_words: usize,
    /// Number of `BinExt` mask slots stored in the unified commitment.
    pub num_masks: usize,
    pub ligero: ZkLigeroParams,
}

impl ZkTraceParams {
    pub fn new(
        bit_vars: usize,
        blind_words: usize,
        num_masks: usize,
        profile: BinZkProfile,
    ) -> Result<Self, ZkLigeroError> {
        if !(6..=40).contains(&bit_vars) {
            return Err(ZkLigeroError::Size);
        }
        let data_words = 1usize << (bit_vars - 6);
        if blind_words > data_words {
            return Err(ZkLigeroError::Size);
        }
        let msg_len = data_words
            .checked_add(blind_words)
            .and_then(|x| x.checked_add(320 + 5 + 5 + 5))
            .and_then(|x| x.checked_add(num_masks.checked_mul(5)?))
            .ok_or(ZkLigeroError::Size)?;
        let ligero = ZkLigeroParams::new(msg_len, profile)?;
        Ok(Self { profile, bit_vars, blind_words, num_masks, ligero })
    }

    #[inline]
    pub const fn data_words(&self) -> usize {
        1usize << (self.bit_vars - 6)
    }

    #[inline]
    const fn off_blind(&self) -> usize {
        self.data_words()
    }

    #[inline]
    const fn off_t(&self) -> usize {
        self.data_words() + self.blind_words
    }

    #[inline]
    const fn off_r(&self) -> usize {
        self.off_t() + 320
    }

    #[inline]
    const fn off_b(&self) -> usize {
        self.off_r() + 5
    }

    #[inline]
    const fn off_p(&self) -> usize {
        self.off_b() + 5
    }

    #[inline]
    const fn off_masks(&self) -> usize {
        self.off_p() + 5
    }

    pub fn descriptor(&self) -> Vec<u8> {
        let mut out = b"dsig-zktrace/v1".to_vec();
        out.push(self.profile.id());
        for x in [self.bit_vars, self.blind_words, self.num_masks] {
            out.extend_from_slice(&(x as u64).to_le_bytes());
        }
        out.extend_from_slice(&self.ligero.descriptor());
        out
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZkTraceCommitment(pub ZkLigeroCommitment);

impl ZkTraceCommitment {
    #[inline]
    pub const fn profile(&self) -> BinZkProfile {
        self.0.profile
    }

    #[inline]
    pub fn root_bytes(&self) -> &[u8] {
        self.0.root_bytes()
    }
}

pub struct ZkTraceState {
    params: ZkTraceParams,
    commitment: ZkTraceCommitment,
    data_words: Vec<u64>,
    blind_words: Vec<u64>,
    t_trace: [GF2_64; 320],
    r_trace: BinExt,
    p_otp: BinExt,
    ligero: ZkLigeroState,
}

impl ZkTraceState {
    #[inline]
    pub fn params(&self) -> &ZkTraceParams {
        &self.params
    }

    #[inline]
    pub fn commitment(&self) -> ZkTraceCommitment {
        self.commitment
    }

    /// The uniform one-time pad `p_otp` committed inside this state, used by callers (such as
    /// `ZkSpine`) to mask `mu = m~(z)` as `mu_blind = mu + p_otp`.
    #[inline]
    pub const fn p_otp(&self) -> BinExt {
        self.p_otp
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkTraceProof {
    /// 320 trace-zero elements `U[k] = sum_i Q_{i,k} X_i + alpha[k%64] p_otp[k/64] + rho*c_k + t[k]^2 + t[k]`.
    pub u_trace: [GF2_64; 320],
    /// Blinded random linear combination `a_trace = r + sum_k delta[k] * t[k]`.
    pub a_trace: BinExt,
    /// Single unified 1-level `ZK-Ligero(GF2^64)` opening.
    pub ligero: ZkLigeroProof,
}

impl ZkTraceProof {
    const WIRE_TAG: &'static [u8; 4] = b"ZKT1";

    pub fn byte_len(&self) -> usize {
        Self::WIRE_TAG.len() + 320 * GF2_64::BYTES + BIN_EXT_BYTES + self.ligero.byte_len()
    }

    pub fn write_into(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(Self::WIRE_TAG);
        for u in &self.u_trace {
            out.extend_from_slice(&u.to_bytes());
        }
        out.extend_from_slice(&self.a_trace.to_bytes());
        self.ligero.write_into(out);
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.byte_len());
        self.write_into(&mut out);
        out
    }

    pub fn read_from(input: &mut &[u8]) -> Option<Self> {
        let (tag, rest) = input.split_at_checked(4)?;
        if tag != Self::WIRE_TAG {
            return None;
        }
        let (u_bytes, rest) = rest.split_at_checked(320 * GF2_64::BYTES)?;
        let mut u_trace = [GF2_64::ZERO; 320];
        for (slot, chunk) in u_trace.iter_mut().zip(u_bytes.chunks_exact(GF2_64::BYTES)) {
            *slot = GF2_64::from_bytes(chunk.try_into().ok()?);
        }
        let (a_bytes, mut rest) = rest.split_at_checked(BIN_EXT_BYTES)?;
        let a_trace = BinExt::from_bytes(a_bytes.try_into().ok()?);
        let ligero = ZkLigeroProof::read_from(&mut rest)?;
        *input = rest;
        Some(Self { u_trace, a_trace, ligero })
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut inp = bytes;
        let proof = Self::read_from(&mut inp)?;
        inp.is_empty().then_some(proof)
    }
}

/// Commit packed bit-table words, optional sparse `b = 1` blinding prefix, trace masks, `(r, r^2)`,
/// `p_otp`, and `mask_bank` values in ONE unified `ZkLigero` tree using a custom batched row encoder.
pub fn commit_trace_with_encoder<E, F>(
    params: &ZkTraceParams,
    data_words: &[u64],
    blind_words: &[u64],
    mask_bank: &[BinExt],
    rng: &mut XofRng,
    encode_rows: F,
) -> Result<(ZkTraceCommitment, ZkTraceState), E>
where
    E: From<ZkLigeroError>,
    F: FnOnce(&[&[GF2_64]], usize) -> Result<Vec<Vec<GF2_64>>, E>,
{
    if data_words.len() != params.data_words()
        || blind_words.len() != params.blind_words
        || mask_bank.len() != params.num_masks
    {
        return Err(ZkLigeroError::Shape.into());
    }
    let t_trace: [GF2_64; 320] = core::array::from_fn(|_| GF2_64(rng.next_u64()));
    let r_trace = BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())));
    let b_trace = r_trace.square();
    let p_otp = BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())));

    let mut flat = Vec::with_capacity(params.ligero.msg_len);
    flat.extend(data_words.iter().map(|&w| GF2_64(w)));
    flat.extend(blind_words.iter().map(|&w| GF2_64(w)));
    flat.extend_from_slice(&t_trace);
    flat.extend_from_slice(&r_trace.0);
    flat.extend_from_slice(&b_trace.0);
    flat.extend_from_slice(&p_otp.0);
    for m in mask_bank {
        flat.extend_from_slice(&m.0);
    }
    debug_assert_eq!(flat.len(), params.ligero.msg_len);

    let (ligero_com, ligero_state) = commit_ligero_with_encoder(&params.ligero, &flat, rng, encode_rows)?;
    let commitment = ZkTraceCommitment(ligero_com);
    let state = ZkTraceState {
        params: params.clone(),
        commitment,
        data_words: data_words.to_vec(),
        blind_words: blind_words.to_vec(),
        t_trace,
        r_trace,
        p_otp,
        ligero: ligero_state,
    };
    Ok((commitment, state))
}

/// Commit packed bit-table words, optional sparse `b = 1` blinding prefix, trace masks, `(r, r^2)`,
/// `p_otp`, and `mask_bank` values in ONE unified `ZkLigero` tree.
pub fn commit_trace(
    params: &ZkTraceParams,
    data_words: &[u64],
    blind_words: &[u64],
    mask_bank: &[BinExt],
    rng: &mut XofRng,
) -> Result<(ZkTraceCommitment, ZkTraceState), ZkLigeroError> {
    commit_trace_with_encoder(params, data_words, blind_words, mask_bank, rng, |rows, d| {
        Ok(encode_ligero_rows_cpu(rows, d))
    })
}

fn validate_trace_inputs(
    params: &ZkTraceParams,
    z: &[BinExt],
    extra_queries: &[TraceLinearQuery],
) -> Result<bool, ZkLigeroError> {
    let has_top = if z.len() == params.bit_vars {
        if params.blind_words != 0 {
            return Err(ZkLigeroError::Shape);
        }
        false
    } else if z.len() == params.bit_vars + 1 {
        true
    } else {
        return Err(ZkLigeroError::Shape);
    };
    for q in extra_queries {
        if q.mask_terms.iter().any(|&(slot, _)| slot >= params.num_masks) {
            return Err(ZkLigeroError::Shape);
        }
    }
    Ok(has_top)
}

fn bind_trace_statement(
    params: &ZkTraceParams,
    commitment: &ZkTraceCommitment,
    z: &[BinExt],
    mu_blind: BinExt,
    extra_queries: &[TraceLinearQuery],
    t: &mut BinTranscript,
) {
    t.absorb_header(b"zktrace/params", &params.descriptor());
    commitment.0.root.absorb_into(t, b"zktrace/root");
    t.absorb_ext(b"zktrace/z", z);
    t.absorb_ext(b"zktrace/mu-blind", &[mu_blind]);
    t.absorb_count(b"zktrace/num-extra", extra_queries.len());
    for q in extra_queries {
        t.absorb_ext(b"zktrace/extra-p", &[q.p_otp_coeff, q.value]);
        let mut buf = Vec::with_capacity(1 + 6 * q.mask_terms.len());
        buf.push(q.mask_terms.len() as u64);
        for &(slot, coeff) in &q.mask_terms {
            buf.push(slot as u64);
            buf.extend(coeff.0.iter().map(|c| c.0));
        }
        t.absorb_words(b"zktrace/extra-terms", &buf);
    }
}

/// Compute the 64 lane evaluations `lanes[v] = sum_i bit_v(X_i) * w_i` across `data_words`
/// (weighted by `scale_data * eq(z_hi, i)`) and `blind_words` (weighted by `scale_blind * eq(z_hi, y)`).
fn compute_weighted_lanes(
    data_words: &[u64],
    blind_words: &[u64],
    z_hi: &[BinExt],
    scale_data: BinExt,
    scale_blind: BinExt,
) -> [BinExt; 64] {
    let mut out = if scale_data != BinExt::ZERO {
        let mut s = crate::zk_bitpcs::lanes(data_words, z_hi);
        for slot in &mut s {
            *slot *= scale_data;
        }
        s
    } else {
        [BinExt::ZERO; 64]
    };
    if !blind_words.is_empty() && scale_blind != BinExt::ZERO {
        let eq_hi = StreamingEq::new(z_hi);
        for (y, &w) in blind_words.iter().enumerate() {
            if w == 0 {
                continue;
            }
            let wy = scale_blind * eq_hi.eval_at(y);
            if wy == BinExt::ZERO {
                continue;
            }
            let mut bits = w;
            while bits != 0 {
                let v = bits.trailing_zeros() as usize;
                out[v] ^= wy;
                bits &= bits - 1;
            }
        }
    }
    out
}

/// Fast `lanes` + bit-transpose computation of `S[k] = sum_{i=0..L-1} Q_{i, k} * X_i` (`k = 0..320`),
/// where `Q_{i, k} = sum_{u=0..63} bit_k(eq_lo[u] * w_i) * alpha[u]`:
/// `S[k] = sum_{u=0..63} alpha[u] * (sum_{v=0..63} bit_k(eq_lo[u] * lanes[v]) * X^v)`.
fn compute_trace_sums_fast(eq_lo: &[BinExt], lanes: &[BinExt; 64]) -> [GF2_64; 320] {
    debug_assert_eq!(eq_lo.len(), 64);
    let alpha = dual_basis();
    par::fold_range(
        64,
        4,
        || [GF2_64::ZERO; 320],
        |mut acc, u| {
            let eu = eq_lo[u];
            if eu == BinExt::ZERO {
                return acc;
            }
            let au = alpha[u];
            let mut col_words = [0u64; 320];
            for (v, &lv) in lanes.iter().enumerate() {
                if lv == BinExt::ZERO {
                    continue;
                }
                let prod = eu * lv;
                let v_bit = 1u64 << v;
                for limb in 0..5 {
                    let mut bits = prod.0[limb].0;
                    let base = 64 * limb;
                    while bits != 0 {
                        let b = bits.trailing_zeros() as usize;
                        col_words[base + b] |= v_bit;
                        bits &= bits - 1;
                    }
                }
            }
            for k in 0..320 {
                if col_words[k] != 0 {
                    acc[k] ^= au * GF2_64(col_words[k]);
                }
            }
            acc
        },
        |mut a, b| {
            for k in 0..320 {
                a[k] ^= b[k];
            }
            a
        },
    )
}

/// Build the 320-element `GF(2)`-linear map table `K[0..320]` such that for every `w in BinExt`,
/// `sum_{m=0..319} bit_m(w) * K[m] == sum_{k=0..319} gamma[k] * Q_k(w)`, where
/// `Q_k(w) = sum_{u=0..63} bit_k(eq_lo[u] * w) * alpha[u]`.
fn build_psi_lut(eq_lo: &[BinExt], gamma: &[BinExt; 320]) -> PhiLut {
    debug_assert_eq!(eq_lo.len(), 64);
    let alpha = dual_basis();
    let phi_gamma = PhiLut::new(gamma);
    let k_tab = par::fold_range(
        64,
        4,
        || [BinExt::ZERO; 320],
        |mut acc, u| {
            let eu = eq_lo[u];
            if eu == BinExt::ZERO {
                return acc;
            }
            let au = alpha[u];
            let mut base_y = eu;
            for d in 0..5 {
                let mut cur = base_y;
                let off = 64 * d;
                for b in 0..64 {
                    acc[off + b] ^= phi_gamma.apply(cur).mul_gf64(au);
                    cur = mul_x_ext(cur);
                }
                base_y = mul_y(base_y);
            }
            acc
        },
        |mut a, b| {
            for m in 0..320 {
                a[m] ^= b[m];
            }
            a
        },
    );
    PhiLut::new(&k_tab)
}

/// Build the single merged linear query `(W_total, s_total)` over the unified `ZkLigero` vector.
#[allow(clippy::too_many_arguments)]
fn build_trace_ligero_query(
    params: &ZkTraceParams,
    z: &[BinExt],
    has_top: bool,
    mu_blind: BinExt,
    u_trace: &[GF2_64; 320],
    delta: &[BinExt],
    gamma: &[BinExt; 320],
    a_trace: BinExt,
    eta_trace: BinExt,
    eta_masks: BinExt,
    extra_queries: &[TraceLinearQuery],
) -> (Vec<BinExt>, BinExt) {
    let eq_lo = eq_table(&z[..6]);
    let z_hi = &z[6..params.bit_vars];
    let (scale_data, scale_blind) = if has_top {
        let z_top = z[params.bit_vars];
        (BinExt::ONE ^ z_top, z_top)
    } else {
        (BinExt::ONE, BinExt::ZERO)
    };

    let mut w_total = vec![BinExt::ZERO; params.ligero.msg_len];

    // Equation 2 (scaled by `eta_trace`) on `data_words` and `blind_words`:
    // Fold `eta_trace` into `gamma` once (320 muls instead of `data_words + blind_words` muls).
    if eta_trace != BinExt::ZERO && (scale_data != BinExt::ZERO || (params.blind_words > 0 && scale_blind != BinExt::ZERO)) {
        let mut gamma_scaled = [BinExt::ZERO; 320];
        scale_slice(eta_trace, gamma, &mut gamma_scaled);
        let psi = build_psi_lut(&eq_lo, &gamma_scaled);
        let eq_hi = StreamingEq::new(z_hi);
        if scale_data != BinExt::ZERO {
            let lo_len = eq_hi.lo_len();
            let lo_vars = eq_hi.lo_vars();
            let lo_tab = eq_hi.lo_table();
            let data_dst = &mut w_total[..params.data_words()];
            par::for_each_aligned_chunk_mut(data_dst, lo_len, 4, |start, chunk| {
                for (sub_idx, sub) in chunk.chunks_exact_mut(lo_len).enumerate() {
                    let blk_s = scale_data * eq_hi.block_scale((start >> lo_vars) + sub_idx);
                    if blk_s == BinExt::ZERO {
                        continue;
                    }
                    scale_slice(blk_s, lo_tab, sub);
                    for slot in sub.iter_mut() {
                        *slot = psi.apply(*slot);
                    }
                }
            });
        }
        if params.blind_words > 0 && scale_blind != BinExt::ZERO {
            let off_b = params.off_blind();
            for y in 0..params.blind_words {
                let wy = scale_blind * eq_hi.eval_at(y);
                if wy != BinExt::ZERO {
                    w_total[off_b + y] ^= psi.apply(wy);
                }
            }
        }
    }

    // Equation 1 (weight `1`): `sum_k delta[k] * t[k] + r = a_trace`.
    let off_t = params.off_t();
    for k in 0..320 {
        w_total[off_t + k] ^= delta[k];
    }
    let off_r = params.off_r();
    accumulate_ext_limbs(&mut w_total[off_r..off_r + 5], BinExt::ONE);

    // Equation 2 (weight `eta_trace`) on `t[0..320]`, `b`, `p_otp`, and target `s2`.
    let alpha = dual_basis();
    let rho = trace_one_elem();
    for k in 0..320 {
        w_total[off_t + k] ^= eta_trace * gamma[k];
    }
    let off_b = params.off_b();
    accumulate_ext_limbs(&mut w_total[off_b..off_b + 5], eta_trace);

    let off_p = params.off_p();
    for limb in 0..5 {
        let mut acc = BinExt::ZERO;
        for b in 0..64 {
            acc ^= gamma[64 * limb + b].mul_gf64(alpha[b]);
        }
        w_total[off_p + limb] ^= eta_trace * acc;
    }

    let mut s2 = a_trace.square();
    for k in 0..320 {
        let rhs_k = if mu_blind.bit(k) == 1 { u_trace[k] ^ rho } else { u_trace[k] };
        s2 ^= gamma[k].mul_gf64(rhs_k);
    }

    let mut s_total = a_trace ^ (eta_trace * s2);

    // Equation 3 (weight `eta_trace^2`, batched by powers of `eta_masks`): extra linear queries on `(p_otp, mask_bank)`.
    let off_masks = params.off_masks();
    let mut weight = eta_trace.square();
    for q in extra_queries {
        if q.p_otp_coeff != BinExt::ZERO {
            accumulate_ext_limbs(&mut w_total[off_p..off_p + 5], weight * q.p_otp_coeff);
        }
        for &(slot, coeff) in &q.mask_terms {
            if coeff != BinExt::ZERO {
                let m_off = off_masks + 5 * slot;
                accumulate_ext_limbs(&mut w_total[m_off..m_off + 5], weight * coeff);
            }
        }
        s_total ^= weight * q.value;
        weight *= eta_masks;
    }

    (w_total, s_total)
}

/// Open `m~(z) + p_otp = mu_blind` together with `extra_queries` on `(p_otp, mask_bank)` in ONE
/// `ZK-Ligero(GF2^64)` opening. Consumes `state`.
pub fn open_trace(
    state: ZkTraceState,
    z: &[BinExt],
    mu_blind: BinExt,
    extra_queries: &[TraceLinearQuery],
    t: &mut BinTranscript,
) -> Result<ZkTraceProof, ZkLigeroError> {
    let params = state.params;
    let has_top = validate_trace_inputs(&params, z, extra_queries)?;
    bind_trace_statement(&params, &state.commitment, z, mu_blind, extra_queries, t);

    let eq_lo = eq_table(&z[..6]);
    let z_hi = &z[6..params.bit_vars];
    let (scale_data, scale_blind) = if has_top {
        let z_top = z[params.bit_vars];
        (BinExt::ONE ^ z_top, z_top)
    } else {
        (BinExt::ONE, BinExt::ZERO)
    };

    let lanes = compute_weighted_lanes(&state.data_words, &state.blind_words, z_hi, scale_data, scale_blind);
    let s_vals = compute_trace_sums_fast(&eq_lo, &lanes);

    let alpha = dual_basis();
    let rho = trace_one_elem();
    let mut u_trace = [GF2_64::ZERO; 320];
    for k in 0..320 {
        let ck_rho = if mu_blind.bit(k) == 1 { rho } else { GF2_64::ZERO };
        let tk = state.t_trace[k];
        u_trace[k] = s_vals[k] ^ (alpha[k % 64] * state.p_otp.0[k / 64]) ^ ck_rho ^ tk.square() ^ tk;
        if u_trace[k].trace_fast() != 0 {
            return Err(ZkLigeroError::TraceNonZero);
        }
    }

    t.absorb_gf64(b"zktrace/u", &u_trace);
    let delta = t.challenge_exts(320);
    let gamma: [BinExt; 320] = core::array::from_fn(|k| delta[k].square());

    let a_trace = state.r_trace ^ dot_gf64(&delta, &state.t_trace);
    t.absorb_ext(b"zktrace/a-trace", &[a_trace]);

    let eta_trace = t.challenge_ext();
    let eta_masks = t.challenge_ext();

    let (w_total, s_total) = build_trace_ligero_query(
        &params,
        z,
        has_top,
        mu_blind,
        &u_trace,
        &delta,
        &gamma,
        a_trace,
        eta_trace,
        eta_masks,
        extra_queries,
    );

    let ligero = open_ligero_bound(state.ligero, &w_total, s_total, t)?;
    Ok(ZkTraceProof { u_trace, a_trace, ligero })
}

/// Verify [`open_trace`].
pub fn verify_trace(
    params: &ZkTraceParams,
    commitment: &ZkTraceCommitment,
    z: &[BinExt],
    mu_blind: BinExt,
    extra_queries: &[TraceLinearQuery],
    proof: &ZkTraceProof,
    t: &mut BinTranscript,
) -> Result<(), ZkLigeroError> {
    if commitment.profile() != params.profile {
        return Err(ZkLigeroError::ProfileMismatch);
    }
    let has_top = validate_trace_inputs(params, z, extra_queries)?;
    bind_trace_statement(params, commitment, z, mu_blind, extra_queries, t);

    // Every `U[k]` must have absolute GF(2)-trace zero.
    if proof.u_trace.iter().any(|u| u.trace_fast() != 0) {
        return Err(ZkLigeroError::TraceNonZero);
    }

    t.absorb_gf64(b"zktrace/u", &proof.u_trace);
    let delta = t.challenge_exts(320);
    let gamma: [BinExt; 320] = core::array::from_fn(|k| delta[k].square());

    t.absorb_ext(b"zktrace/a-trace", &[proof.a_trace]);

    let eta_trace = t.challenge_ext();
    let eta_masks = t.challenge_ext();

    let (w_total, s_total) = build_trace_ligero_query(
        params,
        z,
        has_top,
        mu_blind,
        &proof.u_trace,
        &delta,
        &gamma,
        proof.a_trace,
        eta_trace,
        eta_masks,
        extra_queries,
    );

    verify_ligero_bound(&params.ligero, &commitment.0, &w_total, s_total, &proof.ligero, t)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::poly::mle_eval_bits;

    fn rand_ext(rng: &mut XofRng) -> BinExt {
        BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
    }

    #[test]
    fn merkle32_matches_turboshake256_and_octopus_verifies() {
        let a = [0x11u8; 32];
        let b = [0x22u8; 32];
        let mut cat = [0u8; 64];
        cat[..32].copy_from_slice(&a);
        cat[32..].copy_from_slice(&b);
        let mut expect = [0u8; 32];
        dsig_field::keccak::turboshake256(&cat, DOMAIN_NODE, &mut expect);
        assert_eq!(hash_node32(&a, &b), expect);

        // Verify 32-byte Octopus Merkle multi-opening roundtrip and tampering rejection.
        let mut rng = XofRng::from_seed([7; 32]);
        let cols: Vec<Vec<GF2_64>> = (0..64)
            .map(|_| (0..10).map(|_| GF2_64(rng.next_u64())).collect())
            .collect();
        let salt = [0x5Au8; 16];
        let tree = MerkleTree32::from_leaves(64, |j| hash_leaf_gf64_32(&cols[j], &salt));
        let idxs = [0usize, 1, 5, 19, 44, 63];
        let sibs = tree.open(&idxs);
        assert_eq!(sibs.len() % 32, 0);
        let leaves: Vec<(usize, Digest32)> = idxs.iter().map(|&j| (j, hash_leaf_gf64_32(&cols[j], &salt))).collect();
        assert_eq!(root_from_opening32(6, &leaves, &sibs), Some(tree.root()));
        let mut bad_sibs = sibs.clone();
        bad_sibs[0] ^= 1;
        assert_ne!(root_from_opening32(6, &leaves, &bad_sibs), Some(tree.root()));
    }

    /// The 16-wide SIMD column hasher equals the scalar salted leaf hash at every row count around
    /// the 17-lane rate boundary, where the salt lanes spill into a further permutation.
    #[test]
    fn simd_column_hasher_matches_scalar_salted_leaf() {
        let mut rng = XofRng::from_seed([0x51; 32]);
        for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
            let sb = profile.salt_bytes();
            let code_cols = 64usize;
            for n_rows in [1usize, 2, 13, 14, 15, 16, 17, 18, 31, 34, 35] {
                let code_rows: Vec<Vec<GF2_64>> =
                    (0..n_rows).map(|_| (0..code_cols).map(|_| GF2_64(rng.next_u64())).collect()).collect();
                let mut salts = vec![0u8; code_cols * sb];
                rng.fill(&mut salts);
                let col = |j: usize| -> Vec<GF2_64> { code_rows.iter().map(|r| r[j]).collect() };
                let simd = LigeroMerkle::from_columns(profile, &code_rows, code_cols, &salts).root();
                let scalar = match profile {
                    BinZkProfile::Everyday80 => LigeroRoot::D32(
                        MerkleTree32::from_leaves(code_cols, |j| hash_leaf_gf64_32(&col(j), &salts[j * sb..(j + 1) * sb])).root(),
                    ),
                    BinZkProfile::Standard128 => LigeroRoot::D48(
                        BinMerkleTree::from_leaves(0, code_cols, |j| hash_leaf_gf64_bin(j as u64, &col(j), &salts[j * sb..(j + 1) * sb])).root(),
                    ),
                };
                assert_eq!(simd, scalar, "{profile:?} n_rows={n_rows}");
            }
        }
    }

    #[test]
    fn mul_y_and_mul_x_and_lch_mds_blinding_rank() {
        let mut rng = XofRng::from_seed([11; 32]);
        for _ in 0..1000 {
            let a = rand_ext(&mut rng);
            assert_eq!(mul_y(a), a * BinExt::Y);
            assert_eq!(mul_x_ext(a), a.mul_gf64(GF2_64::X));
        }

        // Verify unconditional Lagrange MDS blinding: the `q x q` evaluation matrix of novel-basis
        // polynomials `W_0 .. W_{q-1}` on ANY `q` distinct points in `U^(0)` (including `0`) has
        // full rank `q` over `GF(2^64)`.
        let m = 5usize; // row_cols = 32
        let d = 8usize; // code_cols = 256
        let q = 16usize;
        let subs = LchSubspaces::new(d, m);
        // Columns `0, 1, 7, 13, ...` explicitly including `0`.
        let mut chosen = vec![0usize];
        while chosen.len() < q {
            let idx = (rng.next_u64() as usize) & ((1 << d) - 1);
            if !chosen.contains(&idx) {
                chosen.push(idx);
            }
        }
        // Build `q x q` matrix `A[row][col] = Enc(e_row)[chosen[col]]`.
        let mut mat: Vec<Vec<GF2_64>> = (0..q)
            .map(|r| {
                let mut coeffs = vec![GF2_64::ZERO; 1 << m];
                coeffs[r] = GF2_64::ONE;
                let enc = additive_fft_gf64_seq(&coeffs, d, &subs);
                chosen.iter().map(|&j| enc[j]).collect()
            })
            .collect();
        // Gaussian elimination over `GF(2^64)`: must find a nonzero pivot in every column.
        for col in 0..q {
            let piv = (col..q).find(|&r| mat[r][col] != GF2_64::ZERO).expect("MDS matrix must have full rank");
            mat.swap(col, piv);
            let inv = mat[col][col].inverse();
            for r in (col + 1)..q {
                let factor = mat[r][col] * inv;
                if factor != GF2_64::ZERO {
                    for c in col..q {
                        let v = mat[col][c];
                        mat[r][c] ^= factor * v;
                    }
                }
            }
        }
    }

    #[test]
    fn fast_trace_sums_and_psi_lut_match_brute_force() {
        let mut rng = XofRng::from_seed([19; 32]);
        let bit_vars = 10usize;
        let data_words: Vec<u64> = (0..1 << (bit_vars - 6)).map(|_| rng.next_u64()).collect();
        let blind_words: Vec<u64> = (0..4).map(|_| rng.next_u64()).collect();
        let z: Vec<BinExt> = (0..bit_vars + 1).map(|_| rand_ext(&mut rng)).collect();
        let eq_lo = eq_table(&z[..6]);
        let eq_hi = eq_table(&z[6..bit_vars]);
        let z_top = z[bit_vars];
        let scale_data = BinExt::ONE ^ z_top;
        let scale_blind = z_top;

        let alpha = dual_basis();
        let mut all_x: Vec<GF2_64> = data_words.iter().map(|&w| GF2_64(w)).collect();
        all_x.extend(blind_words.iter().map(|&w| GF2_64(w)));
        let mut all_w: Vec<BinExt> = eq_hi.iter().map(|&e| scale_data * e).collect();
        all_w.extend(eq_hi[..blind_words.len()].iter().map(|&e| scale_blind * e));

        // Brute-force `Q_{i, k}` and `S_k = sum_i Q_{i, k} * X_i`.
        let mut brute_s = [GF2_64::ZERO; 320];
        let gamma: [BinExt; 320] = core::array::from_fn(|_| rand_ext(&mut rng));
        let mut brute_wx = vec![BinExt::ZERO; all_x.len()];
        for i in 0..all_x.len() {
            for k in 0..320 {
                let mut q_ik = GF2_64::ZERO;
                for u in 0..64 {
                    if (eq_lo[u] * all_w[i]).bit(k) == 1 {
                        q_ik ^= alpha[u];
                    }
                }
                brute_s[k] ^= q_ik * all_x[i];
                brute_wx[i] ^= gamma[k].mul_gf64(q_ik);
            }
        }

        let lanes = compute_weighted_lanes(&data_words, &blind_words, &z[6..bit_vars], scale_data, scale_blind);
        let fast_s = compute_trace_sums_fast(&eq_lo, &lanes);
        assert_eq!(fast_s, brute_s);

        let psi = build_psi_lut(&eq_lo, &gamma);
        for i in 0..all_x.len() {
            assert_eq!(psi.apply(all_w[i]), brute_wx[i], "PsiLut mismatch at word {i}");
        }
        assert_eq!(dot_gf64(&brute_wx, &all_x), dot_gf64(&gamma, &fast_s));

        // Check `Tr(S_k) == bit_k(m~(z))`.
        let mut full_words = data_words.clone();
        full_words.extend_from_slice(&blind_words);
        full_words.resize(2 * data_words.len(), 0);
        let eval = mle_eval_bits(&full_words, &z);
        for k in 0..320 {
            assert_eq!(fast_s[k].trace_fast(), eval.bit(k));
        }
    }

    #[test]
    fn ligero_roundtrip_and_negative_falsifiers_both_profiles() {
        for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
            let mut rng = XofRng::from_seed([31 + profile.id(); 32]);
            let msg_len = 2500usize;
            let params = ZkLigeroParams::new(msg_len, profile).unwrap();
            let msg: Vec<GF2_64> = (0..msg_len).map(|_| GF2_64(rng.next_u64())).collect();
            let weights: Vec<BinExt> = (0..msg_len).map(|_| rand_ext(&mut rng)).collect();
            let claim = dot_gf64(&weights, &msg);

            let t0 = std::time::Instant::now();
            let (com, state) = commit_ligero(&params, &msg, &mut rng).unwrap();
            let mut tp = BinTranscript::new(b"ligero-test");
            let proof = open_ligero(state, &weights, claim, &mut tp).unwrap();
            let prove_ms = t0.elapsed().as_secs_f64() * 1e3;

            let wire = proof.to_bytes();
            assert_eq!(wire.len(), proof.byte_len());
            assert_eq!(ZkLigeroProof::from_bytes(&wire), Some(proof.clone()));
            assert_eq!(ZkLigeroProof::from_bytes(&wire[..wire.len() - 1]), None);

            let t1 = std::time::Instant::now();
            let mut tv = BinTranscript::new(b"ligero-test");
            verify_ligero(&params, &com, &weights, claim, &proof, &mut tv).unwrap();
            let verify_ms = t1.elapsed().as_secs_f64() * 1e3;
            println!(
                "zk_ligero ({profile:?}, msg={msg_len}, R={}, C={}): {} B, prove={prove_ms:.2} ms, verify={verify_ms:.2} ms",
                params.num_rows, params.row_cols, wire.len()
            );

            // 1. Wrong claim rejected.
            assert_eq!(
                verify_ligero(&params, &com, &weights, claim ^ BinExt::ONE, &proof, &mut BinTranscript::new(b"ligero-test")),
                Err(ZkLigeroError::Pow) // transcript diverged before PoW
            );

            // 2. Corrupted PoW nonce rejected.
            let mut bad_pow = proof.clone();
            bad_pow.pow_nonce ^= 1;
            assert_eq!(
                verify_ligero(&params, &com, &weights, claim, &bad_pow, &mut BinTranscript::new(b"ligero-test")),
                Err(ZkLigeroError::Pow)
            );

            // 3. Corrupted `z_blind` WITH re-ground PoW caught by `InnerProduct` (and `CodewordConsistency`
            //    if shifted inside `ker(w_comb)`).
            let mut bad_z = proof.clone();
            bad_z.z_blind[params.queries] ^= BinExt::ONE;
            // Re-replay transcript up to `z_blind` to re-grind valid PoW for the corrupted `z_blind`.
            {
                let mut t_re = BinTranscript::new(b"ligero-test");
                t_re.absorb_ext(b"zkligero/weights", &weights);
                bind_ligero_header(&params, &com, claim, &mut t_re);
                t_re.absorb_ext(b"zkligero/mask-sum", &[bad_z.mask_sum]);
                let _lambda_sc = t_re.challenge_ext();
                for &[c0, c2] in &bad_z.row_sumcheck {
                    t_re.absorb_ext(b"zkligero/row-sc", &[c0, c2]);
                    let _ = t_re.challenge_ext();
                }
                let _tau = t_re.challenge_ext();
                t_re.absorb_ext(b"zkligero/s-omega", &[bad_z.s_omega]);
                let _beta = t_re.challenge_ext();
                t_re.absorb_ext(b"zkligero/z-blind", &bad_z.z_blind);
                let seed = squeeze_pow_seed(&mut t_re);
                bad_z.pow_nonce = grind_pow(&seed, params.grind_bits);
            }
            assert_eq!(
                verify_ligero(&params, &com, &weights, claim, &bad_z, &mut BinTranscript::new(b"ligero-test")),
                Err(ZkLigeroError::InnerProduct)
            );

            // 4. Flipped opened Merkle leaf rejected (`CodewordConsistency`).
            let mut bad_leaf = proof.clone();
            bad_leaf.opened_cols[0] ^= GF2_64::ONE;
            let err_l = verify_ligero(&params, &com, &weights, claim, &bad_leaf, &mut BinTranscript::new(b"ligero-test")).unwrap_err();
            assert_eq!(err_l, ZkLigeroError::CodewordConsistency);

            // 5. Flipped Merkle sibling rejected (`Merkle`).
            let mut bad_sib = proof.clone();
            bad_sib.siblings[0] ^= 1;
            let err_s = verify_ligero(&params, &com, &weights, claim, &bad_sib, &mut BinTranscript::new(b"ligero-test")).unwrap_err();
            assert_eq!(err_s, ZkLigeroError::Merkle);

            // 5b. A wrong salt on an opened column is refused (`Merkle`), at the first and the last
            //     opened column, and a salt list of the wrong length is refused before hashing.
            for k in [0usize, params.queries - 1] {
                let mut bad_salt = proof.clone();
                bad_salt.opened_salts[k * params.salt_bytes] ^= 1;
                let err = verify_ligero(&params, &com, &weights, claim, &bad_salt, &mut BinTranscript::new(b"ligero-test"));
                assert_eq!(err, Err(ZkLigeroError::Merkle), "salt of opened column {k}");
            }
            let mut short_salt = proof.clone();
            short_salt.opened_salts.pop();
            let err = verify_ligero(&params, &com, &weights, claim, &short_salt, &mut BinTranscript::new(b"ligero-test"));
            assert_eq!(err, Err(ZkLigeroError::Shape));

            // 6. Malformed `M_g` column injection (cheating prover writes nonzero into `M_g[queries..g_off]`)
            //    caught by `tau^0` inner-product check even with valid PoW and valid Merkle tree!
            let (bad_com, mut bad_state) = commit_ligero(&params, &msg, &mut rng).unwrap();
            bad_state.m_g[params.queries] ^= GF2_64::ONE;
            let d = params.log_code_cols();
            let subs = LchSubspaces::new(d, params.log_c);
            bad_state.code_rows[params.msg_rows] = additive_fft_gf64_seq(&bad_state.m_g, d, &subs);
            bad_state.tree = LigeroMerkle::from_columns(profile, &bad_state.code_rows, params.code_cols, &bad_state.salts);
            let bad_com_rebuilt = ZkLigeroCommitment { profile, root: bad_state.tree.root() };
            assert_ne!(bad_com_rebuilt, bad_com);
            bad_state.commitment = bad_com_rebuilt;
            let bad_proof = prove_with_tampered_rows(bad_state, &weights, claim, &mut BinTranscript::new(b"mg-inj"));
            let err_mg = verify_ligero(&params, &bad_com_rebuilt, &weights, claim, &bad_proof, &mut BinTranscript::new(b"mg-inj")).unwrap_err();
            assert_eq!(err_mg, ZkLigeroError::InnerProduct, "M_g column injection must be caught by tau^0 check");

            // 7. Malformed `M_0` column injection into `g_words` slots (`M_0[g_off..row_cols]` nonzero)
            //    caught by `tau^2` inner-product check even with valid PoW and valid Merkle tree!
            let (_, mut bad_state2) = commit_ligero(&params, &msg, &mut rng).unwrap();
            bad_state2.m_rows[0][params.queries + params.data_cols] ^= GF2_64::ONE;
            bad_state2.code_rows[0] = additive_fft_gf64_seq(&bad_state2.m_rows[0], d, &subs);
            bad_state2.tree = LigeroMerkle::from_columns(profile, &bad_state2.code_rows, params.code_cols, &bad_state2.salts);
            let bad_com2 = ZkLigeroCommitment { profile, root: bad_state2.tree.root() };
            bad_state2.commitment = bad_com2;
            let bad_proof2 = prove_with_tampered_rows(bad_state2, &weights, claim, &mut BinTranscript::new(b"mi-inj"));
            let err_mi = verify_ligero(&params, &bad_com2, &weights, claim, &bad_proof2, &mut BinTranscript::new(b"mi-inj")).unwrap_err();
            assert_eq!(err_mi, ZkLigeroError::InnerProduct, "M_i column injection into g_words must be caught by tau^2 check");
        }
    }

    /// Helper that honestly runs the prover arithmetic on a committed state whose `M_g` or `M_i`
    /// violates the disjoint-column zero-support invariant, producing valid PoW and Merkle openings
    /// so the verifier's bivariate `tau` Schwartz–Zippel check is isolated and falsified directly.
    fn prove_with_tampered_rows(
        state: ZkLigeroState,
        weights: &[BinExt],
        claim: BinExt,
        t: &mut BinTranscript,
    ) -> ZkLigeroProof {
        let params = state.params;
        t.absorb_ext(b"zkligero/weights", weights);
        bind_ligero_header(&params, &state.commitment, claim, t);
        let q = params.queries;
        let data_cols = params.data_cols;
        let g_off = q + data_cols;
        let mask_sum = state.row_mask.hypercube_sum();
        t.absorb_ext(b"zkligero/mask-sum", &[mask_sum]);
        let lambda_sc = t.challenge_ext();
        let mut running = claim ^ (lambda_sc * mask_sum);

        let mut w_rows: Vec<Vec<BinExt>> = (0..params.num_rows)
            .map(|r| {
                let mut row = vec![BinExt::ZERO; data_cols];
                let start = r * data_cols;
                if start < weights.len() {
                    let take = data_cols.min(weights.len() - start);
                    row[..take].copy_from_slice(&weights[start..start + take]);
                }
                row
            })
            .collect();
        let mut m_cur: Vec<Vec<BinExt>> = state
            .m_rows
            .iter()
            .map(|r| r[q..g_off].iter().map(|&x| BinExt::from_gf64(x)).collect())
            .collect();
        let mut row_sumcheck = Vec::with_capacity(params.log_r);
        let mut r_row = Vec::with_capacity(params.log_r);
        let mut prefix = BinExt::ONE;
        for k in 0..params.log_r {
            let half = m_cur.len() / 2;
            let mut c0 = BinExt::ZERO;
            let mut c2 = BinExt::ZERO;
            for j in 0..half {
                for c in 0..data_cols {
                    c0 ^= m_cur[2 * j][c] * w_rows[2 * j][c];
                    c2 ^= (m_cur[2 * j][c] ^ m_cur[2 * j + 1][c]) * (w_rows[2 * j][c] ^ w_rows[2 * j + 1][c]);
                }
            }
            c0 ^= lambda_sc * prefix * state.row_mask.a0[k];
            c2 ^= lambda_sc * prefix * state.row_mask.a2[k];
            t.absorb_ext(b"zkligero/row-sc", &[c0, c2]);
            let rk = t.challenge_ext();
            running = c0 ^ (rk * ((running ^ c2) ^ (rk * c2)));
            row_sumcheck.push([c0, c2]);
            r_row.push(rk);
            prefix *= rk;
            m_cur = (0..half)
                .map(|j| (0..data_cols).map(|c| m_cur[2 * j][c] ^ (rk * (m_cur[2 * j][c] ^ m_cur[2 * j + 1][c]))).collect())
                .collect();
            w_rows = (0..half)
                .map(|j| (0..data_cols).map(|c| w_rows[2 * j][c] ^ (rk * (w_rows[2 * j][c] ^ w_rows[2 * j + 1][c]))).collect())
                .collect();
        }
        let eq_r = eq_table(&r_row);
        let tau = t.challenge_ext();
        let mut w_comb = vec![BinExt::ZERO; params.row_cols];
        w_comb[q..g_off].copy_from_slice(&w_rows[0]);
        RowSumcheckMask::eval_weights(&r_row, &mut w_comb[g_off..params.row_cols]);
        for slot in &mut w_comb[g_off..params.row_cols] {
            *slot *= tau * lambda_sc;
        }
        let s_omega = dot(&state.omega, &w_comb);
        t.absorb_ext(b"zkligero/s-omega", &[s_omega]);
        let beta = t.challenge_ext();
        let mut z_blind = vec![BinExt::ZERO; params.row_cols];
        for (r, &er) in eq_r.iter().enumerate() {
            let ter = tau * er;
            for c in 0..params.row_cols {
                z_blind[c] ^= ter.mul_gf64(state.m_rows[r][c]);
            }
        }
        for c in 0..params.row_cols {
            z_blind[c] ^= BinExt::from_gf64(state.m_g[c]) ^ (beta * state.omega[c]);
        }
        t.absorb_ext(b"zkligero/z-blind", &z_blind);
        let pow_seed = squeeze_pow_seed(t);
        let pow_nonce = grind_pow(&pow_seed, params.grind_bits);
        t.absorb_word(b"zkligero/pow-nonce", pow_nonce);
        let indices = sample_column_indices(&params, t);
        let mut opened_cols = Vec::with_capacity(indices.len() * params.total_rows());
        for &j in &indices {
            for row in &state.code_rows {
                opened_cols.push(row[j]);
            }
        }
        let sb = params.salt_bytes;
        let opened_salts = indices.iter().flat_map(|&j| state.salts[j * sb..(j + 1) * sb].iter().copied()).collect();
        let siblings = state.tree.open(&indices);
        ZkLigeroProof {
            mask_sum,
            row_sumcheck,
            s_omega,
            z_blind,
            pow_nonce,
            opened_cols,
            opened_salts,
            digest_bytes: params.digest_bytes as u8,
            siblings,
        }
    }

    #[test]
    fn trace_bit_pcs_roundtrip_and_negative_falsifiers_both_profiles() {
        for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
            let mut rng = XofRng::from_seed([51 + profile.id(); 32]);
            let bit_vars = 17usize; // 2^17 data bits = 2048 words
            let blind_words = 32usize; // 2048 sparse b=1 blinding bits
            let num_masks = 48usize;
            let params = ZkTraceParams::new(bit_vars, blind_words, num_masks, profile).unwrap();

            let data_words: Vec<u64> = (0..params.data_words()).map(|_| rng.next_u64()).collect();
            let blind_prefix: Vec<u64> = (0..blind_words).map(|_| rng.next_u64()).collect();
            let masks: Vec<BinExt> = (0..num_masks).map(|_| rand_ext(&mut rng)).collect();

            let t0 = std::time::Instant::now();
            let (com, state) = commit_trace(&params, &data_words, &blind_prefix, &masks, &mut rng).unwrap();
            let z: Vec<BinExt> = (0..bit_vars + 1).map(|_| rand_ext(&mut rng)).collect();
            let mut full_words = data_words.clone();
            full_words.extend_from_slice(&blind_prefix);
            full_words.resize(2 * data_words.len(), 0);
            let mu = mle_eval_bits(&full_words, &z);
            let mu_blind = mu ^ state.p_otp();

            // Extra linear queries mixing `p_otp` and `mask_bank`.
            let c_p = rand_ext(&mut rng);
            let c_m0 = rand_ext(&mut rng);
            let c_m1 = rand_ext(&mut rng);
            let q0 = TraceLinearQuery {
                p_otp_coeff: c_p,
                mask_terms: vec![(0, c_m0), (7, c_m1)],
                value: (c_p * state.p_otp()) ^ (c_m0 * masks[0]) ^ (c_m1 * masks[7]),
            };
            let q1 = TraceLinearQuery {
                p_otp_coeff: BinExt::ZERO,
                mask_terms: vec![(3, BinExt::ONE), (47, c_m0)],
                value: masks[3] ^ (c_m0 * masks[47]),
            };
            let extra = vec![q0, q1];

            let mut tp = BinTranscript::new(b"trace-test");
            let proof = open_trace(state, &z, mu_blind, &extra, &mut tp).unwrap();
            let prove_ms = t0.elapsed().as_secs_f64() * 1e3;

            let wire = proof.to_bytes();
            assert_eq!(wire.len(), proof.byte_len());
            assert_eq!(ZkTraceProof::from_bytes(&wire), Some(proof.clone()));
            assert_eq!(ZkTraceProof::from_bytes(&wire[..wire.len() - 1]), None);

            let t1 = std::time::Instant::now();
            verify_trace(&params, &com, &z, mu_blind, &extra, &proof, &mut BinTranscript::new(b"trace-test")).unwrap();
            let verify_ms = t1.elapsed().as_secs_f64() * 1e3;
            println!(
                "zk_trace ({profile:?}, 2^{bit_vars} bits + {blind_words}B + {num_masks}M): {} B, prove={prove_ms:.2} ms, verify={verify_ms:.2} ms",
                wire.len()
            );

            // 1. Non-zero trace `U_k` rejected immediately with `TraceNonZero`.
            let mut bad_u = proof.clone();
            bad_u.u_trace[17] ^= trace_one_elem();
            assert_eq!(
                verify_trace(&params, &com, &z, mu_blind, &extra, &bad_u, &mut BinTranscript::new(b"trace-test")),
                Err(ZkLigeroError::TraceNonZero)
            );

            // 2. Wrong trace bit (`mu_blind` flipped by 1 bit) rejected!
            let err_bit = verify_trace(
                &params,
                &com,
                &z,
                mu_blind ^ BinExt::ONE,
                &extra,
                &proof,
                &mut BinTranscript::new(b"trace-test"),
            )
            .unwrap_err();
            assert_ne!(err_bit, ZkLigeroError::Size);

            // 3. Prover trying to open a wrong `mu_blind` is rejected on trace check.
            let (_, state_bad) = commit_trace(&params, &data_words, &blind_prefix, &masks, &mut rng).unwrap();
            let bad_mu = mu ^ state_bad.p_otp() ^ BinExt::ONE;
            assert_eq!(
                open_trace(state_bad, &z, bad_mu, &extra, &mut BinTranscript::new(b"trace-bad")).unwrap_err(),
                ZkLigeroError::TraceNonZero
            );

            // 4. Profile mismatch (downgrade/upgrade) rejected immediately.
            let other_profile = match profile {
                BinZkProfile::Everyday80 => BinZkProfile::Standard128,
                BinZkProfile::Standard128 => BinZkProfile::Everyday80,
            };
            let other_params = ZkTraceParams::new(bit_vars, blind_words, num_masks, other_profile).unwrap();
            assert_eq!(
                verify_trace(&other_params, &com, &z, mu_blind, &extra, &proof, &mut BinTranscript::new(b"trace-test")),
                Err(ZkLigeroError::ProfileMismatch)
            );
        }

        // Smallest table (`bit_vars = 6`, 64 bits, no `b = 1` half) works cleanly without any >= 18 floor.
        let mut rng = XofRng::from_seed([77; 32]);
        let small_params = ZkTraceParams::new(6, 0, 0, BinZkProfile::Everyday80).unwrap();
        let data = [rng.next_u64()];
        let (com, state) = commit_trace(&small_params, &data, &[], &[], &mut rng).unwrap();
        let z: Vec<BinExt> = (0..6).map(|_| rand_ext(&mut rng)).collect();
        let mu_blind = mle_eval_bits(&data, &z) ^ state.p_otp();
        let proof = open_trace(state, &z, mu_blind, &[], &mut BinTranscript::new(b"small")).unwrap();
        verify_trace(&small_params, &com, &z, mu_blind, &[], &proof, &mut BinTranscript::new(b"small")).unwrap();
    }

    #[test]
    fn wire_oom_headers_rejected_before_allocation() {
        for huge in [u32::MAX, 1u32 << 28, 1_000_000] {
            // A huge opened-salt count after an empty proof prefix.
            let mut bad_salt = b"ZKL2".to_vec();
            bad_salt.extend_from_slice(&[0u8; BIN_EXT_BYTES]);
            bad_salt.extend_from_slice(&0u32.to_le_bytes());
            bad_salt.extend_from_slice(&[0u8; BIN_EXT_BYTES]);
            bad_salt.extend_from_slice(&0u32.to_le_bytes());
            bad_salt.extend_from_slice(&0u64.to_le_bytes());
            bad_salt.extend_from_slice(&0u32.to_le_bytes());
            bad_salt.extend_from_slice(&huge.to_le_bytes());
            assert_eq!(ZkLigeroProof::from_bytes(&bad_salt), None);

            let mut bad = b"ZKL2".to_vec();
            bad.extend_from_slice(&[0u8; BIN_EXT_BYTES]);
            bad.extend_from_slice(&huge.to_le_bytes());
            assert_eq!(ZkLigeroProof::from_bytes(&bad), None);
        }
        // Invalid digest_bytes rejected.
        let mut bad_db = b"ZKL2".to_vec();
        bad_db.extend_from_slice(&[0u8; BIN_EXT_BYTES]); // mask_sum
        bad_db.extend_from_slice(&0u32.to_le_bytes()); // 0 row_sumcheck
        bad_db.extend_from_slice(&[0u8; BIN_EXT_BYTES]); // s_omega
        bad_db.extend_from_slice(&0u32.to_le_bytes()); // 0 z_blind
        bad_db.extend_from_slice(&0u64.to_le_bytes()); // pow_nonce
        bad_db.extend_from_slice(&0u32.to_le_bytes()); // 0 opened_cols
        bad_db.extend_from_slice(&0u32.to_le_bytes()); // 0 opened_salts
        bad_db.push(16u8); // invalid digest_bytes
        bad_db.extend_from_slice(&0u32.to_le_bytes());
        assert_eq!(ZkLigeroProof::from_bytes(&bad_db), None);
    }
}

#[cfg(test)]
#[path = "zk_ligero_salt_tests.rs"]
mod salt_tests;
