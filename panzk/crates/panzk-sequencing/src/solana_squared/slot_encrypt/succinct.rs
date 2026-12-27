// SPDX-License-Identifier: AGPL-3.0-or-later
//! Succinct non-zero-knowledge block-opening and batch-`Void` re-encryption
//! proof for Construction S committees up to `N = 2,048`.
//!
//! ### Overview
//!
//! In block `B[n+2]`, when a slot contains one or more `Void` tickets, a raw
//! `KeyPart` must post `t` validator release keys (`t * 642 B` = `55.2 KiB` at
//! `N = 128`, `219.6 KiB` at `N = 512`, `877.0 KiB` at `N = 2,048`), and a
//! directory-free `DirectoryFreeWitness` posts `t` authenticated full releases
//! plus `N - t` silent column openings (`348 KiB` to `5.81 MiB`).
//!
//! The proof stands in for the key set of a validator that holds the pair directory.
//! A directory-free validator needs every member's `u_i` to re-encrypt the opened
//! tickets, and `t` releases `(z_i, z'_i)` are the shortest authenticated source of
//! those, so there the key set is already paid for and a proof saves nothing; the
//! column-authenticated verifier below exists for completeness and needs all `N`
//! columns. [VoidProof] and [open_block] pick, per block, nothing (no full-length
//! `Void`), the key set, or this proof, whichever is shortest.
//!
//! Because all released keys and ciphertexts are public at `B[n+2]`, no zero
//! knowledge is required. This module implements a non-ZK interleaved
//! Reed-Solomon / Ligero argument over `zq::Field` with `GF(q^6)` Fiat-Shamir
//! challenges (BCIKS Theorem 1.6 at the unique decoding radius, `<= 2^-128`
//! per stage) that proves:
//! 1. **Authentic short releasing keys (`S`, `|S| = t`):** Every coefficient of
//!    `z_j` and `z'_j` (`j in 0..t`) satisfies the exact zero-slack degree-9
//!    range polynomial `P_9(v) = \prod_{b=-4}^4 (v - b) = 0 (mod q)`
//!    (`||z_j||_inf <= 4`, `||z'_j||_inf <= 4`) and the linear identity
//!    `A^T z_j + z'_j = u_{S[j]} = a_{S[j]} + c_{S[j]} b_{S[j]} (mod q)`
//!    against the authenticated `EpochTree` columns under `member_epoch_roots`.
//! 2. **Deterministic `Opened` re-encryption:** Every `TicketVerdict::Opened`
//!    ticket's `tape` deterministically rebuilds the entire ciphertext header
//!    across all `N` committee seats and authenticates the AEAD body for the
//!    ciphertext hashing to `ct_digest`.
//! 3. **Unforgeable batch `Void` refutation:** For every `TicketVerdict::Void`
//!    ticket (across `Mode::Ramp`, `Mode::RomCompact`, `Mode::Exact128`, and
//!    `Mode::Rom48`), either the ciphertext is syntactically shorter than a
//!    header + AEAD tag, or the `t` authentic short keys `S` decrypt the
//!    ciphertext's wraps (proved exactly inside the same `P_9` + univariate
//!    sumcheck linear system via balanced base-9 Voronoi interval digits in
//!    `[-4, 4]`) to shares / reconciled ROM seeds whose unique degree-`< t`
//!    `GF(2^16)` interpolant `tape_cand` **fails** deterministic re-encryption
//!    (`BlockCtx::reopen(ct, tape_cand).is_err()`).
//!
//! ### Algebraic layout & soundness (`<= 2^-128`)
//!
//! Let `ell` be a power of two dividing `q - 1` with `ell >= t` and `B = floor(ell / t)`,
//! so each seat `j in 0..t` occupies `B` sub-columns `c = j + t * k_lo`
//! (`0 <= k_lo < B`) on the subgroup `H_ell`. The seat pitch is `t` itself, not the
//! next power of two: the rank-1 structure needs only a `seat x sub-column` product
//! layout, and pitch `t` fits `floor(ell / t)` sub-columns where a power-of-two pitch
//! fits `ell / 2^ceil(log2 t)` (23 against 16 at `t = 86`, 11 against 8 at `t = 342`,
//! 5 against 4 at `t = 1366`), which removes that share of witness rows from every
//! opened column.
//! All witness entries (`z_j`, `z'_j`, and base-9 Voronoi digits for every
//! `Void` ticket's wrap coordinates) lie in `{-4, ..., +4}` and are arranged
//! into an `R x ell` matrix `W` of base-field polynomials `p_r in F[X]_{< ell}`.
//!
//! - **Round 1 (`root_W`):** Merkle commitment to the `N_code = 32 * ell` coset
//!   evaluations of the `R` rows of `W`.
//! - **Challenge 1 (`ch1`):** `GF(q^6)` vectors `gamma` (`P_9` batching),
//!   `r_seat` (length `t`), `r_auth` (length `m`), and per-`Void`-ticket wrap
//!   and cap challenge vectors. Because the linear constraint matrix is rank-1
//!   separable (`A_mat[r, j + t * k_lo] = r_seat[j] * C_coord[r, k_lo]`),
//!   evaluating the linear check polynomial `L(X) = \sum_r q_r(X) p_r(X)` takes
//!   only `B` polynomial products for the prover and `O(Q_col * ell)` barycentric
//!   ops for the verifier.
//! - **Round 2 (`root_Q`):** Merkle commitment to `10` degree-`< ell` extension
//!   polynomials (`60` base rows): the `8` degree-`< ell` chunks `g_0..g_7` of
//!   `g(X) = (\sum_r gamma_r P_9(p_r(X))) / (X^ell - 1)` plus the univariate
//!   sumcheck pair `(L_quo, h)` satisfying `L(X) = target/ell + X*h(X) + (X^ell - 1)*L_quo(X)`
//!   with `deg(h) <= ell - 2`.
//! - **Challenge 2 (`ch2`):** `GF(q^6)` proximity-combination challenges
//!   `(alpha, beta)` folding all `R + 11` rows (including virtual `X * h`) into
//!   a single degree-`< ell` extension polynomial `w(X)` (`ell` elements in `GF(q^6)`).
//! - **Challenge 3 (`ch3`):** `Q_col = 134` column queries in `[0, N_code)` with
//!   deduplicated Merkle multi-proofs for `root_W` and `root_Q`.
//!
//! At rate `ell / N_code = 1/32` (`N_code = 32 * ell`), unique-decoding radius
//! `e = floor((N_code - ell - 1) / 2)` gives `P = max(N_code - e - 1, ell - 1 + e, 9 * ell - 1)
//! = (33 / 64) * N_code`, so `(P / N_code)^134 = (33 / 64)^134 < 2^-128.05` and
//! stage-1 soundness `N_code / q^6 <= 2^-134` across all tiers `N in [1, 2048]`.

use super::{
    Admitted, Epoch, Hash, Mode, Setup, Vector, adaptive,
    cipher::{BlockCtx, header_len_for, inputs_for, tape_len_for},
    dirfree::{DirFreeError, EpochTree, FullRelease, SilentColumn, public_keys},
    field::interpolate as gf16_interpolate,
    read,
    ring::{D, Poly},
    vectors,
    wire::{decompress, unpack as wire_unpack},
    xof,
    zq::{Domain, EXT, Ext, Field, ZERO},
};
use sha3::{
    Shake256,
    digest::{ExtendableOutput, Update},
};

/// Number of degree-`< ell` quotient chunks splitting `g(X) = c_gamma(X) / (X^ell - 1)`.
const G_CHUNKS: usize = 8;
/// Total extension polynomials committed in round 2: `g_0..g_7`, `L_quo`, `h`.
const Q_EXT_ROWS: usize = G_CHUNKS + 2;
/// Base-field rows in the round-2 Merkle tree (`10 * 6 = 60`).
const Q_BASE_ROWS: usize = Q_EXT_ROWS * EXT;
/// Number of `beta` challenges: `g_0..g_7`, `L_quo`, `h`, and virtual `X * h`.
const BETA_LEN: usize = Q_EXT_ROWS + 1;
/// ChaCha20-Poly1305 authentication tag bytes.
const AEAD_TAG: usize = 16;

/// Domain-separated 32-byte digest of a ciphertext bound into [TicketVerdict].
pub fn ct_digest(ct: &[u8]) -> Hash {
    read(&mut xof(&[b"srpw/1/succinct/ct", ct]))
}

/// Public per-ticket verdict in a [BlockStatement].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TicketVerdict {
    /// Ciphertext deterministically re-encrypts from `tape` to `ct_digest`.
    Opened {
        ct_digest: Hash,
        mode: Mode,
        tape: Vec<u8>,
    },
    /// Ciphertext fails deterministic re-encryption under the `t` authentic
    /// releasing seats `S` (or is syntactically shorter than a header + tag).
    Void { ct_digest: Hash, mode: Mode },
}

impl TicketVerdict {
    pub fn ct_digest(&self) -> Hash {
        match self {
            Self::Opened { ct_digest, .. } | Self::Void { ct_digest, .. } => *ct_digest,
        }
    }
    pub fn mode(&self) -> Mode {
        match self {
            Self::Opened { mode, .. } | Self::Void { mode, .. } => *mode,
        }
    }
}

/// Public statement of a succinct block-opening and batch-`Void` proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlockStatement {
    pub epoch: Epoch,
    /// The non-empty batch of the epoch whose registered pairs the committee uses.
    pub batch_idx: usize,
    /// The slot of the ticket block. Batches count only the slots that had a seen
    /// ticket, so the slot is not `epoch.first_slot + batch_idx` once a slot was empty.
    pub slot: u64,
    pub block_id: Hash,
    pub threshold: usize,
    pub member_epoch_roots: Vec<Hash>,
    pub verdicts: Vec<TicketVerdict>,
}

/// Per-`Void`-ticket public evidence bound into the statement before round 1.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VoidEvidence {
    /// Ciphertext is shorter than `header_len + 16`; trivially void.
    MalformedLength,
    /// `Mode::Ramp` or `Mode::Exact128`: candidate tape reconstructed from the
    /// `t` releasing seats `S`; verifier confirms `reopen(ct, tape_cand).is_err()`
    /// and Ligero proves every seat's wrap decodes to the degree-`< t` share of `tape_cand`.
    ReconstructedTape { tape_cand: Vec<u8> },
    /// `Mode::RomCompact` or `Mode::Rom48`: reconciled 128-bit ROM seeds for
    /// the `t` releasing seats `S`; verifier unmasks the shares, interpolates
    /// `tape_cand`, confirms `reopen(ct, tape_cand).is_err()`, and Ligero proves
    /// every seat's wrap reconciles to `r_seeds[j]`.
    ReconciledSeeds { r_seeds: Vec<[u8; 16]> },
}

impl VoidEvidence {
    fn encode(&self, out: &mut Vec<u8>) {
        match self {
            Self::MalformedLength => out.push(0),
            Self::ReconstructedTape { tape_cand } => {
                out.push(1);
                out.extend_from_slice(&(tape_cand.len() as u32).to_le_bytes());
                out.extend_from_slice(tape_cand);
            }
            Self::ReconciledSeeds { r_seeds } => {
                out.push(2);
                out.extend_from_slice(&(r_seeds.len() as u32).to_le_bytes());
                for s in r_seeds {
                    out.extend_from_slice(s);
                }
            }
        }
    }

    fn decode<'a>(rest: &mut &'a [u8]) -> Option<Self> {
        let tag = *take_slice(rest, 1)?.first()?;
        match tag {
            0 => Some(Self::MalformedLength),
            1 => {
                let len = u32::from_le_bytes(take_slice(rest, 4)?.try_into().ok()?) as usize;
                let tape_cand = take_slice(rest, len)?.to_vec();
                Some(Self::ReconstructedTape { tape_cand })
            }
            2 => {
                let count = u32::from_le_bytes(take_slice(rest, 4)?.try_into().ok()?) as usize;
                let raw = take_slice(rest, count.checked_mul(16)?)?;
                let r_seeds = raw
                    .chunks_exact(16)
                    .map(|c| c.try_into().unwrap())
                    .collect();
                Some(Self::ReconciledSeeds { r_seeds })
            }
            _ => None,
        }
    }

    pub fn wire_len(&self) -> usize {
        match self {
            Self::MalformedLength => 1,
            Self::ReconstructedTape { tape_cand } => 1 + 4 + tape_cand.len(),
            Self::ReconciledSeeds { r_seeds } => 1 + 4 + 16 * r_seeds.len(),
        }
    }
}

/// The plaintext of each ticket in ticket order: `None` for a `Void` ticket.
pub type OpenedTickets = Vec<Option<Vec<u8>>>;

/// Errors produced during proving or verifying a [SuccinctBlockProof].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SuccinctError {
    Parameters,
    TooFewValidReleases,
    EpochRootMismatch(usize),
    ColumnAuth(DirFreeError),
    TicketCountMismatch,
    CiphertextDigestMismatch(usize),
    OpenedReencryptFailed(usize),
    InvalidVoidEvidence(usize),
    FalseVoid(usize),
    InvalidSeatBitmap,
    MalformedProofEncoding,
    NonExactWitness,
    MerkleVerificationFailed,
    ProximityCheckFailed,
    RangeCheckFailed,
    LinearCheckFailed,
    /// A full-length `Void` ticket with no key set and no proof.
    MissingVoidProof(usize),
    /// A key set or a proof on a block with no full-length `Void` ticket: its bytes
    /// would be nobody's to pay for.
    VoidProofWithoutVoid,
    /// The key set is not exactly `t` distinct valid releases for the block.
    InvalidKeySet(super::Error),
}

/// Interleaved-RS / Ligero code parameters for [SuccinctBlockProof].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SuccinctShape {
    /// Subgroup size carrying witness rows (power of two dividing `q - 1`).
    pub ell: usize,
    /// Coset NTT subgroup size (`ell <= h`, power of two dividing `q - 1`).
    pub h: usize,
    /// Number of cosets of `H` (`N_code = h * cosets`, power of two).
    pub cosets: usize,
    /// Number of queried columns drawn with replacement (`Q_col`).
    pub q_col: usize,
}

impl SuccinctShape {
    pub fn n_code(&self) -> usize {
        self.h * self.cosets
    }

    /// Unique decoding radius `e = floor((N_code - ell - 1) / 2)`.
    pub fn radius(&self) -> usize {
        (self.n_code() - self.ell - 1) / 2
    }

    /// Worst-case number of columns passing all checks on a false statement
    /// outside stage-1 bad events: `max(N_code - e - 1, ell - 1 + e, 9 * ell - 1)`.
    pub fn passing(&self) -> usize {
        let n = self.n_code();
        let e = self.radius();
        (n - e - 1).max(self.ell - 1 + e).max(9 * self.ell - 1)
    }

    /// Query-stage soundness bits `q_col * log2(N_code / passing)`.
    pub fn query_bits(&self) -> f64 {
        self.q_col as f64 * (self.n_code() as f64 / self.passing() as f64).log2()
    }

    /// First-stage soundness bits `6 * log2(q) - log2(N_code)`.
    pub fn challenge_bits(&self, q: u32) -> f64 {
        EXT as f64 * (q as f64).log2() - (self.n_code() as f64).log2()
    }

    /// Validate algebraic invariants required by the protocol.
    pub fn check(&self, f: &Field, threshold: usize) -> Result<(), SuccinctError> {
        let n = self.n_code();
        if threshold == 0
            || !self.ell.is_power_of_two()
            || !self.h.is_power_of_two()
            || !self.cosets.is_power_of_two()
            || self.q_col == 0
            || self.ell < threshold
            || self.ell > self.h
            || !(f.q as usize - 1).is_multiple_of(self.h)
            || self.cosets >= (f.q as usize - 1) / self.h
            || 9 * self.ell >= n
            || self.passing() >= n
        {
            return Err(SuccinctError::Parameters);
        }
        Ok(())
    }

    /// Standard `<= 2^-128` shape (rate `1/32`, `N_code = 32 * ell`, `Q_col = 134`)
    /// tuned across committee sizes `N = 1..=2048`.
    pub fn standard_for(setup: &Setup, threshold: usize) -> Result<Self, SuccinctError> {
        if threshold == 0 || threshold > setup.n {
            return Err(SuccinctError::Parameters);
        }
        let max_two_adic = 1usize << (setup.field.q - 1).trailing_zeros();
        let target_ell = match setup.n {
            1..=32 => 1024,
            33..=128 => 2048,
            129..=512 => 4096,
            _ => 8192,
        };
        let ell = target_ell
            .max(threshold.next_power_of_two())
            .min(max_two_adic);
        if ell < threshold {
            return Err(SuccinctError::Parameters);
        }
        let n_code = 32 * ell;
        let h = if max_two_adic >= 32_768 && ell >= 8192 {
            32_768
        } else {
            4096.max(ell).min(max_two_adic)
        };
        let cosets = n_code / h;
        let mut shape = Self {
            ell,
            h,
            cosets,
            q_col: 134,
        };
        while shape.query_bits() < 128.0 {
            shape.q_col += 1;
        }
        shape.check(&setup.field, threshold)?;
        debug_assert!(shape.query_bits() >= 128.0 && shape.challenge_bits(setup.field.q) >= 128.0);
        Ok(shape)
    }
}

/// Serialized non-ZK succinct block-opening and batch-`Void` proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SuccinctBlockProof {
    shape: SuccinctShape,
    n_members: usize,
    n_rows: usize,
    seat_bitmap: Vec<u8>,
    void_evidences: Vec<VoidEvidence>,
    root_w: Hash,
    root_q: Hash,
    w_raw: Vec<u8>,
    cols_w_raw: Vec<u8>,
    merkle_w: Vec<Hash>,
    cols_q_raw: Vec<u8>,
    merkle_q: Vec<Hash>,
}

impl SuccinctBlockProof {
    pub fn shape(&self) -> SuccinctShape {
        self.shape
    }

    pub fn n_rows(&self) -> usize {
        self.n_rows
    }

    pub fn seats(&self) -> Vec<usize> {
        unpack_bitmap(&self.seat_bitmap, self.n_members).unwrap_or_default()
    }

    pub fn void_evidences(&self) -> &[VoidEvidence] {
        &self.void_evidences
    }

    /// Exact canonical wire byte length of this proof.
    pub fn wire_len(&self) -> usize {
        self.encode().len()
    }

    /// Component-wise wire byte breakdown `(header_meta, void_evidences, w_poly, cols_w, cols_q, merkle_w, merkle_q)`.
    pub fn byte_breakdown(&self) -> (usize, usize, usize, usize, usize, usize, usize) {
        let header_meta = 6 * 4 + 4 + self.seat_bitmap.len() + 4 + 64 + 4 + 4 + 4 + 4 + 4;
        let void_b: usize = self.void_evidences.iter().map(VoidEvidence::wire_len).sum();
        (
            header_meta,
            void_b,
            self.w_raw.len(),
            self.cols_w_raw.len(),
            self.cols_q_raw.len(),
            self.merkle_w.len() * 32,
            self.merkle_q.len() * 32,
        )
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        for x in [
            self.shape.ell,
            self.shape.h,
            self.shape.cosets,
            self.shape.q_col,
            self.n_members,
            self.n_rows,
        ] {
            out.extend_from_slice(&(x as u32).to_le_bytes());
        }
        out.extend_from_slice(&(self.seat_bitmap.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.seat_bitmap);
        out.extend_from_slice(&(self.void_evidences.len() as u32).to_le_bytes());
        for ev in &self.void_evidences {
            ev.encode(&mut out);
        }
        out.extend_from_slice(&self.root_w);
        out.extend_from_slice(&self.root_q);
        out.extend_from_slice(&(self.w_raw.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.w_raw);
        out.extend_from_slice(&(self.cols_w_raw.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.cols_w_raw);
        out.extend_from_slice(&(self.merkle_w.len() as u32).to_le_bytes());
        for h in &self.merkle_w {
            out.extend_from_slice(h);
        }
        out.extend_from_slice(&(self.cols_q_raw.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.cols_q_raw);
        out.extend_from_slice(&(self.merkle_q.len() as u32).to_le_bytes());
        for h in &self.merkle_q {
            out.extend_from_slice(h);
        }
        out
    }

    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let mut rest = bytes;
        let read_u32 = |r: &mut &[u8]| -> Option<usize> {
            Some(u32::from_le_bytes(take_slice(r, 4)?.try_into().ok()?) as usize)
        };
        let ell = read_u32(&mut rest)?;
        let h = read_u32(&mut rest)?;
        let cosets = read_u32(&mut rest)?;
        let q_col = read_u32(&mut rest)?;
        let n_members = read_u32(&mut rest)?;
        let n_rows = read_u32(&mut rest)?;
        let bm_len = read_u32(&mut rest)?;
        let seat_bitmap = take_slice(&mut rest, bm_len)?.to_vec();
        let ev_count = read_u32(&mut rest)?;
        // Every evidence takes at least one byte, so a count beyond the remaining bytes
        // is malformed; refusing it here keeps the allocation bounded by the input.
        if ev_count > rest.len() {
            return None;
        }
        let mut void_evidences = Vec::with_capacity(ev_count);
        for _ in 0..ev_count {
            void_evidences.push(VoidEvidence::decode(&mut rest)?);
        }
        let root_w: Hash = take_slice(&mut rest, 32)?.try_into().ok()?;
        let root_q: Hash = take_slice(&mut rest, 32)?.try_into().ok()?;
        let w_len = read_u32(&mut rest)?;
        let w_raw = take_slice(&mut rest, w_len)?.to_vec();
        let cw_len = read_u32(&mut rest)?;
        let cols_w_raw = take_slice(&mut rest, cw_len)?.to_vec();
        let mw_count = read_u32(&mut rest)?;
        let mw_raw = take_slice(&mut rest, mw_count.checked_mul(32)?)?;
        let merkle_w = mw_raw
            .chunks_exact(32)
            .map(|c| c.try_into().unwrap())
            .collect();
        let cq_len = read_u32(&mut rest)?;
        let cols_q_raw = take_slice(&mut rest, cq_len)?.to_vec();
        let mq_count = read_u32(&mut rest)?;
        let mq_raw = take_slice(&mut rest, mq_count.checked_mul(32)?)?;
        let merkle_q = mq_raw
            .chunks_exact(32)
            .map(|c| c.try_into().unwrap())
            .collect();
        if !rest.is_empty() {
            return None;
        }
        Some(Self {
            shape: SuccinctShape {
                ell,
                h,
                cosets,
                q_col,
            },
            n_members,
            n_rows,
            seat_bitmap,
            void_evidences,
            root_w,
            root_q,
            w_raw,
            cols_w_raw,
            merkle_w,
            cols_q_raw,
            merkle_q,
        })
    }
}

fn take_slice<'a>(rest: &mut &'a [u8], len: usize) -> Option<&'a [u8]> {
    if rest.len() < len {
        return None;
    }
    let (head, tail) = rest.split_at(len);
    *rest = tail;
    Some(head)
}

/// Zero-padded little-endian fixed-width packer for `Z_q` field elements.
fn pack_u32(values: impl IntoIterator<Item = u32>, bits: usize) -> Vec<u8> {
    let mut out = Vec::new();
    let (mut buf, mut len) = (0u64, 0usize);
    for v in values {
        debug_assert!(v < (1u32 << bits));
        buf |= (v as u64) << len;
        len += bits;
        while len >= 8 {
            out.push(buf as u8);
            buf >>= 8;
            len -= 8;
        }
    }
    if len > 0 {
        out.push(buf as u8);
    }
    out
}

fn packed_len(count: usize, bits: usize) -> usize {
    (count * bits).div_ceil(8)
}

/// Canonical fixed-width unpacker: refuses wrong byte length, any `x >= q`,
/// and any nonzero trailing padding bits.
fn unpack_u32(raw: &[u8], count: usize, f: &Field) -> Option<Vec<u32>> {
    if raw.len() != packed_len(count, f.bits) {
        return None;
    }
    let mut bytes = raw.iter();
    let (mut buf, mut len) = (0u64, 0usize);
    let mut out = Vec::with_capacity(count);
    let mask = (1u64 << f.bits) - 1;
    for _ in 0..count {
        while len < f.bits {
            buf |= (*bytes.next()? as u64) << len;
            len += 8;
        }
        let x = (buf & mask) as u32;
        buf >>= f.bits;
        len -= f.bits;
        if x >= f.q {
            return None;
        }
        out.push(x);
    }
    (buf == 0).then_some(out)
}

fn pack_ext(poly: &[Ext], bits: usize) -> Vec<u8> {
    pack_u32(poly.iter().flatten().copied(), bits)
}

fn unpack_ext(raw: &[u8], count: usize, f: &Field) -> Option<Vec<Ext>> {
    let flat = unpack_u32(raw, count * EXT, f)?;
    Some(flat.as_chunks::<EXT>().0.to_vec())
}

/// Canonical `n`-bit bitmap of strictly ascending member indices in `0..n`.
fn pack_bitmap(seats: &[usize], n: usize) -> Vec<u8> {
    let mut bm = vec![0u8; n.div_ceil(8)];
    for &s in seats {
        debug_assert!(s < n);
        bm[s / 8] |= 1u8 << (s % 8);
    }
    bm
}

/// Unpack a canonical `n`-bit bitmap, rejecting wrong length or nonzero padding bits `>= n`.
fn unpack_bitmap(bm: &[u8], n: usize) -> Option<Vec<usize>> {
    if bm.len() != n.div_ceil(8) {
        return None;
    }
    let mut seats = Vec::new();
    for (byte_idx, &b) in bm.iter().enumerate() {
        for bit in 0..8 {
            let idx = byte_idx * 8 + bit;
            let set = (b >> bit) & 1 == 1;
            if idx >= n {
                if set {
                    return None;
                }
            } else if set {
                seats.push(idx);
            }
        }
    }
    Some(seats)
}

/// Exact degree-9 range polynomial `P_9(v) = v (v^2 - 1)(v^2 - 4)(v^2 - 9)(v^2 - 16)`.
/// Vanishes over `Z_q` (`q > 9` prime) if and only if `v in {-4, -3, -2, -1, 0, 1, 2, 3, 4}`.
#[inline]
pub fn poly9(f: &Field, v: u32) -> u32 {
    let v2 = f.mul(v, v);
    let t1 = f.sub(v2, 1);
    let t2 = f.sub(v2, 4);
    let t3 = f.sub(v2, 9);
    let t4 = f.sub(v2, 16);
    let p12 = f.mul(t1, t2);
    let p34 = f.mul(t3, t4);
    f.mul(v, f.mul(p12, p34))
}

/// Construct positive integer weights `w_0, ..., w_{L-1}` for any multiple of 8
/// `u8_max = 8 * T` such that `{ sum c_k w_k : c_k in 0..=8 } == [0, u8_max]`
/// with zero gaps and exact upper bound `8 * sum w_k == u8_max`.
pub(crate) fn weights_for_mult8(u8_max: u64) -> Vec<u64> {
    debug_assert_eq!(u8_max % 8, 0);
    let mut rem = u8_max / 8;
    let mut weights = Vec::new();
    let mut covered = 0u64;
    while rem > 0 {
        let w = rem.min(8 * covered + 1);
        weights.push(w);
        covered += w;
        rem -= w;
    }
    debug_assert_eq!(8 * covered, u8_max);
    weights
}

/// Decompose `x in [0, u8_max + 8 - is_narrow]` into signed digits in `[-4..=4]`:
/// `weights.len()` base digits `d_k`, plus `(d_a, d_cap)` satisfying
/// `sum w_k (d_k + 4) + (d_a + 4) == x` and `d_cap - d_a == is_narrow`.
pub(crate) fn decompose_unified(x: u64, weights: &[u64], is_narrow: u8) -> Vec<i32> {
    debug_assert!(is_narrow <= 1);
    let max_ca = (8 - is_narrow) as u64;
    let c_a = x.min(max_ca);
    let c_cap = c_a + is_narrow as u64;
    let mut rest = x - c_a;
    let mut digits = vec![0i32; weights.len() + 2];
    for k in (0..weights.len()).rev() {
        let w = weights[k];
        let c = (rest / w).min(8);
        rest -= c * w;
        digits[k] = c as i32 - 4;
    }
    debug_assert_eq!(rest, 0);
    digits[weights.len()] = c_a as i32 - 4;
    digits[weights.len() + 1] = c_cap as i32 - 4;
    digits
}

/// Exact cyclic Voronoi interval `(start, is_narrow)` in `Z_q` (`q = 4M + 1`)
/// for `wire::compress(w, q, 1) == bit`:
/// `compress(w, q, 1) == bit` iff `(w - start) mod q in [0, 2M - is_narrow]`.
#[inline]
pub(crate) fn compress1_interval(bit: u8, q: u32) -> (u32, u8) {
    debug_assert!(bit <= 1 && (q - 1).is_multiple_of(4));
    let m = (q - 1) / 4;
    if bit == 0 { (q - m, 0) } else { (m + 1, 1) }
}

/// Exact cyclic Voronoi interval `(start, is_narrow)` in `Z_q` (`q = 4M + 1`)
/// for `adaptive::reconcile_open_coord(y, hint1, q) == seed2`:
/// `reconcile_open_coord(y, hint1, q) == seed2` iff `(y - start) mod q in [0, M - is_narrow]`.
#[inline]
pub(crate) fn reconcile_interval(hint1: u8, seed2: u8, q: u32) -> (u32, u8) {
    debug_assert!(hint1 <= 1 && seed2 < 4 && (q - 1).is_multiple_of(4));
    let q64 = q as i64;
    let m = ((q - 1) / 4) as i64;
    let c = 8 + (1 - 2 * hint1 as i64) * q64;
    let lo_num = 4 * q64 * seed2 as i64 - c;
    let hi_num = 4 * q64 * (seed2 as i64 + 1) - c - 1;
    let y_lo = (lo_num + 15).div_euclid(16);
    let y_hi = hi_num.div_euclid(16);
    let width = y_hi - y_lo;
    debug_assert!(width == m || width == m - 1);
    let is_narrow = if width == m { 0 } else { 1 };
    (y_lo.rem_euclid(q64) as u32, is_narrow)
}

/// Sub-columns per seat in the witness layout: seat `j in 0..t` occupies positions
/// `j + t * k_lo` (`0 <= k_lo < seat_stride`) of `H_ell`, all below `t * seat_stride <= ell`.
#[inline]
fn seat_stride(ell: usize, t: usize) -> usize {
    debug_assert!(t >= 1 && t <= ell);
    ell / t
}

fn merkle_leaf(tag: &[u8], col_packed: &[u8]) -> Hash {
    read(&mut xof(&[b"srpw/1/succinct/leaf", tag, col_packed]))
}

fn merkle_node(left: &Hash, right: &Hash) -> Hash {
    read(&mut xof(&[b"srpw/1/succinct/node", left, right]))
}

fn merkle_finish(nodes: &mut [Hash], n_leaves: usize) -> Hash {
    debug_assert_eq!(nodes.len(), 2 * n_leaves);
    for i in (1..n_leaves).rev() {
        nodes[i] = merkle_node(&nodes[2 * i], &nodes[2 * i + 1]);
    }
    nodes[1]
}

/// Emit canonical deduplicated sibling hashes for sorted unique leaf indices `picks`.
fn merkle_open(nodes: &[Hash], n_leaves: usize, picks: &[usize]) -> Vec<Hash> {
    debug_assert!(!picks.is_empty());
    let mut cur: Vec<usize> = picks.iter().map(|&p| n_leaves + p).collect();
    let mut siblings = Vec::new();
    while cur.len() > 1 || cur[0] > 1 {
        let mut next = Vec::with_capacity(cur.len());
        let mut i = 0;
        while i < cur.len() {
            let idx = cur[i];
            if i + 1 < cur.len() && cur[i + 1] == (idx ^ 1) {
                next.push(idx >> 1);
                i += 2;
            } else {
                siblings.push(nodes[idx ^ 1]);
                next.push(idx >> 1);
                i += 1;
            }
        }
        cur = next;
    }
    siblings
}

/// Verify canonical deduplicated sibling hashes against `root`, refusing extra or missing hashes.
fn merkle_verify(
    root: &Hash,
    n_leaves: usize,
    picks: &[usize],
    leaf_hashes: &[Hash],
    siblings: &[Hash],
) -> bool {
    if picks.is_empty() || picks.len() != leaf_hashes.len() {
        return false;
    }
    let mut cur: Vec<(usize, Hash)> = picks
        .iter()
        .zip(leaf_hashes)
        .map(|(&p, &h)| (n_leaves + p, h))
        .collect();
    let mut sib_idx = 0usize;
    while cur.len() > 1 || cur[0].0 > 1 {
        let mut next = Vec::with_capacity(cur.len());
        let mut i = 0;
        while i < cur.len() {
            let (idx, h) = cur[i];
            if i + 1 < cur.len() && cur[i + 1].0 == (idx ^ 1) {
                let parent = if idx & 1 == 0 {
                    merkle_node(&h, &cur[i + 1].1)
                } else {
                    merkle_node(&cur[i + 1].1, &h)
                };
                next.push((idx >> 1, parent));
                i += 2;
            } else {
                let Some(&sib) = siblings.get(sib_idx) else {
                    return false;
                };
                sib_idx += 1;
                let parent = if idx & 1 == 0 {
                    merkle_node(&h, &sib)
                } else {
                    merkle_node(&sib, &h)
                };
                next.push((idx >> 1, parent));
                i += 1;
            }
        }
        cur = next;
    }
    sib_idx == siblings.len() && cur[0].0 == 1 && cur[0].1 == *root
}

/// Multi-coset Vandermonde inverter for interpolating degree-`< k_cosets * H`
/// polynomials from their evaluations on `k_cosets` distinct cosets `s_c * H`.
struct MultiCoset {
    k_cosets: usize,
    h: usize,
    /// `k_cosets x k_cosets` inverse Vandermonde matrix `V^{-1}` where `V[c][d] = (s_c^H)^d`.
    v_inv: Vec<Vec<u32>>,
}

impl MultiCoset {
    fn new(f: &Field, h: usize, shifts: &[u32]) -> Self {
        let k = shifts.len();
        let cs: Vec<u32> = shifts.iter().map(|&s| f.pow(s, h as u64)).collect();
        let mut aug = vec![vec![0u32; 2 * k]; k];
        for r in 0..k {
            let mut p = 1u32;
            for c in 0..k {
                aug[r][c] = p;
                p = f.mul(p, cs[r]);
            }
            aug[r][k + r] = 1;
        }
        for col in 0..k {
            let pivot = (col..k)
                .find(|&r| aug[r][col] != 0)
                .expect("distinct cosets");
            aug.swap(col, pivot);
            let inv_p = f.inv(aug[col][col]);
            for x in &mut aug[col] {
                *x = f.mul(*x, inv_p);
            }
            for r in 0..k {
                if r == col || aug[r][col] == 0 {
                    continue;
                }
                let factor = aug[r][col];
                for c in col..2 * k {
                    let sub = f.mul(factor, aug[col][c]);
                    aug[r][c] = f.sub(aug[r][c], sub);
                }
            }
        }
        let v_inv = aug.into_iter().map(|row| row[k..].to_vec()).collect();
        Self {
            k_cosets: k,
            h,
            v_inv,
        }
    }

    /// Reconstruct exact polynomial coefficients (length `k_cosets * H`) from
    /// per-coset interpolated remainders `R_c(X) = P(X) mod (X^H - s_c^H)`.
    fn combine_remainders(&self, f: &Field, remainders: &[Vec<u32>]) -> Vec<u32> {
        debug_assert_eq!(remainders.len(), self.k_cosets);
        let mut coeffs = vec![0u32; self.k_cosets * self.h];
        for block in 0..self.k_cosets {
            let dst = &mut coeffs[block * self.h..(block + 1) * self.h];
            for c in 0..self.k_cosets {
                let w = self.v_inv[block][c];
                if w == 0 {
                    continue;
                }
                for (d, &rc) in dst.iter_mut().zip(&remainders[c]) {
                    *d = f.add(*d, f.mul(w, rc));
                }
            }
        }
        coeffs
    }
}

/// Build the exact coefficient-dot-product adjoint matrix `A_adj` of `z -> A^T z`
/// so that `<r, A^T z> == <A_adj r, z> (mod q)` for all `r, z in Z_q^m`.
fn build_adjoint_matrix(setup: &Setup) -> Vec<Poly> {
    let k = setup.k;
    let q = setup.ring.q;
    let mut adj_coeffs = vec![[0i32; D]; k * k];
    // Column `j` of `A^T` is `A^T(e_j)` where `e_j` has 1 in polynomial `j`, coeff 0.
    // Its `i`-th polynomial entry is `A[j, i]`, so the adjoint block `(j, i)` uses
    // `A[j, i](X^{-1}) mod (X^D + 1)`: coeff 0 stays, coeff `t > 0` is `-A[j, i][D - t]`.
    for j in 0..k {
        let mut ej = vec![[0i32; D]; k];
        ej[j][0] = 1;
        let col = setup.ring.apply(&setup.matrix, &ej, true);
        for i in 0..k {
            let p = &col[i];
            let mut rev = [0i32; D];
            rev[0] = p[0].rem_euclid(q);
            for t in 1..D {
                rev[t] = (-p[D - t]).rem_euclid(q);
            }
            // In `ring.apply(&adj, r, false)`, output `j` sums `adj[j * k + i] * r[i]`.
            adj_coeffs[j * k + i] = rev;
        }
    }
    setup.ring.matrix(adj_coeffs)
}

/// Apply the coefficient-dot-product adjoint of `A^T` to an `m`-vector over `GF(q^6)`.
fn adjoint_apply_ext(setup: &Setup, adj_matrix: &[Poly], r: &[Ext]) -> Vec<Ext> {
    let k = setup.k;
    let m = k * D;
    debug_assert_eq!(r.len(), m);
    let mut out = vec![ZERO; m];
    for lane in 0..EXT {
        let mut r_polys = vec![[0i32; D]; k];
        for p in 0..k {
            for h in 0..D {
                r_polys[p][h] = r[p * D + h][lane] as i32;
            }
        }
        let img = setup.ring.apply(adj_matrix, &r_polys, false);
        for p in 0..k {
            for h in 0..D {
                out[p * D + h][lane] = img[p][h] as u32;
            }
        }
    }
    out
}

/// Accumulate `sum_{idx} scale[idx] * v_{stride * idx}` into `acc[0..m]`,
/// where `<v_pos, z> == inner(c1, z)[pos] (mod q)` for `pos = stride * idx`.
fn accumulate_c1_dot_ext(f: &Field, c1: &[Poly], stride: usize, scales: &[Ext], acc: &mut [Ext]) {
    let k = c1.len();
    debug_assert_eq!(acc.len(), k * D);
    for (idx, sc) in scales.iter().enumerate() {
        let pos = stride * idx;
        debug_assert!(pos < D);
        for p in 0..k {
            let base = p * D;
            for j in 0..=pos {
                let coeff = c1[p][pos - j] as u32;
                let term = f.ext_scale(sc, coeff);
                acc[base + j] = f.ext_add(&acc[base + j], &term);
            }
            for j in (pos + 1)..D {
                let coeff = f.sub(0, c1[p][D + pos - j] as u32);
                let term = f.ext_scale(sc, coeff);
                acc[base + j] = f.ext_add(&acc[base + j], &term);
            }
        }
    }
}

/// Montgomery batch inversion in `F`: given nonzero `xs`, returns `xs[i]^{-1}`.
fn batch_inv(f: &Field, xs: &[u32]) -> Vec<u32> {
    if xs.is_empty() {
        return Vec::new();
    }
    let mut prefix = Vec::with_capacity(xs.len());
    let mut prod = 1u32;
    for &x in xs {
        prod = f.mul(prod, x);
        prefix.push(prod);
    }
    let mut inv_prod = f.inv(prod);
    let mut out = vec![0u32; xs.len()];
    for i in (1..xs.len()).rev() {
        out[i] = f.mul(inv_prod, prefix[i - 1]);
        inv_prod = f.mul(inv_prod, xs[i]);
    }
    out[0] = inv_prod;
    out
}

/// Parsed full-length `Void` ticket equations shared identically by prover and verifier.
struct ActiveVoid {
    c1: Vec<Poly>,
    stride: usize,
    n_coords: usize,
    weights: Vec<u64>,
    n_digits: usize,
    /// `+1` for `Ramp`/`Exact128`/`Rom48`, `-1` for `RomCompact`.
    sign_digits: i32,
    /// Per releasing seat `j in 0..t`, per coord `h in 0..n_coords`: public RHS of wrap equation.
    rhs_wrap: Vec<Vec<u32>>,
    /// Per releasing seat `j in 0..t`, per coord `h in 0..n_coords`: public RHS (`0` or `1`) of cap equation.
    rhs_cap: Vec<Vec<u32>>,
    /// Per releasing seat `j in 0..t`, per coord `h in 0..n_coords`: `is_narrow` (`0` or `1`) for witness generation.
    is_narrow: Vec<Vec<u8>>,
    /// Per releasing seat `j in 0..t`, per coord `h in 0..n_coords`: interval start for witness generation.
    starts: Vec<Vec<u32>>,
    /// Per releasing seat `j in 0..t`, per coord `h in 0..n_coords`: decompressed `v_dec` (for `sign_digits > 0`).
    v_decs: Vec<Vec<u32>>,
}

fn rom48_wrap_mask(domain: &Hash, id: &Hash, member: usize, r_seed: &[u8; 16]) -> [u8; 16] {
    read(&mut xof(&[
        b"srpw/1/rom-wrap",
        domain,
        id,
        &(member as u32).to_le_bytes(),
        r_seed,
    ]))
}

fn bytes_to_u16s(bytes: &[u8]) -> Vec<u16> {
    bytes
        .as_chunks::<2>()
        .0
        .iter()
        .map(|&w| u16::from_le_bytes(w))
        .collect()
}

fn mode_index(mode: Mode) -> usize {
    match mode {
        Mode::Ramp => 0,
        Mode::Exact128 => 1,
        Mode::Rom48 => 2,
        Mode::RomCompact => 3,
    }
}

/// Validate every `Opened` ticket via deterministic re-encryption and validate/parse
/// every `Void` ticket's public evidence, rejecting any false `Void` immediately.
fn check_verdicts_and_parse_voids(
    setup: &Setup,
    statement: &BlockStatement,
    u_keys: &[Vector],
    cts: &[&[u8]],
    seats: &[usize],
    void_evidences: &[VoidEvidence],
) -> Result<(Vec<ActiveVoid>, OpenedTickets), SuccinctError> {
    let f = &setup.field;
    let q = f.q;
    let q_i32 = setup.ring.q;
    let t = statement.threshold;
    let slot = statement.slot;
    if cts.len() != statement.verdicts.len() {
        return Err(SuccinctError::TicketCountMismatch);
    }
    let void_count = statement
        .verdicts
        .iter()
        .filter(|v| matches!(v, TicketVerdict::Void { .. }))
        .count();
    if void_evidences.len() != void_count {
        return Err(SuccinctError::InvalidVoidEvidence(0));
    }

    let xs_seats: Vec<u16> = seats.iter().map(|&s| (s + 1) as u16).collect();
    let inputs = inputs_for(setup.n, t);
    let m_quarter = ((q - 1) / 4) as u64;
    let weights_2m = weights_for_mult8(2 * m_quarter - 8);
    let shift_2m = f.red(4 * (weights_2m.iter().sum::<u64>() + 1));
    let weights_m = weights_for_mult8(m_quarter - 8);
    let shift_m = f.red(4 * (weights_m.iter().sum::<u64>() + 1));

    let mut active_voids = Vec::new();
    let mut opened: OpenedTickets = Vec::with_capacity(cts.len());
    let mut ev_cursor = 0usize;

    let mut contexts: [Option<BlockCtx<'_>>; 4] = std::array::from_fn(|_| None);
    for (ticket_idx, (verdict, &ct)) in statement.verdicts.iter().zip(cts).enumerate() {
        if ct_digest(ct) != verdict.ct_digest() {
            return Err(SuccinctError::CiphertextDigestMismatch(ticket_idx));
        }
        let mode = verdict.mode();
        if t < 16 / mode.width() {
            return Err(SuccinctError::Parameters);
        }
        let ctx = contexts[mode_index(mode)]
            .get_or_insert_with(|| BlockCtx::new(setup, slot, t, mode, statement.block_id, u_keys));
        match verdict {
            TicketVerdict::Opened { tape, .. } => {
                if tape.len() != tape_len_for(t, mode) {
                    return Err(SuccinctError::OpenedReencryptFailed(ticket_idx));
                }
                let Ok(plaintext) = ctx.reopen(ct, tape) else {
                    return Err(SuccinctError::OpenedReencryptFailed(ticket_idx));
                };
                opened.push(Some(plaintext));
            }
            TicketVerdict::Void { .. } => {
                opened.push(None);
                let ev = &void_evidences[ev_cursor];
                ev_cursor += 1;
                let hdr_len = header_len_for(setup, mode);
                if ct.len() < hdr_len + AEAD_TAG {
                    if !matches!(ev, VoidEvidence::MalformedLength) {
                        return Err(SuccinctError::InvalidVoidEvidence(ticket_idx));
                    }
                    continue;
                }
                if matches!(ev, VoidEvidence::MalformedLength) {
                    return Err(SuccinctError::InvalidVoidEvidence(ticket_idx));
                }
                let c1_du = adaptive::c1_bits(setup, mode);
                let c1_len = setup.k * D * c1_du / 8;
                let (c1_raw, wraps) = ct[..hdr_len].split_at(c1_len);
                let c1 = vectors(
                    wire_unpack(c1_raw, c1_du).map(|x| decompress(x, q_i32, c1_du)),
                    setup.k,
                );
                let step = mode.wrap_bytes();

                match mode {
                    Mode::Ramp | Mode::Exact128 => {
                        let VoidEvidence::ReconstructedTape { tape_cand } = ev else {
                            return Err(SuccinctError::InvalidVoidEvidence(ticket_idx));
                        };
                        if tape_cand.len() != tape_len_for(t, mode) {
                            return Err(SuccinctError::InvalidVoidEvidence(ticket_idx));
                        }
                        if ctx.reopen(ct, tape_cand).is_ok() {
                            return Err(SuccinctError::FalseVoid(ticket_idx));
                        }
                        let width = mode.width();
                        let n_coords = width * 16;
                        let tape_words = bytes_to_u16s(tape_cand);
                        let shares = gf16_interpolate(&inputs, &tape_words, &xs_seats, width);
                        let mut rhs_wrap = Vec::with_capacity(t);
                        let mut rhs_cap = Vec::with_capacity(t);
                        let mut is_narrow_all = Vec::with_capacity(t);
                        let mut starts_all = Vec::with_capacity(t);
                        let mut v_decs_all = Vec::with_capacity(t);
                        for (j, &seat) in seats.iter().enumerate() {
                            let wrap_slice = &wraps[seat * step..(seat + 1) * step];
                            let v_decs: Vec<u32> = wire_unpack(wrap_slice, 2)
                                .take(n_coords)
                                .map(|v| decompress(v, q_i32, 2) as u32)
                                .collect();
                            let mut rw = Vec::with_capacity(n_coords);
                            let mut rc = Vec::with_capacity(n_coords);
                            let mut nr = Vec::with_capacity(n_coords);
                            let mut st = Vec::with_capacity(n_coords);
                            for h in 0..n_coords {
                                let word = shares[j * width + h / 16];
                                let bit = ((word >> (h % 16)) & 1) as u8;
                                let (start, is_narrow) = compress1_interval(bit, q);
                                rw.push(f.sub(f.sub(v_decs[h], start), shift_2m));
                                rc.push(is_narrow as u32);
                                nr.push(is_narrow);
                                st.push(start);
                            }
                            rhs_wrap.push(rw);
                            rhs_cap.push(rc);
                            is_narrow_all.push(nr);
                            starts_all.push(st);
                            v_decs_all.push(v_decs);
                        }
                        active_voids.push(ActiveVoid {
                            c1,
                            stride: 1,
                            n_coords,
                            weights: weights_2m.clone(),
                            n_digits: weights_2m.len() + 2,
                            sign_digits: 1,
                            rhs_wrap,
                            rhs_cap,
                            is_narrow: is_narrow_all,
                            starts: starts_all,
                            v_decs: v_decs_all,
                        });
                    }
                    Mode::RomCompact => {
                        let VoidEvidence::ReconciledSeeds { r_seeds } = ev else {
                            return Err(SuccinctError::InvalidVoidEvidence(ticket_idx));
                        };
                        if r_seeds.len() != t {
                            return Err(SuccinctError::InvalidVoidEvidence(ticket_idx));
                        }
                        let mut shares = Vec::with_capacity(t);
                        for (j, &seat) in seats.iter().enumerate() {
                            let start_off = seat * step;
                            let mask = adaptive::rom_compact_wrap_mask(
                                &ctx.domain,
                                &statement.block_id,
                                seat,
                                &r_seeds[j],
                            );
                            let masked = u16::from_le_bytes([
                                wraps[start_off + adaptive::COMPACT_HINT_BYTES],
                                wraps[start_off + adaptive::COMPACT_HINT_BYTES + 1],
                            ]);
                            shares.push(masked ^ mask);
                        }
                        let tape_cand: Vec<u8> = gf16_interpolate(&xs_seats, &shares, &inputs, 1)
                            .into_iter()
                            .take(16)
                            .flat_map(u16::to_le_bytes)
                            .collect();
                        if ctx.reopen(ct, &tape_cand).is_ok() {
                            return Err(SuccinctError::FalseVoid(ticket_idx));
                        }
                        let n_coords = adaptive::COMPACT_COORDS;
                        let mut rhs_wrap = Vec::with_capacity(t);
                        let mut rhs_cap = Vec::with_capacity(t);
                        let mut is_narrow_all = Vec::with_capacity(t);
                        let mut starts_all = Vec::with_capacity(t);
                        for (j, &seat) in seats.iter().enumerate() {
                            let hint_bytes =
                                &wraps[seat * step..seat * step + adaptive::COMPACT_HINT_BYTES];
                            let mut rw = Vec::with_capacity(n_coords);
                            let mut rc = Vec::with_capacity(n_coords);
                            let mut nr = Vec::with_capacity(n_coords);
                            let mut st = Vec::with_capacity(n_coords);
                            for h in 0..n_coords {
                                let hint1 = (hint_bytes[h / 8] >> (h % 8)) & 1;
                                let seed2 = (r_seeds[j][h / 4] >> (2 * (h % 4))) & 3;
                                let (start, is_narrow) = reconcile_interval(hint1, seed2, q);
                                rw.push(f.add(start, shift_m));
                                rc.push(is_narrow as u32);
                                nr.push(is_narrow);
                                st.push(start);
                            }
                            rhs_wrap.push(rw);
                            rhs_cap.push(rc);
                            is_narrow_all.push(nr);
                            starts_all.push(st);
                        }
                        active_voids.push(ActiveVoid {
                            c1,
                            stride: adaptive::COMPACT_STRIDE,
                            n_coords,
                            weights: weights_m.clone(),
                            n_digits: weights_m.len() + 2,
                            sign_digits: -1,
                            rhs_wrap,
                            rhs_cap,
                            is_narrow: is_narrow_all,
                            starts: starts_all,
                            v_decs: Vec::new(),
                        });
                    }
                    Mode::Rom48 => {
                        let VoidEvidence::ReconciledSeeds { r_seeds } = ev else {
                            return Err(SuccinctError::InvalidVoidEvidence(ticket_idx));
                        };
                        if r_seeds.len() != t {
                            return Err(SuccinctError::InvalidVoidEvidence(ticket_idx));
                        }
                        let mut shares = vec![0u16; 8 * t];
                        for (j, &seat) in seats.iter().enumerate() {
                            let start_off = seat * step;
                            let mask = rom48_wrap_mask(
                                &ctx.domain,
                                &statement.block_id,
                                seat,
                                &r_seeds[j],
                            );
                            let masked = &wraps[start_off + 32..start_off + 48];
                            for w_idx in 0..8 {
                                let lo = masked[2 * w_idx] ^ mask[2 * w_idx];
                                let hi = masked[2 * w_idx + 1] ^ mask[2 * w_idx + 1];
                                shares[8 * j + w_idx] = u16::from_le_bytes([lo, hi]);
                            }
                        }
                        let tape_cand: Vec<u8> = gf16_interpolate(&xs_seats, &shares, &inputs, 8)
                            .into_iter()
                            .take(16)
                            .flat_map(u16::to_le_bytes)
                            .collect();
                        if ctx.reopen(ct, &tape_cand).is_ok() {
                            return Err(SuccinctError::FalseVoid(ticket_idx));
                        }
                        let n_coords = 128;
                        let mut rhs_wrap = Vec::with_capacity(t);
                        let mut rhs_cap = Vec::with_capacity(t);
                        let mut is_narrow_all = Vec::with_capacity(t);
                        let mut starts_all = Vec::with_capacity(t);
                        let mut v_decs_all = Vec::with_capacity(t);
                        for (j, &seat) in seats.iter().enumerate() {
                            let wrap_slice = &wraps[seat * step..seat * step + 32];
                            let v_decs: Vec<u32> = wire_unpack(wrap_slice, 2)
                                .take(n_coords)
                                .map(|v| decompress(v, q_i32, 2) as u32)
                                .collect();
                            let mut rw = Vec::with_capacity(n_coords);
                            let mut rc = Vec::with_capacity(n_coords);
                            let mut nr = Vec::with_capacity(n_coords);
                            let mut st = Vec::with_capacity(n_coords);
                            for h in 0..n_coords {
                                let bit = (r_seeds[j][h / 8] >> (h % 8)) & 1;
                                let (start, is_narrow) = compress1_interval(bit, q);
                                rw.push(f.sub(f.sub(v_decs[h], start), shift_2m));
                                rc.push(is_narrow as u32);
                                nr.push(is_narrow);
                                st.push(start);
                            }
                            rhs_wrap.push(rw);
                            rhs_cap.push(rc);
                            is_narrow_all.push(nr);
                            starts_all.push(st);
                            v_decs_all.push(v_decs);
                        }
                        active_voids.push(ActiveVoid {
                            c1,
                            stride: 1,
                            n_coords,
                            weights: weights_2m.clone(),
                            n_digits: weights_2m.len() + 2,
                            sign_digits: 1,
                            rhs_wrap,
                            rhs_cap,
                            is_narrow: is_narrow_all,
                            starts: starts_all,
                            v_decs: v_decs_all,
                        });
                    }
                }
            }
        }
    }
    Ok((active_voids, opened))
}

/// Build the public `VoidEvidence` entries from valid releasing keys `(seats, z_keys)`
/// for all `Void` tickets in `statement.verdicts`.
fn build_void_evidences(
    setup: &Setup,
    statement: &BlockStatement,
    u_keys: &[Vector],
    cts: &[&[u8]],
    seats: &[usize],
    z_keys: &[Vector],
) -> Result<Vec<VoidEvidence>, SuccinctError> {
    let t = statement.threshold;
    let q_i32 = setup.ring.q;
    let slot = statement.slot;
    let keyed: Vec<(usize, Vector)> = seats.iter().copied().zip(z_keys.iter().cloned()).collect();
    let mut out = Vec::new();
    let mut contexts: [Option<BlockCtx<'_>>; 4] = std::array::from_fn(|_| None);
    for (ticket_idx, (verdict, &ct)) in statement.verdicts.iter().zip(cts).enumerate() {
        let TicketVerdict::Void { mode, .. } = *verdict else {
            continue;
        };
        let hdr_len = header_len_for(setup, mode);
        if ct.len() < hdr_len + AEAD_TAG {
            out.push(VoidEvidence::MalformedLength);
            continue;
        }
        let ctx = contexts[mode_index(mode)]
            .get_or_insert_with(|| BlockCtx::new(setup, slot, t, mode, statement.block_id, u_keys));
        let c1_du = adaptive::c1_bits(setup, mode);
        let c1_len = setup.k * D * c1_du / 8;
        let (c1_raw, wraps) = ct[..hdr_len].split_at(c1_len);
        let c1 = vectors(
            wire_unpack(c1_raw, c1_du).map(|x| decompress(x, q_i32, c1_du)),
            setup.k,
        );
        let step = mode.wrap_bytes();
        match mode {
            Mode::Ramp | Mode::Exact128 => {
                let tape_cand = ctx.reconstruct(&keyed, &ct[..hdr_len]);
                if ctx.reopen(ct, &tape_cand).is_ok() {
                    return Err(SuccinctError::FalseVoid(ticket_idx));
                }
                out.push(VoidEvidence::ReconstructedTape { tape_cand });
            }
            Mode::RomCompact => {
                let mut r_seeds = Vec::with_capacity(t);
                for (&seat, z) in seats.iter().zip(z_keys) {
                    let dot = adaptive::inner_stride4(&c1, z);
                    let hint_bytes: &[u8; adaptive::COMPACT_HINT_BYTES] = wraps
                        [seat * step..seat * step + adaptive::COMPACT_HINT_BYTES]
                        .try_into()
                        .unwrap();
                    r_seeds.push(adaptive::reconcile_open_64(&dot, hint_bytes, q_i32));
                }
                out.push(VoidEvidence::ReconciledSeeds { r_seeds });
            }
            Mode::Rom48 => {
                let mut r_seeds = Vec::with_capacity(t);
                for (&seat, z) in seats.iter().zip(z_keys) {
                    let dot = super::ring::inner(&c1, z, 128);
                    let mut r_seed = [0u8; 16];
                    for (h, v) in wire_unpack(&wraps[seat * step..seat * step + 32], 2).enumerate()
                    {
                        let w = decompress(v, q_i32, 2) as i64 - dot[h];
                        r_seed[h / 8] |= (super::wire::compress(w, q_i32, 1) as u8) << (h % 8);
                    }
                    r_seeds.push(r_seed);
                }
                out.push(VoidEvidence::ReconciledSeeds { r_seeds });
            }
        }
    }
    Ok(out)
}

/// Internal interleaved-RS / Ligero engine context for a fixed `(Setup, SuccinctShape)`.
struct SuccinctCtx<'s> {
    setup: &'s Setup,
    shape: SuccinctShape,
    small: Domain,
    big: Domain,
    shifts: Vec<u32>,
    m: usize,
}

impl<'s> SuccinctCtx<'s> {
    fn new(
        setup: &'s Setup,
        shape: SuccinctShape,
        threshold: usize,
    ) -> Result<Self, SuccinctError> {
        shape.check(&setup.field, threshold)?;
        let f = &setup.field;
        let shifts = (0..shape.cosets)
            .map(|c| f.pow(f.generator, c as u64 + 1))
            .collect();
        Ok(Self {
            setup,
            shape,
            small: Domain::new(f, shape.ell),
            big: Domain::new(f, shape.h),
            shifts,
            m: setup.k * D,
        })
    }

    fn f(&self) -> &Field {
        &self.setup.field
    }

    fn point(&self, p: usize) -> u32 {
        let coset = p / self.shape.h;
        let idx = p % self.shape.h;
        self.f().mul(self.shifts[coset], self.big.w[idx])
    }

    fn statement_hash(
        &self,
        statement: &BlockStatement,
        b_stride: usize,
        n_rows: usize,
        seat_bitmap: &[u8],
        void_evidences: &[VoidEvidence],
    ) -> Hash {
        let mut h = Shake256::default();
        h.update(b"srpw/1/succinct/stmt");
        h.update(&self.setup.domain);
        for x in [
            self.shape.ell,
            self.shape.h,
            self.shape.cosets,
            self.shape.q_col,
            b_stride,
            n_rows,
            statement.epoch.slots,
            statement.batch_idx,
            statement.threshold,
            statement.member_epoch_roots.len(),
            statement.verdicts.len(),
        ] {
            h.update(&(x as u32).to_le_bytes());
        }
        h.update(&statement.epoch.number.to_be_bytes());
        h.update(&statement.epoch.first_slot.to_be_bytes());
        h.update(&statement.slot.to_be_bytes());
        h.update(&statement.block_id);
        for root in &statement.member_epoch_roots {
            h.update(root);
        }
        for v in &statement.verdicts {
            match v {
                TicketVerdict::Opened {
                    ct_digest,
                    mode,
                    tape,
                } => {
                    h.update(&[0u8, mode.tag()]);
                    h.update(ct_digest);
                    h.update(&(tape.len() as u32).to_le_bytes());
                    h.update(tape);
                }
                TicketVerdict::Void { ct_digest, mode } => {
                    h.update(&[1u8, mode.tag()]);
                    h.update(ct_digest);
                }
            }
        }
        h.update(&(seat_bitmap.len() as u32).to_le_bytes());
        h.update(seat_bitmap);
        let mut ev_buf = Vec::new();
        ev_buf.extend_from_slice(&(void_evidences.len() as u32).to_le_bytes());
        for ev in void_evidences {
            ev.encode(&mut ev_buf);
        }
        h.update(&ev_buf);
        read(&mut h.finalize_xof())
    }

    /// Challenge 1: `gamma` (for `P_9`), `r_seat` (length `t`), `r_auth` (length `m`),
    /// and per-active-`Void` `(r_void_wrap, r_void_cap)`.
    fn challenge1(
        &self,
        stmt_hash: &Hash,
        root_w: &Hash,
        n_rows: usize,
        t: usize,
        active_voids: &[ActiveVoid],
    ) -> (
        Hash,
        Vec<Ext>,
        Vec<Ext>,
        Vec<Ext>,
        Vec<(Vec<Ext>, Vec<Ext>)>,
    ) {
        let ch1: Hash = read(&mut xof(&[b"srpw/1/succinct/ch1", stmt_hash, root_w]));
        let mut rng = xof(&[b"srpw/1/succinct/ch1-expand", &ch1]);
        let mut draw =
            |len: usize| -> Vec<Ext> { (0..len).map(|_| self.f().sample_ext(&mut rng)).collect() };
        let gamma = draw(n_rows);
        let r_seat = draw(t);
        let r_auth = draw(self.m);
        let r_voids = active_voids
            .iter()
            .map(|av| (draw(av.n_coords), draw(av.n_coords)))
            .collect();
        (ch1, gamma, r_seat, r_auth, r_voids)
    }

    /// Challenge 2: `alpha` (length `n_rows`) and `beta` (`BETA_LEN = 11`).
    fn challenge2(
        &self,
        ch1: &Hash,
        root_q: &Hash,
        n_rows: usize,
    ) -> (Hash, Vec<Ext>, [Ext; BETA_LEN]) {
        let ch2: Hash = read(&mut xof(&[b"srpw/1/succinct/ch2", ch1, root_q]));
        let mut rng = xof(&[b"srpw/1/succinct/ch2-expand", &ch2]);
        let alpha = (0..n_rows).map(|_| self.f().sample_ext(&mut rng)).collect();
        let beta = std::array::from_fn(|_| self.f().sample_ext(&mut rng));
        (ch2, alpha, beta)
    }

    /// Challenge 3: `q_col` uniform column queries in `[0, N_code)`, sorted and deduplicated.
    fn challenge3(&self, ch2: &Hash, w_raw: &[u8]) -> Vec<usize> {
        let mut rng = xof(&[b"srpw/1/succinct/ch3", ch2, w_raw]);
        let mask = self.shape.n_code() - 1;
        let mut picks: Vec<usize> = (0..self.shape.q_col)
            .map(|_| u32::from_le_bytes(read(&mut rng)) as usize & mask)
            .collect();
        picks.sort_unstable();
        picks.dedup();
        picks
    }

    /// Build the rank-1 coordinate matrix `c_coord[row][k_lo]` (`n_rows x b_stride`)
    /// and the combined public linear-check RHS scalar `target`.
    #[allow(clippy::too_many_arguments)]
    fn build_linear_system(
        &self,
        u_keys: &[Vector],
        seats: &[usize],
        active_voids: &[ActiveVoid],
        b_stride: usize,
        n_rows: usize,
        r_seat: &[Ext],
        r_auth: &[Ext],
        r_voids: &[(Vec<Ext>, Vec<Ext>)],
    ) -> (Vec<Vec<Ext>>, Ext) {
        let f = self.f();
        let m = self.m;
        let t = seats.len();
        let m_seat = 2 * m
            + active_voids
                .iter()
                .map(|av| av.n_coords * av.n_digits)
                .sum::<usize>();
        let mut c_flat = vec![ZERO; m_seat];
        let mut target = ZERO;

        // 1. Key authentication equations: A^T z_j + z'_j = u_{S[j]} (mod q).
        let adj_matrix = build_adjoint_matrix(self.setup);
        let c_z = adjoint_apply_ext(self.setup, &adj_matrix, r_auth);
        c_flat[..m].copy_from_slice(&c_z);
        c_flat[m..2 * m].copy_from_slice(r_auth);

        for (j, &seat) in seats.iter().enumerate() {
            let mut acc = [0u64; EXT];
            for (k, &u_val) in u_keys[seat].iter().flatten().enumerate() {
                let u_u64 = u_val as u64;
                for l in 0..EXT {
                    acc[l] += r_auth[k][l] as u64 * u_u64;
                }
                if k % 256 == 255 {
                    acc = acc.map(|x| f.red(x) as u64);
                }
            }
            let dot_u = acc.map(|x| f.red(x));
            target = f.ext_add(&target, &f.ext_mul(&r_seat[j], &dot_u));
        }

        // 2. Active Void ticket wrap Voronoi + cap equations.
        let mut off = 2 * m;
        for (av, (r_wrap, r_cap)) in active_voids.iter().zip(r_voids) {
            accumulate_c1_dot_ext(f, &av.c1, av.stride, r_wrap, &mut c_flat[..m]);
            let l_weights = av.weights.len();
            for h in 0..av.n_coords {
                let base = off + h * av.n_digits;
                let rw = r_wrap[h];
                let rc = r_cap[h];
                for (k, &w_val) in av.weights.iter().enumerate() {
                    let term = f.ext_scale(&rw, f.red(w_val));
                    c_flat[base + k] = if av.sign_digits > 0 {
                        f.ext_add(&c_flat[base + k], &term)
                    } else {
                        f.ext_sub(&c_flat[base + k], &term)
                    };
                }
                // d_a term in wrap equation + (-d_a) in cap equation.
                let da_wrap = if av.sign_digits > 0 {
                    f.ext_add(&c_flat[base + l_weights], &rw)
                } else {
                    f.ext_sub(&c_flat[base + l_weights], &rw)
                };
                c_flat[base + l_weights] = f.ext_sub(&da_wrap, &rc);
                // d_cap term in cap equation (`d_cap - d_a = rhs_cap`).
                c_flat[base + l_weights + 1] = f.ext_add(&c_flat[base + l_weights + 1], &rc);
            }
            for j in 0..t {
                let mut acc = [0u64; EXT];
                for h in 0..av.n_coords {
                    let w_rhs = av.rhs_wrap[j][h] as u64;
                    let c_rhs = av.rhs_cap[j][h] as u64;
                    for l in 0..EXT {
                        acc[l] += r_wrap[h][l] as u64 * w_rhs + r_cap[h][l] as u64 * c_rhs;
                    }
                    if h % 128 == 127 {
                        acc = acc.map(|x| f.red(x) as u64);
                    }
                }
                let seat_rhs = acc.map(|x| f.red(x));
                target = f.ext_add(&target, &f.ext_mul(&r_seat[j], &seat_rhs));
            }
            off += av.n_coords * av.n_digits;
        }

        let mut c_coord = vec![vec![ZERO; b_stride]; n_rows];
        for (idx, &val) in c_flat.iter().enumerate() {
            c_coord[idx / b_stride][idx % b_stride] = val;
        }
        (c_coord, target)
    }

    /// Assemble the `n_rows x ell` witness polynomial coefficients `coef_w` (in `F[X]_{< ell}`)
    /// from `(z_keys, z_err_keys)` and active `Void` tickets' Voronoi base-9 digits.
    fn build_witness_polys(
        &self,
        z_keys: &[Vector],
        z_err_keys: &[Vector],
        active_voids: &[ActiveVoid],
        b_stride: usize,
    ) -> Vec<Vec<u32>> {
        let f = self.f();
        let m = self.m;
        let t = z_keys.len();
        let m_seat = 2 * m
            + active_voids
                .iter()
                .map(|av| av.n_coords * av.n_digits)
                .sum::<usize>();
        let n_rows = m_seat.div_ceil(b_stride);
        let ell = self.shape.ell;
        let mut rows = vec![vec![0u32; ell]; n_rows];

        for j in 0..t {
            let mut idx = 0usize;
            let mut put = |val_i32: i32| {
                let row = idx / b_stride;
                let k_lo = idx % b_stride;
                rows[row][j + t * k_lo] = f.signed(val_i32 as i64);
                idx += 1;
            };
            for &c in z_keys[j].iter().flatten() {
                put(c);
            }
            for &c in z_err_keys[j].iter().flatten() {
                put(c);
            }
            for av in active_voids {
                let dot_vals: Vec<i64> = if av.stride == 1 {
                    super::ring::inner(&av.c1, &z_keys[j], av.n_coords)[..av.n_coords].to_vec()
                } else {
                    adaptive::inner_stride4(&av.c1, &z_keys[j]).to_vec()
                };
                for h in 0..av.n_coords {
                    let dot_mod = f.signed(dot_vals[h]);
                    let x = if av.sign_digits > 0 {
                        let w_mod = f.sub(av.v_decs[j][h], dot_mod);
                        f.sub(w_mod, av.starts[j][h]) as u64
                    } else {
                        f.sub(dot_mod, av.starts[j][h]) as u64
                    };
                    let max_x =
                        8 * av.weights.iter().sum::<u64>() + (8 - av.is_narrow[j][h]) as u64;
                    let digits = if x <= max_x {
                        decompose_unified(x, &av.weights, av.is_narrow[j][h])
                    } else {
                        // Out-of-interval witness (only reachable via test hook on forged Void):
                        // clamp so prover still emits a malformed-witness proof for rejection tests.
                        decompose_unified(max_x, &av.weights, av.is_narrow[j][h])
                    };
                    for d in digits {
                        put(d);
                    }
                }
            }
            debug_assert_eq!(idx, m_seat);
        }

        for row in &mut rows {
            self.small.transform(f, row, true);
        }
        rows
    }

    /// Evaluate `coef_rows` (`r` polynomials of degree `< ell`) on a single coset `coset`,
    /// returning `r` vectors of length `h`.
    fn eval_rows_on_coset(&self, coef_rows: &[Vec<u32>], coset: usize) -> Vec<Vec<u32>> {
        let f = self.f();
        let shift = self.shifts[coset];
        coef_rows
            .iter()
            .map(|c| self.big.evaluate(f, c, shift))
            .collect()
    }

    /// Commit `coef_rows` across all `cosets` cosets in parallel using `std::thread::scope`
    /// with a reusable per-column byte buffer and cache-friendly 64-column tiling.
    fn commit_tree(&self, tag: &[u8], coef_rows: &[Vec<u32>]) -> (Hash, Vec<Hash>) {
        let n_code = self.shape.n_code();
        let h = self.shape.h;
        let bits = self.f().bits;
        let col_bytes = packed_len(coef_rows.len(), bits);
        let mut nodes = vec![[0u8; 32]; 2 * n_code];
        let leaf_chunks: Vec<Vec<Hash>> = std::thread::scope(|scope| {
            let handles: Vec<_> = (0..self.shape.cosets)
                .map(|coset| {
                    scope.spawn(move || {
                        let evals = self.eval_rows_on_coset(coef_rows, coset);
                        let mut leaves = vec![[0u8; 32]; h];
                        let mut col_packed = Vec::with_capacity(col_bytes);
                        let n_rows = evals.len();
                        const TILE: usize = 64;
                        let mut tile_buf = vec![0u32; TILE * n_rows];
                        let mut j0 = 0usize;
                        while j0 < h {
                            let width = (h - j0).min(TILE);
                            for (r, row) in evals.iter().enumerate() {
                                for w in 0..width {
                                    tile_buf[w * n_rows + r] = row[j0 + w];
                                }
                            }
                            for w in 0..width {
                                col_packed.clear();
                                let (mut buf, mut len) = (0u64, 0usize);
                                for &v in &tile_buf[w * n_rows..(w + 1) * n_rows] {
                                    buf |= (v as u64) << len;
                                    len += bits;
                                    while len >= 8 {
                                        col_packed.push(buf as u8);
                                        buf >>= 8;
                                        len -= 8;
                                    }
                                }
                                if len > 0 {
                                    col_packed.push(buf as u8);
                                }
                                leaves[j0 + w] = merkle_leaf(tag, &col_packed);
                            }
                            j0 += width;
                        }
                        leaves
                    })
                })
                .collect();
            handles.into_iter().map(|hd| hd.join().unwrap()).collect()
        });
        for (coset, chunk) in leaf_chunks.into_iter().enumerate() {
            nodes[n_code + coset * h..n_code + (coset + 1) * h].copy_from_slice(&chunk);
        }
        let root = merkle_finish(&mut nodes, n_code);
        (root, nodes)
    }

    /// Extract opened columns at sorted `picks` by evaluating only touched cosets in parallel.
    fn extract_columns(&self, coef_rows: &[Vec<u32>], picks: &[usize]) -> Vec<u8> {
        let h = self.shape.h;
        let bits = self.f().bits;
        let mut groups: Vec<(usize, Vec<usize>)> = Vec::new();
        for &p in picks {
            let coset = p / h;
            let idx = p % h;
            if let Some(last) = groups.last_mut()
                && last.0 == coset
            {
                last.1.push(idx);
            } else {
                groups.push((coset, vec![idx]));
            }
        }
        let parts: Vec<Vec<u32>> = std::thread::scope(|scope| {
            let handles: Vec<_> = groups
                .iter()
                .map(|(coset, indices)| {
                    let coset = *coset;
                    scope.spawn(move || {
                        let evals = self.eval_rows_on_coset(coef_rows, coset);
                        let mut out = Vec::with_capacity(indices.len() * evals.len());
                        for &j in indices {
                            for row in &evals {
                                out.push(row[j]);
                            }
                        }
                        out
                    })
                })
                .collect();
            handles.into_iter().map(|hd| hd.join().unwrap()).collect()
        });
        pack_u32(parts.into_iter().flatten(), bits)
    }

    /// Core prover over already-constructed `coef_w` and `active_voids`.
    /// Returns `(proof, exact_range && exact_linear)`.
    #[allow(clippy::too_many_arguments)]
    fn prove_from_witness(
        &self,
        statement: &BlockStatement,
        u_keys: &[Vector],
        seats: &[usize],
        seat_bitmap: Vec<u8>,
        void_evidences: Vec<VoidEvidence>,
        active_voids: &[ActiveVoid],
        coef_w: &[Vec<u32>],
    ) -> (SuccinctBlockProof, bool) {
        let f = self.f();
        let sh = self.shape;
        let ell = sh.ell;
        let h = sh.h;
        let n_code = sh.n_code();
        let t = seats.len();
        let b_stride = seat_stride(ell, t);
        let n_rows = coef_w.len();

        let stmt_hash =
            self.statement_hash(statement, b_stride, n_rows, &seat_bitmap, &void_evidences);

        // Round 1: Commit W.
        let (root_w, nodes_w) = self.commit_tree(b"W", coef_w);

        // Challenge 1.
        let (ch1, gamma, r_seat, r_auth, r_voids) =
            self.challenge1(&stmt_hash, &root_w, n_rows, t, active_voids);

        // Compute degree-9 quotient g(X) = (sum_r gamma_r P_9(p_r(X))) / (X^ell - 1)
        // using multi-coset interpolation on the first `k_g = ceil(9 * ell / h)` cosets in parallel.
        let k_g = (9 * ell).div_ceil(h);
        let mc_g = MultiCoset::new(f, h, &self.shifts[..k_g]);
        let gamma_ref = &gamma;
        let c_gamma_evals: Vec<Vec<Ext>> = std::thread::scope(|scope| {
            let handles: Vec<_> = (0..k_g)
                .map(|coset| {
                    scope.spawn(move || {
                        let evals = self.eval_rows_on_coset(coef_w, coset);
                        let mut acc = vec![[0u64; EXT]; h];
                        for r in 0..n_rows {
                            let gr = gamma_ref[r];
                            let row_ev = &evals[r];
                            for j in 0..h {
                                let p9 = poly9(f, row_ev[j]) as u64;
                                for l in 0..EXT {
                                    acc[j][l] += gr[l] as u64 * p9;
                                }
                            }
                            if r % 128 == 127 {
                                for x in acc.as_flattened_mut() {
                                    *x = f.red(*x) as u64;
                                }
                            }
                        }
                        acc.into_iter().map(|a| a.map(|x| f.red(x))).collect()
                    })
                })
                .collect();
            handles.into_iter().map(|hd| hd.join().unwrap()).collect()
        });

        let mut c_gamma_coef = vec![ZERO; k_g * h];
        for lane in 0..EXT {
            let remainders: Vec<Vec<u32>> = (0..k_g)
                .map(|coset| {
                    let vals: Vec<u32> = c_gamma_evals[coset].iter().map(|e| e[lane]).collect();
                    self.big.interpolate(f, &vals, self.shifts[coset])
                })
                .collect();
            let lane_coef = mc_g.combine_remainders(f, &remainders);
            for (dst, &v) in c_gamma_coef.iter_mut().zip(&lane_coef) {
                dst[lane] = v;
            }
        }
        // Divide by X^ell - 1 in place: quotient at [ell..9*ell], remainder at [0..ell].
        for d in (ell..c_gamma_coef.len()).rev() {
            c_gamma_coef[d - ell] = f.ext_add(&c_gamma_coef[d - ell], &c_gamma_coef[d]);
        }
        let exact_range = c_gamma_coef[..ell].iter().all(|&x| x == ZERO)
            && c_gamma_coef[9 * ell..].iter().all(|&x| x == ZERO);

        let mut g_chunks: Vec<Vec<Ext>> = Vec::with_capacity(G_CHUNKS);
        for s in 0..G_CHUNKS {
            g_chunks.push(c_gamma_coef[(s + 1) * ell..(s + 2) * ell].to_vec());
        }

        // Linear auth + Void wrap univariate sumcheck: L(X) = sum_{k_lo} S_poly[k_lo] * P_comb[k_lo].
        let (c_coord, target) = self.build_linear_system(
            u_keys,
            seats,
            active_voids,
            b_stride,
            n_rows,
            &r_seat,
            &r_auth,
            &r_voids,
        );

        let mut p_comb = vec![vec![ZERO; ell]; b_stride];
        for k_lo in 0..b_stride {
            for d in 0..ell {
                let mut acc = [0u64; EXT];
                for r in 0..n_rows {
                    let cc = c_coord[r][k_lo];
                    let w_rd = coef_w[r][d] as u64;
                    if w_rd == 0 {
                        continue;
                    }
                    for l in 0..EXT {
                        acc[l] += cc[l] as u64 * w_rd;
                    }
                    if r % 128 == 127 {
                        acc = acc.map(|x| f.red(x) as u64);
                    }
                }
                p_comb[k_lo][d] = acc.map(|x| f.red(x));
            }
        }

        let mut s_poly = vec![vec![ZERO; ell]; b_stride];
        for k_lo in 0..b_stride {
            for lane in 0..EXT {
                let mut buf = vec![0u32; ell];
                for j in 0..t {
                    buf[j + t * k_lo] = r_seat[j][lane];
                }
                self.small.transform(f, &mut buf, true);
                for d in 0..ell {
                    s_poly[k_lo][d][lane] = buf[d];
                }
            }
        }

        let k_l = (2 * ell).div_ceil(h);
        let mc_l = MultiCoset::new(f, h, &self.shifts[..k_l]);
        let mut l_evals = vec![vec![ZERO; h]; k_l];
        for coset in 0..k_l {
            let shift = self.shifts[coset];
            for k_lo in 0..b_stride {
                let mut s_ev = vec![ZERO; h];
                let mut p_ev = vec![ZERO; h];
                for lane in 0..EXT {
                    let sc: Vec<u32> = s_poly[k_lo].iter().map(|e| e[lane]).collect();
                    let pc: Vec<u32> = p_comb[k_lo].iter().map(|e| e[lane]).collect();
                    let sv = self.big.evaluate(f, &sc, shift);
                    let pv = self.big.evaluate(f, &pc, shift);
                    for j in 0..h {
                        s_ev[j][lane] = sv[j];
                        p_ev[j][lane] = pv[j];
                    }
                }
                for j in 0..h {
                    let prod = f.ext_mul(&s_ev[j], &p_ev[j]);
                    l_evals[coset][j] = f.ext_add(&l_evals[coset][j], &prod);
                }
            }
        }

        let mut l_coef = vec![ZERO; k_l * h];
        for lane in 0..EXT {
            let remainders: Vec<Vec<u32>> = (0..k_l)
                .map(|coset| {
                    let vals: Vec<u32> = l_evals[coset].iter().map(|e| e[lane]).collect();
                    self.big.interpolate(f, &vals, self.shifts[coset])
                })
                .collect();
            let lane_coef = mc_l.combine_remainders(f, &remainders);
            for (dst, &v) in l_coef.iter_mut().zip(&lane_coef) {
                dst[lane] = v;
            }
        }
        let l_quo: Vec<Ext> = l_coef[ell..2 * ell].to_vec();
        let l_rem: Vec<Ext> = (0..ell)
            .map(|d| f.ext_add(&l_coef[d], &l_coef[ell + d]))
            .collect();
        let exact_linear = f.ext_scale(&l_rem[0], ell as u32) == target;
        let mut h_poly = vec![ZERO; ell];
        h_poly[..ell - 1].copy_from_slice(&l_rem[1..ell]);

        // Round 2: Commit Q (`g_0..g_7`, `l_quo`, `h_poly` as `60` base rows of length `ell`).
        let mut q_ext_polys: Vec<&[Ext]> = Vec::with_capacity(Q_EXT_ROWS);
        for g_s in &g_chunks {
            q_ext_polys.push(g_s);
        }
        q_ext_polys.push(&l_quo);
        q_ext_polys.push(&h_poly);
        let mut coef_q = Vec::with_capacity(Q_BASE_ROWS);
        for poly in &q_ext_polys {
            for lane in 0..EXT {
                coef_q.push(poly.iter().map(|e| e[lane]).collect::<Vec<u32>>());
            }
        }
        let (root_q, nodes_q) = self.commit_tree(b"Q", &coef_q);

        // Challenge 2: fold all `n_rows + 11` rows into one degree-`< ell` polynomial `w(X)`.
        let (ch2, alpha, beta) = self.challenge2(&ch1, &root_q, n_rows);
        let mut w_poly = vec![ZERO; ell];
        for d in 0..ell {
            let mut acc = [0u64; EXT];
            for r in 0..n_rows {
                let c_rd = coef_w[r][d] as u64;
                if c_rd == 0 {
                    continue;
                }
                for l in 0..EXT {
                    acc[l] += alpha[r][l] as u64 * c_rd;
                }
                if r % 128 == 127 {
                    acc = acc.map(|x| f.red(x) as u64);
                }
            }
            let mut v = acc.map(|x| f.red(x));
            for (s, g_s) in g_chunks.iter().enumerate() {
                v = f.ext_add(&v, &f.ext_mul(&beta[s], &g_s[d]));
            }
            v = f.ext_add(&v, &f.ext_mul(&beta[8], &l_quo[d]));
            v = f.ext_add(&v, &f.ext_mul(&beta[9], &h_poly[d]));
            if d > 0 {
                // Virtual `X * h(X)` term at coefficient `d` is `h[d - 1]` (with `h[ell - 1] = 0`).
                v = f.ext_add(&v, &f.ext_mul(&beta[10], &h_poly[d - 1]));
            }
            w_poly[d] = v;
        }
        let w_raw = pack_ext(&w_poly, f.bits);

        // Challenge 3: open `picks` columns from `W` and `Q`.
        let picks = self.challenge3(&ch2, &w_raw);
        let cols_w_raw = self.extract_columns(coef_w, &picks);
        let cols_q_raw = self.extract_columns(&coef_q, &picks);
        let merkle_w = merkle_open(&nodes_w, n_code, &picks);
        let merkle_q = merkle_open(&nodes_q, n_code, &picks);

        let proof = SuccinctBlockProof {
            shape: sh,
            n_members: self.setup.n,
            n_rows,
            seat_bitmap,
            void_evidences,
            root_w,
            root_q,
            w_raw,
            cols_w_raw,
            merkle_w,
            cols_q_raw,
            merkle_q,
        };
        (proof, exact_range && exact_linear)
    }

    fn verify_proof(
        &self,
        statement: &BlockStatement,
        u_keys: &[Vector],
        cts: &[&[u8]],
        proof: &SuccinctBlockProof,
    ) -> Result<OpenedTickets, SuccinctError> {
        let f = self.f();
        let sh = self.shape;
        let ell = sh.ell;
        let n_code = sh.n_code();
        let t = statement.threshold;
        if proof.shape != sh || proof.n_members != self.setup.n {
            return Err(SuccinctError::Parameters);
        }
        let Some(seats) = unpack_bitmap(&proof.seat_bitmap, self.setup.n) else {
            return Err(SuccinctError::InvalidSeatBitmap);
        };
        if seats.len() != t {
            return Err(SuccinctError::InvalidSeatBitmap);
        }

        // 1. Validate every Opened ticket and parse/check every Void ticket's evidence.
        let (active_voids, opened) = check_verdicts_and_parse_voids(
            self.setup,
            statement,
            u_keys,
            cts,
            &seats,
            &proof.void_evidences,
        )?;
        let b_stride = seat_stride(ell, t);
        let m_seat = 2 * self.m
            + active_voids
                .iter()
                .map(|av| av.n_coords * av.n_digits)
                .sum::<usize>();
        let expected_rows = m_seat.div_ceil(b_stride);
        if proof.n_rows != expected_rows {
            return Err(SuccinctError::MalformedProofEncoding);
        }
        let n_rows = proof.n_rows;

        // 2. Canonical unpacking of w(X).
        let Some(w_poly) = unpack_ext(&proof.w_raw, ell, f) else {
            return Err(SuccinctError::MalformedProofEncoding);
        };

        // 3. Recompute Fiat-Shamir challenges.
        let stmt_hash = self.statement_hash(
            statement,
            b_stride,
            n_rows,
            &proof.seat_bitmap,
            &proof.void_evidences,
        );
        let (ch1, gamma, r_seat, r_auth, r_voids) =
            self.challenge1(&stmt_hash, &proof.root_w, n_rows, t, &active_voids);
        let (ch2, alpha, beta) = self.challenge2(&ch1, &proof.root_q, n_rows);
        let picks = self.challenge3(&ch2, &proof.w_raw);

        // 4. Canonical unpacking of opened columns & Merkle multi-proof verification.
        let Some(cols_w_flat) = unpack_u32(&proof.cols_w_raw, picks.len() * n_rows, f) else {
            return Err(SuccinctError::MalformedProofEncoding);
        };
        let Some(cols_q_flat) = unpack_u32(&proof.cols_q_raw, picks.len() * Q_BASE_ROWS, f) else {
            return Err(SuccinctError::MalformedProofEncoding);
        };

        let leaf_hashes_w: Vec<Hash> = cols_w_flat
            .chunks_exact(n_rows)
            .map(|col| merkle_leaf(b"W", &pack_u32(col.iter().copied(), f.bits)))
            .collect();
        if !merkle_verify(
            &proof.root_w,
            n_code,
            &picks,
            &leaf_hashes_w,
            &proof.merkle_w,
        ) {
            return Err(SuccinctError::MerkleVerificationFailed);
        }

        let leaf_hashes_q: Vec<Hash> = cols_q_flat
            .chunks_exact(Q_BASE_ROWS)
            .map(|col| merkle_leaf(b"Q", &pack_u32(col.iter().copied(), f.bits)))
            .collect();
        if !merkle_verify(
            &proof.root_q,
            n_code,
            &picks,
            &leaf_hashes_q,
            &proof.merkle_q,
        ) {
            return Err(SuccinctError::MerkleVerificationFailed);
        }

        // 5. Build rank-1 linear constraint matrix C_coord and public RHS `target`.
        let (c_coord, target) = self.build_linear_system(
            u_keys,
            &seats,
            &active_voids,
            b_stride,
            n_rows,
            &r_seat,
            &r_auth,
            &r_voids,
        );
        let inv_ell = f.inv(ell as u32);
        let target_div_ell = f.ext_scale(&target, inv_ell);

        // 6. Verify proximity, degree-9 range, and univariate sumcheck at every queried column.
        for (q_idx, &p) in picks.iter().enumerate() {
            let eta = self.point(p);
            let eta_ell = f.pow(eta, ell as u64);
            let vanish = f.sub(eta_ell, 1);
            let u_col = &cols_w_flat[q_idx * n_rows..(q_idx + 1) * n_rows];
            let q_col = &cols_q_flat[q_idx * Q_BASE_ROWS..(q_idx + 1) * Q_BASE_ROWS];

            let q_ext = |idx: usize| -> Ext { std::array::from_fn(|lane| q_col[idx * EXT + lane]) };
            let g_vals: [Ext; G_CHUNKS] = std::array::from_fn(q_ext);
            let l_quo_val = q_ext(8);
            let h_val = q_ext(9);

            // Check (1): proximity + degree bound (`w(eta)` matches combined row + virtual `eta * h`).
            let mut acc_w = [0u64; EXT];
            for r in 0..n_rows {
                let u_r = u_col[r] as u64;
                for l in 0..EXT {
                    acc_w[l] += alpha[r][l] as u64 * u_r;
                }
                if r % 128 == 127 {
                    acc_w = acc_w.map(|x| f.red(x) as u64);
                }
            }
            let mut rhs_w = acc_w.map(|x| f.red(x));
            for (s, gv) in g_vals.iter().enumerate() {
                rhs_w = f.ext_add(&rhs_w, &f.ext_mul(&beta[s], gv));
            }
            rhs_w = f.ext_add(&rhs_w, &f.ext_mul(&beta[8], &l_quo_val));
            let beta_h = f.ext_add(&beta[9], &f.ext_scale(&beta[10], eta));
            rhs_w = f.ext_add(&rhs_w, &f.ext_mul(&beta_h, &h_val));
            if f.eval_ext(&w_poly, eta) != rhs_w {
                return Err(SuccinctError::ProximityCheckFailed);
            }

            // Check (2): degree-9 range check `Z_H(eta) * sum_s eta^{s*ell} g_s(eta) == sum_r gamma_r P_9(u_r)`.
            let mut g_full = ZERO;
            for gv in g_vals.iter().rev() {
                g_full = f.ext_add(&f.ext_scale(&g_full, eta_ell), gv);
            }
            let lhs_p9 = f.ext_scale(&g_full, vanish);
            let mut acc_p9 = [0u64; EXT];
            for r in 0..n_rows {
                let p9 = poly9(f, u_col[r]) as u64;
                for l in 0..EXT {
                    acc_p9[l] += gamma[r][l] as u64 * p9;
                }
                if r % 128 == 127 {
                    acc_p9 = acc_p9.map(|x| f.red(x) as u64);
                }
            }
            let rhs_p9 = acc_p9.map(|x| f.red(x));
            if lhs_p9 != rhs_p9 {
                return Err(SuccinctError::RangeCheckFailed);
            }

            // Check (3): linear auth + Void wrap sumcheck via barycentric `\Lambda[k_lo](eta)`.
            let diffs: Vec<u32> = (0..ell).map(|c| f.sub(eta, self.small.w[c])).collect();
            let inv_diffs = batch_inv(f, &diffs);
            let scale = f.mul(vanish, inv_ell);

            let mut rhs_lin = ZERO;
            for k_lo in 0..b_stride {
                let mut acc_lam = [0u64; EXT];
                for j in 0..t {
                    let c = j + t * k_lo;
                    let wt = f.mul(f.mul(scale, self.small.w[c]), inv_diffs[c]) as u64;
                    for l in 0..EXT {
                        acc_lam[l] += r_seat[j][l] as u64 * wt;
                    }
                    if j % 128 == 127 {
                        acc_lam = acc_lam.map(|x| f.red(x) as u64);
                    }
                }
                let lam_k = acc_lam.map(|x| f.red(x));

                let mut acc_pc = [0u64; EXT];
                for r in 0..n_rows {
                    let u_r = u_col[r] as u64;
                    let cc = c_coord[r][k_lo];
                    for l in 0..EXT {
                        acc_pc[l] += cc[l] as u64 * u_r;
                    }
                    if r % 128 == 127 {
                        acc_pc = acc_pc.map(|x| f.red(x) as u64);
                    }
                }
                let pc_k = acc_pc.map(|x| f.red(x));
                rhs_lin = f.ext_add(&rhs_lin, &f.ext_mul(&lam_k, &pc_k));
            }
            let lhs_lin = f.ext_add(
                &f.ext_add(&target_div_ell, &f.ext_scale(&h_val, eta)),
                &f.ext_scale(&l_quo_val, vanish),
            );
            if lhs_lin != rhs_lin {
                return Err(SuccinctError::LinearCheckFailed);
            }
        }
        Ok(opened)
    }
}

fn validate_statement_header(
    setup: &Setup,
    statement: &BlockStatement,
) -> Result<(), SuccinctError> {
    if statement.member_epoch_roots.len() != setup.n
        || statement.epoch.slots == 0
        || statement.batch_idx >= statement.epoch.slots
        || statement.threshold == 0
        || statement.threshold > setup.n
    {
        return Err(SuccinctError::Parameters);
    }
    Ok(())
}

/// Extract authenticated `u_0..u_{N-1}` from admitted registrations and verify
/// that each member's [EpochTree] root matches `statement.member_epoch_roots`.
fn u_keys_from_admitted(
    setup: &Setup,
    statement: &BlockStatement,
    admitted: &[Admitted],
    trees: Option<&[EpochTree]>,
) -> Result<Vec<Vector>, SuccinctError> {
    if admitted.len() != setup.n {
        return Err(SuccinctError::Parameters);
    }
    let slot = statement.slot;
    // The registrations must be this statement's: member `i` at seat `i`, registered for
    // the statement's epoch. Without this a prebuilt tree could match the statement's
    // root while the keys come from a registration of another epoch or seat.
    for (i, adm) in admitted.iter().enumerate() {
        if adm.member() != i || adm.epoch() != statement.epoch {
            return Err(SuccinctError::EpochRootMismatch(i));
        }
    }
    if let Some(ts) = trees {
        if ts.len() != setup.n {
            return Err(SuccinctError::Parameters);
        }
        for (i, tree) in ts.iter().enumerate() {
            if tree.root() != statement.member_epoch_roots[i]
                || !tree.built_from(&admitted[i], statement.batch_idx)
            {
                return Err(SuccinctError::EpochRootMismatch(i));
            }
        }
    } else {
        for (i, adm) in admitted.iter().enumerate() {
            if EpochTree::new(setup, adm).root() != statement.member_epoch_roots[i] {
                return Err(SuccinctError::EpochRootMismatch(i));
            }
        }
    }
    let comm = setup
        .committee_for_batch(
            slot,
            statement.batch_idx,
            admitted,
            statement.threshold,
            Mode::Exact128,
        )
        .map_err(|_| SuccinctError::Parameters)?;
    Ok(comm.all_public_keys(&statement.block_id))
}

/// The members' keys `u_0..u_{N-1}` from an opened column of each, checked against `statement.member_epoch_roots`.
fn u_keys_from_columns(setup: &Setup, statement: &BlockStatement, columns: &[SilentColumn]) -> Result<Vec<Vector>, SuccinctError> {
    if columns.len() != setup.n {
        return Err(SuccinctError::Parameters);
    }
    public_keys(setup, &statement.member_epoch_roots, statement.epoch.slots, &statement.block_id, statement.batch_idx, columns).map_err(SuccinctError::ColumnAuth)
}

/// Prove a [BlockStatement] with the standard `<= 2^-128` [SuccinctShape] using
/// admitted registrations (plus optional pre-built [EpochTree]s to avoid recomputing roots)
/// and at least `statement.threshold` valid [FullRelease]s.
pub fn prove_block(
    setup: &Setup,
    statement: &BlockStatement,
    admitted: &[Admitted],
    trees: Option<&[EpochTree]>,
    cts: &[&[u8]],
    full_releases: &[FullRelease],
) -> Result<SuccinctBlockProof, SuccinctError> {
    let shape = SuccinctShape::standard_for(setup, statement.threshold)?;
    prove_block_with_shape(setup, shape, statement, admitted, trees, cts, full_releases)
}

/// Prove a [BlockStatement] under an explicit [SuccinctShape].
pub fn prove_block_with_shape(
    setup: &Setup,
    shape: SuccinctShape,
    statement: &BlockStatement,
    admitted: &[Admitted],
    trees: Option<&[EpochTree]>,
    cts: &[&[u8]],
    full_releases: &[FullRelease],
) -> Result<SuccinctBlockProof, SuccinctError> {
    validate_statement_header(setup, statement)?;
    let u_keys = u_keys_from_admitted(setup, statement, admitted, trees)?;
    prove_block_with_u_keys(setup, shape, statement, &u_keys, cts, full_releases)
}

/// Prove a [BlockStatement] from authenticated `u_0..u_{N-1}` and [FullRelease]s.
pub(crate) fn prove_block_with_u_keys(
    setup: &Setup,
    shape: SuccinctShape,
    statement: &BlockStatement,
    u_keys: &[Vector],
    cts: &[&[u8]],
    full_releases: &[FullRelease],
) -> Result<SuccinctBlockProof, SuccinctError> {
    validate_statement_header(setup, statement)?;
    if u_keys.len() != setup.n {
        return Err(SuccinctError::Parameters);
    }
    let t = statement.threshold;
    let (seats, z_keys, z_err_keys) = select_valid_releases(setup, u_keys, t, full_releases)?;

    let void_evidences = build_void_evidences(setup, statement, u_keys, cts, &seats, &z_keys)?;
    let (active_voids, _) =
        check_verdicts_and_parse_voids(setup, statement, u_keys, cts, &seats, &void_evidences)?;

    let ctx = SuccinctCtx::new(setup, shape, t)?;
    let b_stride = seat_stride(shape.ell, t);
    let coef_w = ctx.build_witness_polys(&z_keys, &z_err_keys, &active_voids, b_stride);
    let seat_bitmap = pack_bitmap(&seats, setup.n);
    let (proof, exact) = ctx.prove_from_witness(
        statement,
        u_keys,
        &seats,
        seat_bitmap,
        void_evidences,
        &active_voids,
        &coef_w,
    );
    if !exact {
        return Err(SuccinctError::NonExactWitness);
    }
    Ok(proof)
}

/// The first `t` distinct valid releases, in member order: `(seats, z, z')` with every
/// coefficient in `[-4, 4]` and `A^T z + z' = u_seat (mod q)`.
#[allow(clippy::type_complexity)]
fn select_valid_releases(
    setup: &Setup,
    u_keys: &[Vector],
    t: usize,
    full_releases: &[FullRelease],
) -> Result<(Vec<usize>, Vec<Vector>, Vec<Vector>), SuccinctError> {
    let rel_bytes = setup.k * D * 4 / 8;
    let mut valid_by_member: Vec<Option<(Vector, Vector)>> = vec![None; setup.n];
    let mut count = 0usize;
    for fr in full_releases {
        if count >= t || fr.member >= setup.n || valid_by_member[fr.member].is_some() {
            continue;
        }
        if fr.z_bytes.len() != rel_bytes || fr.z_err_bytes.len() != rel_bytes {
            continue;
        }
        let z = vectors(wire_unpack(&fr.z_bytes, 4).map(|v| v - 4), setup.k);
        let z_err = vectors(wire_unpack(&fr.z_err_bytes, 4).map(|v| v - 4), setup.k);
        if z.iter().flatten().any(|&v| v > 4) || z_err.iter().flatten().any(|&v| v > 4) {
            continue;
        }
        if setup.product_plus(&z, &z_err, true) != u_keys[fr.member] {
            continue;
        }
        valid_by_member[fr.member] = Some((z, z_err));
        count += 1;
    }
    if count < t {
        return Err(SuccinctError::TooFewValidReleases);
    }

    let mut seats = Vec::with_capacity(t);
    let mut z_keys = Vec::with_capacity(t);
    let mut z_err_keys = Vec::with_capacity(t);
    for (member, entry) in valid_by_member.into_iter().enumerate() {
        if let Some((z, z_err)) = entry {
            seats.push(member);
            z_keys.push(z);
            z_err_keys.push(z_err);
        }
    }
    Ok((seats, z_keys, z_err_keys))
}

/// Verify a [SuccinctBlockProof] against the standard `<= 2^-128` [SuccinctShape]
/// using admitted epoch registrations (plus optional pre-built [EpochTree]s
/// matching `statement.member_epoch_roots`).
pub fn verify_block_with_admitted(
    setup: &Setup,
    statement: &BlockStatement,
    admitted: &[Admitted],
    trees: Option<&[EpochTree]>,
    cts: &[&[u8]],
    proof: &SuccinctBlockProof,
) -> Result<(), SuccinctError> {
    let expected_shape = SuccinctShape::standard_for(setup, statement.threshold)?;
    verify_block_with_admitted_and_shape(
        setup,
        expected_shape,
        statement,
        admitted,
        trees,
        cts,
        proof,
    )
}

/// Verify a [SuccinctBlockProof] under an explicit verifier-pinned [SuccinctShape]
/// using admitted epoch registrations.
pub fn verify_block_with_admitted_and_shape(
    setup: &Setup,
    expected_shape: SuccinctShape,
    statement: &BlockStatement,
    admitted: &[Admitted],
    trees: Option<&[EpochTree]>,
    cts: &[&[u8]],
    proof: &SuccinctBlockProof,
) -> Result<(), SuccinctError> {
    validate_statement_header(setup, statement)?;
    let u_keys = u_keys_from_admitted(setup, statement, admitted, trees)?;
    verify_block_with_u_keys(setup, expected_shape, statement, &u_keys, cts, proof)
}

/// Verify a [SuccinctBlockProof] in directory-free mode against the standard
/// `<= 2^-128` [SuccinctShape], holding only `statement.member_epoch_roots`
/// and authenticating every `u_i` via its [EpochTree] [SilentColumn] opening.
pub fn verify_block_with_columns(
    setup: &Setup,
    statement: &BlockStatement,
    columns: &[SilentColumn],
    cts: &[&[u8]],
    proof: &SuccinctBlockProof,
) -> Result<(), SuccinctError> {
    let expected_shape = SuccinctShape::standard_for(setup, statement.threshold)?;
    verify_block_with_columns_and_shape(setup, expected_shape, statement, columns, cts, proof)
}

/// Verify a [SuccinctBlockProof] in directory-free mode under an explicit
/// verifier-pinned [SuccinctShape].
pub fn verify_block_with_columns_and_shape(
    setup: &Setup,
    expected_shape: SuccinctShape,
    statement: &BlockStatement,
    columns: &[SilentColumn],
    cts: &[&[u8]],
    proof: &SuccinctBlockProof,
) -> Result<(), SuccinctError> {
    validate_statement_header(setup, statement)?;
    let u_keys = u_keys_from_columns(setup, statement, columns)?;
    verify_block_with_u_keys(setup, expected_shape, statement, &u_keys, cts, proof)
}

pub(crate) fn verify_block_with_u_keys(
    setup: &Setup,
    expected_shape: SuccinctShape,
    statement: &BlockStatement,
    u_keys: &[Vector],
    cts: &[&[u8]],
    proof: &SuccinctBlockProof,
) -> Result<(), SuccinctError> {
    validate_statement_header(setup, statement)?;
    if u_keys.len() != setup.n || proof.shape != expected_shape {
        return Err(SuccinctError::Parameters);
    }
    let ctx = SuccinctCtx::new(setup, expected_shape, statement.threshold)?;
    ctx.verify_proof(statement, u_keys, cts, proof).map(drop)
}

/// What a block is opened under: the epoch, the non-empty batch, the block hash, the
/// threshold and the one wrap mode of the committee.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BlockSpec {
    pub epoch: Epoch,
    pub batch_idx: usize,
    pub slot: u64,
    pub block_id: Hash,
    pub threshold: usize,
    pub mode: Mode,
}

/// What a block carries beside its verdicts to justify its `Void` tickets.
///
/// A ticket that opens is justified by its tape, and a ticket shorter than a header and a
/// tag by its length, so a block with no other ticket carries [VoidProof::None] and a
/// verifier refuses anything more: the bytes of a key set or of a proof are always some
/// full-length voided ticket's to pay for. With such a ticket the block carries either
/// exactly `t` releases or a [SuccinctBlockProof], whichever its builder found shorter;
/// both yield the same verdicts, because a verdict is a function of the ciphertext.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VoidProof {
    None,
    KeySet(Vec<super::Release>),
    Succinct(Box<SuccinctBlockProof>),
}

impl VoidProof {
    /// Bytes on the wire: nothing, `count:u16 || (member:u16 || key)*`, or the proof.
    pub fn wire_len(&self) -> usize {
        match self {
            Self::None => 0,
            Self::KeySet(keys) => 2 + keys.iter().map(|r| 2 + r.bytes.len()).sum::<usize>(),
            Self::Succinct(p) => p.wire_len(),
        }
    }
}

/// Which justification a builder produces for a block with a full-length `Void` ticket.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProofPolicy {
    /// The shorter of the key set and the succinct proof.
    Smallest,
    KeySet,
    Succinct,
}

impl BlockStatement {
    /// Whether every verdict names `mode`. A committee has one wrap mode, and a verifier
    /// that knows it refuses a statement that reads a ticket under another.
    pub fn pins_mode(&self, mode: Mode) -> bool {
        self.verdicts.iter().all(|v| v.mode() == mode)
    }
}

/// Witness entries per seat that one full-length `Void` ticket of `mode` adds.
fn void_witness_len(mode: Mode, q: u32) -> usize {
    let m_quarter = ((q - 1) / 4) as u64;
    match mode {
        Mode::Ramp => 16 * (weights_for_mult8(2 * m_quarter - 8).len() + 2),
        Mode::Exact128 | Mode::Rom48 => 128 * (weights_for_mult8(2 * m_quarter - 8).len() + 2),
        Mode::RomCompact => adaptive::COMPACT_COORDS * (weights_for_mult8(m_quarter - 8).len() + 2),
    }
}

impl SuccinctShape {
    /// Witness rows of a proof for `t` seats and the given full-length `Void` modes.
    pub fn rows_for(&self, setup: &Setup, t: usize, void_modes: &[Mode]) -> usize {
        let m_seat = 2 * setup.k * D
            + void_modes
                .iter()
                .map(|&m| void_witness_len(m, setup.field.q))
                .sum::<usize>();
        m_seat.div_ceil(seat_stride(self.ell, t))
    }

    /// An estimate of a proof's wire length, exact but for the two Merkle multi-proofs,
    /// which are counted as `q_col * (depth - floor(log2 q_col))` siblings each (above
    /// the measured count at every standard shape).
    pub fn wire_len_estimate(&self, setup: &Setup, t: usize, void_modes: &[Mode]) -> usize {
        let bits = setup.field.bits;
        let rows = self.rows_for(setup, t, void_modes);
        let evidence: usize = void_modes
            .iter()
            .map(|&m| match m {
                Mode::Ramp | Mode::Exact128 => 5 + tape_len_for(t, m),
                Mode::RomCompact | Mode::Rom48 => 5 + 16 * t,
            })
            .sum();
        let depth = self.n_code().trailing_zeros() as usize;
        let siblings = self.q_col * depth.saturating_sub(self.q_col.ilog2() as usize);
        6 * 4
            + 4
            + setup.n.div_ceil(8)
            + 4
            + 64
            + 5 * 4
            + evidence
            + packed_len(self.ell * EXT, bits)
            + packed_len(self.q_col * rows, bits)
            + packed_len(self.q_col * Q_BASE_ROWS, bits)
            + 2 * 32 * siblings
    }
}

/// The first full-length `Void` ticket of a statement, if any, after checking that the
/// ciphertexts are the statement's.
fn first_full_length_void(
    setup: &Setup,
    statement: &BlockStatement,
    cts: &[&[u8]],
) -> Result<Option<usize>, SuccinctError> {
    if cts.len() != statement.verdicts.len() {
        return Err(SuccinctError::TicketCountMismatch);
    }
    let mut first = None;
    for (i, (v, &ct)) in statement.verdicts.iter().zip(cts).enumerate() {
        if ct_digest(ct) != v.ct_digest() {
            return Err(SuccinctError::CiphertextDigestMismatch(i));
        }
        if let TicketVerdict::Void { mode, .. } = v
            && ct.len() >= header_len_for(setup, *mode) + AEAD_TAG
            && first.is_none()
        {
            first = Some(i);
        }
    }
    Ok(first)
}

/// Check every verdict with a key set, or with none: an `Opened` ticket re-encrypts from
/// its tape, a short `Void` ticket is short, and a full-length `Void` ticket fails to open
/// under the `t` keys.
fn check_verdicts_with_keys(
    setup: &Setup,
    statement: &BlockStatement,
    u_keys: &[Vector],
    cts: &[&[u8]],
    keys: Option<&[(usize, Vector)]>,
) -> Result<OpenedTickets, SuccinctError> {
    let t = statement.threshold;
    let slot = statement.slot;
    let mut opened = Vec::with_capacity(cts.len());
    let mut contexts: [Option<BlockCtx<'_>>; 4] = std::array::from_fn(|_| None);
    for (i, (v, &ct)) in statement.verdicts.iter().zip(cts).enumerate() {
        let mode = v.mode();
        if t < 16 / mode.width() {
            return Err(SuccinctError::Parameters);
        }
        let ctx = contexts[mode_index(mode)]
            .get_or_insert_with(|| BlockCtx::new(setup, slot, t, mode, statement.block_id, u_keys));
        match v {
            TicketVerdict::Opened { tape, .. } => {
                if tape.len() != tape_len_for(t, mode) {
                    return Err(SuccinctError::OpenedReencryptFailed(i));
                }
                let Ok(plaintext) = ctx.reopen(ct, tape) else {
                    return Err(SuccinctError::OpenedReencryptFailed(i));
                };
                opened.push(Some(plaintext));
            }
            TicketVerdict::Void { .. } => {
                if ct.len() >= header_len_for(setup, mode) + AEAD_TAG {
                    let Some(keys) = keys else {
                        return Err(SuccinctError::MissingVoidProof(i));
                    };
                    if ctx.open(keys, ct).is_ok() {
                        return Err(SuccinctError::FalseVoid(i));
                    }
                }
                opened.push(None);
            }
        }
    }
    Ok(opened)
}

/// Verify a statement with its [VoidProof] from authenticated `u_0..u_{N-1}`, and return
/// the plaintext of every opened ticket.
pub(crate) fn verify_opening_with_u_keys(
    setup: &Setup,
    expected_shape: SuccinctShape,
    statement: &BlockStatement,
    u_keys: &[Vector],
    cts: &[&[u8]],
    proof: &VoidProof,
) -> Result<OpenedTickets, SuccinctError> {
    validate_statement_header(setup, statement)?;
    if u_keys.len() != setup.n {
        return Err(SuccinctError::Parameters);
    }
    let full_void = first_full_length_void(setup, statement, cts)?;
    match proof {
        VoidProof::None => check_verdicts_with_keys(setup, statement, u_keys, cts, None),
        VoidProof::KeySet(keys) => {
            if full_void.is_none() {
                return Err(SuccinctError::VoidProofWithoutVoid);
            }
            if keys.len() != statement.threshold {
                return Err(SuccinctError::InvalidKeySet(super::Error::TooFew));
            }
            let mut seen = vec![false; setup.n];
            let mut checked = Vec::with_capacity(keys.len());
            for r in keys {
                if r.member >= setup.n {
                    return Err(SuccinctError::InvalidKeySet(super::Error::InvalidRelease(
                        r.member,
                    )));
                }
                if seen[r.member] {
                    return Err(SuccinctError::InvalidKeySet(super::Error::Duplicate(
                        r.member,
                    )));
                }
                seen[r.member] = true;
                let z = super::dirfree::check_release_against_u(setup, &u_keys[r.member], r)
                    .map_err(SuccinctError::InvalidKeySet)?;
                checked.push((r.member, z));
            }
            check_verdicts_with_keys(setup, statement, u_keys, cts, Some(&checked))
        }
        VoidProof::Succinct(p) => {
            if full_void.is_none() {
                return Err(SuccinctError::VoidProofWithoutVoid);
            }
            if p.shape != expected_shape {
                return Err(SuccinctError::Parameters);
            }
            SuccinctCtx::new(setup, expected_shape, statement.threshold)?
                .verify_proof(statement, u_keys, cts, p)
        }
    }
}

/// Verify a statement with its [VoidProof] at the standard `<= 2^-128` shape, holding the
/// admitted registrations, and return the plaintext of every opened ticket.
pub fn verify_opening_with_admitted(
    setup: &Setup,
    statement: &BlockStatement,
    admitted: &[Admitted],
    trees: Option<&[EpochTree]>,
    cts: &[&[u8]],
    proof: &VoidProof,
) -> Result<OpenedTickets, SuccinctError> {
    validate_statement_header(setup, statement)?;
    let shape = SuccinctShape::standard_for(setup, statement.threshold)?;
    let u_keys = u_keys_from_admitted(setup, statement, admitted, trees)?;
    verify_opening_with_u_keys(setup, shape, statement, &u_keys, cts, proof)
}

/// Verify a statement with its [VoidProof] at the standard shape, holding only the
/// members' epoch roots and one authenticated column per member.
pub fn verify_opening_with_columns(
    setup: &Setup,
    statement: &BlockStatement,
    columns: &[SilentColumn],
    cts: &[&[u8]],
    proof: &VoidProof,
) -> Result<OpenedTickets, SuccinctError> {
    validate_statement_header(setup, statement)?;
    let shape = SuccinctShape::standard_for(setup, statement.threshold)?;
    let u_keys = u_keys_from_columns(setup, statement, columns)?;
    verify_opening_with_u_keys(setup, shape, statement, &u_keys, cts, proof)
}

/// Open a block: decide every ticket with the first `t` valid releases, and justify the
/// full-length `Void` tickets as `policy` says.
#[allow(clippy::too_many_arguments)]
pub(crate) fn open_block_with_u_keys(
    setup: &Setup,
    shape: SuccinctShape,
    spec: &BlockSpec,
    member_epoch_roots: Vec<Hash>,
    u_keys: &[Vector],
    cts: &[&[u8]],
    full_releases: &[FullRelease],
    policy: ProofPolicy,
) -> Result<(BlockStatement, VoidProof), SuccinctError> {
    let mut statement = BlockStatement {
        epoch: spec.epoch,
        batch_idx: spec.batch_idx,
        slot: spec.slot,
        block_id: spec.block_id,
        threshold: spec.threshold,
        member_epoch_roots,
        verdicts: Vec::with_capacity(cts.len()),
    };
    validate_statement_header(setup, &statement)?;
    let t = spec.threshold;
    if u_keys.len() != setup.n || t < 16 / spec.mode.width() {
        return Err(SuccinctError::Parameters);
    }
    let (seats, z_keys, _) = select_valid_releases(setup, u_keys, t, full_releases)?;
    let keyed: Vec<(usize, Vector)> = seats.iter().copied().zip(z_keys.iter().cloned()).collect();
    let ctx = BlockCtx::new(setup, spec.slot, t, spec.mode, spec.block_id, u_keys);
    let full_len = header_len_for(setup, spec.mode) + AEAD_TAG;
    let mut full_voids = 0usize;
    for &ct in cts {
        statement.verdicts.push(match ctx.open(&keyed, ct) {
            Ok((tape, _)) => TicketVerdict::Opened {
                ct_digest: ct_digest(ct),
                mode: spec.mode,
                tape,
            },
            Err(_) => {
                full_voids += usize::from(ct.len() >= full_len);
                TicketVerdict::Void {
                    ct_digest: ct_digest(ct),
                    mode: spec.mode,
                }
            }
        });
    }
    if full_voids == 0 {
        return Ok((statement, VoidProof::None));
    }
    let key_set = || {
        VoidProof::KeySet(
            keyed
                .iter()
                .map(|(member, z)| super::Release {
                    member: *member,
                    bytes: super::wire::pack(z.iter().flatten().map(|&v| v + 4), 4),
                })
                .collect(),
        )
    };
    let key_set_len = 2 + t * setup.release_entry_len();
    let succinct = match policy {
        ProofPolicy::KeySet => false,
        ProofPolicy::Succinct => true,
        ProofPolicy::Smallest => {
            shape.wire_len_estimate(setup, t, &vec![spec.mode; full_voids]) < key_set_len
        }
    };
    if !succinct {
        return Ok((statement, key_set()));
    }
    let proof = prove_block_with_u_keys(setup, shape, &statement, u_keys, cts, full_releases)?;
    if policy == ProofPolicy::Smallest && proof.wire_len() >= key_set_len {
        return Ok((statement, key_set()));
    }
    Ok((statement, VoidProof::Succinct(Box::new(proof))))
}

/// Open a block at the standard `<= 2^-128` shape from the admitted registrations and
/// their epoch trees: the statement (whose roots are the trees') and its [VoidProof].
pub fn open_block(
    setup: &Setup,
    spec: &BlockSpec,
    admitted: &[Admitted],
    trees: &[EpochTree],
    cts: &[&[u8]],
    full_releases: &[FullRelease],
    policy: ProofPolicy,
) -> Result<(BlockStatement, VoidProof), SuccinctError> {
    let shape = SuccinctShape::standard_for(setup, spec.threshold)?;
    let roots: Vec<Hash> = trees.iter().map(EpochTree::root).collect();
    let header = BlockStatement {
        epoch: spec.epoch,
        batch_idx: spec.batch_idx,
        slot: spec.slot,
        block_id: spec.block_id,
        threshold: spec.threshold,
        member_epoch_roots: roots.clone(),
        verdicts: vec![],
    };
    validate_statement_header(setup, &header)?;
    let u_keys = u_keys_from_admitted(setup, &header, admitted, Some(trees))?;
    open_block_with_u_keys(
        setup,
        shape,
        spec,
        roots,
        &u_keys,
        cts,
        full_releases,
        policy,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::{RANK, ring::Ring};
    use chacha20poly1305::KeyInit;

    /// Fast shape for unit & mutation tests (`ell = 128`, `N_code = 2048`, `q_col = 8`).
    /// Full `<= 2^-128` shapes are verified separately across `N = 16..=2048`.
    const FAST_SHAPE: SuccinctShape = SuccinctShape {
        ell: 128,
        h: 512,
        cosets: 4,
        q_col: 8,
    };

    const ONE_EPOCH: Epoch = Epoch {
        number: 3,
        first_slot: 42,
        slots: 1,
    };

    fn setup_committee_fixture(
        seed: Hash,
        n: usize,
        t: usize,
        mode: Mode,
        id: &Hash,
    ) -> (
        Setup,
        Vec<Admitted>,
        Vec<EpochTree>,
        Vec<Hash>,
        Vec<FullRelease>,
        Vec<Vector>,
    ) {
        let s = super::super::tests::quick(seed, n, RANK);
        let (admitted, secrets) = super::super::tests::roster(&s);
        let trees: Vec<EpochTree> = admitted.iter().map(|a| EpochTree::new(&s, a)).collect();
        let roots: Vec<Hash> = trees.iter().map(EpochTree::root).collect();
        let full_releases: Vec<FullRelease> = secrets
            .into_iter()
            .map(|sk| sk.release_with_error(id))
            .collect();
        let comm = s.committee(42, &admitted, t, mode).unwrap();
        let u_keys = comm.all_public_keys(id);
        (s, admitted, trees, roots, full_releases, u_keys)
    }

    fn make_mixed_ciphertexts(
        s: &Setup,
        admitted: &[Admitted],
        t: usize,
        mode: Mode,
        id: &Hash,
        spoiled: &[bool],
    ) -> Vec<Vec<u8>> {
        let comm = s.committee(42, admitted, t, mode).unwrap();
        spoiled
            .iter()
            .enumerate()
            .map(|(j, &bad)| {
                let ct = comm
                    .encrypt(id, format!("succinct tx {j}").as_bytes())
                    .unwrap();
                if !bad {
                    return ct;
                }
                match j % 4 {
                    0 => read::<64>(&mut xof(&[b"succinct-junk", &[j as u8]]))
                        .repeat(ct.len() / 64 + 1)[..ct.len()]
                        .to_vec(),
                    1 => {
                        let mut c = ct;
                        *c.last_mut().unwrap() ^= 1;
                        c
                    }
                    2 => comm.encrypt(&[0xee; 32], b"wrong block").unwrap(),
                    _ => ct[..ct.len() / 2].to_vec(),
                }
            })
            .collect()
    }

    fn build_honest_statement(
        s: &Setup,
        admitted: &[Admitted],
        roots: &[Hash],
        t: usize,
        mode: Mode,
        id: &Hash,
        full_releases: &[FullRelease],
        cts: &[&[u8]],
    ) -> BlockStatement {
        let comm = s.committee(42, admitted, t, mode).unwrap();
        let short_releases: Vec<_> = full_releases.iter().map(FullRelease::to_release).collect();
        let combined = comm.combine(id, &short_releases[..t]).unwrap();
        let verdicts: Vec<TicketVerdict> = cts
            .iter()
            .map(|ct| match combined.open(ct) {
                Ok((tape, _)) => TicketVerdict::Opened {
                    ct_digest: ct_digest(ct),
                    mode,
                    tape,
                },
                Err(_) => TicketVerdict::Void {
                    ct_digest: ct_digest(ct),
                    mode,
                },
            })
            .collect();
        BlockStatement {
            epoch: ONE_EPOCH,
            batch_idx: 0,
            slot: 42,
            block_id: *id,
            threshold: t,
            member_epoch_roots: roots.to_vec(),
            verdicts,
        }
    }

    /// Test-only raw prover allowing arbitrary (possibly forged) keys and VoidEvidence
    /// to test soundness refutation and false-Void rejection.
    #[allow(clippy::too_many_arguments)]
    fn prove_raw_for_test(
        setup: &Setup,
        shape: SuccinctShape,
        statement: &BlockStatement,
        u_keys: &[Vector],
        cts: &[&[u8]],
        seats: &[usize],
        z_keys: &[Vector],
        z_err_keys: &[Vector],
        void_evidences: Vec<VoidEvidence>,
    ) -> (SuccinctBlockProof, bool) {
        let (active_voids, _) =
            check_verdicts_and_parse_voids(setup, statement, u_keys, cts, seats, &void_evidences)
                .expect("raw test fixture must pass public verdict/evidence syntax");
        let ctx = SuccinctCtx::new(setup, shape, statement.threshold).unwrap();
        let b_stride = seat_stride(shape.ell, statement.threshold);
        let coef_w = ctx.build_witness_polys(z_keys, z_err_keys, &active_voids, b_stride);
        let seat_bitmap = pack_bitmap(seats, setup.n);
        ctx.prove_from_witness(
            statement,
            u_keys,
            seats,
            seat_bitmap,
            void_evidences,
            &active_voids,
            &coef_w,
        )
    }

    #[test]
    fn degree9_polynomial_exact_roots_across_all_primes() {
        for bits in 24..=27 {
            let ring = Ring::new(bits);
            let f = Field::new(ring.q as u32, bits);
            for b in -4i64..=4 {
                assert_eq!(poly9(&f, f.signed(b)), 0, "bits={bits}, b={b}");
            }
            for bad in [-100i64, -10, -6, -5, 5, 6, 10, 100, (ring.q / 2) as i64] {
                assert_ne!(poly9(&f, f.signed(bad)), 0, "bits={bits}, bad={bad}");
            }
        }
    }

    #[test]
    fn adjoint_matrix_and_c1_dot_match_direct_inner_products() {
        for (n, k) in [(16, 4), (16, 5), (200, 5), (600, 5)] {
            let s = super::super::tests::quick([0x19; 32], n, k);
            let f = &s.field;
            let m = k * D;
            let adj = build_adjoint_matrix(&s);
            let mut rng = xof(&[b"adjoint-test", &(n as u32).to_le_bytes(), &[k as u8]]);
            let r_auth: Vec<Ext> = (0..m).map(|_| f.sample_ext(&mut rng)).collect();
            let c_z = adjoint_apply_ext(&s, &adj, &r_auth);
            let z: Vector = (0..k)
                .map(|_| std::array::from_fn(|_| (f.sample(&mut rng) % 9) as i32 - 4))
                .collect();
            let az = s.ring.apply(&s.matrix, &z, true);

            let mut lhs = ZERO;
            let mut rhs = ZERO;
            for (idx, (&az_v, &z_v)) in az.iter().flatten().zip(z.iter().flatten()).enumerate() {
                lhs = f.ext_add(&lhs, &f.ext_scale(&r_auth[idx], az_v as u32));
                rhs = f.ext_add(&rhs, &f.ext_scale(&c_z[idx], f.signed(z_v as i64)));
            }
            assert_eq!(lhs, rhs, "n={n}, k={k}");

            // Check c1 dot accumulation for both stride 1 (128 coords) and stride 4 (64 coords).
            let c1: Vector = (0..k)
                .map(|_| std::array::from_fn(|_| f.sample(&mut rng) as i32))
                .collect();
            for (stride, count) in [(1usize, 128usize), (4usize, 64usize)] {
                let scales: Vec<Ext> = (0..count).map(|_| f.sample_ext(&mut rng)).collect();
                let mut acc = vec![ZERO; m];
                accumulate_c1_dot_ext(f, &c1, stride, &scales, &mut acc);
                let mut direct = ZERO;
                let dots: Vec<i64> = if stride == 1 {
                    super::super::ring::inner(&c1, &z, count)[..count].to_vec()
                } else {
                    adaptive::inner_stride4(&c1, &z).to_vec()
                };
                for (h, &d) in dots.iter().enumerate() {
                    direct = f.ext_add(&direct, &f.ext_scale(&scales[h], f.signed(d)));
                }
                let mut via_acc = ZERO;
                for (idx, &z_v) in z.iter().flatten().enumerate() {
                    via_acc = f.ext_add(&via_acc, &f.ext_scale(&acc[idx], f.signed(z_v as i64)));
                }
                assert_eq!(direct, via_acc, "stride={stride}");
            }
        }
    }

    #[test]
    fn multicoset_interpolation_and_merkle_multiproof_exact() {
        let s = super::super::tests::quick([0x21; 32], 16, RANK);
        let f = &s.field;
        let h = 256;
        let k_c = 5;
        let big = Domain::new(f, h);
        let shifts: Vec<u32> = (0..k_c).map(|c| f.pow(f.generator, c as u64 + 1)).collect();
        let mc = MultiCoset::new(f, h, &shifts);
        let mut rng = xof(&[b"mc-test"]);
        let coeffs: Vec<u32> = (0..k_c * h).map(|_| f.sample(&mut rng)).collect();
        let remainders: Vec<Vec<u32>> = (0..k_c)
            .map(|c| {
                let ev = big.evaluate(f, &coeffs, shifts[c]);
                big.interpolate(f, &ev, shifts[c])
            })
            .collect();
        assert_eq!(mc.combine_remainders(f, &remainders), coeffs);

        // Merkle multi-proof verification and mutation rejection.
        let n_leaves = 256;
        let mut nodes = vec![[0u8; 32]; 2 * n_leaves];
        for p in 0..n_leaves {
            nodes[n_leaves + p] = merkle_leaf(b"T", &(p as u32).to_le_bytes());
        }
        let root = merkle_finish(&mut nodes, n_leaves);
        let picks = [0usize, 1, 5, 17, 18, 127, 128, 255];
        let leaves: Vec<Hash> = picks.iter().map(|&p| nodes[n_leaves + p]).collect();
        let sibs = merkle_open(&nodes, n_leaves, &picks);
        assert!(merkle_verify(&root, n_leaves, &picks, &leaves, &sibs));
        // Mutating a sibling, dropping one, or appending a trailing hash must fail.
        let mut bad_sib = sibs.clone();
        bad_sib[0][0] ^= 1;
        assert!(!merkle_verify(&root, n_leaves, &picks, &leaves, &bad_sib));
        assert!(!merkle_verify(
            &root,
            n_leaves,
            &picks,
            &leaves,
            &sibs[..sibs.len() - 1]
        ));
        let mut extra = sibs.clone();
        extra.push([0u8; 32]);
        assert!(!merkle_verify(&root, n_leaves, &picks, &leaves, &extra));
        let mut bad_leaf = leaves.clone();
        bad_leaf[3][0] ^= 1;
        assert!(!merkle_verify(&root, n_leaves, &picks, &bad_leaf, &sibs));
    }

    #[test]
    fn voronoi_intervals_and_base9_decomposition_are_exact() {
        for bits in 24..=27 {
            let q = Ring::new(bits).q as u32;
            let q_i32 = q as i32;
            let m = ((q - 1) / 4) as u64;
            let w_2m = weights_for_mult8(2 * m - 8);
            let w_m = weights_for_mult8(m - 8);

            // Check compress_1 exact boundaries.
            for bit in [0u8, 1] {
                let (start, is_narrow) = compress1_interval(bit, q);
                let width = 2 * m - is_narrow as u64;
                assert_ne!(
                    super::super::wire::compress(((start + q - 1) % q) as i64, q_i32, 1) as u8,
                    bit
                );
                assert_eq!(super::super::wire::compress(start as i64, q_i32, 1) as u8, bit);
                assert_eq!(
                    super::super::wire::compress(((start as u64 + width) % q as u64) as i64, q_i32, 1)
                        as u8,
                    bit
                );
                assert_ne!(
                    super::super::wire::compress(((start as u64 + width + 1) % q as u64) as i64, q_i32, 1)
                        as u8,
                    bit
                );
                for x in [0, 1, width / 2, width - 1, width] {
                    let ds = decompose_unified(x, &w_2m, is_narrow);
                    assert!(ds.iter().all(|&d| (-4..=4).contains(&d)));
                    let rec: u64 = ds[..w_2m.len()]
                        .iter()
                        .zip(&w_2m)
                        .map(|(&d, &w)| (d + 4) as u64 * w)
                        .sum::<u64>()
                        + (ds[w_2m.len()] + 4) as u64;
                    assert_eq!(rec, x);
                    assert_eq!(ds[w_2m.len() + 1] - ds[w_2m.len()], is_narrow as i32);
                }
            }

            // Check RomCompact reconcile_open_coord exact boundaries.
            for hint1 in [0u8, 1] {
                let mut total = 0u64;
                for seed2 in 0u8..4 {
                    let (start, is_narrow) = reconcile_interval(hint1, seed2, q);
                    let width = m - is_narrow as u64;
                    total += width + 1;
                    assert_ne!(
                        adaptive::reconcile_open_coord(((start + q - 1) % q) as i64, hint1, q_i32),
                        seed2
                    );
                    assert_eq!(
                        adaptive::reconcile_open_coord(start as i64, hint1, q_i32),
                        seed2
                    );
                    assert_eq!(
                        adaptive::reconcile_open_coord(
                            ((start as u64 + width) % q as u64) as i64,
                            hint1,
                            q_i32
                        ),
                        seed2
                    );
                    assert_ne!(
                        adaptive::reconcile_open_coord(
                            ((start as u64 + width + 1) % q as u64) as i64,
                            hint1,
                            q_i32
                        ),
                        seed2
                    );
                    let ds = decompose_unified(width, &w_m, is_narrow);
                    assert!(ds.iter().all(|&d| (-4..=4).contains(&d)));
                    assert_eq!(ds[w_m.len() + 1] - ds[w_m.len()], is_narrow as i32);
                }
                assert_eq!(total, q as u64);
            }
        }
    }

    /// The solution set of the in-proof wrap equations, enumerated: for every residue
    /// `y in [0, q)` and every hint, the digits `d_k, d_a, d_cap in [-4, 4]` with
    /// `d_cap - d_a = is_narrow (mod q)` satisfy the wrap equation modulo `q` for exactly
    /// one seed, the one `reconcile_open_coord` decodes; likewise for `compress_1` and its
    /// bit. Every arithmetic step is taken modulo `q`, as the verifier's field takes it,
    /// so a digit choice that wrapped around `q` would show up as a second provable seed.
    #[test]
    fn wrap_equations_admit_exactly_the_decoded_symbol_for_every_residue() {
        fn provable(q: u64, weights: &[u64], is_narrow: u64) -> Vec<bool> {
            // Residues `x = sum w_k (d_k + 4) + (d_a + 4) (mod q)` over all digit choices
            // that pass `P_9` and the cap equation.
            let mut hit = vec![false; q as usize];
            let n = weights.len();
            let mut digits = vec![0u64; n];
            loop {
                let base: u64 = digits.iter().zip(weights).map(|(&c, &w)| c * w).sum();
                for c_a in 0u64..9 {
                    for c_cap in 0u64..9 {
                        // d_cap - d_a = is_narrow (mod q) with d = c - 4.
                        if (c_cap + q - c_a) % q == is_narrow % q {
                            hit[((base + c_a) % q) as usize] = true;
                        }
                    }
                }
                let mut k = 0;
                loop {
                    if k == n {
                        return hit;
                    }
                    digits[k] += 1;
                    if digits[k] < 9 {
                        break;
                    }
                    digits[k] = 0;
                    k += 1;
                }
            }
        }
        for q in [97u32, 193, 257, 353, 449, 577, 641, 769] {
            let q64 = q as u64;
            let m = (q64 - 1) / 4;
            assert_eq!(m % 8, 0);
            let w_m = weights_for_mult8(m - 8);
            let w_2m = weights_for_mult8(2 * m - 8);
            // RomCompact reconciliation: seed provable for y iff (y - start) mod q is a
            // reachable x.
            for hint in 0u8..2 {
                for y in 0..q64 {
                    let decoded = adaptive::reconcile_open_coord(y as i64, hint, q as i32);
                    let mut proved = Vec::new();
                    for seed in 0u8..4 {
                        let (start, is_narrow) = reconcile_interval(hint, seed, q);
                        let reach = provable(q64, &w_m, is_narrow as u64);
                        if reach[((y + q64 - start as u64) % q64) as usize] {
                            proved.push(seed);
                        }
                    }
                    assert_eq!(proved, vec![decoded], "q={q} hint={hint} y={y}");
                }
            }
            // compress_1: bit provable for w iff (w - start) mod q is a reachable x.
            for w in 0..q64 {
                let decoded = super::super::wire::compress(w as i64, q as i32, 1) as u8;
                let mut proved = Vec::new();
                for bit in 0u8..2 {
                    let (start, is_narrow) = compress1_interval(bit, q);
                    let reach = provable(q64, &w_2m, is_narrow as u64);
                    if reach[((w + q64 - start as u64) % q64) as usize] {
                        proved.push(bit);
                    }
                }
                assert_eq!(proved, vec![decoded], "q={q} w={w}");
            }
        }

        // At the deployed primes the digit space is too large to enumerate, so the same
        // statement is checked through its three parts: the reachable integers are
        // exactly [0, U] with U < q (no wrap), the intervals of one hint partition
        // [0, q), and one unit past a narrow interval needs the digit d_cap = 5.
        for bits in 24..=27 {
            let q = Ring::new(bits).q as u32;
            let q64 = q as u64;
            let f = Field::new(q, bits);
            let m = (q64 - 1) / 4;
            for (weights, u_wide) in [
                (weights_for_mult8(m - 8), m),
                (weights_for_mult8(2 * m - 8), 2 * m),
            ] {
                // Gap-free: each weight is at most one more than 8 times the sum before it.
                let mut covered = 0u64;
                for &w in &weights {
                    assert!(w >= 1 && w <= 8 * covered + 1);
                    covered += w;
                }
                assert_eq!(8 * covered + 8, u_wide);
                assert!(u_wide < q64, "the largest digit sum stays below q");
                // One past a narrow interval is x = U_wide, reachable only with
                // c_a = 8, that is d_a = 4 and d_cap = 5, which P_9 refuses.
                assert_ne!(poly9(&f, f.signed(5)), 0);
                assert_ne!(poly9(&f, f.signed(-5)), 0);
            }
            let mut state = 0x243f_6a88_85a3_08d3u64 ^ bits as u64;
            for _ in 0..200_000 {
                state = state
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
                let y = (state >> 20) % q64;
                let hint = ((state >> 7) & 1) as u8;
                let decoded = adaptive::reconcile_open_coord(y as i64, hint, q as i32);
                let mut inside = Vec::new();
                for seed in 0u8..4 {
                    let (start, is_narrow) = reconcile_interval(hint, seed, q);
                    let x = (y + q64 - start as u64) % q64;
                    if x <= m - is_narrow as u64 {
                        inside.push(seed);
                    }
                }
                assert_eq!(inside, vec![decoded], "bits={bits} y={y} hint={hint}");
                let bit = super::super::wire::compress(y as i64, q as i32, 1) as u8;
                let mut inside = Vec::new();
                for b in 0u8..2 {
                    let (start, is_narrow) = compress1_interval(b, q);
                    if (y + q64 - start as u64) % q64 <= 2 * m - is_narrow as u64 {
                        inside.push(b);
                    }
                }
                assert_eq!(inside, vec![bit], "bits={bits} w={y}");
            }
        }
    }

    /// Seat pitch `t`: a threshold that is not a power of two fills `floor(ell / t)`
    /// sub-columns, and the proof still verifies and still refuses a forged `Void`.
    #[test]
    fn dense_seat_pitch_with_a_threshold_that_is_no_power_of_two() {
        assert_eq!(seat_stride(2048, 86), 23);
        assert_eq!(seat_stride(4096, 342), 11);
        assert_eq!(seat_stride(8192, 1366), 5);
        assert_eq!(seat_stride(1024, 16), 64);
        let id = [0x3d; 32];
        for mode in [Mode::Ramp, Mode::RomCompact] {
            let (n, t) = (24, 19);
            let (s, admitted, trees, roots, full_releases, u_keys) =
                setup_committee_fixture([0x60 + mode.tag(); 32], n, t, mode, &id);
            let cts_owned =
                make_mixed_ciphertexts(&s, &admitted, t, mode, &id, &[false, true, true]);
            let cts: Vec<&[u8]> = cts_owned.iter().map(Vec::as_slice).collect();
            let stmt =
                build_honest_statement(&s, &admitted, &roots, t, mode, &id, &full_releases, &cts);
            let proof = prove_block_with_shape(
                &s,
                FAST_SHAPE,
                &stmt,
                &admitted,
                Some(&trees),
                &cts,
                &full_releases,
            )
            .unwrap();
            let stride = seat_stride(FAST_SHAPE.ell, t);
            assert_eq!(stride, 6);
            let void_modes: Vec<Mode> = stmt
                .verdicts
                .iter()
                .zip(&cts)
                .filter(|(v, ct)| {
                    matches!(v, TicketVerdict::Void { .. })
                        && ct.len() >= header_len_for(&s, mode) + AEAD_TAG
                })
                .map(|_| mode)
                .collect();
            // A flipped tag and a ciphertext for another block: both full length.
            assert_eq!(void_modes.len(), 2);
            assert_eq!(proof.n_rows(), FAST_SHAPE.rows_for(&s, t, &void_modes));
            verify_block_with_u_keys(&s, FAST_SHAPE, &stmt, &u_keys, &cts, &proof).unwrap();

            // The last releasing seat is constrained like the first: a key off by one
            // there fails the linear check.
            let seats: Vec<usize> = (0..t).collect();
            let z_keys: Vec<Vector> = full_releases[..t]
                .iter()
                .map(|fr| vectors(wire_unpack(&fr.z_bytes, 4).map(|v| v - 4), s.k))
                .collect();
            let mut bad_ze: Vec<Vector> = full_releases[..t]
                .iter()
                .map(|fr| vectors(wire_unpack(&fr.z_err_bytes, 4).map(|v| v - 4), s.k))
                .collect();
            let c = &mut bad_ze[t - 1][s.k - 1][D - 1];
            *c = if *c == 4 { 3 } else { *c + 1 };
            let evs = build_void_evidences(&s, &stmt, &u_keys, &cts, &seats, &z_keys).unwrap();
            let (bad, exact) = prove_raw_for_test(
                &s, FAST_SHAPE, &stmt, &u_keys, &cts, &seats, &z_keys, &bad_ze, evs,
            );
            assert!(!exact);
            assert_eq!(
                verify_block_with_u_keys(&s, FAST_SHAPE, &stmt, &u_keys, &cts, &bad),
                Err(SuccinctError::LinearCheckFailed)
            );
        }
    }

    /// A proof that announces more `Void` evidences than it has bytes is refused before
    /// anything is allocated for them.
    #[test]
    fn decode_refuses_an_evidence_count_beyond_the_input() {
        let mut wire = Vec::new();
        for x in [128u32, 512, 4, 8, 24, 40] {
            wire.extend_from_slice(&x.to_le_bytes());
        }
        wire.extend_from_slice(&0u32.to_le_bytes());
        wire.extend_from_slice(&u32::MAX.to_le_bytes());
        wire.extend_from_slice(&[0u8; 64]);
        assert!(SuccinctBlockProof::decode(&wire).is_none());
    }

    /// Prebuilt trees vouch only for the registrations they were built from, for the
    /// statement's epoch.
    #[test]
    fn prebuilt_trees_vouch_only_for_their_own_registrations() {
        let id = [0x17; 32];
        let (n, t) = (16, 16);
        let (s, admitted, trees, roots, full_releases, _) =
            setup_committee_fixture([0x71; 32], n, t, Mode::Ramp, &id);
        let cts_owned = make_mixed_ciphertexts(&s, &admitted, t, Mode::Ramp, &id, &[false]);
        let cts: Vec<&[u8]> = cts_owned.iter().map(Vec::as_slice).collect();
        let stmt = build_honest_statement(
            &s,
            &admitted,
            &roots,
            t,
            Mode::Ramp,
            &id,
            &full_releases,
            &cts,
        );
        // Another epoch number with the same first slot: the roots still match the trees.
        let mut other_epoch = stmt.clone();
        other_epoch.epoch.number += 1;
        assert_eq!(
            prove_block_with_shape(
                &s,
                FAST_SHAPE,
                &other_epoch,
                &admitted,
                Some(&trees),
                &cts,
                &full_releases,
            ),
            Err(SuccinctError::EpochRootMismatch(0))
        );
        // A tree of another setup's member at seat 5, with the statement's root rewritten
        // to match it: the registration at seat 5 is not that tree's.
        let (s2, admitted2, _, _, _, _) =
            setup_committee_fixture([0x72; 32], n, t, Mode::Ramp, &id);
        let mut trees_swapped = trees;
        trees_swapped[5] = EpochTree::new(&s2, &admitted2[5]);
        let mut stmt_swapped = stmt;
        stmt_swapped.member_epoch_roots[5] = trees_swapped[5].root();
        assert_eq!(
            prove_block_with_shape(
                &s,
                FAST_SHAPE,
                &stmt_swapped,
                &admitted,
                Some(&trees_swapped),
                &cts,
                &full_releases,
            ),
            Err(SuccinctError::EpochRootMismatch(5))
        );
    }

    /// The opening of a block: no bytes without a full-length `Void` ticket, and with one
    /// a key set or a proof, which give the same plaintexts and refuse the same frames.
    #[test]
    fn an_opening_carries_a_proof_only_for_a_full_length_void() {
        let id = [0x5c; 32];
        let (n, t) = (24, 16);
        let mode = Mode::RomCompact;
        let (s, admitted, trees, roots, full_releases, u_keys) =
            setup_committee_fixture([0x91; 32], n, t, mode, &id);
        let spec = BlockSpec {
            epoch: ONE_EPOCH,
            batch_idx: 0,
            slot: 42,
            block_id: id,
            threshold: t,
            mode,
        };
        let open = |cts: &[&[u8]], policy| {
            open_block_with_u_keys(
                &s,
                FAST_SHAPE,
                &spec,
                roots.clone(),
                &u_keys,
                cts,
                &full_releases,
                policy,
            )
            .unwrap()
        };
        let verify = |stmt: &BlockStatement, cts: &[&[u8]], proof: &VoidProof| {
            verify_opening_with_u_keys(&s, FAST_SHAPE, stmt, &u_keys, cts, proof)
        };

        // Two valid tickets and a truncated one: nothing to justify.
        let cts_owned =
            make_mixed_ciphertexts(&s, &admitted, t, mode, &id, &[false, false, false, true]);
        let cts: Vec<&[u8]> = cts_owned.iter().map(Vec::as_slice).collect();
        assert!(cts[3].len() < header_len_for(&s, mode) + AEAD_TAG);
        let (stmt, proof) = open(&cts, ProofPolicy::Smallest);
        assert_eq!(proof, VoidProof::None);
        assert_eq!(proof.wire_len(), 0);
        assert!(stmt.pins_mode(mode) && !stmt.pins_mode(Mode::Ramp));
        let opened = verify(&stmt, &cts, &proof).unwrap();
        assert_eq!(opened[0].as_deref(), Some(&b"succinct tx 0"[..]));
        assert_eq!(opened[3], None);
        // A key set here would be bytes nobody voided.
        let keys: Vec<super::super::Release> = full_releases[..t]
            .iter()
            .map(FullRelease::to_release)
            .collect();
        assert_eq!(
            verify(&stmt, &cts, &VoidProof::KeySet(keys.clone())),
            Err(SuccinctError::VoidProofWithoutVoid)
        );

        // One full-length void (a flipped tag): a key set or a proof, never nothing.
        let cts_owned = make_mixed_ciphertexts(&s, &admitted, t, mode, &id, &[false, true]);
        let cts: Vec<&[u8]> = cts_owned.iter().map(Vec::as_slice).collect();
        let (stmt, by_keys) = open(&cts, ProofPolicy::KeySet);
        let (stmt2, by_proof) = open(&cts, ProofPolicy::Succinct);
        assert_eq!(stmt, stmt2);
        assert!(matches!(by_keys, VoidProof::KeySet(ref k) if k.len() == t));
        assert_eq!(by_keys.wire_len(), 2 + t * s.release_entry_len());
        assert!(matches!(by_proof, VoidProof::Succinct(_)));
        let a = verify(&stmt, &cts, &by_keys).unwrap();
        let b = verify(&stmt, &cts, &by_proof).unwrap();
        assert_eq!(a, b);
        assert_eq!(a, vec![Some(b"succinct tx 0".to_vec()), None]);
        assert_eq!(
            verify(&stmt, &cts, &VoidProof::None),
            Err(SuccinctError::MissingVoidProof(1))
        );
        // The slot is part of what a ciphertext is sealed under: read at another slot the
        // opened ticket no longer re-encrypts.
        let mut other_slot = stmt.clone();
        other_slot.slot += 1;
        assert_eq!(
            verify(&other_slot, &cts, &by_keys),
            Err(SuccinctError::OpenedReencryptFailed(0))
        );
        assert!(verify(&other_slot, &cts, &by_proof).is_err());
        // At this committee size the key set is the shorter one.
        let (_, smallest) = open(&cts, ProofPolicy::Smallest);
        assert_eq!(
            smallest.wire_len().min(by_proof.wire_len()),
            smallest.wire_len()
        );

        // Framing the valid ticket as void fails under either justification.
        let mut framed = stmt.clone();
        framed.verdicts[0] = TicketVerdict::Void {
            ct_digest: ct_digest(cts[0]),
            mode,
        };
        assert_eq!(
            verify(&framed, &cts, &by_keys),
            Err(SuccinctError::FalseVoid(0))
        );
        assert!(verify(&framed, &cts, &by_proof).is_err());

        // A key set must be exactly t distinct valid releases.
        let VoidProof::KeySet(good) = by_keys else {
            unreachable!()
        };
        assert_eq!(
            verify(&stmt, &cts, &VoidProof::KeySet(good[..t - 1].to_vec())),
            Err(SuccinctError::InvalidKeySet(super::super::Error::TooFew))
        );
        let mut dup = good.clone();
        dup[1] = dup[0].clone();
        assert_eq!(
            verify(&stmt, &cts, &VoidProof::KeySet(dup)),
            Err(SuccinctError::InvalidKeySet(super::super::Error::Duplicate(
                good[0].member
            )))
        );
        let mut bent = good.clone();
        bent[2].bytes[0] = (bent[2].bytes[0] & !15) | ((bent[2].bytes[0] & 15) + 1) % 9;
        assert_eq!(
            verify(&stmt, &cts, &VoidProof::KeySet(bent)),
            Err(SuccinctError::InvalidKeySet(super::super::Error::InvalidRelease(
                good[2].member
            )))
        );
        let _ = (keys, trees);
    }

    #[test]
    fn standard_shapes_meet_128_bit_soundness_across_all_tiers() {
        for (n, t, want_ell, want_n_code, want_q_col) in [
            (16usize, 16usize, 1024usize, 32_768usize, 134usize),
            (128, 86, 2048, 65_536, 134),
            (512, 342, 4096, 131_072, 134),
            (2048, 1366, 8192, 262_144, 134),
        ] {
            let s = Setup::new([0x33; 32], n).unwrap();
            let sh = SuccinctShape::standard_for(&s, t).unwrap();
            assert_eq!(
                (sh.ell, sh.n_code(), sh.q_col),
                (want_ell, want_n_code, want_q_col)
            );
            assert!(sh.query_bits() >= 128.0, "n={n}: {}", sh.query_bits());
            assert!(
                SuccinctShape {
                    q_col: sh.q_col - 1,
                    ..sh
                }
                .query_bits()
                    < 128.0
            );
            assert!(
                sh.challenge_bits(s.field.q) >= 128.0,
                "n={n}: {}",
                sh.challenge_bits(s.field.q)
            );
            // Exact rate-1/32 ratio: passing / n_code == 33 / 64.
            assert_eq!(sh.passing() * 64, 33 * sh.n_code());
        }
    }

    #[test]
    fn honest_roundtrip_all_four_modes_and_directory_free_columns() {
        let id = [0x51; 32];
        for mode in [Mode::Ramp, Mode::RomCompact, Mode::Exact128, Mode::Rom48] {
            let (n, t) = (24, 16);
            let (s, admitted, trees, roots, full_releases, _) =
                setup_committee_fixture([0x40 + mode.tag(); 32], n, t, mode, &id);
            let spoiled = [false, true, false, true, true, true];
            let cts_owned = make_mixed_ciphertexts(&s, &admitted, t, mode, &id, &spoiled);
            let cts: Vec<&[u8]> = cts_owned.iter().map(Vec::as_slice).collect();
            let stmt =
                build_honest_statement(&s, &admitted, &roots, t, mode, &id, &full_releases, &cts);

            let proof = prove_block_with_shape(
                &s,
                FAST_SHAPE,
                &stmt,
                &admitted,
                Some(&trees),
                &cts,
                &full_releases,
            )
            .unwrap();

            // Round-trip canonical wire encoding.
            let encoded = proof.encode();
            let decoded = SuccinctBlockProof::decode(&encoded).unwrap();
            assert_eq!(decoded, proof);

            // Verify with admitted registrations.
            verify_block_with_admitted_and_shape(
                &s,
                FAST_SHAPE,
                &stmt,
                &admitted,
                Some(&trees),
                &cts,
                &decoded,
            )
            .unwrap();

            // Verify in directory-free mode holding ONLY `member_epoch_roots` + EpochTree column openings!
            let cols: Vec<SilentColumn> = trees
                .iter()
                .map(|tr| tr.open_silent_column(&s, 0, &id).unwrap())
                .collect();
            verify_block_with_columns_and_shape(&s, FAST_SHAPE, &stmt, &cols, &cts, &decoded)
                .unwrap();

            // Tampering with a single member's EpochTree column opening must fail!
            let mut bad_cols = cols.clone();
            bad_cols[7].u_bytes[0] ^= 1;
            assert!(matches!(
                verify_block_with_columns_and_shape(
                    &s, FAST_SHAPE, &stmt, &bad_cols, &cts, &decoded
                ),
                Err(SuccinctError::ColumnAuth(DirFreeError::BadMerkleProof(7)))
            ));

            // Tampering with a single member's epoch root must fail!
            let mut bad_stmt = stmt.clone();
            bad_stmt.member_epoch_roots[3][0] ^= 1;
            assert_eq!(
                verify_block_with_admitted_and_shape(
                    &s,
                    FAST_SHAPE,
                    &bad_stmt,
                    &admitted,
                    Some(&trees),
                    &cts,
                    &decoded,
                ),
                Err(SuccinctError::EpochRootMismatch(3))
            );
        }
    }

    #[test]
    fn false_void_attempts_are_rejected_across_modes() {
        let id = [0x77; 32];
        for mode in [Mode::Ramp, Mode::RomCompact, Mode::Exact128, Mode::Rom48] {
            let (n, t) = (24, 16);
            let (s, admitted, trees, roots, full_releases, u_keys) =
                setup_committee_fixture([0x80 + mode.tag(); 32], n, t, mode, &id);
            let cts_owned = make_mixed_ciphertexts(&s, &admitted, t, mode, &id, &[false, false]);
            let cts: Vec<&[u8]> = cts_owned.iter().map(Vec::as_slice).collect();
            let mut stmt =
                build_honest_statement(&s, &admitted, &roots, t, mode, &id, &full_releases, &cts);

            // Extract real valid keys for seats 0..t.
            let seats: Vec<usize> = (0..t).collect();
            let z_keys: Vec<Vector> = full_releases[..t]
                .iter()
                .map(|fr| vectors(wire_unpack(&fr.z_bytes, 4).map(|v| v - 4), s.k))
                .collect();
            let z_err_keys: Vec<Vector> = full_releases[..t]
                .iter()
                .map(|fr| vectors(wire_unpack(&fr.z_err_bytes, 4).map(|v| v - 4), s.k))
                .collect();

            // Malicious builder tries to falsely mark valid ticket 0 as Void!
            stmt.verdicts[0] = TicketVerdict::Void {
                ct_digest: ct_digest(cts[0]),
                mode,
            };

            // Attempt 1: Honest prover immediately refuses to frame a valid ciphertext as Void!
            assert_eq!(
                prove_block_with_shape(
                    &s,
                    FAST_SHAPE,
                    &stmt,
                    &admitted,
                    Some(&trees),
                    &cts,
                    &full_releases,
                ),
                Err(SuccinctError::FalseVoid(0))
            );

            // Attempt 2: Malicious prover claims MalformedLength on a full-length valid ciphertext.
            let mut bogus_malformed = prove_block_with_shape(
                &s,
                FAST_SHAPE,
                &build_honest_statement(&s, &admitted, &roots, t, mode, &id, &full_releases, &cts),
                &admitted,
                Some(&trees),
                &cts,
                &full_releases,
            )
            .unwrap();
            bogus_malformed.void_evidences = vec![VoidEvidence::MalformedLength];
            assert_eq!(
                verify_block_with_admitted_and_shape(
                    &s,
                    FAST_SHAPE,
                    &stmt,
                    &admitted,
                    Some(&trees),
                    &cts,
                    &bogus_malformed,
                ),
                Err(SuccinctError::InvalidVoidEvidence(0))
            );

            // Attempt 3: Malicious prover supplies a FORGED tape_cand / r_seeds that fails reopen()
            // and runs the raw Ligero prover with real keys (mismatched Voronoi equations!).
            let forged_ev = match mode {
                Mode::Ramp | Mode::Exact128 => {
                    let mut fake_tape = vec![0xa5u8; tape_len_for(t, mode)];
                    fake_tape[0] ^= 0xff;
                    VoidEvidence::ReconstructedTape {
                        tape_cand: fake_tape,
                    }
                }
                Mode::RomCompact | Mode::Rom48 => VoidEvidence::ReconciledSeeds {
                    r_seeds: vec![[0x5au8; 16]; t],
                },
            };
            let (forged_proof, exact) = prove_raw_for_test(
                &s,
                FAST_SHAPE,
                &stmt,
                &u_keys,
                &cts,
                &seats,
                &z_keys,
                &z_err_keys,
                vec![forged_ev],
            );
            assert!(
                !exact,
                "forged Void witness must NOT be algebraically exact"
            );
            assert!(
                verify_block_with_admitted_and_shape(
                    &s,
                    FAST_SHAPE,
                    &stmt,
                    &admitted,
                    Some(&trees),
                    &cts,
                    &forged_proof,
                )
                .is_err(),
                "mode={mode:?}: verifier MUST reject forged Void proof!"
            );
        }
    }

    #[test]
    fn soundness_refutation_bad_keys_and_proof_mutations() {
        let id = [0x99; 32];
        let (n, t) = (24, 16);
        let (s, admitted, trees, roots, full_releases, u_keys) =
            setup_committee_fixture([0x29; 32], n, t, Mode::Ramp, &id);
        let cts_owned = make_mixed_ciphertexts(&s, &admitted, t, Mode::Ramp, &id, &[false, true]);
        let cts: Vec<&[u8]> = cts_owned.iter().map(Vec::as_slice).collect();
        let stmt = build_honest_statement(
            &s,
            &admitted,
            &roots,
            t,
            Mode::Ramp,
            &id,
            &full_releases,
            &cts,
        );
        let seats: Vec<usize> = (0..t).collect();
        let z_keys: Vec<Vector> = full_releases[..t]
            .iter()
            .map(|fr| vectors(wire_unpack(&fr.z_bytes, 4).map(|v| v - 4), s.k))
            .collect();
        let z_err_keys: Vec<Vector> = full_releases[..t]
            .iter()
            .map(|fr| vectors(wire_unpack(&fr.z_err_bytes, 4).map(|v| v - 4), s.k))
            .collect();
        let honest_evs = build_void_evidences(&s, &stmt, &u_keys, &cts, &seats, &z_keys).unwrap();
        let stmt_keys_only = BlockStatement {
            verdicts: vec![],
            ..stmt.clone()
        };

        // 1. Out-of-range z (coeff = 5, violating degree-9 polynomial P_9), even with u adjusted!
        {
            let mut bad_z = z_keys.clone();
            bad_z[3][2][17] = 5;
            let mut adj_u = u_keys.clone();
            adj_u[3] = s.product_plus(&bad_z[3], &z_err_keys[3], true);
            let (bad_proof, exact) = prove_raw_for_test(
                &s,
                FAST_SHAPE,
                &stmt_keys_only,
                &adj_u,
                &[],
                &seats,
                &bad_z,
                &z_err_keys,
                vec![],
            );
            assert!(!exact);
            assert_eq!(
                verify_block_with_u_keys(&s, FAST_SHAPE, &stmt_keys_only, &adj_u, &[], &bad_proof),
                Err(SuccinctError::RangeCheckFailed)
            );
        }

        // 2. Out-of-range z' (coeff = -5, violating P_9), even with u adjusted!
        {
            let mut bad_ze = z_err_keys.clone();
            bad_ze[5][0][99] = -5;
            let mut adj_u = u_keys.clone();
            adj_u[5] = s.product_plus(&z_keys[5], &bad_ze[5], true);
            let (bad_proof, exact) = prove_raw_for_test(
                &s,
                FAST_SHAPE,
                &stmt_keys_only,
                &adj_u,
                &[],
                &seats,
                &z_keys,
                &bad_ze,
                vec![],
            );
            assert!(!exact);
            assert_eq!(
                verify_block_with_u_keys(&s, FAST_SHAPE, &stmt_keys_only, &adj_u, &[], &bad_proof),
                Err(SuccinctError::RangeCheckFailed)
            );
        }

        // 3. Short keys in [-4..4] that violate A^T z + z' == u_i (linear auth violation)!
        {
            let mut bad_ze = z_err_keys.clone();
            bad_ze[2][1][4] = if bad_ze[2][1][4] == 4 {
                3
            } else {
                bad_ze[2][1][4] + 1
            };
            let (bad_proof, exact) = prove_raw_for_test(
                &s,
                FAST_SHAPE,
                &stmt,
                &u_keys,
                &cts,
                &seats,
                &z_keys,
                &bad_ze,
                honest_evs.clone(),
            );
            assert!(!exact);
            assert_eq!(
                verify_block_with_u_keys(&s, FAST_SHAPE, &stmt, &u_keys, &cts, &bad_proof),
                Err(SuccinctError::LinearCheckFailed)
            );
        }

        // 4. Proof wire mutations, weak-shape smuggling, bad bitmap, bad Opened tape, bad digest.
        let proof = prove_block_with_shape(
            &s,
            FAST_SHAPE,
            &stmt,
            &admitted,
            Some(&trees),
            &cts,
            &full_releases,
        )
        .unwrap();
        assert!(
            verify_block_with_admitted_and_shape(
                &s,
                FAST_SHAPE,
                &stmt,
                &admitted,
                Some(&trees),
                &cts,
                &proof,
            )
            .is_ok()
        );

        // Weak-shape proof MUST be rejected by standard verifier!
        assert_eq!(
            verify_block_with_admitted(&s, &stmt, &admitted, Some(&trees), &cts, &proof),
            Err(SuccinctError::Parameters)
        );

        // Mutating each proof field fails verification.
        let mut p1 = proof.clone();
        p1.root_w[0] ^= 1;
        assert!(verify_block_with_u_keys(&s, FAST_SHAPE, &stmt, &u_keys, &cts, &p1).is_err());

        let mut p2 = proof.clone();
        p2.root_q[0] ^= 1;
        assert!(verify_block_with_u_keys(&s, FAST_SHAPE, &stmt, &u_keys, &cts, &p2).is_err());

        let mut p3 = proof.clone();
        p3.w_raw[0] ^= 1;
        assert!(verify_block_with_u_keys(&s, FAST_SHAPE, &stmt, &u_keys, &cts, &p3).is_err());

        let mut p4 = proof.clone();
        p4.cols_w_raw[0] ^= 1;
        assert!(verify_block_with_u_keys(&s, FAST_SHAPE, &stmt, &u_keys, &cts, &p4).is_err());

        let mut p5 = proof.clone();
        p5.cols_q_raw[0] ^= 1;
        assert!(verify_block_with_u_keys(&s, FAST_SHAPE, &stmt, &u_keys, &cts, &p5).is_err());

        let mut p6 = proof.clone();
        p6.merkle_w[0][0] ^= 1;
        assert_eq!(
            verify_block_with_u_keys(&s, FAST_SHAPE, &stmt, &u_keys, &cts, &p6),
            Err(SuccinctError::MerkleVerificationFailed)
        );

        let mut p7 = proof.clone();
        p7.seat_bitmap[0] ^= 1;
        assert_eq!(
            verify_block_with_u_keys(&s, FAST_SHAPE, &stmt, &u_keys, &cts, &p7),
            Err(SuccinctError::InvalidSeatBitmap)
        );

        // Nonzero padding bit in bitmap for n = 20 (3 bytes, top 4 bits must be 0).
        assert!(unpack_bitmap(&[0xff, 0xff, 0x1f], 20).is_none());
        assert_eq!(unpack_bitmap(&[0xff, 0xff, 0x0f], 20).unwrap().len(), 20);

        // Trailing bytes / truncation on wire decode fail.
        let wire = proof.encode();
        assert!(SuccinctBlockProof::decode(&wire[..wire.len() - 1]).is_none());
        assert!(SuccinctBlockProof::decode(&[&wire[..], &[0u8]].concat()).is_none());

        // Altered Opened tape fails.
        let mut bad_open = stmt.clone();
        if let TicketVerdict::Opened { tape, .. } = &mut bad_open.verdicts[0] {
            tape[0] ^= 1;
        }
        assert_eq!(
            verify_block_with_u_keys(&s, FAST_SHAPE, &bad_open, &u_keys, &cts, &proof),
            Err(SuccinctError::OpenedReencryptFailed(0))
        );

        // Too few valid releases rejected by prover.
        assert_eq!(
            prove_block_with_shape(
                &s,
                FAST_SHAPE,
                &stmt,
                &admitted,
                Some(&trees),
                &cts,
                &full_releases[..t - 1],
            ),
            Err(SuccinctError::TooFewValidReleases)
        );

        // Non-canonical field element >= q inside w_raw is rejected at unpack time.
        {
            let mut bad_canon = proof.clone();
            let mut vals = unpack_u32(&bad_canon.w_raw, FAST_SHAPE.ell * EXT, &s.field).unwrap();
            vals[0] = s.field.q;
            bad_canon.w_raw = pack_u32(vals, s.field.bits);
            assert_eq!(
                verify_block_with_u_keys(&s, FAST_SHAPE, &stmt, &u_keys, &cts, &bad_canon),
                Err(SuccinctError::MalformedProofEncoding)
            );
        }

        // Altered block_id fails.
        let mut bad_id = stmt.clone();
        bad_id.block_id[0] ^= 1;
        assert!(verify_block_with_u_keys(&s, FAST_SHAPE, &bad_id, &u_keys, &cts, &proof).is_err());
    }

    #[test]
    fn full_strength_128bit_scaling_and_byte_sizes_n16_to_n2048() {
        let id = [0xa7; 32];
        let mut prev_sizes = Vec::new();
        for &(n, t) in &[(16usize, 16usize), (128, 86), (512, 342), (2048, 1366)] {
            let t0 = std::time::Instant::now();
            let s = Setup::new([0x55; 32], n).unwrap();
            let shape = SuccinctShape::standard_for(&s, t).unwrap();
            assert!(shape.query_bits() >= 128.0 && shape.challenge_bits(s.field.q) >= 128.0);

            // Fast deterministic fixture for large N without spending minutes on 2048 registration proofs.
            let mut u_keys = Vec::with_capacity(n);
            let mut full_releases = Vec::with_capacity(n);
            let mut roots = Vec::with_capacity(n);
            for i in 0..n {
                let samples = s.samples(&ONE_EPOCH, i, [i as u8; 32]);
                let (_pairs, mut sks, _) = s.build(i, samples);
                let fr = sks.remove(0).release_with_error(&id);
                let z = vectors(wire_unpack(&fr.z_bytes, 4).map(|v| v - 4), s.k);
                let ze = vectors(wire_unpack(&fr.z_err_bytes, 4).map(|v| v - 4), s.k);
                let u = s.product_plus(&z, &ze, true);
                roots.push(read(&mut xof(&[
                    b"fixture-root",
                    &(i as u32).to_le_bytes(),
                ])));
                u_keys.push(u);
                full_releases.push(fr);
            }

            // Build one honest Opened ticket + one full-length Void ticket in Mode::Ramp.
            let ctx = BlockCtx::new(&s, 42, t, Mode::Ramp, id, &u_keys);
            let tape = vec![0x3bu8; tape_len_for(t, Mode::Ramp)];
            let mut ct_open = ctx.build_header(&tape);
            let aead = chacha20poly1305::ChaCha20Poly1305::new((&tape[..32]).into());
            let aad: Hash = read(&mut xof(&[b"srpw/1/payload", &ctx.domain, &id, &ct_open]));
            let body = chacha20poly1305::aead::Aead::encrypt(
                &aead,
                &chacha20poly1305::Nonce::default(),
                chacha20poly1305::aead::Payload {
                    msg: b"scale test tx",
                    aad: &aad,
                },
            )
            .unwrap();
            ct_open.extend(body);
            assert_eq!(ctx.reopen(&ct_open, &tape).unwrap(), b"scale test tx");

            // Spoiled full-length ciphertext (flipped AEAD tag bit -> genuine full-length Void).
            let mut ct_void = ct_open.clone();
            *ct_void.last_mut().unwrap() ^= 1;

            let cts: Vec<&[u8]> = vec![&ct_open, &ct_void];
            let stmt = BlockStatement {
                epoch: ONE_EPOCH,
                batch_idx: 0,
                slot: 42,
                block_id: id,
                threshold: t,
                member_epoch_roots: roots,
                verdicts: vec![
                    TicketVerdict::Opened {
                        ct_digest: ct_digest(&ct_open),
                        mode: Mode::Ramp,
                        tape: tape.clone(),
                    },
                    TicketVerdict::Void {
                        ct_digest: ct_digest(&ct_void),
                        mode: Mode::Ramp,
                    },
                ],
            };

            let t_prove = std::time::Instant::now();
            let proof =
                prove_block_with_u_keys(&s, shape, &stmt, &u_keys, &cts, &full_releases).unwrap();
            let prove_ms = t_prove.elapsed().as_millis();

            let encoded = proof.encode();
            let decoded = SuccinctBlockProof::decode(&encoded).unwrap();
            assert_eq!(decoded, proof);

            let t_ver = std::time::Instant::now();
            verify_block_with_u_keys(&s, shape, &stmt, &u_keys, &cts, &decoded).unwrap();
            let ver_ms = t_ver.elapsed().as_millis();

            let raw_key_set = 2 + t * s.release_entry_len();
            let depth = super::super::dirfree::epoch_tree_depth(super::super::EPOCH_SLOTS).unwrap();
            let rel_wire = 2 + 2 * (s.k * D / 2) + 32 * depth;
            let col_wire = 2 + (s.k * D * s.bits / 8) + 32 * depth;
            let dirfree_witness = t * rel_wire + (n - t) * col_wire;
            let (hdr_b, void_b, w_b, cw_b, cq_b, mw_b, mq_b) = proof.byte_breakdown();
            let total_b = encoded.len();
            // What a validator without the directory needs beside the proof: a column
            // per member.
            let with_columns = n * col_wire + total_b;
            println!(
                "N={n:>4} t={t:>4} ell={:>4} N_code={:>6} Q={:>3} R={:>3} | proof={:>7} B (meta={hdr_b} void={void_b} w={w_b} colW={cw_b} colQ={cq_b} mkW={mw_b} mkQ={mq_b}) | raw_keyset={:>7} B ({:.2}x) | directory-free: row (ii) witness={:>7} B, proof + N columns={:>8} B | prove={}ms ver={}ms total={}ms",
                shape.ell,
                shape.n_code(),
                shape.q_col,
                proof.n_rows(),
                total_b,
                raw_key_set,
                raw_key_set as f64 / total_b as f64,
                dirfree_witness,
                with_columns,
                prove_ms,
                ver_ms,
                t0.elapsed().as_millis(),
            );
            assert_eq!(
                proof.n_rows(),
                shape.rows_for(&s, t, &[Mode::Ramp]),
                "rows of one full-length Ramp void"
            );
            assert!(
                shape.wire_len_estimate(&s, t, &[Mode::Ramp]) >= total_b,
                "the estimate that decides between key set and proof is an upper bound"
            );
            prev_sizes.push((n, total_b, raw_key_set, dirfree_witness, with_columns));
        }

        // With the directory, the proof is shorter than the key set at N = 2048 and not
        // below N = 512. Without it, the proof and the columns it needs are longer than
        // the row (ii) witness at every size: releases are the shorter source of u_i.
        let &(_, proof_2048, raw_2048, _, _) = prev_sizes.last().unwrap();
        assert!(
            proof_2048 < raw_2048,
            "expected succinct proof ({proof_2048} B) < raw key set ({raw_2048} B) at N = 2048"
        );
        for &(n, proof_b, raw_b, dirfree_b, with_columns) in &prev_sizes {
            assert!(with_columns > dirfree_b, "N={n}");
            assert!(n >= 2048 || proof_b > raw_b, "N={n}");
        }
    }

    #[test]
    fn full_strength_rom_compact_and_opened_only_n128_to_n2048() {
        let id = [0xb3; 32];
        for &(n, t) in &[(128usize, 86usize), (512, 342), (2048, 1366)] {
            let s = Setup::new([0x66; 32], n).unwrap();
            let shape = SuccinctShape::standard_for(&s, t).unwrap();
            let mut u_keys = Vec::with_capacity(n);
            let mut full_releases = Vec::with_capacity(n);
            let mut roots = Vec::with_capacity(n);
            for i in 0..n {
                let samples = s.samples(&ONE_EPOCH, i, [i as u8; 32]);
                let (_pairs, mut sks, _) = s.build(i, samples);
                let fr = sks.remove(0).release_with_error(&id);
                let z = vectors(wire_unpack(&fr.z_bytes, 4).map(|v| v - 4), s.k);
                let ze = vectors(wire_unpack(&fr.z_err_bytes, 4).map(|v| v - 4), s.k);
                u_keys.push(s.product_plus(&z, &ze, true));
                roots.push(read(&mut xof(&[b"rc-root", &(i as u32).to_le_bytes()])));
                full_releases.push(fr);
            }

            let ctx = BlockCtx::new(&s, 42, t, Mode::RomCompact, id, &u_keys);
            let tape = [0x4du8; 32];
            let mut ct_open = ctx.build_header(&tape);
            let key_bytes = adaptive::rom_compact_aead_key(&ctx.domain, &id, &tape);
            let aead = chacha20poly1305::ChaCha20Poly1305::new((&key_bytes).into());
            let aad: Hash = read(&mut xof(&[b"srpw/1/payload", &ctx.domain, &id, &ct_open]));
            let body = chacha20poly1305::aead::Aead::encrypt(
                &aead,
                &chacha20poly1305::Nonce::default(),
                chacha20poly1305::aead::Payload {
                    msg: b"romcompact scale tx",
                    aad: &aad,
                },
            )
            .unwrap();
            ct_open.extend(body);
            let mut ct_void = ct_open.clone();
            *ct_void.last_mut().unwrap() ^= 1;

            // 1. All-Opened (0 Void) proof of t authentic seats + Opened re-encryption.
            let stmt_open = BlockStatement {
                epoch: ONE_EPOCH,
                batch_idx: 0,
                slot: 42,
                block_id: id,
                threshold: t,
                member_epoch_roots: roots.clone(),
                verdicts: vec![TicketVerdict::Opened {
                    ct_digest: ct_digest(&ct_open),
                    mode: Mode::RomCompact,
                    tape: tape.to_vec(),
                }],
            };
            let t0 = std::time::Instant::now();
            let p_open = prove_block_with_u_keys(
                &s,
                shape,
                &stmt_open,
                &u_keys,
                &[ct_open.as_slice()],
                &full_releases,
            )
            .unwrap();
            let p_open_ms = t0.elapsed().as_millis();
            let tv0 = std::time::Instant::now();
            verify_block_with_u_keys(
                &s,
                shape,
                &stmt_open,
                &u_keys,
                &[ct_open.as_slice()],
                &p_open,
            )
            .unwrap();
            let v_open_ms = tv0.elapsed().as_millis();

            // 2. 1 Opened + 1 full-length RomCompact Void proof.
            let stmt_void = BlockStatement {
                epoch: ONE_EPOCH,
                batch_idx: 0,
                slot: 42,
                block_id: id,
                threshold: t,
                member_epoch_roots: roots,
                verdicts: vec![
                    TicketVerdict::Opened {
                        ct_digest: ct_digest(&ct_open),
                        mode: Mode::RomCompact,
                        tape: tape.to_vec(),
                    },
                    TicketVerdict::Void {
                        ct_digest: ct_digest(&ct_void),
                        mode: Mode::RomCompact,
                    },
                ],
            };
            let cts_v = [ct_open.as_slice(), ct_void.as_slice()];
            let t1 = std::time::Instant::now();
            let p_void =
                prove_block_with_u_keys(&s, shape, &stmt_void, &u_keys, &cts_v, &full_releases)
                    .unwrap();
            let p_void_ms = t1.elapsed().as_millis();
            let tv1 = std::time::Instant::now();
            verify_block_with_u_keys(&s, shape, &stmt_void, &u_keys, &cts_v, &p_void).unwrap();
            let v_void_ms = tv1.elapsed().as_millis();

            let raw_key_set = 2 + t * s.release_entry_len();
            println!(
                "ROMC N={n:>4} t={t:>4} | 0-Void: proof={:>7} B (R={:>3}, prove={}ms, ver={}ms) | 1-Void(RomCompact): proof={:>7} B (R={:>3}, void_ev={} B, prove={}ms, ver={}ms) | raw_keyset={:>7} B",
                p_open.wire_len(),
                p_open.n_rows(),
                p_open_ms,
                v_open_ms,
                p_void.wire_len(),
                p_void.n_rows(),
                p_void.byte_breakdown().1,
                p_void_ms,
                v_void_ms,
                raw_key_set,
            );
            if n == 2048 {
                assert!(p_open.wire_len() < raw_key_set);
                assert!(p_void.wire_len() < raw_key_set);
            }
        }
    }
}
