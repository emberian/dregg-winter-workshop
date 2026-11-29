// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Core `Dark-PoUW` plane engine: strip Merkle commitment, `GL_r(GF(p))` rejection-sampled
//! low-rank noise, fused L1/register tile-digest mining (zero `(n/r)^3` HBM/RAM spill) supporting
//! both `ProductTile` (`Remark 2.1`) and `RunningSum` (`Algorithm 6.4`), and `4 n^2 r` skinny denoising.

use crate::field::{is_invertible, Prime};
use crate::gemm::{gemm, PackedB};
use crate::keccak_x4::arx_universal_fold_digest;
use crate::par::par_map;
use crate::xof::{ds, ticket_value, Digest, Merkle, Ts, RATE};

pub const SUB_R: usize = 16; // Matches AVX2 `NR = 16`; keeps proofs < 20 KiB up to r = 512!
pub const TICKET_TAIL_LEN: usize = 10 + SUB_R * SUB_R; // 266 bytes (< 2 * 136 = 272 -> 2 Keccak perms!)

/// Toeplitz-NH iterations; each gives 64 bits with collision probability `2^-32` over 32-bit words.
pub const NH_ROUNDS: usize = 4;
/// 32-bit message words per sub-tile.
pub const NH_MSG_WORDS: usize = SUB_R * SUB_R / 4;
/// Toeplitz key: iteration `r` uses words `4r .. 4r + NH_MSG_WORDS`.
pub const NH_KEY_WORDS: usize = NH_MSG_WORDS + 4 * (NH_ROUNDS - 1);
/// `t, i, l, j, su, sv` followed by the NH digest.
pub const NH_TAIL_LEN: usize = 10 + 8 * NH_ROUNDS;

/// `NH_r(m) = sum_i ((m_{2i} + k_{4r+2i}) mod 2^32) * ((m_{2i+1} + k_{4r+2i+1}) mod 2^32) mod 2^64`, with `m` the
/// sub-tile read as little-endian 32-bit words.
#[inline]
pub fn nh_digest(key: &[u32; NH_KEY_WORDS], sub: &[u8; 256]) -> [u64; NH_ROUNDS] {
    let mut m = [0u32; NH_MSG_WORDS];
    for (w, c) in m.iter_mut().zip(sub.chunks_exact(4)) {
        *w = u32::from_le_bytes(c.try_into().unwrap());
    }
    std::array::from_fn(|r| {
        let k = &key[4 * r..4 * r + NH_MSG_WORDS];
        let mut acc = 0u64;
        for i in 0..NH_MSG_WORDS / 2 {
            let x = m[2 * i].wrapping_add(k[2 * i]) as u64;
            let y = m[2 * i + 1].wrapping_add(k[2 * i + 1]) as u64;
            acc = acc.wrapping_add(x * y);
        }
        acc
    })
}

/// `NH` ticket tail: `t, i, l, j, su, sv` then the digest words little-endian.
#[inline]
pub fn pack_nh_tail(meta: &[u8; 10], nh: &[u64; NH_ROUNDS]) -> [u8; NH_TAIL_LEN] {
    let mut out = [0u8; NH_TAIL_LEN];
    out[..10].copy_from_slice(meta);
    for (c, w) in out[10..].chunks_exact_mut(8).zip(nh) {
        c.copy_from_slice(&w.to_le_bytes());
    }
    out
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TranscriptMode {
    /// `Remark 2.1`: hashes reduced tile product `M_{i,l,j} = A'_{i,l} B'_{l,j} mod p_t`.
    ProductTile = 0,
    /// `Algorithm 6.4`: hashes running partial sum `C'^{(l)}_{i,j} = (C'^{(l-1)}_{i,j} + M_{i,l,j}) mod p_t`.
    RunningSum = 1,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DigestMode {
    /// Canonical consensus ticket digest (unconditional ROM): full `TurboSHAKE256` over every tile byte.
    TurboShake256 = 0,
    /// Hardware-neutral register-only ARX heuristic benchmark control (`0` LUTs, `0` GPU bank conflicts).
    ArxFold = 1,
    /// Labelled fast mode, not the consensus default: the 256 reduced sub-tile bytes are compressed by a
    /// Toeplitz-NH universal hash (`NH_ROUNDS x 64` bits, collision probability `<= 2^-128` for two distinct
    /// sub-tiles under the per-header key) and the digest, the header and the tile index go through one
    /// `TurboSHAKE256` call (one `Keccak-p[1600,12]` from the header midstate instead of two).
    /// The key is unstructured and derived once per header `(sigma, eta, root)` ([`Header::nh_key`]).
    NhUniversalTurboShake = 2,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Dims {
    pub m: usize,
    pub k: usize,
    pub n: usize,
    pub r: usize,
}

/// Row tiling: `M` is a multiple of `SUB_R`, not necessarily of `r`. The last row tile holds
/// `M - (row_tiles - 1) r` rows; only its first `rows / SUB_R` sub-tile rows are mined, hashed and committed, and its
/// `E_L` block is the row-major prefix of the full `r x r` block. For `M % r == 0` every formula is the full-tile one, so
/// such jobs keep their roots, tickets and proofs byte for byte.
impl Dims {
    pub fn check(&self) {
        let r = self.r;
        assert!(r >= SUB_R && r % SUB_R == 0 && self.m > 0 && self.m % SUB_R == 0 && self.k % r == 0 && self.n % r == 0);
    }
    pub fn row_tiles(&self) -> usize {
        self.m.div_ceil(self.r)
    }
    pub fn rows_in_tile(&self, i: usize) -> usize {
        (self.m - i * self.r).min(self.r)
    }
    pub fn strips_in_tile(&self, i: usize) -> usize {
        self.rows_in_tile(i) / SUB_R
    }
    /// Index of A strip `(bi, bl, su)` within a plane's strips, in `(bi, bl, su)` order.
    pub fn a_strip_index(&self, bi: usize, bl: usize, su: usize) -> usize {
        bi * (self.r / SUB_R) * (self.k / self.r) + bl * self.strips_in_tile(bi) + su
    }
    pub fn strips_a_per_plane(&self) -> usize {
        (self.m / SUB_R) * (self.k / self.r)
    }
    pub fn strips_b_per_plane(&self) -> usize {
        (self.k / self.r) * (self.n / SUB_R)
    }
    pub fn transcript_subtiles(&self) -> usize {
        (self.m / SUB_R) * (self.k / self.r) * (self.n / SUB_R)
    }
}

pub fn extract_a_strip(plane: &[u8], cols: usize, bi: usize, bl: usize, su: usize, r: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(SUB_R * r);
    let r0 = bi * r + su * SUB_R;
    for row in 0..SUB_R {
        let off = (r0 + row) * cols + bl * r;
        out.extend_from_slice(&plane[off..off + r]);
    }
    out
}

pub fn extract_b_strip(plane: &[u8], cols: usize, bl: usize, bj: usize, sv: usize, r: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(r * SUB_R);
    let c0 = bj * r + sv * SUB_R;
    for row in 0..r {
        let off = (bl * r + row) * cols + c0;
        out.extend_from_slice(&plane[off..off + SUB_R]);
    }
    out
}

pub fn strip_leaf_hash(which: u8, t: usize, b0: usize, b1: usize, sub: usize, data: &[u8]) -> Digest {
    let mut h = Ts::new(ds::LEAF);
    h.absorb(&[which, t as u8, sub as u8]).absorb_u32(b0 as u32).absorb_u32(b1 as u32).absorb(data);
    h.digest()
}

pub struct Job {
    pub dims: Dims,
    pub primes: Vec<Prime>,
    pub a: Vec<Vec<u8>>,
    pub b: Vec<Vec<u8>>,
    pub tree: Merkle,
}

impl Job {
    pub fn leaf_idx_a(&self, t: usize, bi: usize, bl: usize, su: usize) -> usize {
        let d = &self.dims;
        t * d.strips_a_per_plane() + d.a_strip_index(bi, bl, su)
    }
    pub fn leaf_idx_b(&self, t: usize, bl: usize, bj: usize, sv: usize) -> usize {
        let d = &self.dims;
        let subs = d.r / SUB_R;
        self.a.len() * d.strips_a_per_plane() + t * d.strips_b_per_plane() + (bl * (d.n / d.r) + bj) * subs + sv
    }

    pub fn commit(dims: Dims, primes: Vec<Prime>, a: Vec<Vec<u8>>, b: Vec<Vec<u8>>) -> Self {
        dims.check();
        let subs = dims.r / SUB_R;
        let kt = dims.k / dims.r;
        let nt = dims.n / dims.r;
        let mut leaves = Vec::with_capacity(primes.len() * (dims.strips_a_per_plane() + dims.strips_b_per_plane()));
        for (t, pa) in a.iter().enumerate() {
            leaves.extend(par_map(dims.strips_a_per_plane(), |idx| {
                let (bi, rest) = (idx / (subs * kt), idx % (subs * kt));
                let s_i = dims.strips_in_tile(bi);
                let (bl, su) = (rest / s_i, rest % s_i);
                strip_leaf_hash(b'A', t, bi, bl, su, &extract_a_strip(pa, dims.k, bi, bl, su, dims.r))
            }));
        }
        for (t, pb) in b.iter().enumerate() {
            leaves.extend(par_map(dims.strips_b_per_plane(), |idx| {
                let (tile_idx, sv) = (idx / subs, idx % subs);
                let (bl, bj) = (tile_idx / nt, tile_idx % nt);
                strip_leaf_hash(b'B', t, bl, bj, sv, &extract_b_strip(pb, dims.n, bl, bj, sv, dims.r))
            }));
        }
        Self { dims, primes, a, b, tree: Merkle::build(leaves) }
    }
    pub fn root(&self) -> Digest {
        self.tree.root()
    }
}

/// Challenge header: `sigma` (on a chain, `chain::BlockTemplate::sigma`, a hash of the parent block's hash, the height,
/// the target, the coinbase and the transaction root), the nonce `eta`, and the job root `root_AB`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
    pub sigma: Digest,
    pub eta: u64,
    pub root: Digest,
}

impl Header {
    #[inline]
    pub fn rate_prefix(&self) -> [u8; RATE] {
        let mut b = [0u8; RATE];
        b[..32].copy_from_slice(&self.sigma);
        b[32..40].copy_from_slice(&self.eta.to_le_bytes());
        b[40..72].copy_from_slice(&self.root);
        b
    }

    #[inline]
    pub fn fold_keys(&self) -> [u64; 4] {
        let mut h = Ts::new(ds::TICKET);
        h.absorb(b"sbox_fold_keys").absorb(&self.sigma).absorb_u64(self.eta).absorb(&self.root);
        let d = h.digest();
        std::array::from_fn(|k| u64::from_le_bytes(d[8 * k..8 * (k + 1)].try_into().unwrap()))
    }

    /// Unstructured per-header Toeplitz-NH key for [`DigestMode::NhUniversalTurboShake`].
    pub fn nh_key(&self) -> [u32; NH_KEY_WORDS] {
        let mut h = Ts::new(ds::TICKET_NH);
        h.absorb(b"dpw/nh-key/v1").absorb(&self.sigma).absorb_u64(self.eta).absorb(&self.root);
        let mut st = h.reader();
        std::array::from_fn(|_| u32::from_le_bytes(std::array::from_fn(|_| st.next_byte())))
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Kind {
    EL = 0,
    ER = 1,
    FL = 2,
    FR = 3,
}

/// Seekable noise block; rejection-samples `ER` and `FL` in `GL_r(GF(p))` for exact tile bijection.
pub fn noise_block(h: &Header, t: usize, kind: Kind, idx: usize, f: &Prime, r: usize) -> Vec<u32> {
    let need_unit = matches!(kind, Kind::ER | Kind::FL);
    for attempt in 0u32.. {
        let mut x = Ts::new(ds::NOISE);
        x.absorb(&h.sigma).absorb_u64(h.eta).absorb(&h.root);
        x.absorb(&[t as u8, kind as u8]).absorb_u32(idx as u32).absorb_u32(attempt);
        let mut st = x.reader();
        let blk: Vec<u32> = (0..r * r).map(|_| st.next_mod(f.p)).collect();
        if !need_unit || is_invertible(&blk, r, f) {
            return blk;
        }
    }
    unreachable!()
}

pub struct Noise {
    pub el: Vec<u32>,
    pub er: Vec<u32>,
    pub fl: Vec<u32>,
    pub fr: Vec<u32>,
}

pub fn sample_noise(h: &Header, t: usize, d: &Dims, f: &Prime) -> Noise {
    let r = d.r;
    // `rows` may end in a short block (E_L of a short last row tile): keep the row-major prefix of its full block.
    let vstack = |rows: usize, kind: Kind| {
        let mut v = par_map(rows.div_ceil(r), |i| noise_block(h, t, kind, i, f, r)).concat();
        v.truncate(rows * r);
        v
    };
    let hcat = |cols: usize, kind: Kind| {
        let blks = par_map(cols / r, |i| noise_block(h, t, kind, i, f, r));
        let mut out = vec![0u32; r * cols];
        for (bi, b) in blks.iter().enumerate() {
            for row in 0..r {
                out[row * cols + bi * r..row * cols + bi * r + r].copy_from_slice(&b[row * r..(row + 1) * r]);
            }
        }
        out
    };
    Noise { el: vstack(d.m, Kind::EL), er: hcat(d.k, Kind::ER), fl: vstack(d.k, Kind::FL), fr: hcat(d.n, Kind::FR) }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MineStats {
    pub subtiles: u64,
    pub best: u64,
    pub best_at: (u16, u16, u16, u8, u8), // (i, l, j, su, sv)
    pub winners: u64,
}

impl MineStats {
    pub fn merge(self, o: Self) -> Self {
        Self {
            subtiles: self.subtiles + o.subtiles,
            winners: self.winners + o.winners,
            best: self.best.min(o.best),
            best_at: if self.best <= o.best { self.best_at } else { o.best_at },
        }
    }
}

#[inline]
pub fn pack_tail(t: usize, i: usize, l: usize, j: usize, su: usize, sv: usize, sub: &[u8; 256], out: &mut [u8; TICKET_TAIL_LEN]) {
    out[0..2].copy_from_slice(&(t as u16).to_le_bytes());
    out[2..4].copy_from_slice(&(i as u16).to_le_bytes());
    out[4..6].copy_from_slice(&(l as u16).to_le_bytes());
    out[6..8].copy_from_slice(&(j as u16).to_le_bytes());
    out[8] = su as u8;
    out[9] = sv as u8;
    out[10..].copy_from_slice(sub);
}

#[inline]
pub fn single_ticket(h: &Header, t: usize, i: usize, l: usize, j: usize, su: usize, sv: usize, sub: &[u8; 256], dm: DigestMode) -> u64 {
    let pre = h.rate_prefix();
    let mut tail = [0u8; TICKET_TAIL_LEN];
    pack_tail(t, i, l, j, su, sv, sub, &mut tail);
    match dm {
        DigestMode::TurboShake256 => {
            let mut x = Ts::new(ds::TICKET);
            x.absorb(&pre).absorb(&tail);
            ticket_value(&x.digest())
        }
        DigestMode::ArxFold => {
            let meta: &[u8; 10] = tail[..10].try_into().unwrap();
            ticket_value(&arx_universal_fold_digest(ds::TICKET, &h.fold_keys(), meta, sub))
        }
        DigestMode::NhUniversalTurboShake => {
            let meta: &[u8; 10] = tail[..10].try_into().unwrap();
            nh_ticket(&pre, meta, &nh_digest(&h.nh_key(), sub))
        }
    }
}

/// `TurboSHAKE256(TICKET_NH; header prefix || t, i, l, j, su, sv || NH digest)`.
#[inline]
pub fn nh_ticket(pre: &[u8; RATE], meta: &[u8; 10], nh: &[u64; NH_ROUNDS]) -> u64 {
    let mut x = Ts::new(ds::TICKET_NH);
    x.absorb(pre).absorb(&pack_nh_tail(meta, nh));
    ticket_value(&x.digest())
}

pub fn to_i16<T: Copy + Into<u32> + Sync>(x: &[T]) -> Vec<i16> {
    x.iter().map(|&v| v.into() as i16).collect()
}

pub fn matmul_mod<T: Copy + Into<u32> + Sync, U: Copy + Into<u32> + Sync>(
    x: &[T], rows: usize, y: &[U], inner: usize, cols: usize, f: &Prime,
) -> Vec<u32> {
    gemm(&to_i16(x), rows, &PackedB::pack(y, inner, cols)).into_iter().map(|v| f.red(v)).collect()
}

pub fn bare_plane(job: &Job, t: usize) -> Vec<u32> {
    matmul_mod(&job.a[t], job.dims.m, &job.b[t], job.dims.k, job.dims.n, &job.primes[t])
}
