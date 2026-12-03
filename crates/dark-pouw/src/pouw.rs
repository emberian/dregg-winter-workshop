// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Core `Dark-PoUW` plane engine: strip Merkle commitment, `GL_r(GF(p))` rejection-sampled
//! low-rank noise, fused L1/register tile-digest mining (zero `(n/r)^3` HBM/RAM spill) supporting
//! both `ProductTile` (`Remark 2.1`) and `RunningSum` (`Algorithm 6.4`), and `4 n^2 r` skinny denoising.

use crate::field::Prime;
use crate::gemm::{gemm, PackedB};
use crate::keccak_x4::arx_universal_fold_digest;
use crate::par::par_map;
use crate::xof::{ds, ticket_value, Digest, Merkle};

pub use hfhss_wire::pouw::{
    nh_digest, nh_ticket, noise_block, pack_nh_tail, pack_tail, strip_leaf_hash, Dims, Header,
    NoiseKind as Kind, NH_KEY_WORDS, NH_MSG_WORDS, NH_ROUNDS, NH_TAIL_LEN, SUB_R,
    TICKET_TAIL_LEN,
};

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
pub fn single_ticket(h: &Header, t: usize, i: usize, l: usize, j: usize, su: usize, sv: usize, sub: &[u8; 256], dm: DigestMode) -> u64 {
    match dm {
        DigestMode::TurboShake256 => {
            hfhss_wire::pouw::single_ticket(h, t, i, l, j, su, sv, sub, hfhss_wire::pouw::DigestMode::TurboShake256)
        }
        DigestMode::NhUniversalTurboShake => {
            hfhss_wire::pouw::single_ticket(h, t, i, l, j, su, sv, sub, hfhss_wire::pouw::DigestMode::NhUniversalTurboShake)
        }
        DigestMode::ArxFold => {
            let mut tail = [0u8; TICKET_TAIL_LEN];
            pack_tail(t, i, l, j, su, sv, sub, &mut tail);
            let meta: &[u8; 10] = tail[..10].try_into().unwrap();
            ticket_value(&arx_universal_fold_digest(ds::TICKET, &h.fold_keys(), meta, sub))
        }
    }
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
