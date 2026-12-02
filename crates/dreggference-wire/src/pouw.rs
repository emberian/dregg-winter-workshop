// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Pure `#![no_std]` verifier for `hfhss` `dark-pouw` `WinningTileProof`, `Ptq1WeightOpening`,
//! `WeightOpening`, and structural admissibility checks (`block_admissible`: full-block rank,
//! 12 off-diagonal `(r/4)x(r/4)` sub-block ranks, and `16x16` Kronecker unfolding rank),
//! bit-exact with `hfhss/crates/dark-pouw/src/{pouw.rs, proof_freivalds.rs, weight_binding.rs}`.

use alloc::vec;
use alloc::vec::Vec;

use crate::keccak::{TurboShake256, RATE};

pub type Digest = [u8; 32];

pub const SUB_R: usize = 16;
pub const TILE: usize = 128;
pub const PTQ1_BLOCK_BYTES: usize = 28;
pub const TICKET_TAIL_LEN: usize = 10 + SUB_R * SUB_R;
pub const NH_ROUNDS: usize = 4;
pub const NH_MSG_WORDS: usize = SUB_R * SUB_R / 4;
pub const NH_KEY_WORDS: usize = NH_MSG_WORDS + 4 * (NH_ROUNDS - 1);
pub const NH_TAIL_LEN: usize = 10 + 8 * NH_ROUNDS;

pub const RANK_SLACK: usize = 1;
pub const KRON_UNFOLD_MIN_RANK: usize = 12;

/// Domain-separation bytes matching `hfhss/crates/dark-pouw/src/xof.rs::ds`.
pub mod ds {
    pub const LEAF: u8 = 0x10;
    pub const NODE: u8 = 0x11;
    pub const NOISE: u8 = 0x12;
    pub const TICKET: u8 = 0x13;
    pub const TICKET_NH: u8 = 0x18;
}

/// The 18 largest primes `< 256` matching `hfhss/crates/dark-pouw/src/field.rs`.
pub const PRIMES18: [u32; 18] = [
    251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Prime {
    pub p: u32,
    mu: u64,
}

impl Prime {
    pub const fn new(p: u32) -> Self {
        Self {
            p,
            mu: (1u64 << 32) / (p as u64),
        }
    }

    #[inline(always)]
    pub fn red(&self, x: u32) -> u32 {
        let q = (((x as u64) * self.mu) >> 32) as u32;
        let r = x.wrapping_sub(q.wrapping_mul(self.p));
        if r >= self.p {
            r - self.p
        } else {
            r
        }
    }

    #[inline(always)]
    pub fn sub(&self, a: u32, b: u32) -> u32 {
        if a >= b {
            a - b
        } else {
            a + self.p - b
        }
    }

    #[inline(always)]
    pub fn mul(&self, a: u32, b: u32) -> u32 {
        self.red(a * b)
    }

    pub fn pow(&self, mut b: u32, mut e: u32) -> u32 {
        let mut acc = 1u32;
        b = self.red(b);
        while e > 0 {
            if e & 1 == 1 {
                acc = self.mul(acc, b);
            }
            b = self.mul(b, b);
            e >>= 1;
        }
        acc
    }

    #[inline]
    pub fn inv(&self, a: u32) -> u32 {
        let rem = self.red(a);
        assert!(rem != 0, "zero is not invertible in GF(p)");
        self.pow(rem, self.p - 2)
    }

    #[inline(always)]
    pub fn from_i64(&self, x: i64) -> u32 {
        x.rem_euclid(self.p as i64) as u32
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum DigestMode {
    TurboShake256 = 0,
    NhUniversalTurboShake = 2,
}

impl DigestMode {
    pub fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::TurboShake256),
            2 => Some(Self::NhUniversalTurboShake),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum NoiseKind {
    EL = 0,
    ER = 1,
    FL = 2,
    FR = 3,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Dims {
    pub m: usize,
    pub k: usize,
    pub n: usize,
    pub r: usize,
}

impl Dims {
    pub fn row_tiles(&self) -> usize {
        self.m.div_ceil(self.r)
    }
    pub fn rows_in_tile(&self, i: usize) -> usize {
        (self.m - i * self.r).min(self.r)
    }
    pub fn strips_in_tile(&self, i: usize) -> usize {
        self.rows_in_tile(i) / SUB_R
    }
    pub fn a_strip_index(&self, bi: usize, bl: usize, su: usize) -> usize {
        bi * (self.r / SUB_R) * (self.k / self.r) + bl * self.strips_in_tile(bi) + su
    }
    pub fn strips_a_per_plane(&self) -> usize {
        (self.m / SUB_R) * (self.k / self.r)
    }
    pub fn strips_b_per_plane(&self) -> usize {
        (self.k / self.r) * (self.n / SUB_R)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
    pub sigma: Digest,
    pub eta: u64,
    pub root: Digest,
}

impl Header {
    pub fn rate_prefix(&self) -> [u8; RATE] {
        let mut b = [0u8; RATE];
        b[..32].copy_from_slice(&self.sigma);
        b[32..40].copy_from_slice(&self.eta.to_le_bytes());
        b[40..72].copy_from_slice(&self.root);
        b
    }

    pub fn nh_key(&self) -> [u32; NH_KEY_WORDS] {
        let mut h = TurboShake256::new(ds::TICKET_NH);
        h.absorb(b"dpw/nh-key/v1")
            .absorb(&self.sigma)
            .absorb_u64(self.eta)
            .absorb(&self.root);
        let mut st = h.reader();
        core::array::from_fn(|_| u32::from_le_bytes(core::array::from_fn(|_| st.next_byte())))
    }
}

#[inline]
pub fn ticket_value(d: &Digest) -> u64 {
    u64::from_le_bytes(d[..8].try_into().unwrap())
}

pub fn node_hash(l: &Digest, r: &Digest) -> Digest {
    let mut h = TurboShake256::new(ds::NODE);
    h.absorb(l).absorb(r);
    h.digest32()
}

pub fn merkle_verify(root: &Digest, leaf: Digest, mut idx: usize, path: &[Digest]) -> bool {
    let mut acc = leaf;
    for sib in path {
        acc = if idx & 1 == 0 {
            node_hash(&acc, sib)
        } else {
            node_hash(sib, &acc)
        };
        idx >>= 1;
    }
    idx == 0 && &acc == root
}

pub fn strip_leaf_hash(which: u8, t: usize, b0: usize, b1: usize, sub: usize, data: &[u8]) -> Digest {
    let mut h = TurboShake256::new(ds::LEAF);
    h.absorb(&[which, t as u8, sub as u8])
        .absorb_u32(b0 as u32)
        .absorb_u32(b1 as u32)
        .absorb(data);
    h.digest32()
}

/// Canonical `PTQ1_0` trit decoder (`{-1, 0, +1}`) matching `vulkan_miner.rs::ptq1_0_trit`.
#[inline]
pub fn ptq1_0_trit(blk: &[u8], e: usize) -> i8 {
    let (b, n) = if e < 80 {
        (blk[e & 15], e >> 4)
    } else if e < 120 {
        (blk[16 + ((e - 80) & 7)], (e - 80) >> 3)
    } else {
        (blk[24 + ((e - 120) & 1)], (e - 120) >> 1)
    };
    const PW: [u32; 5] = [1, 3, 9, 27, 81];
    let q = (b as u32 * PW[n]) & 255;
    ((q * 3) >> 8) as i8 - 1
}

/// Canonical leaf hash for `PTQ1_0` `128 x 128` block `(bl, bj)`.
pub fn ptq1_block_leaf_hash(bl: usize, bj: usize, blocks: &[u8], q: &[i8]) -> Digest {
    assert_eq!(blocks.len(), TILE * PTQ1_BLOCK_BYTES);
    assert_eq!(q.len(), TILE);
    let mut h = TurboShake256::new(ds::LEAF);
    h.absorb(b"P")
        .absorb_u32(bl as u32)
        .absorb_u32(bj as u32)
        .absorb(blocks);
    let mut qb = [0u8; TILE];
    for c in 0..TILE {
        qb[c] = q[c] as u8;
    }
    h.absorb(&qb);
    h.digest32()
}

pub fn decode_ptq1_block_mod_p(blocks: &[u8], q: &[i8], f: &Prime) -> Vec<u8> {
    assert_eq!(blocks.len(), TILE * PTQ1_BLOCK_BYTES);
    assert_eq!(q.len(), TILE);
    let mut out = vec![0u8; TILE * TILE];
    for col in 0..TILE {
        let blk = &blocks[col * PTQ1_BLOCK_BYTES..(col + 1) * PTQ1_BLOCK_BYTES];
        let positive = f.from_i64(q[col] as i64) as u8;
        let negative = f.sub(0, positive as u32) as u8;
        let values = [negative, 0, positive];
        for row in 0..TILE {
            out[row * TILE + col] = values[(ptq1_0_trit(blk, row) + 1) as usize];
        }
    }
    out
}

#[inline]
pub fn nh_digest(key: &[u32; NH_KEY_WORDS], sub: &[u8; 256]) -> [u64; NH_ROUNDS] {
    let mut m = [0u32; NH_MSG_WORDS];
    for (w, c) in m.iter_mut().zip(sub.chunks_exact(4)) {
        *w = u32::from_le_bytes(c.try_into().unwrap());
    }
    core::array::from_fn(|r| {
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

#[allow(clippy::too_many_arguments)]
pub fn single_ticket(
    h: &Header,
    t: usize,
    i: usize,
    l: usize,
    j: usize,
    su: usize,
    sv: usize,
    sub: &[u8; 256],
    dm: DigestMode,
) -> u64 {
    let pre = h.rate_prefix();
    let mut meta = [0u8; 10];
    meta[0..2].copy_from_slice(&(t as u16).to_le_bytes());
    meta[2..4].copy_from_slice(&(i as u16).to_le_bytes());
    meta[4..6].copy_from_slice(&(l as u16).to_le_bytes());
    meta[6..8].copy_from_slice(&(j as u16).to_le_bytes());
    meta[8] = su as u8;
    meta[9] = sv as u8;
    match dm {
        DigestMode::TurboShake256 => {
            let mut x = TurboShake256::new(ds::TICKET);
            x.absorb(&pre).absorb(&meta).absorb(sub);
            ticket_value(&x.digest32())
        }
        DigestMode::NhUniversalTurboShake => {
            let nh = nh_digest(&h.nh_key(), sub);
            let mut nh_bytes = [0u8; 8 * NH_ROUNDS];
            for (c, w) in nh_bytes.chunks_exact_mut(8).zip(&nh) {
                c.copy_from_slice(&w.to_le_bytes());
            }
            let mut x = TurboShake256::new(ds::TICKET_NH);
            x.absorb(&pre).absorb(&meta).absorb(&nh_bytes);
            ticket_value(&x.digest32())
        }
    }
}

pub fn is_invertible(m: &[u32], r: usize, f: &Prime) -> bool {
    let mut a = m.to_vec();
    let p = f.p;
    for col in 0..r {
        let Some(piv) = (col..r).find(|&row| f.red(a[row * r + col]) != 0) else {
            return false;
        };
        if piv != col {
            for k in col..r {
                a.swap(piv * r + k, col * r + k);
            }
        }
        let piv_val = f.red(a[col * r + col]);
        a[col * r + col] = piv_val;
        for k in (col + 1)..r {
            a[col * r + k] = f.red(a[col * r + k]);
        }
        let inv = f.inv(piv_val);
        let p_minus_inv = p - inv;
        let (head, tail) = a.split_at_mut((col + 1) * r);
        let piv_tail = &head[col * r + col + 1..(col + 1) * r];
        for row_slice in tail.chunks_exact_mut(r) {
            let entry = f.red(row_slice[col]);
            if entry == 0 {
                continue;
            }
            let nf = f.mul(entry, p_minus_inv);
            for (dst, &src) in row_slice[col + 1..].iter_mut().zip(piv_tail) {
                *dst += nf * src;
            }
        }
    }
    true
}

pub fn noise_block(h: &Header, t: usize, kind: NoiseKind, idx: usize, f: &Prime, r: usize) -> Vec<u32> {
    let need_unit = matches!(kind, NoiseKind::ER | NoiseKind::FL);
    for attempt in 0u32.. {
        let mut x = TurboShake256::new(ds::NOISE);
        x.absorb(&h.sigma)
            .absorb_u64(h.eta)
            .absorb(&h.root)
            .absorb(&[t as u8, kind as u8])
            .absorb_u32(idx as u32)
            .absorb_u32(attempt);
        let mut st = x.reader();
        let blk: Vec<u32> = (0..r * r).map(|_| st.next_mod(f.p)).collect();
        if !need_unit || is_invertible(&blk, r, f) {
            return blk;
        }
    }
    unreachable!()
}

fn noise_el_subrows(h: &Header, t: usize, i: usize, su: usize, r: usize, f: &Prime) -> Vec<u32> {
    let mut x = TurboShake256::new(ds::NOISE);
    x.absorb(&h.sigma)
        .absorb_u64(h.eta)
        .absorb(&h.root)
        .absorb(&[t as u8, NoiseKind::EL as u8])
        .absorb_u32(i as u32)
        .absorb_u32(0);
    let mut st = x.reader();
    for _ in 0..(su * SUB_R * r) {
        let _ = st.next_mod(f.p);
    }
    (0..SUB_R * r).map(|_| st.next_mod(f.p)).collect()
}

fn noise_fr_subcols(h: &Header, t: usize, j: usize, sv: usize, r: usize, f: &Prime) -> Vec<u32> {
    let mut x = TurboShake256::new(ds::NOISE);
    x.absorb(&h.sigma)
        .absorb_u64(h.eta)
        .absorb(&h.root)
        .absorb(&[t as u8, NoiseKind::FR as u8])
        .absorb_u32(j as u32)
        .absorb_u32(0);
    let mut st = x.reader();
    let mut out = vec![0u32; r * SUB_R];
    let c0 = sv * SUB_R;
    for row in 0..r {
        for _ in 0..c0 {
            let _ = st.next_mod(f.p);
        }
        for v in 0..SUB_R {
            out[row * SUB_R + v] = st.next_mod(f.p);
        }
        for _ in (c0 + SUB_R)..r {
            let _ = st.next_mod(f.p);
        }
    }
    out
}

pub fn tile_arith_fits(p: u32, r: usize) -> bool {
    if !(2..=256).contains(&p) {
        return false;
    }
    // Both noise products reduce their dot products before the final product.
    // The largest unreduced entry is (p-1) + r*(p-1)^2.
    let pm = u128::from(p - 1);
    (r as u128) * pm * pm + pm <= u128::from(u32::MAX)
}

#[allow(clippy::too_many_arguments)]
fn noised_subtile_mod_p(
    h: &Header,
    t: usize,
    i: usize,
    l: usize,
    j: usize,
    su: usize,
    sv: usize,
    r: usize,
    f: &Prime,
    a_strip: &[u8],
    b_strip: &[u8],
) -> [u8; 256]{
    let el_sub = noise_el_subrows(h, t, i, su, r, f);
    let er_blk = noise_block(h, t, NoiseKind::ER, l, f, r);
    let fl_blk = noise_block(h, t, NoiseKind::FL, l, f, r);
    let fr_sub = noise_fr_subcols(h, t, j, sv, r, f);

    let mut er_t = vec![0u32; r * r];
    for row in 0..r {
        for col in 0..r {
            er_t[col * r + row] = er_blk[row * r + col];
        }
    }
    let mut tilde_a = vec![0u32; SUB_R * r];
    for u in 0..SUB_R {
        let el_row = &el_sub[u * r..(u + 1) * r];
        let a_row = &a_strip[u * r..(u + 1) * r];
        let out_row = &mut tilde_a[u * r..(u + 1) * r];
        for k in 0..r {
            let er_col = &er_t[k * r..(k + 1) * r];
            let mut acc = a_row[k] as u32;
            for (&e, &c) in el_row.iter().zip(er_col) {
                acc = acc.wrapping_add(e.wrapping_mul(c));
            }
            out_row[k] = f.red(acc);
        }
    }
    let mut fr_t = vec![0u32; SUB_R * r];
    for row in 0..r {
        for v in 0..SUB_R {
            fr_t[v * r + row] = fr_sub[row * SUB_R + v];
        }
    }
    let mut tilde_b_t = vec![0u32; SUB_R * r];
    for k in 0..r {
        let fl_row = &fl_blk[k * r..(k + 1) * r];
        let b_row = &b_strip[k * SUB_R..(k + 1) * SUB_R];
        for v in 0..SUB_R {
            let fr_col = &fr_t[v * r..(v + 1) * r];
            let mut acc = b_row[v] as u32;
            for (&fl, &fr) in fl_row.iter().zip(fr_col) {
                acc = acc.wrapping_add(fl.wrapping_mul(fr));
            }
            tilde_b_t[v * r + k] = f.red(acc);
        }
    }
    let mut out = [0u8; 256];
    for u in 0..SUB_R {
        let ta_row = &tilde_a[u * r..(u + 1) * r];
        let out_row = &mut out[u * SUB_R..(u + 1) * SUB_R];
        for v in 0..SUB_R {
            let tb_col = &tilde_b_t[v * r..(v + 1) * r];
            let mut s = 0u32;
            for (&a, &b) in ta_row.iter().zip(tb_col) {
                s = s.wrapping_add(a.wrapping_mul(b));
            }
            out_row[v] = f.red(s) as u8;
        }
    }
    out
}

#[inline]
pub fn off_diag_min_rank(r: usize) -> usize {
    (3 * (r / 4)) / 4
}

/// Rank of an `r x r` row-major byte matrix modulo `p` over `GF(p)` using lazy `u32` elimination
/// (`r <= 128`, `p < 256` => `r * (p-1)^2 < 2^23 << u32::MAX`, zero per-entry Barrett calls).
#[inline(never)]
pub fn rank_mod_p(m: &[u8], r: usize, f: &Prime) -> usize {
    rank_until(m, r, f, r)
}

fn rank_until(m: &[u8], r: usize, f: &Prime, required: usize) -> usize {
    // Entries are reduced when their column or pivot row is visited.
    let mut a: Vec<u32> = m.iter().map(|&v| v as u32).collect();
    let p = f.p;
    let mut rank = 0;
    for col in 0..r {
        let Some(piv) = (rank..r).find(|&row| f.red(a[row * r + col]) != 0) else {
            continue;
        };
        if piv != rank {
            for k in col..r {
                a.swap(piv * r + k, rank * r + k);
            }
        }
        let piv_val = f.red(a[rank * r + col]);
        a[rank * r + col] = piv_val;
        for k in (col + 1)..r {
            a[rank * r + k] = f.red(a[rank * r + k]);
        }
        let inv = f.inv(piv_val);
        let p_minus_inv = p - inv;
        let (head, tail) = a.split_at_mut((rank + 1) * r);
        let piv_tail = &head[rank * r + col + 1..(rank + 1) * r];
        for row_slice in tail.chunks_exact_mut(r) {
            let entry = f.red(row_slice[col]);
            if entry == 0 {
                continue;
            }
            let nf = f.mul(entry, p_minus_inv);
            for (dst, &src) in row_slice[col + 1..].iter_mut().zip(piv_tail) {
                *dst += nf * src;
            }
        }
        rank += 1;
        if rank == required {
            break;
        }
    }
    rank
}

#[inline(never)]
pub fn kronecker_unfold_rank(block: &[u8], r: usize, f: &Prime) -> usize {
    kronecker_ranks(block, r, f).0
}

/// Project all inner coordinates with the same independent challenge vector
/// shared by the 16 sub-blocks. Accumulation is exact before reduction.
fn kronecker_ranks(block: &[u8], r: usize, f: &Prime) -> (usize, usize) {
    let sub = r / 4;
    let mut h = TurboShake256::new(ds::LEAF);
    h.absorb(b"dark-pouw/kron-projection/v1")
        .absorb_u32(r as u32)
        .absorb_u32(f.p)
        .absorb(block);
    let mut rng = h.reader();
    let mut halves = vec![[0u32; 256]; 2];
    for c in 0..sub {
        for d in 0..sub {
            let j = c * sub + d;
            let row: [u32; 16] = core::array::from_fn(|_| rng.next_mod(f.p));
            for (i, out) in halves[j % 2].chunks_exact_mut(16).enumerate() {
                let w = u32::from(block[(i / 4 * sub + c) * r + (i % 4 * sub + d)]);
                if j > 1 && (j & 0x3fff) < 2 {
                    for x in out.iter_mut() {
                        *x = f.red(*x);
                    }
                }
                for (x, v) in out.iter_mut().zip(row) {
                    *x += w * v;
                }
            }
        }
    }
    let full = core::array::from_fn::<_, 256, _>(|i| {
        f.red(f.red(halves[0][i]) + f.red(halves[1][i])) as u8
    });
    let rank = rank_mod_p(&full, 16, f);
    let half = if sub * sub < 32 {
        rank
    } else {
        halves
            .iter()
            .map(|h| rank_mod_p(&h.map(|x| f.red(x) as u8), 16, f))
            .min()
            .unwrap()
    };
    (rank, half)
}

fn deficient_projection(block: &[u8], r: usize, f: &Prime) -> bool {
    let (full, supported) = kronecker_ranks(block, r, f);
    full.min(supported) < KRON_UNFOLD_MIN_RANK
}

/// Structural admissibility predicate matching `hfhss/crates/dark-pouw/src/weight_binding.rs::block_admissible`:
/// 1. Full block rank `>= r - 1`
/// 2. All 12 off-diagonal `(r/4) x (r/4)` sub-blocks have rank `>= 3*(r/4)/4`
/// 3. `16 x 16` Kronecker unfolding has rank `>= 12`.
pub fn block_admissible(block: &[u8], r: usize, f: &Prime) -> bool {
    if r < 16 || r % 4 != 0 || block.len() != r * r {
        return false;
    }
    // Check cheapest discriminators first (Kronecker 16x16, then off-diag sub-blocks, then full rank):
    // mathematically identical conjunction, much faster rejection of forged zero/Hadamard/diag/perm blocks!
    if deficient_projection(block, r, f) {
        return false;
    }
    let off_min = off_diag_min_rank(r);
    let sub = r / 4;
    let mut sub_buf = vec![0u8; sub * sub];
    for a in 0..4 {
        for b in 0..4 {
            if a == b {
                continue;
            }
            for row in 0..sub {
                let src = (a * sub + row) * r + b * sub;
                sub_buf[row * sub..(row + 1) * sub].copy_from_slice(&block[src..src + sub]);
            }
            if rank_until(&sub_buf, sub, f, off_min) < off_min {
                return false;
            }
        }
    }
    rank_until(block, r, f, r - RANK_SLACK) >= r - RANK_SLACK
}

/// Test the full predicate for small blocks, or the unfolding and one selected
/// off-diagonal minor for larger blocks.
pub fn check_block_inadmissible_fast(block: &[u8], r: usize, f: &Prime, off_diag_idx: u8) -> bool {
    if r < 16 || r % 4 != 0 || r.checked_mul(r) != Some(block.len()) {
        return true;
    }
    if r <= 32 {
        return !block_admissible(block, r, f);
    }
    inadmissible_minor(block, r, f, off_diag_idx)
}

/// Evaluate the same two minor checks directly on an authenticated PTQ1 tile.
/// Each entry depends only on a packed column and its signed scale.
pub fn ptq1_inadmissible_minor(blocks: &[u8], q: &[i8], f: &Prime, off_diag_idx: u8) -> bool {
    if blocks.len() != TILE * PTQ1_BLOCK_BYTES || q.len() != TILE {
        return false;
    }
    let block = decode_ptq1_block_mod_p(blocks, q, f);
    inadmissible_minor(&block, TILE, f, off_diag_idx)
}

// Each distinct normalized row contributes at most one dimension, before or after
// projection. This exact upper bound avoids expanding the challenge on simple tiles.
fn few_row_directions(block: &[u8], r: usize, f: &Prime, parity: usize) -> bool {
    let sub = r / 4;
    let width = sub * sub / 2;
    let mut rows = vec![0u8; 16 * width];
    let mut directions = 0;
    for i in 0..16 {
        let (previous, tail) = rows.split_at_mut(directions * width);
        let row = &mut tail[..width];
        for c in 0..sub {
            let start = (i / 4 * sub + c) * r + i % 4 * sub;
            for (out, &x) in row[c * sub / 2..(c + 1) * sub / 2]
                .iter_mut()
                .zip(block[start + parity..start + sub].iter().step_by(2))
            {
                *out = x;
            }
        }
        let Some(pivot) = row.iter().copied().find(|x| *x != 0) else {
            continue;
        };
        if pivot != 1 {
            let inv = f.inv(pivot as u32);
            for x in row.iter_mut() {
                *x = f.mul(*x as u32, inv) as u8;
            }
        }
        if !previous.chunks_exact(width).any(|other| other == row) {
            directions += 1;
            if directions == KRON_UNFOLD_MIN_RANK {
                return false;
            }
        }
    }
    true
}

fn inadmissible_minor(block: &[u8], r: usize, f: &Prime, off_diag_idx: u8) -> bool {
    let sub = r / 4;
    if r == TILE && (few_row_directions(block, r, f, 0) || few_row_directions(block, r, f, 1)) {
        return true;
    }
    let idx = usize::from(off_diag_idx) % 12;
    let a = idx / 3;
    let b = idx % 3 + usize::from(idx % 3 >= a);
    let mut minor = vec![0u8; sub * sub];
    for (i, row) in minor.chunks_exact_mut(sub).enumerate() {
        for (j, dst) in row.iter_mut().enumerate() {
            *dst = block[(a * sub + i) * r + b * sub + j];
        }
    }
    let required = off_diag_min_rank(r);
    rank_until(&minor, sub, f, required) < required || deficient_projection(block, r, f)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WinningTileProof {
    pub t: u16,
    pub i: u16,
    pub l: u16,
    pub j: u16,
    pub su: u8,
    pub sv: u8,
    pub m_sub: [u8; 256],
    pub a_strip: Vec<u8>,
    pub b_strip: Vec<u8>,
    pub a_path: Vec<Digest>,
    pub b_path: Vec<Digest>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ptq1WeightOpening {
    pub blocks: Vec<u8>,
    pub q: Vec<i8>,
    pub path: Vec<Digest>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WeightOpening {
    pub strips: Vec<Vec<u8>>,
    pub paths: Vec<Vec<Digest>>,
}

pub fn verify_winning_tile(
    h: &Header,
    d: &Dims,
    primes: &[Prime],
    pf: &WinningTileProof,
    dm: DigestMode,
    target: u64,
) -> bool {
    let r = d.r;
    if r < SUB_R || r % SUB_R != 0 {
        return false;
    }
    let (t, i, l, j, su, sv) = (
        pf.t as usize,
        pf.i as usize,
        pf.l as usize,
        pf.j as usize,
        pf.su as usize,
        pf.sv as usize,
    );
    let subs = r / SUB_R;
    if d.m == 0
        || d.m % SUB_R != 0
        || d.k % r != 0
        || d.n % r != 0
        || t >= primes.len()
        || i >= d.row_tiles()
        || l >= d.k / r
        || j >= d.n / r
        || su >= d.strips_in_tile(i)
        || sv >= subs
    {
        return false;
    }
    if pf.a_strip.len() != SUB_R * r || pf.b_strip.len() != r * SUB_R {
        return false;
    }
    let f = primes[t];
    if !tile_arith_fits(f.p, r) {
        return false;
    }
    if pf
        .m_sub
        .iter()
        .chain(&pf.a_strip)
        .chain(&pf.b_strip)
        .any(|&b| (b as u32) >= f.p)
    {
        return false;
    }
    if single_ticket(h, t, i, l, j, su, sv, &pf.m_sub, dm) >= target {
        return false;
    }
    let idx_a = t * d.strips_a_per_plane() + d.a_strip_index(i, l, su);
    let idx_b = primes.len() * d.strips_a_per_plane()
        + t * d.strips_b_per_plane()
        + (l * (d.n / r) + j) * subs
        + sv;
    if !merkle_verify(&h.root, strip_leaf_hash(b'A', t, i, l, su, &pf.a_strip), idx_a, &pf.a_path)
        || !merkle_verify(&h.root, strip_leaf_hash(b'B', t, l, j, sv, &pf.b_strip), idx_b, &pf.b_path)
    {
        return false;
    }
    let got = noised_subtile_mod_p(h, t, i, l, j, su, sv, r, &f, &pf.a_strip, &pf.b_strip);
    got == pf.m_sub
}

#[allow(clippy::too_many_arguments)]
pub fn verify_winning_tile_ptq1(
    h: &Header,
    d: &Dims,
    primes: &[Prime],
    pf: &WinningTileProof,
    dm: DigestMode,
    target: u64,
    weight_root: &Digest,
    opening: &Ptq1WeightOpening,
) -> bool {
    if d.r != TILE || !verify_winning_tile(h, d, primes, pf, dm, target) {
        return false;
    }
    if opening.blocks.len() != TILE * PTQ1_BLOCK_BYTES || opening.q.len() != TILE {
        return false;
    }
    let (t, bl, bj, sv) = (pf.t as usize, pf.l as usize, pf.j as usize, pf.sv as usize);
    let leaf = ptq1_block_leaf_hash(bl, bj, &opening.blocks, &opening.q);
    if !merkle_verify(weight_root, leaf, bl * (d.n / TILE) + bj, &opening.path) {
        return false;
    }
    let f = primes[t];
    let block = decode_ptq1_block_mod_p(&opening.blocks, &opening.q, &f);
    for row in 0..TILE {
        let off = row * TILE + sv * SUB_R;
        if block[off..off + SUB_R] != pf.b_strip[row * SUB_R..(row + 1) * SUB_R] {
            return false;
        }
    }
    block_admissible(&block, TILE, &f)
}

fn b_leaf_index(k: usize, n: usize, r: usize, t: usize, bl: usize, bj: usize, sv: usize) -> usize {
    let subs = r / SUB_R;
    t * (k / r) * (n / SUB_R) + (bl * (n / r) + bj) * subs + sv
}

#[allow(clippy::too_many_arguments)]
pub fn verify_winning_tile_registered(
    h: &Header,
    d: &Dims,
    primes: &[Prime],
    pf: &WinningTileProof,
    dm: DigestMode,
    target: u64,
    weight_root: &Digest,
    opening: &WeightOpening,
) -> bool {
    if !verify_winning_tile(h, d, primes, pf, dm, target) {
        return false;
    }
    let (t, l, j, sv) = (pf.t as usize, pf.l as usize, pf.j as usize, pf.sv as usize);
    let (r, subs, f) = (d.r, d.r / SUB_R, primes[t]);
    if opening.strips.len() != subs
        || opening.paths.len() != subs
        || opening.strips[sv] != pf.b_strip
    {
        return false;
    }
    for (s, (strip, path)) in opening.strips.iter().zip(&opening.paths).enumerate() {
        if strip.len() != r * SUB_R || strip.iter().any(|&b| b as u32 >= f.p) {
            return false;
        }
        if !merkle_verify(
            weight_root,
            strip_leaf_hash(b'B', t, l, j, s, strip),
            b_leaf_index(d.k, d.n, r, t, l, j, s),
            path,
        ) {
            return false;
        }
    }
    let mut block = vec![0u8; r * r];
    for (s, strip) in opening.strips.iter().enumerate() {
        for row in 0..r {
            block[row * r + s * SUB_R..row * r + (s + 1) * SUB_R]
                .copy_from_slice(&strip[row * SUB_R..(row + 1) * SUB_R]);
        }
    }
    block_admissible(&block, r, &f)
}

/// Wire bundle for `WinningTileProof` + `Ptq1WeightOpening` (or `WeightOpening`) uploaded into
/// `ProofBuffer` (or passed inline for small `r = 16`).
pub const TILE_BUNDLE_MAGIC: [u8; 4] = *b"DPWT";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TileOpeningKind {
    /// `PTQ1_0` native `128 x 128` opening (for `r = 128`).
    Ptq1(Ptq1WeightOpening),
    /// General residue-plane strip opening (for `r = 16, 32, ...`).
    Registered(WeightOpening),
    /// Fraud-proof opening of a single committed `PTQ1_0` `128 x 128` block `(bl, bj)` + witness `off_diag_idx`
    /// proving the block in `model.ptq1_merkle_root` violates `block_admissible` (e.g. stacked-H / zero block).
    InadmissiblePtq1Block {
        prime_idx: u8,
        bl: u16,
        bj: u16,
        off_diag_idx: u8,
        opening: Ptq1WeightOpening,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TileDisputeBundle {
    pub header: Header,
    pub dims: Dims,
    pub num_primes: u8,
    pub digest_mode: DigestMode,
    pub target: u64,
    pub proof: Option<WinningTileProof>,
    pub opening: TileOpeningKind,
}

impl TileDisputeBundle {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(512);
        out.extend_from_slice(&TILE_BUNDLE_MAGIC);
        out.extend_from_slice(&self.header.sigma);
        out.extend_from_slice(&self.header.eta.to_le_bytes());
        out.extend_from_slice(&self.header.root);
        out.extend_from_slice(&(self.dims.m as u32).to_le_bytes());
        out.extend_from_slice(&(self.dims.k as u32).to_le_bytes());
        out.extend_from_slice(&(self.dims.n as u32).to_le_bytes());
        out.extend_from_slice(&(self.dims.r as u32).to_le_bytes());
        out.push(self.num_primes);
        out.push(self.digest_mode as u8);
        out.extend_from_slice(&self.target.to_le_bytes());
        match &self.proof {
            None => out.push(0),
            Some(pf) => {
                out.push(1);
                out.extend_from_slice(&pf.t.to_le_bytes());
                out.extend_from_slice(&pf.i.to_le_bytes());
                out.extend_from_slice(&pf.l.to_le_bytes());
                out.extend_from_slice(&pf.j.to_le_bytes());
                out.push(pf.su);
                out.push(pf.sv);
                out.extend_from_slice(&pf.m_sub);
                out.extend_from_slice(&(pf.a_strip.len() as u32).to_le_bytes());
                out.extend_from_slice(&pf.a_strip);
                out.extend_from_slice(&(pf.b_strip.len() as u32).to_le_bytes());
                out.extend_from_slice(&pf.b_strip);
                out.push(pf.a_path.len() as u8);
                for d in &pf.a_path {
                    out.extend_from_slice(d);
                }
                out.push(pf.b_path.len() as u8);
                for d in &pf.b_path {
                    out.extend_from_slice(d);
                }
            }
        }
        match &self.opening {
            TileOpeningKind::Ptq1(o) => {
                out.push(0);
                write_ptq1_opening(&mut out, o);
            }
            TileOpeningKind::Registered(o) => {
                out.push(1);
                out.push(o.strips.len() as u8);
                for s in &o.strips {
                    out.extend_from_slice(&(s.len() as u32).to_le_bytes());
                    out.extend_from_slice(s);
                }
                out.push(o.paths.len() as u8);
                for p in &o.paths {
                    out.push(p.len() as u8);
                    for d in p {
                        out.extend_from_slice(d);
                    }
                }
            }
            TileOpeningKind::InadmissiblePtq1Block {
                prime_idx,
                bl,
                bj,
                off_diag_idx,
                opening,
            } => {
                out.push(2);
                out.push(*prime_idx);
                out.extend_from_slice(&bl.to_le_bytes());
                out.extend_from_slice(&bj.to_le_bytes());
                out.push(*off_diag_idx);
                write_ptq1_opening(&mut out, opening);
            }
        }
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut cur = bytes;
        if take(&mut cur, 4)? != TILE_BUNDLE_MAGIC {
            return None;
        }
        let sigma: Digest = take(&mut cur, 32)?.try_into().ok()?;
        let eta = u64::from_le_bytes(take(&mut cur, 8)?.try_into().ok()?);
        let root: Digest = take(&mut cur, 32)?.try_into().ok()?;
        let m = u32::from_le_bytes(take(&mut cur, 4)?.try_into().ok()?) as usize;
        let k = u32::from_le_bytes(take(&mut cur, 4)?.try_into().ok()?) as usize;
        let n = u32::from_le_bytes(take(&mut cur, 4)?.try_into().ok()?) as usize;
        let r = u32::from_le_bytes(take(&mut cur, 4)?.try_into().ok()?) as usize;
        let num_primes = take(&mut cur, 1)?[0];
        if num_primes == 0 || (num_primes as usize) > PRIMES18.len() {
            return None;
        }
        let digest_mode = DigestMode::from_u8(take(&mut cur, 1)?[0])?;
        let target = u64::from_le_bytes(take(&mut cur, 8)?.try_into().ok()?);
        let has_pf = take(&mut cur, 1)?[0];
        let proof = match has_pf {
            0 => None,
            1 => {
                let t = u16::from_le_bytes(take(&mut cur, 2)?.try_into().ok()?);
                let i = u16::from_le_bytes(take(&mut cur, 2)?.try_into().ok()?);
                let l = u16::from_le_bytes(take(&mut cur, 2)?.try_into().ok()?);
                let j = u16::from_le_bytes(take(&mut cur, 2)?.try_into().ok()?);
                let su = take(&mut cur, 1)?[0];
                let sv = take(&mut cur, 1)?[0];
                let m_sub: [u8; 256] = take(&mut cur, 256)?.try_into().ok()?;
                let al = u32::from_le_bytes(take(&mut cur, 4)?.try_into().ok()?) as usize;
                let a_strip = take(&mut cur, al)?.to_vec();
                let bl = u32::from_le_bytes(take(&mut cur, 4)?.try_into().ok()?) as usize;
                let b_strip = take(&mut cur, bl)?.to_vec();
                let apn = take(&mut cur, 1)?[0] as usize;
                let mut a_path = Vec::with_capacity(apn);
                for _ in 0..apn {
                    a_path.push(take(&mut cur, 32)?.try_into().ok()?);
                }
                let bpn = take(&mut cur, 1)?[0] as usize;
                let mut b_path = Vec::with_capacity(bpn);
                for _ in 0..bpn {
                    b_path.push(take(&mut cur, 32)?.try_into().ok()?);
                }
                Some(WinningTileProof {
                    t,
                    i,
                    l,
                    j,
                    su,
                    sv,
                    m_sub,
                    a_strip,
                    b_strip,
                    a_path,
                    b_path,
                })
            }
            _ => return None,
        };
        let kind = take(&mut cur, 1)?[0];
        let opening = match kind {
            0 => TileOpeningKind::Ptq1(read_ptq1_opening(&mut cur)?),
            1 => {
                let ns = take(&mut cur, 1)?[0] as usize;
                let mut strips = Vec::with_capacity(ns);
                for _ in 0..ns {
                    let sl = u32::from_le_bytes(take(&mut cur, 4)?.try_into().ok()?) as usize;
                    strips.push(take(&mut cur, sl)?.to_vec());
                }
                let np = take(&mut cur, 1)?[0] as usize;
                let mut paths = Vec::with_capacity(np);
                for _ in 0..np {
                    let pl = take(&mut cur, 1)?[0] as usize;
                    let mut p = Vec::with_capacity(pl);
                    for _ in 0..pl {
                        p.push(take(&mut cur, 32)?.try_into().ok()?);
                    }
                    paths.push(p);
                }
                TileOpeningKind::Registered(WeightOpening { strips, paths })
            }
            2 => {
                let prime_idx = take(&mut cur, 1)?[0];
                let bl = u16::from_le_bytes(take(&mut cur, 2)?.try_into().ok()?);
                let bj = u16::from_le_bytes(take(&mut cur, 2)?.try_into().ok()?);
                let off_diag_idx = take(&mut cur, 1)?[0];
                let opening = read_ptq1_opening(&mut cur)?;
                TileOpeningKind::InadmissiblePtq1Block {
                    prime_idx,
                    bl,
                    bj,
                    off_diag_idx,
                    opening,
                }
            }
            _ => return None,
        };
        if !cur.is_empty() {
            return None;
        }
        Some(Self {
            header: Header { sigma, eta, root },
            dims: Dims { m, k, n, r },
            num_primes,
            digest_mode,
            target,
            proof,
            opening,
        })
    }
}

fn write_ptq1_opening(out: &mut Vec<u8>, o: &Ptq1WeightOpening) {
    out.extend_from_slice(&(o.blocks.len() as u32).to_le_bytes());
    out.extend_from_slice(&o.blocks);
    out.extend_from_slice(&(o.q.len() as u32).to_le_bytes());
    for &qv in &o.q {
        out.push(qv as u8);
    }
    out.push(o.path.len() as u8);
    for d in &o.path {
        out.extend_from_slice(d);
    }
}

fn read_ptq1_opening(cur: &mut &[u8]) -> Option<Ptq1WeightOpening> {
    let bl = u32::from_le_bytes(take(cur, 4)?.try_into().ok()?) as usize;
    let blocks = take(cur, bl)?.to_vec();
    let ql = u32::from_le_bytes(take(cur, 4)?.try_into().ok()?) as usize;
    let q_raw = take(cur, ql)?;
    let q: Vec<i8> = q_raw.iter().map(|&b| b as i8).collect();
    let pn = take(cur, 1)?[0] as usize;
    let mut path = Vec::with_capacity(pn);
    for _ in 0..pn {
        path.push(take(cur, 32)?.try_into().ok()?);
    }
    Some(Ptq1WeightOpening { blocks, q, path })
}

fn take<'a>(cur: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
    if cur.len() < n {
        return None;
    }
    let (h, t) = cur.split_at(n);
    *cur = t;
    Some(h)
}

#[cfg(test)]
mod projection_tests {
    use super::*;

    #[test]
    fn both_supported_ranks_match_direct_field_sums() {
        let r = 32;
        let f = Prime::new(PRIMES18[0] as u32);
        let mut seed = TurboShake256::new(ds::LEAF);
        seed.absorb(b"projection reference matrix");
        let mut stream = seed.reader();
        let block: Vec<_> = (0..r * r).map(|_| stream.next_mod(f.p) as u8).collect();
        let mut h = TurboShake256::new(ds::LEAF);
        h.absorb(b"dark-pouw/kron-projection/v1")
            .absorb_u32(r as u32)
            .absorb_u32(f.p)
            .absorb(&block);
        let mut stream = h.reader();
        let sub = r / 4;
        let mut halves = [[0u8; 256]; 2];
        for coord in 0..sub * sub {
            let half = &mut halves[coord % 2];
            for col in 0..16 {
                let coefficient = stream.next_mod(f.p);
                for row in 0..16 {
                    let x = block[(row / 4 * sub + coord / sub) * r + row % 4 * sub + coord % sub];
                    let cell = &mut half[row * 16 + col];
                    *cell = ((u32::from(*cell) + u32::from(x) * coefficient) % f.p) as u8;
                }
            }
        }
        let full: [u8; 256] = core::array::from_fn(|i| {
            ((u32::from(halves[0][i]) + u32::from(halves[1][i])) % f.p) as u8
        });
        let supported = halves.iter().map(|m| rank_mod_p(m, 16, &f)).min().unwrap();
        assert_eq!(
            kronecker_ranks(&block, r, &f),
            (rank_mod_p(&full, 16, &f), supported)
        );
    }
}
