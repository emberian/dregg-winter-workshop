// SPDX-License-Identifier: AGPL-3.0-or-later
//! Single authoritative `#![no_std]` + `alloc` implementation of:
//! - `PTQ1_0` block admissibility (`full >= r-1`, 12x off-diag `>= 3*(r/4)/4`, Kronecker `16x16 >= 12`),
//! - `WinningTileProof`, `Ptq1WeightOpening`, `WeightOpening`, `DPWT` (`TileDisputeBundle`),
//! - `verify_winning_tile`, `verify_winning_tile_ptq1`, `verify_winning_tile_registered`,
//! - Strict Deterministic CBOR v2 (`RFC 8949 §4.2`) codec for `WinningTileProof`,
//! - `v2` dual-prime `p61^5 x M61^3` ciphertext settlement (`settle_q5_lift`).

use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

pub use crate::col_dispute::{
    ptq1_0_encode, ptq1_0_trit, ptq1_block_leaf_hash, PTQ1_BLOCK_BYTES, TILE,
};
use crate::fp61::{
    add_m61, add_p61, reduce_m61_u128, reduce_p61_u128, res_i128_m61, res_i128_p61, small_res,
    Prime, H5, M61, P61, PRIMES18, Q5,
};
use crate::keccak::{ds, merkle_verify_exact, ticket_value, Digest, TurboShake256, RATE};

pub const SUB_R: usize = 16;
pub const TICKET_TAIL_LEN: usize = 10 + SUB_R * SUB_R;
pub const NH_ROUNDS: usize = 4;
pub const NH_MSG_WORDS: usize = SUB_R * SUB_R / 4;
pub const NH_KEY_WORDS: usize = NH_MSG_WORDS + 4 * (NH_ROUNDS - 1);
pub const NH_TAIL_LEN: usize = 10 + 8 * NH_ROUNDS;

pub const RANK_SLACK: usize = 1;
pub const OFF_DIAG_SUB_MIN_RANK_128: usize = 24;
pub const KRON_UNFOLD_MIN_RANK: usize = 12;
pub const TILE_BUNDLE_MAGIC: [u8; 4] = *b"DPWT";
pub const W_ABS_MAX: u64 = 127;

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
    pub fn check(&self) {
        let r = self.r;
        assert!(
            r >= SUB_R
                && r % SUB_R == 0
                && self.m > 0
                && self.m % SUB_R == 0
                && self.k % r == 0
                && self.n % r == 0
        );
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
        let mut h = TurboShake256::new(ds::TICKET);
        h.absorb(b"sbox_fold_keys")
            .absorb(&self.sigma)
            .absorb_u64(self.eta)
            .absorb(&self.root);
        let d = h.digest32();
        core::array::from_fn(|k| u64::from_le_bytes(d[8 * k..8 * (k + 1)].try_into().unwrap()))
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

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegisteredWeight {
    pub k: usize,
    pub n: usize,
    pub r: usize,
    pub primes: Vec<u32>,
    pub root: Digest,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegisteredPtq1Weight {
    pub k: usize,
    pub n: usize,
    pub root: Digest,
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

#[inline]
pub fn strip_leaf_hash(
    which: u8,
    t: usize,
    b0: usize,
    b1: usize,
    sub: usize,
    data: &[u8],
) -> Digest {
    let mut h = TurboShake256::new(ds::LEAF);
    h.absorb(&[which, t as u8, sub as u8])
        .absorb_u32(b0 as u32)
        .absorb_u32(b1 as u32)
        .absorb(data);
    h.digest32()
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

#[inline]
pub fn pack_nh_tail(meta: &[u8; 10], nh: &[u64; NH_ROUNDS]) -> [u8; NH_TAIL_LEN] {
    let mut out = [0u8; NH_TAIL_LEN];
    out[..10].copy_from_slice(meta);
    for (c, w) in out[10..].chunks_exact_mut(8).zip(nh) {
        c.copy_from_slice(&w.to_le_bytes());
    }
    out
}

#[inline]
pub fn pack_tail(
    t: usize,
    i: usize,
    l: usize,
    j: usize,
    su: usize,
    sv: usize,
    sub: &[u8; 256],
    out: &mut [u8; TICKET_TAIL_LEN],
) {
    out[0..2].copy_from_slice(&(t as u16).to_le_bytes());
    out[2..4].copy_from_slice(&(i as u16).to_le_bytes());
    out[4..6].copy_from_slice(&(l as u16).to_le_bytes());
    out[6..8].copy_from_slice(&(j as u16).to_le_bytes());
    out[8] = su as u8;
    out[9] = sv as u8;
    out[10..].copy_from_slice(sub);
}

#[inline]
pub fn nh_ticket(pre: &[u8; RATE], meta: &[u8; 10], nh: &[u64; NH_ROUNDS]) -> u64 {
    let mut x = TurboShake256::new(ds::TICKET_NH);
    x.absorb(pre).absorb(&pack_nh_tail(meta, nh));
    ticket_value(&x.digest32())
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
        DigestMode::NhUniversalTurboShake => nh_ticket(&pre, &meta, &nh_digest(&h.nh_key(), sub)),
    }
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

/// Decode a column-major `PTQ1_0` weight slice `(k x n)` into row-major `Vec<i8>`.
pub fn decode_ptq1_slice_int8(blocks: &[u8], q: &[i8], k: usize, n: usize) -> Option<Vec<i8>> {
    if k == 0 || k % TILE != 0 {
        return None;
    }
    let kt = k / TILE;
    if q.len() != n.checked_mul(kt)? || blocks.len() != q.len().checked_mul(PTQ1_BLOCK_BYTES)? {
        return None;
    }
    let mut out = vec![0i8; k.checked_mul(n)?];
    for col in 0..n {
        for bl in 0..kt {
            let idx = col * kt + bl;
            let blk = &blocks[idx * PTQ1_BLOCK_BYTES..(idx + 1) * PTQ1_BLOCK_BYTES];
            let sc = q[idx];
            let r0 = bl * TILE;
            for e in 0..TILE {
                out[(r0 + e) * n + col] = ptq1_0_trit(blk, e).wrapping_mul(sc);
            }
        }
    }
    Some(out)
}

/// Fast Gaussian elimination invertibility test for `m in GL_r(GF(p))`.
pub fn is_invertible(m: &[u32], r: usize, f: &Prime) -> bool {
    assert_eq!(m.len(), r * r);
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

pub fn noise_block_with_attempts(
    h: &Header,
    t: usize,
    kind: NoiseKind,
    idx: usize,
    f: &Prime,
    r: usize,
) -> (Vec<u32>, u32) {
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
            return (blk, attempt + 1);
        }
    }
    unreachable!()
}

pub fn noise_block(
    h: &Header,
    t: usize,
    kind: NoiseKind,
    idx: usize,
    f: &Prime,
    r: usize,
) -> Vec<u32> {
    noise_block_with_attempts(h, t, kind, idx, f, r).0
}

pub fn noise_el_subrows(
    h: &Header,
    t: usize,
    i: usize,
    su: usize,
    r: usize,
    f: &Prime,
) -> Vec<u32> {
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

pub fn noise_fr_subcols(
    h: &Header,
    t: usize,
    j: usize,
    sv: usize,
    r: usize,
    f: &Prime,
) -> Vec<u32> {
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
    let pm = u128::from(p - 1);
    (r as u128) * pm * pm + pm <= u128::from(u32::MAX)
}

#[allow(clippy::too_many_arguments)]
pub fn noised_subtile_mod_p_with_attempts(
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
) -> ([u8; 256], [u32; 2]) {
    let el_sub = noise_el_subrows(h, t, i, su, r, f);
    let (er_blk, er_att) = noise_block_with_attempts(h, t, NoiseKind::ER, l, f, r);
    let (fl_blk, fl_att) = noise_block_with_attempts(h, t, NoiseKind::FL, l, f, r);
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
    (out, [er_att, fl_att])
}

#[allow(clippy::too_many_arguments)]
pub fn noised_subtile_mod_p(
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
) -> [u8; 256] {
    noised_subtile_mod_p_with_attempts(h, t, i, l, j, su, sv, r, f, a_strip, b_strip).0
}

#[inline]
pub const fn off_diag_min_rank(r: usize) -> usize {
    (3 * (r / 4)) / 4
}

/// Rank of an `r x r` row-major byte matrix modulo `p` over `GF(p)`.
#[inline(never)]
pub fn rank_mod_p(m: &[u8], r: usize, f: &Prime) -> usize {
    rank_until(m, r, f, r)
}

fn rank_until(m: &[u8], r: usize, f: &Prime, required: usize) -> usize {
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

pub fn min_off_diag_sub_rank(block: &[u8], r: usize, f: &Prime) -> usize {
    assert!(r >= 16 && r % 4 == 0 && block.len() == r * r);
    let sub = r / 4;
    let mut sub_buf = vec![0u8; sub * sub];
    let mut min_rk = sub;
    for a in 0..4 {
        for b in 0..4 {
            if a == b {
                continue;
            }
            for row in 0..sub {
                let src = (a * sub + row) * r + b * sub;
                sub_buf[row * sub..(row + 1) * sub].copy_from_slice(&block[src..src + sub]);
            }
            min_rk = min_rk.min(rank_mod_p(&sub_buf, sub, f));
        }
    }
    min_rk
}

/// Project the `16 x (r/4)^2` Kronecker unfolding with shared `dark-pouw/kron-projection/v1` challenges.
/// Returns `(projected_full_rank, min_half_rank)`.
pub fn kronecker_ranks(block: &[u8], r: usize, f: &Prime) -> (usize, usize) {
    assert!(r >= 16 && r % 4 == 0 && block.len() == r * r);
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

#[inline(never)]
pub fn kronecker_unfold_rank(block: &[u8], r: usize, f: &Prime) -> usize {
    kronecker_ranks(block, r, f).0
}

fn deficient_projection(block: &[u8], r: usize, f: &Prime) -> bool {
    let (full, supported) = kronecker_ranks(block, r, f);
    full.min(supported) < KRON_UNFOLD_MIN_RANK
}

/// Structural admissibility predicate:
/// 1. Full block rank `>= r - 1`
/// 2. All 12 off-diagonal `(r/4) x (r/4)` sub-blocks `>= 3 * (r/4) / 4`
/// 3. Full and both disjoint-half `16 x 16` Kronecker unfolding ranks `>= 12`.
pub fn block_admissible(block: &[u8], r: usize, f: &Prime) -> bool {
    if r < 16 || r % 4 != 0 || block.len() != r * r {
        return false;
    }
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

/// Detailed admissibility breakdown for UI/diagnostics (computes exact ranks in the canonical check order).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BlockAdmissibilityDetail {
    /// `0` = admissible, `1` = bad dims, `2` = full rank, `3` = off-diagonal, `4` = kronecker.
    pub status: u8,
    pub full: u32,
    pub min_off: u32,
    pub worst_a: u8,
    pub worst_b: u8,
    pub kron: u32,
    pub half: u32,
}

pub fn block_admissible_detailed(block: &[u8], r: usize, f: &Prime) -> BlockAdmissibilityDetail {
    if r < 16 || r % 4 != 0 || block.len() != r * r {
        return BlockAdmissibilityDetail {
            status: 1,
            full: 0,
            min_off: 0,
            worst_a: 0,
            worst_b: 0,
            kron: 0,
            half: 0,
        };
    }
    let full = rank_mod_p(block, r, f);
    if full < r - RANK_SLACK {
        return BlockAdmissibilityDetail {
            status: 2,
            full: full as u32,
            min_off: 0,
            worst_a: 0,
            worst_b: 0,
            kron: 0,
            half: 0,
        };
    }
    let sub = r / 4;
    let off_min = off_diag_min_rank(r);
    let mut sub_buf = vec![0u8; sub * sub];
    let mut min_off = sub;
    let mut worst_a = 0u8;
    let mut worst_b = 1u8;
    for a in 0..4 {
        for b in 0..4 {
            if a == b {
                continue;
            }
            for row in 0..sub {
                let src = (a * sub + row) * r + b * sub;
                sub_buf[row * sub..(row + 1) * sub].copy_from_slice(&block[src..src + sub]);
            }
            let rk = rank_mod_p(&sub_buf, sub, f);
            if rk < min_off {
                min_off = rk;
                worst_a = a as u8;
                worst_b = b as u8;
            }
        }
    }
    if min_off < off_min {
        return BlockAdmissibilityDetail {
            status: 3,
            full: full as u32,
            min_off: min_off as u32,
            worst_a,
            worst_b,
            kron: 0,
            half: 0,
        };
    }
    let (kron, half) = kronecker_ranks(block, r, f);
    let status = if kron.min(half) < KRON_UNFOLD_MIN_RANK {
        4
    } else {
        0
    };
    BlockAdmissibilityDetail {
        status,
        full: full as u32,
        min_off: min_off as u32,
        worst_a,
        worst_b,
        kron: kron as u32,
        half: half as u32,
    }
}

pub fn check_block_inadmissible_fast(
    block: &[u8],
    r: usize,
    f: &Prime,
    off_diag_idx: u8,
) -> bool {
    if r < 16 || r % 4 != 0 || r.checked_mul(r) != Some(block.len()) {
        return true;
    }
    if r <= 32 {
        return !block_admissible(block, r, f);
    }
    inadmissible_minor(block, r, f, off_diag_idx)
}

pub fn ptq1_inadmissible_minor(blocks: &[u8], q: &[i8], f: &Prime, off_diag_idx: u8) -> bool {
    if blocks.len() != TILE * PTQ1_BLOCK_BYTES || q.len() != TILE {
        return false;
    }
    let block = decode_ptq1_block_mod_p(blocks, q, f);
    inadmissible_minor(&block, TILE, f, off_diag_idx)
}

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
    let leaves = primes.len() * (d.strips_a_per_plane() + d.strips_b_per_plane());
    let idx_a = t * d.strips_a_per_plane() + d.a_strip_index(i, l, su);
    let idx_b = primes.len() * d.strips_a_per_plane()
        + t * d.strips_b_per_plane()
        + (l * (d.n / r) + j) * subs
        + sv;
    if !merkle_verify_exact(
        &h.root,
        strip_leaf_hash(b'A', t, i, l, su, &pf.a_strip),
        idx_a,
        &pf.a_path,
        leaves,
    ) || !merkle_verify_exact(
        &h.root,
        strip_leaf_hash(b'B', t, l, j, sv, &pf.b_strip),
        idx_b,
        &pf.b_path,
        leaves,
    ) {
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
    let leaves = (d.k / TILE) * (d.n / TILE);
    if !merkle_verify_exact(weight_root, leaf, bl * (d.n / TILE) + bj, &opening.path, leaves) {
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

fn b_leaf_index(
    k: usize,
    n: usize,
    r: usize,
    t: usize,
    bl: usize,
    bj: usize,
    sv: usize,
) -> usize {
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
    let leaves = primes.len() * d.strips_b_per_plane();
    for (s, (strip, path)) in opening.strips.iter().zip(&opening.paths).enumerate() {
        if strip.len() != r * SUB_R || strip.iter().any(|&b| b as u32 >= f.p) {
            return false;
        }
        if !merkle_verify_exact(
            weight_root,
            strip_leaf_hash(b'B', t, l, j, s, strip),
            b_leaf_index(d.k, d.n, r, t, l, j, s),
            path,
            leaves,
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

/// Wire bundle (`DPWT`) for `WinningTileProof` + `Ptq1WeightOpening` / `WeightOpening` / `InadmissiblePtq1Block`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TileOpeningKind {
    Ptq1(Ptq1WeightOpening),
    Registered(WeightOpening),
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

// -------------------------------------------------------------------------------------------------
// Strict Deterministic CBOR (RFC 8949 §4.2) for WinningTileProof (schema v2)
// -------------------------------------------------------------------------------------------------

pub mod cbor {
    use super::*;
    use alloc::borrow::ToOwned;

    pub const PROOF_CBOR_VERSION: u64 = 2;

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub enum CborVal {
        Uint(u64),
        Bytes(Vec<u8>),
        Text(String),
        Array(Vec<CborVal>),
        Map(Vec<(CborVal, CborVal)>),
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub enum CborError {
        UnexpectedEof,
        TrailingBytes,
        IndefiniteLengthForbidden,
        NonMinimalInteger,
        InvalidAdditionalInfo(u8),
        UnsupportedMajorType(u8),
        InvalidUtf8,
        UnsortedOrDuplicateMapKeys,
        NestingTooDeep,
        SchemaMismatch(&'static str),
    }

    /// Deepest array or map nesting `decode_deterministic` accepts. The proof
    /// schema nests two levels; the limit keeps hostile input off the stack.
    pub const MAX_NESTING_DEPTH: usize = 64;

    fn write_type_val(out: &mut Vec<u8>, major: u8, val: u64) {
        let hi = major << 5;
        if val < 24 {
            out.push(hi | (val as u8));
        } else if val <= u8::MAX as u64 {
            out.push(hi | 24);
            out.push(val as u8);
        } else if val <= u16::MAX as u64 {
            out.push(hi | 25);
            out.extend_from_slice(&(val as u16).to_be_bytes());
        } else if val <= u32::MAX as u64 {
            out.push(hi | 26);
            out.extend_from_slice(&(val as u32).to_be_bytes());
        } else {
            out.push(hi | 27);
            out.extend_from_slice(&val.to_be_bytes());
        }
    }

    pub fn encode_deterministic(val: &CborVal) -> Result<Vec<u8>, CborError> {
        let mut out = Vec::new();
        encode_into(val, &mut out)?;
        Ok(out)
    }

    fn encode_into(val: &CborVal, out: &mut Vec<u8>) -> Result<(), CborError> {
        match val {
            CborVal::Uint(n) => write_type_val(out, 0, *n),
            CborVal::Bytes(b) => {
                write_type_val(out, 2, b.len() as u64);
                out.extend_from_slice(b);
            }
            CborVal::Text(s) => {
                write_type_val(out, 3, s.len() as u64);
                out.extend_from_slice(s.as_bytes());
            }
            CborVal::Array(items) => {
                write_type_val(out, 4, items.len() as u64);
                for item in items {
                    encode_into(item, out)?;
                }
            }
            CborVal::Map(entries) => {
                let mut pairs: Vec<(Vec<u8>, Vec<u8>)> = Vec::with_capacity(entries.len());
                for (k, v) in entries {
                    pairs.push((encode_deterministic(k)?, encode_deterministic(v)?));
                }
                pairs.sort_by(|a, b| a.0.cmp(&b.0));
                for w in pairs.windows(2) {
                    if w[0].0 == w[1].0 {
                        return Err(CborError::UnsortedOrDuplicateMapKeys);
                    }
                }
                write_type_val(out, 5, pairs.len() as u64);
                for (kb, vb) in pairs {
                    out.extend_from_slice(&kb);
                    out.extend_from_slice(&vb);
                }
            }
        }
        Ok(())
    }

    /// Decodes one deterministic CBOR item. Arrays and maps nested deeper than
    /// [`MAX_NESTING_DEPTH`] are refused with [`CborError::NestingTooDeep`].
    pub fn decode_deterministic(src: &[u8]) -> Result<CborVal, CborError> {
        let mut pos = 0usize;
        let v = decode_item(src, &mut pos, 0)?;
        if pos != src.len() {
            return Err(CborError::TrailingBytes);
        }
        Ok(v)
    }

    fn read_head(src: &[u8], pos: &mut usize) -> Result<(u8, u64), CborError> {
        let b0 = *src.get(*pos).ok_or(CborError::UnexpectedEof)?;
        *pos += 1;
        let major = b0 >> 5;
        let ai = b0 & 0x1f;
        let val = match ai {
            0..=23 => ai as u64,
            24 => {
                let v = *src.get(*pos).ok_or(CborError::UnexpectedEof)? as u64;
                *pos += 1;
                if v < 24 {
                    return Err(CborError::NonMinimalInteger);
                }
                v
            }
            25 => {
                let s = src.get(*pos..*pos + 2).ok_or(CborError::UnexpectedEof)?;
                *pos += 2;
                let v = u16::from_be_bytes([s[0], s[1]]) as u64;
                if v <= u8::MAX as u64 {
                    return Err(CborError::NonMinimalInteger);
                }
                v
            }
            26 => {
                let s = src.get(*pos..*pos + 4).ok_or(CborError::UnexpectedEof)?;
                *pos += 4;
                let v = u32::from_be_bytes([s[0], s[1], s[2], s[3]]) as u64;
                if v <= u16::MAX as u64 {
                    return Err(CborError::NonMinimalInteger);
                }
                v
            }
            27 => {
                let s = src.get(*pos..*pos + 8).ok_or(CborError::UnexpectedEof)?;
                *pos += 8;
                let v = u64::from_be_bytes(s.try_into().unwrap());
                if v <= u32::MAX as u64 {
                    return Err(CborError::NonMinimalInteger);
                }
                v
            }
            31 => return Err(CborError::IndefiniteLengthForbidden),
            other => return Err(CborError::InvalidAdditionalInfo(other)),
        };
        Ok((major, val))
    }

    fn decode_item(src: &[u8], pos: &mut usize, depth: usize) -> Result<CborVal, CborError> {
        let (major, val) = read_head(src, pos)?;
        if matches!(major, 4 | 5) && depth >= MAX_NESTING_DEPTH {
            return Err(CborError::NestingTooDeep);
        }
        match major {
            0 => Ok(CborVal::Uint(val)),
            2 => {
                let end = pos
                    .checked_add(val as usize)
                    .ok_or(CborError::UnexpectedEof)?;
                let slice = src.get(*pos..end).ok_or(CborError::UnexpectedEof)?;
                *pos = end;
                Ok(CborVal::Bytes(slice.to_vec()))
            }
            3 => {
                let end = pos
                    .checked_add(val as usize)
                    .ok_or(CborError::UnexpectedEof)?;
                let slice = src.get(*pos..end).ok_or(CborError::UnexpectedEof)?;
                *pos = end;
                let s = core::str::from_utf8(slice).map_err(|_| CborError::InvalidUtf8)?;
                Ok(CborVal::Text(s.to_owned()))
            }
            4 => {
                let mut items = Vec::with_capacity((val as usize).min(4096));
                for _ in 0..val {
                    items.push(decode_item(src, pos, depth + 1)?);
                }
                Ok(CborVal::Array(items))
            }
            5 => {
                let mut entries = Vec::with_capacity((val as usize).min(4096));
                let mut prev_key_bytes: Option<&[u8]> = None;
                for _ in 0..val {
                    let k_start = *pos;
                    let k = decode_item(src, pos, depth + 1)?;
                    let k_bytes = &src[k_start..*pos];
                    if let Some(prev) = prev_key_bytes {
                        if prev >= k_bytes {
                            return Err(CborError::UnsortedOrDuplicateMapKeys);
                        }
                    }
                    prev_key_bytes = Some(k_bytes);
                    let v = decode_item(src, pos, depth + 1)?;
                    entries.push((k, v));
                }
                Ok(CborVal::Map(entries))
            }
            other => Err(CborError::UnsupportedMajorType(other)),
        }
    }

    impl WinningTileProof {
        pub fn to_deterministic_cbor(&self) -> Vec<u8> {
            let paths_to_cbor =
                |p: &[Digest]| CborVal::Bytes(p.iter().flat_map(|d| *d).collect());
            let map = CborVal::Map(vec![
                (CborVal::Text("v".into()), CborVal::Uint(PROOF_CBOR_VERSION)),
                (
                    CborVal::Text("idx".into()),
                    CborVal::Array(vec![
                        CborVal::Uint(self.t as u64),
                        CborVal::Uint(self.i as u64),
                        CborVal::Uint(self.l as u64),
                        CborVal::Uint(self.j as u64),
                        CborVal::Uint(self.su as u64),
                        CborVal::Uint(self.sv as u64),
                    ]),
                ),
                (CborVal::Text("m".into()), CborVal::Bytes(self.m_sub.to_vec())),
                (CborVal::Text("a".into()), CborVal::Bytes(self.a_strip.clone())),
                (CborVal::Text("b".into()), CborVal::Bytes(self.b_strip.clone())),
                (CborVal::Text("pa".into()), paths_to_cbor(&self.a_path)),
                (CborVal::Text("pb".into()), paths_to_cbor(&self.b_path)),
            ]);
            encode_deterministic(&map).expect("static distinct map keys")
        }

        pub fn from_deterministic_cbor(bytes: &[u8]) -> Result<Self, CborError> {
            let CborVal::Map(entries) = decode_deterministic(bytes)? else {
                return Err(CborError::SchemaMismatch("root must be map"));
            };
            if entries.len() != 7 {
                return Err(CborError::SchemaMismatch("unexpected key set"));
            }
            let get = |k: &str| -> Result<&CborVal, CborError> {
                entries
                    .iter()
                    .find(|(ek, _)| matches!(ek, CborVal::Text(s) if s == k))
                    .map(|(_, v)| v)
                    .ok_or(CborError::SchemaMismatch("missing key"))
            };
            if !matches!(get("v")?, CborVal::Uint(PROOF_CBOR_VERSION)) {
                return Err(CborError::SchemaMismatch("unsupported version"));
            }
            let CborVal::Array(idx) = get("idx")? else {
                return Err(CborError::SchemaMismatch("idx"));
            };
            if idx.len() != 6 {
                return Err(CborError::SchemaMismatch("idx len"));
            }
            let u = |k: usize| match idx[k] {
                CborVal::Uint(n) => Ok(n),
                _ => Err(CborError::SchemaMismatch("idx int")),
            };
            let CborVal::Bytes(mb) = get("m")? else {
                return Err(CborError::SchemaMismatch("m"));
            };
            let m_sub: [u8; 256] = mb
                .as_slice()
                .try_into()
                .map_err(|_| CborError::SchemaMismatch("m len"))?;
            let CborVal::Bytes(a_strip) = get("a")? else {
                return Err(CborError::SchemaMismatch("a"));
            };
            let CborVal::Bytes(b_strip) = get("b")? else {
                return Err(CborError::SchemaMismatch("b"));
            };
            let parse_path = |v: &CborVal| -> Result<Vec<Digest>, CborError> {
                let CborVal::Bytes(raw) = v else {
                    return Err(CborError::SchemaMismatch("path"));
                };
                if raw.len() % 32 != 0 {
                    return Err(CborError::SchemaMismatch("path len"));
                }
                Ok(raw
                    .chunks_exact(32)
                    .map(|c| c.try_into().unwrap())
                    .collect())
            };
            Ok(Self {
                t: u16::try_from(u(0)?).map_err(|_| CborError::SchemaMismatch("t"))?,
                i: u16::try_from(u(1)?).map_err(|_| CborError::SchemaMismatch("i"))?,
                l: u16::try_from(u(2)?).map_err(|_| CborError::SchemaMismatch("l"))?,
                j: u16::try_from(u(3)?).map_err(|_| CborError::SchemaMismatch("j"))?,
                su: u8::try_from(u(4)?).map_err(|_| CborError::SchemaMismatch("su"))?,
                sv: u8::try_from(u(5)?).map_err(|_| CborError::SchemaMismatch("sv"))?,
                m_sub,
                a_strip: a_strip.clone(),
                b_strip: b_strip.clone(),
                a_path: parse_path(get("pa")?)?,
                b_path: parse_path(get("pb")?)?,
            })
        }
    }
}

// -------------------------------------------------------------------------------------------------
// v2 Dual-Prime (`p61^5 x M61^3`) Q5-Lift Settlement & Operand Digests (#![no_std] + alloc)
// -------------------------------------------------------------------------------------------------

pub mod settlement {
    use super::*;

    const OPERAND_LEAF_ENTRIES: usize = 1 << 16;
    const OPERAND_PACK: usize = 512;

    pub const fn operand_width(abs_max: u64) -> usize {
        let bits = (64 - abs_max.leading_zeros()) as usize + 1;
        let w = bits.div_ceil(8);
        if w > 8 { 8 } else { w }
    }

    pub fn operand_digest_seq<E: Copy>(
        tag: u8,
        vals: &[E],
        rows: usize,
        cols: usize,
        width: usize,
        word: impl Fn(E) -> u64,
    ) -> Digest {
        assert_eq!(vals.len(), rows * cols);
        assert!((1..=8).contains(&width));
        let num_leaves = vals.len().div_ceil(OPERAND_LEAF_ENTRIES);
        let mut h_root = TurboShake256::new(ds::FREIVALDS);
        h_root
            .absorb(b"dark-pouw/operand/v1")
            .absorb(&[tag, width as u8])
            .absorb_u64(rows as u64)
            .absorb_u64(cols as u64);
        let mut buf = [0u8; OPERAND_PACK * 8 + 8];
        for li in 0..num_leaves {
            let chunk = &vals[li * OPERAND_LEAF_ENTRIES
                ..((li + 1) * OPERAND_LEAF_ENTRIES).min(vals.len())];
            let mut h = TurboShake256::new(ds::FREIVALDS);
            h.absorb(b"dark-pouw/operand-leaf/v1")
                .absorb(&[tag])
                .absorb_u64(li as u64);
            for sub in chunk.chunks(OPERAND_PACK) {
                for (i, &e) in sub.iter().enumerate() {
                    buf[i * width..i * width + 8].copy_from_slice(&word(e).to_le_bytes());
                }
                h.absorb(&buf[..sub.len() * width]);
            }
            let leaf = h.digest32();
            h_root.absorb(&leaf);
        }
        h_root.digest32()
    }

    pub fn signed_operand_digest_seq(a: &[i64], rows: usize, cols: usize, abs_max: u64) -> Digest {
        assert!(a.iter().all(|&v| v.unsigned_abs() <= abs_max));
        operand_digest_seq(b'A', a, rows, cols, operand_width(abs_max), |v| v as u64)
    }

    pub fn weight_digest_i8_seq(w: &[i8], rows: usize, cols: usize) -> Digest {
        operand_digest_seq(b'W', w, rows, cols, 1, |v| v as u8 as u64)
    }

    pub fn col_l1_max_slice(w: &[i8], k: usize, n: usize) -> u64 {
        if n == 0 || k == 0 {
            return 0;
        }
        let mut l1 = vec![0u64; n];
        for row in w.chunks_exact(n) {
            for (acc, &v) in l1.iter_mut().zip(row) {
                *acc += v.unsigned_abs() as u64;
            }
        }
        l1.into_iter().max().unwrap_or(0)
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub enum Q5SettleError {
        InvalidDims,
        ShapeMismatch,
        WeightOutOfRange,
        BcOutOfRange,
        Y5OutOfRange,
        ZOutOfRange { z_max: u64 },
        BoundOverflow,
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Q5SettleReport {
        pub ok: bool,
        pub bad_rows_p61: Vec<usize>,
        pub bad_rows_m61: Vec<usize>,
        pub z_max: u64,
        pub col_l1: u64,
        pub a_digest: Digest,
        pub w_digest: Digest,
    }

    /// Single-threaded `#![no_std]` + `alloc` v2 dual-prime `p61^5 x M61^3` `settle_q5_lift`,
    /// bit-identical to `dark_pouw::bonsai_ternary_pouw::settle_q5_lift`.
    #[allow(clippy::too_many_arguments)]
    pub fn settle_q5_lift_detailed(
        b_c: &[i64],
        w: &[i8],
        y5: &[i64],
        z: &[i32],
        t_tok: usize,
        k: usize,
        n: usize,
        context_bind: &Digest,
    ) -> Result<Q5SettleReport, Q5SettleError> {
        if t_tok == 0 || k == 0 || n == 0 {
            return Err(Q5SettleError::InvalidDims);
        }
        if t_tok.checked_mul(k) != Some(b_c.len())
            || k.checked_mul(n) != Some(w.len())
            || t_tok.checked_mul(n) != Some(y5.len())
            || t_tok.checked_mul(n) != Some(z.len())
        {
            return Err(Q5SettleError::ShapeMismatch);
        }
        if w.iter().any(|&v| v == i8::MIN) {
            return Err(Q5SettleError::WeightOutOfRange);
        }
        if b_c.iter().any(|&v| v.unsigned_abs() > H5) {
            return Err(Q5SettleError::BcOutOfRange);
        }
        if y5.iter().any(|&v| v.unsigned_abs() > H5) {
            return Err(Q5SettleError::Y5OutOfRange);
        }
        let col_l1 = col_l1_max_slice(w, k, n);
        let z_max = ((H5 as u128) * (col_l1 as u128 + 1) / (Q5 as u128) + 1) as u64;
        if z.iter().any(|&v| v.unsigned_abs() as u64 > z_max) {
            return Err(Q5SettleError::ZOutOfRange { z_max });
        }
        let total_bound =
            (H5 as u128) * (col_l1 as u128) + (H5 as u128) + (Q5 as u128) * (z_max as u128);
        if total_bound
            .checked_mul(2)
            .is_none_or(|b| b >= (P61 as u128) * (M61 as u128))
        {
            return Err(Q5SettleError::BoundOverflow);
        }

        let a_digest = signed_operand_digest_seq(b_c, t_tok, k, H5);
        let w_digest = weight_digest_i8_seq(w, k, n);

        let mut h = TurboShake256::new(ds::FREIVALDS);
        h.absorb(b"dark-pouw/q5-lift-settlement/v2")
            .absorb(context_bind)
            .absorb(&a_digest)
            .absorb(&w_digest)
            .absorb_u64(t_tok as u64)
            .absorb_u64(k as u64)
            .absorb_u64(n as u64)
            .absorb_u64(Q5)
            .absorb_u64(z_max);
        let mut buf = Vec::with_capacity(12 * 512);
        for (yc, zc) in y5.chunks(512).zip(z.chunks(512)) {
            buf.clear();
            for (&yv, &zv) in yc.iter().zip(zc) {
                buf.extend_from_slice(&yv.to_le_bytes());
                buf.extend_from_slice(&zv.to_le_bytes());
            }
            h.absorb(&buf);
        }
        let mut rd = h.reader();
        let v_p: Vec<[u64; 5]> = (0..n)
            .map(|_| core::array::from_fn(|_| rd.next_below(P61)))
            .collect();
        let v_m: Vec<[u64; 3]> = (0..n)
            .map(|_| core::array::from_fn(|_| rd.next_below(M61)))
            .collect();

        // Compute W * v_p and W * v_m with branchless signed 64-term lazy i128 folds.
        let mut wv_p = vec![[0u64; 5]; k];
        let mut wv_m = vec![[0u64; 3]; k];
        for kk in 0..k {
            let row = &w[kk * n..(kk + 1) * n];
            let (mut tp, mut tm) = ([0u64; 5], [0u64; 3]);
            for ((rc, vc), mc) in row.chunks(64).zip(v_p.chunks(64)).zip(v_m.chunks(64)) {
                let (mut ap, mut am) = ([0i128; 5], [0i128; 3]);
                for ((&s, vx), mx) in rc.iter().zip(vc).zip(mc) {
                    let sv = s as i128;
                    for l in 0..5 {
                        ap[l] = ap[l].wrapping_add(sv * vx[l] as i128);
                    }
                    for l in 0..3 {
                        am[l] = am[l].wrapping_add(sv * mx[l] as i128);
                    }
                }
                for l in 0..5 {
                    tp[l] = add_p61(tp[l], res_i128_p61(ap[l]));
                }
                for l in 0..3 {
                    tm[l] = add_m61(tm[l], res_i128_m61(am[l]));
                }
            }
            wv_p[kk] = tp;
            wv_m[kk] = tm;
        }

        let mut bad_rows_p61 = Vec::new();
        let mut bad_rows_m61 = Vec::new();
        for t in 0..t_tok {
            let (mut lhs_p, mut rhs_p) = ([0u64; 5], [0u64; 5]);
            let (mut lhs_m, mut rhs_m) = ([0u64; 3], [0u64; 3]);
            for ((bc, wc), mc) in b_c[t * k..(t + 1) * k]
                .chunks(64)
                .zip(wv_p.chunks(64))
                .zip(wv_m.chunks(64))
            {
                let (mut ap, mut am) = ([0u128; 5], [0u128; 3]);
                for ((&b, wp), wm) in bc.iter().zip(wc).zip(mc) {
                    let bp = small_res(b, P61) as u128;
                    let bm = small_res(b, M61) as u128;
                    for l in 0..5 {
                        ap[l] += bp * wp[l] as u128;
                    }
                    for l in 0..3 {
                        am[l] += bm * wm[l] as u128;
                    }
                }
                for l in 0..5 {
                    lhs_p[l] = add_p61(lhs_p[l], reduce_p61_u128(ap[l]));
                }
                for l in 0..3 {
                    lhs_m[l] = add_m61(lhs_m[l], reduce_m61_u128(am[l]));
                }
            }
            for (((yc, zc), vc), mc) in y5[t * n..(t + 1) * n]
                .chunks(64)
                .zip(z[t * n..(t + 1) * n].chunks(64))
                .zip(v_p.chunks(64))
                .zip(v_m.chunks(64))
            {
                let (mut rp, mut rm) = ([0u128; 5], [0u128; 3]);
                for (((&yv, &zv), vx), mx) in yc.iter().zip(zc).zip(vc).zip(mc) {
                    let x = yv as i128 + (Q5 as i128) * (zv as i128);
                    let xp = res_i128_p61(x) as u128;
                    let xm = res_i128_m61(x) as u128;
                    for l in 0..5 {
                        rp[l] += xp * vx[l] as u128;
                    }
                    for l in 0..3 {
                        rm[l] += xm * mx[l] as u128;
                    }
                }
                for l in 0..5 {
                    rhs_p[l] = add_p61(rhs_p[l], reduce_p61_u128(rp[l]));
                }
                for l in 0..3 {
                    rhs_m[l] = add_m61(rhs_m[l], reduce_m61_u128(rm[l]));
                }
            }
            if lhs_p != rhs_p {
                bad_rows_p61.push(t);
            }
            if lhs_m != rhs_m {
                bad_rows_m61.push(t);
            }
        }
        let ok = bad_rows_p61.is_empty() && bad_rows_m61.is_empty();
        Ok(Q5SettleReport {
            ok,
            bad_rows_p61,
            bad_rows_m61,
            z_max,
            col_l1,
            a_digest,
            w_digest,
        })
    }
}

/// Re-export Merkle helpers for consumers migrating off `dreggference-wire::pouw`.
pub use crate::keccak::{merkle_verify as pouw_merkle_verify, node_hash as pouw_node_hash};
