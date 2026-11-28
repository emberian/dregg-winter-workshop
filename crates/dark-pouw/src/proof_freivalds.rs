// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Winning sub-tile openings and public ciphertext GEMM settlement.
//!
//! - `WinningTileProof` is an `O(r)`-byte strip opening: the `16 x r` strip of `A^{(t)}`, the `r x 16`
//!   strip of `B^{(t)}`, their Merkle paths and the claimed `16 x 16` sub-tile `m_sub` (checked against the
//!   ticket before any heavy work). The verifier recomputes both noised strips from the header in
//!   `O(r^2)`, forms the exact integer products `sum_k tilde_a[u,k] * tilde_b[k,v]` and requires them to
//!   equal `m_sub` mod `p_t`. It is not succinct: verification is quadratic in `r`.
//! - `settle_integer_gemm` settles a full ciphertext product `X = A * W` over the integers: a hard range
//!   check `|X_ij| <= K * max|A| * 127` plus Freivalds modulo both `p61` (one `B61Ext5` probe) and
//!   `M61 = 2^61 - 1` (three independent base-field probes). `p61 * M61 ~ 2^122` exceeds twice the range
//!   bound, so agreement modulo both primes pins the integer. Per-probe error over a uniform probe:
//!   `1/p61^5` and `1/M61^3 ~ 2^-183`; with the probe derived by Fiat-Shamir from a hash over context,
//!   dims, bound and all of `X`, a prover making `Q_H` hash queries succeeds with probability at most
//!   `Q_H * 2^-183`. Neither extension-field bound is mechanized; the Lean development proves the
//!   base-field `1/p` single-probe bound.
//! - `freivalds_mod_p61_ext5` binds only `C mod p61`. It is sound on its own only where decryption itself
//!   is modulo `p61` (Tier-2); every path that decrypts modulo a different modulus must settle with
//!   `settle_integer_gemm`.

use crate::field::Prime;
use crate::par::par_map;
use crate::pouw::*;
use crate::xof::{ds, merkle_verify, Digest, FieldStream, Ts};
use hfhss_benches::{add_p61, reduce_p61_u128, B61Ext5, P61};

pub const M61: u64 = (1u64 << 61) - 1;
/// Largest `|w|` of a quantized `INT8` weight; `-128` is rejected by the settlement.
pub const W_ABS_MAX: u64 = 127;

#[derive(Clone, PartialEq, Eq)]
pub struct WinningTileProof {
    pub t: u16,
    pub i: u16,
    pub l: u16,
    pub j: u16,
    pub su: u8,
    pub sv: u8,
    pub m_sub: [u8; 256], // claimed 16 x 16 winning sub-tile in [0, p_t)
    pub a_strip: Vec<u8>, // 16 x r strip of A^{(t)}
    pub b_strip: Vec<u8>, // r x 16 strip of B^{(t)}
    pub a_path: Vec<Digest>,
    pub b_path: Vec<Digest>,
}

impl std::fmt::Debug for WinningTileProof {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("WinningTileProof")
            .field("coords", &(self.t, self.i, self.l, self.j, self.su, self.sv))
            .field("strip_len", &self.a_strip.len())
            .finish()
    }
}

fn noise_el_subrows(h: &Header, t: usize, i: usize, su: usize, r: usize, f: &Prime) -> Vec<u32> {
    let mut x = Ts::new(ds::NOISE);
    x.absorb(&h.sigma).absorb_u64(h.eta).absorb(&h.root);
    x.absorb(&[t as u8, Kind::EL as u8]).absorb_u32(i as u32).absorb_u32(0);
    let mut st = x.reader();
    for _ in 0..(su * SUB_R * r) {
        let _ = st.next_mod(f.p);
    }
    (0..SUB_R * r).map(|_| st.next_mod(f.p)).collect()
}

fn noise_fr_subcols(h: &Header, t: usize, j: usize, sv: usize, r: usize, f: &Prime) -> Vec<u32> {
    let mut x = Ts::new(ds::NOISE);
    x.absorb(&h.sigma).absorb_u64(h.eta).absorb(&h.root);
    x.absorb(&[t as u8, Kind::FR as u8]).absorb_u32(j as u32).absorb_u32(0);
    let mut st = x.reader();
    let mut out = vec![0u32; r * SUB_R];
    let c0 = sv * SUB_R;
    for row in 0..r {
        for _ in 0..c0 { let _ = st.next_mod(f.p); }
        for v in 0..SUB_R { out[row * SUB_R + v] = st.next_mod(f.p); }
        for _ in (c0 + SUB_R)..r { let _ = st.next_mod(f.p); }
    }
    out
}

/// Exact `u128` sub-tile sums are overflow-free: every noised entry `< 2^64` and `r * max_entry^2 < 2^128`.
pub fn tile_arith_fits(p: u32, r: usize) -> bool {
    let pm = (p - 1) as u128;
    let Some(max_entry) = (r as u128).checked_mul(pm).and_then(|x| x.checked_add(1)).and_then(|x| x.checked_mul(pm)) else {
        return false;
    };
    max_entry <= u64::MAX as u128
        && max_entry.checked_mul(max_entry).and_then(|x| x.checked_mul(r as u128)).is_some()
}

/// `16 x 16` integer sub-tile `(A_strip + EL_sub * ER) * (B_strip + FL * FR_sub)`, exactly over `Z`.
#[allow(clippy::too_many_arguments)]
fn noised_subtile_sums(
    h: &Header, t: usize, i: usize, l: usize, j: usize, su: usize, sv: usize, r: usize, f: &Prime,
    a_strip: &[u8], b_strip: &[u8],
) -> Vec<u128> {
    let el_sub = noise_el_subrows(h, t, i, su, r, f);
    let er_blk = noise_block(h, t, Kind::ER, l, f, r);
    let fl_blk = noise_block(h, t, Kind::FL, l, f, r);
    let fr_sub = noise_fr_subcols(h, t, j, sv, r, f);

    let mut tilde_a = vec![0u64; SUB_R * r];
    for u in 0..SUB_R {
        let el_row = &el_sub[u * r..(u + 1) * r];
        for k in 0..r {
            let mut acc = a_strip[u * r + k] as u64;
            for z in 0..r { acc += (el_row[z] as u64) * (er_blk[z * r + k] as u64); }
            tilde_a[u * r + k] = acc;
        }
    }
    let mut tilde_b = vec![0u64; r * SUB_R];
    for k in 0..r {
        let fl_row = &fl_blk[k * r..(k + 1) * r];
        for v in 0..SUB_R {
            let mut acc = b_strip[k * SUB_R + v] as u64;
            for z in 0..r { acc += (fl_row[z] as u64) * (fr_sub[z * SUB_R + v] as u64); }
            tilde_b[k * SUB_R + v] = acc;
        }
    }
    let mut sums = vec![0u128; SUB_R * SUB_R];
    for u in 0..SUB_R {
        for v in 0..SUB_R {
            let mut s = 0u128;
            for k in 0..r { s += (tilde_a[u * r + k] as u128) * (tilde_b[k * SUB_R + v] as u128); }
            sums[u * SUB_R + v] = s;
        }
    }
    sums
}

#[allow(clippy::too_many_arguments)]
pub fn prove_winning_tile(
    job: &Job, h: &Header, t: usize, i: usize, l: usize, j: usize, su: usize, sv: usize,
) -> WinningTileProof {
    let (d, f) = (job.dims, job.primes[t]);
    let r = d.r;
    assert!(tile_arith_fits(f.p, r), "tile size r = {r} overflows exact u128 sub-tile sums");
    let a_strip = extract_a_strip(&job.a[t], d.k, i, l, su, r);
    let b_strip = extract_b_strip(&job.b[t], d.n, l, j, sv, r);
    let sums = noised_subtile_sums(h, t, i, l, j, su, sv, r, &f, &a_strip, &b_strip);
    let mut m_sub = [0u8; 256];
    for (dst, &s) in m_sub.iter_mut().zip(&sums) {
        *dst = (s % (f.p as u128)) as u8;
    }
    WinningTileProof {
        t: t as u16, i: i as u16, l: l as u16, j: j as u16, su: su as u8, sv: sv as u8,
        m_sub, a_strip, b_strip,
        a_path: job.tree.path(job.leaf_idx_a(t, i, l, su)),
        b_path: job.tree.path(job.leaf_idx_b(t, l, j, sv)),
    }
}

pub fn verify_winning_tile(
    h: &Header, d: &Dims, primes: &[Prime], pf: &WinningTileProof, dm: DigestMode, target: u64,
) -> bool {
    let r = d.r;
    if r < SUB_R || !r.is_multiple_of(SUB_R) {
        return false;
    }
    let (t, i, l, j, su, sv) = (pf.t as usize, pf.i as usize, pf.l as usize, pf.j as usize, pf.su as usize, pf.sv as usize);
    let subs = r / SUB_R;
    if t >= primes.len() || i >= d.m / r || l >= d.k / r || j >= d.n / r || su >= subs || sv >= subs {
        return false;
    }
    if pf.a_strip.len() != SUB_R * r || pf.b_strip.len() != r * SUB_R {
        return false;
    }
    let f = primes[t];
    if !tile_arith_fits(f.p, r) {
        return false;
    }
    if pf.m_sub.iter().chain(&pf.a_strip).chain(&pf.b_strip).any(|&b| (b as u32) >= f.p) {
        return false;
    }
    if single_ticket(h, t, i, l, j, su, sv, &pf.m_sub, dm) >= target {
        return false;
    }
    let idx_a = t * d.strips_a_per_plane() + (i * (d.k / r) + l) * subs + su;
    let idx_b = primes.len() * d.strips_a_per_plane() + t * d.strips_b_per_plane() + (l * (d.n / r) + j) * subs + sv;
    if !merkle_verify(&h.root, strip_leaf_hash(b'A', t, i, l, su, &pf.a_strip), idx_a, &pf.a_path)
        || !merkle_verify(&h.root, strip_leaf_hash(b'B', t, l, j, sv, &pf.b_strip), idx_b, &pf.b_path)
    {
        return false;
    }
    let sums = noised_subtile_sums(h, t, i, l, j, su, sv, r, &f, &pf.a_strip, &pf.b_strip);
    sums.iter().zip(&pf.m_sub).all(|(&s, &m)| s % (f.p as u128) == m as u128)
}

fn sample_ext5_vec(st: &mut FieldStream, len: usize) -> Vec<B61Ext5> {
    (0..len).map(|_| B61Ext5(std::array::from_fn(|_| st.next_below(P61)))).collect()
}

fn matvec_p61_ext5(mat: &[u64], rows: usize, cols: usize, v: &[B61Ext5]) -> Vec<B61Ext5> {
    assert_eq!(mat.len(), rows * cols);
    assert_eq!(v.len(), cols);
    par_map(rows, |i| {
        let row = &mat[i * cols..(i + 1) * cols];
        let mut total = [0u64; 5];
        for (rchunk, vchunk) in row.chunks(64).zip(v.chunks(64)) {
            let mut acc = [0u128; 5];
            for (&s, vx) in rchunk.iter().zip(vchunk) {
                let su = s as u128;
                for (dst, &limb) in acc.iter_mut().zip(&vx.0) {
                    *dst += su * (limb as u128);
                }
            }
            for (tot_l, &acc_l) in total.iter_mut().zip(&acc) {
                *tot_l = add_p61(*tot_l, reduce_p61_u128(acc_l));
            }
        }
        B61Ext5(total)
    })
}

/// `A * (B * v) == C * v` over `B61Ext5` for residues `< p61`.
fn freivalds_leg_p61(a_q: &[u64], b_q: &[u64], c_q: &[u64], m: usize, k: usize, n: usize, v: &[B61Ext5]) -> bool {
    let bv = matvec_p61_ext5(b_q, k, n, v);
    let abv = par_map(m, |i| {
        a_q[i * k..(i + 1) * k].iter().zip(&bv).fold(B61Ext5::ZERO, |tot, (&s, bvx)| tot.add(bvx.scale_base(s)))
    });
    abv == matvec_p61_ext5(c_q, m, n, v)
}

#[inline]
fn reduce_m61_u128(x: u128) -> u64 {
    let m = M61 as u128;
    let y = (x & m) + (x >> 61);
    let z = ((y & m) + (y >> 61)) as u64;
    if z >= M61 { z - M61 } else { z }
}

#[inline]
fn add_m61(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= M61 { s - M61 } else { s }
}

/// `rows x 3` product of a residue matrix (`< M61`) with three independent probe columns over `GF(M61)`.
fn matvec_m61_x3(mat: &[u64], rows: usize, cols: usize, v: &[[u64; 3]]) -> Vec<[u64; 3]> {
    assert_eq!(mat.len(), rows * cols);
    assert_eq!(v.len(), cols);
    par_map(rows, |i| {
        let row = &mat[i * cols..(i + 1) * cols];
        let mut total = [0u64; 3];
        for (rchunk, vchunk) in row.chunks(64).zip(v.chunks(64)) {
            let mut acc = [0u128; 3];
            for (&s, vx) in rchunk.iter().zip(vchunk) {
                let su = s as u128;
                for (dst, &limb) in acc.iter_mut().zip(vx) {
                    *dst += su * (limb as u128);
                }
            }
            for (tot_l, &acc_l) in total.iter_mut().zip(&acc) {
                *tot_l = add_m61(*tot_l, reduce_m61_u128(acc_l));
            }
        }
        total
    })
}

fn freivalds_leg_m61(a_q: &[u64], b_q: &[u64], c_q: &[u64], m: usize, k: usize, n: usize, v: &[[u64; 3]]) -> bool {
    let bv = matvec_m61_x3(b_q, k, n, v);
    let abv = matvec_m61_x3(a_q, m, k, &bv);
    abv == matvec_m61_x3(c_q, m, n, v)
}

fn absorb_u64_matrix(h: &mut Ts, x: &[u64]) {
    let mut raw_buf = [0u8; 4096];
    for chunk in x.chunks(512) {
        for (idx, &v) in chunk.iter().enumerate() {
            raw_buf[8 * idx..8 * (idx + 1)].copy_from_slice(&v.to_le_bytes());
        }
        h.absorb(&raw_buf[..8 * chunk.len()]);
    }
}

/// Key-free Freivalds check of `C_q = A_q * B_q mod p61` with one `B61Ext5` probe derived from
/// `context_bind`, dims and every entry of `C_q`. Binds `C` only modulo `p61`.
pub fn freivalds_mod_p61_ext5(
    a_q: &[u64], b_q: &[u64], c_q: &[u64], m: usize, k: usize, n: usize, context_bind: &Digest,
) -> bool {
    if a_q.len() != m * k || b_q.len() != k * n || c_q.len() != m * n || c_q.iter().any(|&x| x >= P61) {
        return false;
    }
    let mut h = Ts::new(ds::FREIVALDS);
    h.absorb(context_bind).absorb_u32(m as u32).absorb_u32(k as u32).absorb_u32(n as u32);
    absorb_u64_matrix(&mut h, c_q);
    let v = sample_ext5_vec(&mut h.reader(), n);
    freivalds_leg_p61(a_q, b_q, c_q, m, k, n, &v)
}

/// Key-free Freivalds check of `C_q = A_q * B_q mod M61` with three independent `GF(M61)` probes derived
/// from `context_bind`, dims and every entry of `C_q`. Binds `C` only modulo `M61`.
pub fn freivalds_mod_m61_x3(
    a_q: &[u64], b_q: &[u64], c_q: &[u64], m: usize, k: usize, n: usize, context_bind: &Digest,
) -> bool {
    if a_q.len() != m * k || b_q.len() != k * n || c_q.len() != m * n || c_q.iter().any(|&x| x >= M61) {
        return false;
    }
    let mut h = Ts::new(ds::FREIVALDS);
    h.absorb(b"m61x3").absorb(context_bind).absorb_u32(m as u32).absorb_u32(k as u32).absorb_u32(n as u32);
    absorb_u64_matrix(&mut h, c_q);
    let mut rd = h.reader();
    let v: Vec<[u64; 3]> = (0..n).map(|_| std::array::from_fn(|_| rd.next_below(M61))).collect();
    freivalds_leg_m61(a_q, b_q, c_q, m, k, n, &v)
}

/// Range bound `K * a_abs_max * 127` on every honest entry of `X = A * W` (`None` on `u128` overflow).
pub fn integer_gemm_bound(k: usize, a_abs_max: u64) -> Option<u128> {
    (k as u128).checked_mul(a_abs_max as u128)?.checked_mul(W_ABS_MAX as u128)
}

/// Public integer settlement of `X = A * W` for centered `A` (`|a| <= a_abs_max`) and `INT8` `W`
/// (`|w| <= 127`), `X` given exactly as `i128`. Accepts iff every `|X_ij| <= K * a_abs_max * 127` and
/// Freivalds holds modulo both `p61` and `M61` under probes hashed from the whole claim.
#[allow(clippy::too_many_arguments)]
pub fn settle_integer_gemm(
    a: &[i64], w: &[i8], x: &[i128], m: usize, k: usize, n: usize, a_abs_max: u64, context_bind: &Digest,
) -> bool {
    if a.len() != m * k || w.len() != k * n || x.len() != m * n {
        return false;
    }
    let Some(bound) = integer_gemm_bound(k, a_abs_max) else {
        return false;
    };
    // `|X - A W| <= 2 * bound` must stay below `p61 * M61` for the two residues to pin the integer.
    if bound.checked_mul(2).is_none_or(|b2| b2 >= (P61 as u128) * (M61 as u128)) {
        return false;
    }
    if a.iter().any(|&v| v.unsigned_abs() > a_abs_max) || w.iter().any(|&v| v.unsigned_abs() as u64 > W_ABS_MAX) {
        return false;
    }
    if x.iter().any(|&v| v.unsigned_abs() > bound) {
        return false;
    }

    let mut h = Ts::new(ds::FREIVALDS);
    h.absorb(b"dark-pouw/integer-gemm-settlement/v1").absorb(context_bind);
    h.absorb_u64(m as u64).absorb_u64(k as u64).absorb_u64(n as u64).absorb_u64(a_abs_max);
    h.absorb(&bound.to_le_bytes()).absorb_u64(P61).absorb_u64(M61);
    let mut raw_buf = [0u8; 4096];
    for chunk in x.chunks(256) {
        for (idx, &v) in chunk.iter().enumerate() {
            raw_buf[16 * idx..16 * (idx + 1)].copy_from_slice(&v.to_le_bytes());
        }
        h.absorb(&raw_buf[..16 * chunk.len()]);
    }
    let mut rd = h.reader();
    let v_p61 = sample_ext5_vec(&mut rd, n);
    let v_m61: Vec<[u64; 3]> = (0..n).map(|_| std::array::from_fn(|_| rd.next_below(M61))).collect();

    let res = |vals: &[i64], p: u64| -> Vec<u64> { vals.iter().map(|&v| v.rem_euclid(p as i64) as u64).collect() };
    let res8 = |vals: &[i8], p: u64| -> Vec<u64> { vals.iter().map(|&v| (v as i64).rem_euclid(p as i64) as u64).collect() };
    let res128 = |vals: &[i128], p: u64| -> Vec<u64> { vals.iter().map(|&v| v.rem_euclid(p as i128) as u64).collect() };

    freivalds_leg_p61(&res(a, P61), &res8(w, P61), &res128(x, P61), m, k, n, &v_p61)
        && freivalds_leg_m61(&res(a, M61), &res8(w, M61), &res128(x, M61), m, k, n, &v_m61)
}
