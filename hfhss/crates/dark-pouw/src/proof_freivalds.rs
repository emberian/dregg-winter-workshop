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
//!   `Q_H / M61^3 < Q_H * 2^-182`. `lean/Hfhss/SettlementSoundness.lean` mechanizes the per-tuple bound over these probes:
//!   the `B61Ext5` leg is five base-field probes (`add` and `scale_base` act coordinatewise), `M61` is prime
//!   (`m61_is_prime`), and a wrong `X` inside the range bound passes both legs with probability at most
//!   `1/M61^3 < 2^-182` (`settle_integer_gemm_sound`). The hash-to-uniform step is not mechanized.
//! - `freivalds_mod_p61_ext5` binds only `C mod p61`. It is sound on its own only where decryption itself
//!   is modulo `p61` (Tier-2); every path that decrypts modulo a different modulus must settle with
//!   `settle_integer_gemm`.

use crate::field::Prime;
use crate::par::par_map;
use crate::pouw::*;
use crate::xof::{ds, merkle_verify, Digest, FieldStream, Ts};
use hfhss_benches::{add_p61, reduce_p61_u128, B61Ext5, P61};

pub use hfhss_wire::fp61::M61;
pub use hfhss_wire::pouw::{tile_arith_fits, WinningTileProof, W_ABS_MAX};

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
    if d.m == 0 || !d.m.is_multiple_of(SUB_R) || t >= primes.len() || i >= d.row_tiles() || l >= d.k / r || j >= d.n / r || su >= d.strips_in_tile(i) || sv >= subs {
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
    let leaves = primes.len() * (d.strips_a_per_plane() + d.strips_b_per_plane());
    let idx_a = t * d.strips_a_per_plane() + d.a_strip_index(i, l, su);
    let idx_b = primes.len() * d.strips_a_per_plane() + t * d.strips_b_per_plane() + (l * (d.n / r) + j) * subs + sv;
    if !merkle_verify(&h.root, strip_leaf_hash(b'A', t, i, l, su, &pf.a_strip), idx_a, &pf.a_path, leaves)
        || !merkle_verify(&h.root, strip_leaf_hash(b'B', t, l, j, sv, &pf.b_strip), idx_b, &pf.b_path, leaves)
    {
        return false;
    }
    let sums = noised_subtile_sums(h, t, i, l, j, su, sv, r, &f, &pf.a_strip, &pf.b_strip);
    sums.iter().zip(&pf.m_sub).all(|(&s, &m)| s % (f.p as u128) == m as u128)
}


fn sample_ext5_vec(st: &mut FieldStream, len: usize) -> Vec<B61Ext5> {
    (0..len).map(|_| st.next_ext5()).collect()
}

fn sample_m61x3_vec(st: &mut FieldStream, len: usize) -> Vec<[u64; 3]> {
    (0..len).map(|_| std::array::from_fn(|_| st.next_below(M61))).collect()
}

pub(crate) use hfhss_wire::fp61::{
    add_m61, reduce_m61_u128, res_i128_m61, res_i128_p61, small_res,
};

#[inline(always)]
fn identity_res(x: u64) -> u64 {
    x
}

/// `mat * v` over `B61Ext5`, `res` mapping each entry to its residue `< p61`. Every product is below
/// `p61^2 < 2^122`, so 64 of them accumulate in `u128` limbs before one reduction per limb.
fn matvec_p61_ext5<E: Copy + Sync>(
    mat: &[E], rows: usize, cols: usize, v: &[B61Ext5], res: impl Fn(E) -> u64 + Sync,
) -> Vec<B61Ext5> {
    assert_eq!(mat.len(), rows * cols);
    assert_eq!(v.len(), cols);
    par_map(rows, |i| {
        let row = &mat[i * cols..(i + 1) * cols];
        let mut total = [0u64; 5];
        for (rchunk, vchunk) in row.chunks(64).zip(v.chunks(64)) {
            let mut acc = [0u128; 5];
            for (&e, vx) in rchunk.iter().zip(vchunk) {
                let su = res(e) as u128;
                for (dst, &limb) in acc.iter_mut().zip(&vx.0) {
                    *dst += su * (limb.value() as u128);
                }
            }
            for (tot_l, &acc_l) in total.iter_mut().zip(&acc) {
                *tot_l = add_p61(*tot_l, reduce_p61_u128(acc_l));
            }
        }
        B61Ext5::from_raw_u64s(total).expect("canonical reduced limbs")
    })
}

/// `rows x 3` product of a matrix (`res` mapping entries to residues `< M61`) with three independent probe
/// columns over `GF(M61)`; same lazy 64-term `u128` accumulation as [`matvec_p61_ext5`].
fn matvec_m61_x3<E: Copy + Sync>(
    mat: &[E], rows: usize, cols: usize, v: &[[u64; 3]], res: impl Fn(E) -> u64 + Sync,
) -> Vec<[u64; 3]> {
    assert_eq!(mat.len(), rows * cols);
    assert_eq!(v.len(), cols);
    par_map(rows, |i| {
        let row = &mat[i * cols..(i + 1) * cols];
        let mut total = [0u64; 3];
        for (rchunk, vchunk) in row.chunks(64).zip(v.chunks(64)) {
            let mut acc = [0u128; 3];
            for (&e, vx) in rchunk.iter().zip(vchunk) {
                let su = res(e) as u128;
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

/// `A * (B * v) == C * v` over `B61Ext5`; `ra`, `rb`, `rc` map entries to residues `< p61`.
#[allow(clippy::too_many_arguments)]
fn freivalds_leg_p61<A: Copy + Sync, B: Copy + Sync, C: Copy + Sync>(
    a: &[A], b: &[B], c: &[C], m: usize, k: usize, n: usize, v: &[B61Ext5],
    ra: impl Fn(A) -> u64 + Sync, rb: impl Fn(B) -> u64 + Sync, rc: impl Fn(C) -> u64 + Sync,
) -> bool {
    let bv = matvec_p61_ext5(b, k, n, v, rb);
    matvec_p61_ext5(a, m, k, &bv, ra) == matvec_p61_ext5(c, m, n, v, rc)
}

/// `A * (B * v) == C * v` over `GF(M61)^3`; `ra`, `rb`, `rc` map entries to residues `< M61`.
#[allow(clippy::too_many_arguments)]
fn freivalds_leg_m61<A: Copy + Sync, B: Copy + Sync, C: Copy + Sync>(
    a: &[A], b: &[B], c: &[C], m: usize, k: usize, n: usize, v: &[[u64; 3]],
    ra: impl Fn(A) -> u64 + Sync, rb: impl Fn(B) -> u64 + Sync, rc: impl Fn(C) -> u64 + Sync,
) -> bool {
    let bv = matvec_m61_x3(b, k, n, v, rb);
    matvec_m61_x3(a, m, k, &bv, ra) == matvec_m61_x3(c, m, n, v, rc)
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
/// `context_bind`, dims and all three matrices. Binds `C` only modulo `p61`. Entries must be residues.
pub fn freivalds_mod_p61_ext5(
    a_q: &[u64], b_q: &[u64], c_q: &[u64], m: usize, k: usize, n: usize, context_bind: &Digest,
) -> bool {
    if m.checked_mul(k) != Some(a_q.len()) || k.checked_mul(n) != Some(b_q.len()) || m.checked_mul(n) != Some(c_q.len()) {
        return false;
    }
    if a_q.iter().chain(b_q).chain(c_q).any(|&x| x >= P61) {
        return false;
    }
    let mut h = Ts::new(ds::FREIVALDS);
    h.absorb(context_bind).absorb_u32(m as u32).absorb_u32(k as u32).absorb_u32(n as u32);
    h.absorb(&residue_operand_digest(a_q, m, k)).absorb(&residue_operand_digest(b_q, k, n));
    absorb_u64_matrix(&mut h, c_q);
    let v = sample_ext5_vec(&mut h.reader(), n);
    freivalds_leg_p61(a_q, b_q, c_q, m, k, n, &v, identity_res, identity_res, identity_res)
}

/// Key-free Freivalds check of `C_q = A_q * B_q mod M61` with three independent `GF(M61)` probes derived
/// from `context_bind`, dims and all three matrices. Binds `C` only modulo `M61`. Entries must be residues.
pub fn freivalds_mod_m61_x3(
    a_q: &[u64], b_q: &[u64], c_q: &[u64], m: usize, k: usize, n: usize, context_bind: &Digest,
) -> bool {
    if m.checked_mul(k) != Some(a_q.len()) || k.checked_mul(n) != Some(b_q.len()) || m.checked_mul(n) != Some(c_q.len()) {
        return false;
    }
    if a_q.iter().chain(b_q).chain(c_q).any(|&x| x >= M61) {
        return false;
    }
    let mut h = Ts::new(ds::FREIVALDS);
    h.absorb(b"m61x3").absorb(context_bind).absorb_u32(m as u32).absorb_u32(k as u32).absorb_u32(n as u32);
    h.absorb(&operand_digest(b'M', a_q, m, k, 8, |v| v)).absorb(&operand_digest(b'M', b_q, k, n, 8, |v| v));
    absorb_u64_matrix(&mut h, c_q);
    let v = sample_m61x3_vec(&mut h.reader(), n);
    freivalds_leg_m61(a_q, b_q, c_q, m, k, n, &v, identity_res, identity_res, identity_res)
}

// ---------------------------------------------------------------------------------------------------------
// Statement digests and the settlement token
// ---------------------------------------------------------------------------------------------------------

/// Entries per leaf of the operand tree hash (leaves are hashed in parallel, then their digests in order).
const OPERAND_LEAF_ENTRIES: usize = 1 << 16;
const OPERAND_PACK: usize = 512;

pub use hfhss_wire::pouw::settlement::operand_width;

/// Tree digest of a `rows x cols` operand, each entry packed into its low `width` bytes (`word(e)` is its
/// two's-complement `u64`). Injective for a fixed `(tag, width, rows, cols)` whenever every entry fits.
fn operand_digest<E: Copy + Sync>(
    tag: u8, vals: &[E], rows: usize, cols: usize, width: usize, word: impl Fn(E) -> u64 + Sync,
) -> Digest {
    assert_eq!(vals.len(), rows * cols);
    assert!((1..=8).contains(&width));
    let leaves = par_map(vals.len().div_ceil(OPERAND_LEAF_ENTRIES), |li| {
        let chunk = &vals[li * OPERAND_LEAF_ENTRIES..((li + 1) * OPERAND_LEAF_ENTRIES).min(vals.len())];
        let mut h = Ts::new(ds::FREIVALDS);
        h.absorb(b"dark-pouw/operand-leaf/v1").absorb(&[tag]).absorb_u64(li as u64);
        // Each entry writes 8 bytes at `width`-byte stride; the next entry overwrites the spill.
        let mut buf = [0u8; OPERAND_PACK * 8 + 8];
        for sub in chunk.chunks(OPERAND_PACK) {
            for (i, &e) in sub.iter().enumerate() {
                buf[i * width..i * width + 8].copy_from_slice(&word(e).to_le_bytes());
            }
            h.absorb(&buf[..sub.len() * width]);
        }
        h.digest()
    });
    let mut h = Ts::new(ds::FREIVALDS);
    h.absorb(b"dark-pouw/operand/v1").absorb(&[tag, width as u8]).absorb_u64(rows as u64).absorb_u64(cols as u64);
    for d in &leaves {
        h.absorb(d);
    }
    h.digest()
}

/// Digest of a centered left operand (`rows x cols`, every `|a| <= abs_max`), `operand_width(abs_max)` bytes per entry.
pub fn signed_operand_digest(a: &[i64], rows: usize, cols: usize, abs_max: u64) -> Digest {
    assert!(a.iter().all(|&v| v.unsigned_abs() <= abs_max), "operand entry outside |a| <= {abs_max}");
    operand_digest(b'A', a, rows, cols, operand_width(abs_max), |v| v as u64)
}

/// Digest of an `INT8` weight (`rows x cols`), one byte per entry.
pub fn weight_digest_i8(w: &[i8], rows: usize, cols: usize) -> Digest {
    operand_digest(b'W', w, rows, cols, 1, |v| v as u8 as u64)
}

/// Digest of a residue left operand (`rows x cols`, every entry `< p61`), eight bytes per entry.
pub fn residue_operand_digest(a: &[u64], rows: usize, cols: usize) -> Digest {
    assert!(a.iter().all(|&v| v < P61), "operand entry is not a residue modulo p61");
    operand_digest(b'R', a, rows, cols, 8, |v| v)
}

/// Digest of a `GF(M31)` left operand (`rows x cols`, every entry `< M31`), four bytes per entry.
pub fn m31_operand_digest(a: &[u32], rows: usize, cols: usize) -> Digest {
    const P31: u32 = ((1u64 << 31) - 1) as u32;
    assert!(a.iter().all(|&v| v < P31), "operand entry is not a residue modulo M31");
    operand_digest(b'3', a, rows, cols, 4, |v| v as u64)
}

/// Digest of an exact integer product `X` (`rows x cols`, `i128` entries, sixteen little-endian bytes each).
pub fn integer_output_digest(x: &[i128], rows: usize, cols: usize) -> Digest {
    assert_eq!(x.len(), rows * cols);
    let mut h = Ts::new(ds::FREIVALDS);
    h.absorb(b"dark-pouw/integer-output/v1").absorb_u64(rows as u64).absorb_u64(cols as u64);
    let mut raw_buf = [0u8; 4096];
    for chunk in x.chunks(256) {
        for (idx, &v) in chunk.iter().enumerate() {
            raw_buf[16 * idx..16 * (idx + 1)].copy_from_slice(&v.to_le_bytes());
        }
        h.absorb(&raw_buf[..16 * chunk.len()]);
    }
    h.digest()
}

/// Digest of a residue output `C` modulo `p61` (`rows x cols`), eight bytes per entry.
pub fn residue_output_digest(c: &[u64], rows: usize, cols: usize) -> Digest {
    operand_digest(b'C', c, rows, cols, 8, |v| v)
}

/// Digest of a `GF(M31)` output `Y` (`rows x cols`), four bytes per entry.
pub fn m31_output_digest(y: &[u32], rows: usize, cols: usize) -> Digest {
    operand_digest(b'Y', y, rows, cols, 4, |v| v as u64)
}

/// Which relation a settlement checked.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SettledRelation {
    /// `X = A * W` over `Z` ([`settle_integer_gemm`]).
    IntegerGemm,
    /// `B_c * W = Y5 + Q5 * Z` over `Z` (`bonsai_ternary_pouw::settle_q5_lift`).
    Q5Lift,
    /// `C = A * W mod p61` ([`settle_gemm_mod_p61`]); binds the product only modulo `p61`.
    GemmModP61,
    /// `Y = B * W mod M31` ([`settle_gemm_mod_m31`]); public key-free 6-probe (`> 185`-bit) `M31` settlement.
    GemmModM31,
}

/// What one settlement established: the product of the operands with these digests, shapes and range,
/// under `context`. All three digests are computed by the settlement from the operands and the output it
/// checked. `a_abs_max` bounds `|a|` (for [`SettledRelation::GemmModP61`] the entries are residues `<= p61 - 1`).
///
/// `output_digest` commits the settled output, per relation:
/// - [`SettledRelation::IntegerGemm`]: [`integer_output_digest`] of `X`;
/// - [`SettledRelation::GemmModP61`]: [`residue_output_digest`] of `C`;
/// - [`SettledRelation::GemmModM31`]: [`m31_output_digest`] of `Y`;
/// - [`SettledRelation::Q5Lift`]: `bonsai_ternary_pouw::q5_lift_output_digest`, which commits `Y5 mod Q5`
///   positionally against the settled rows of `B_c` through the exact SHA-256 row / output Merkle roots that
///   `dreggference-col-dispute` `PTJ1` ix-0 / ix-1 accept, so a single-column dispute opening can be checked
///   against the settlement without the full matrices.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SettledStatement {
    pub relation: SettledRelation,
    pub m: usize,
    pub k: usize,
    pub n: usize,
    pub a_abs_max: u64,
    pub a_digest: Digest,
    pub w_digest: Digest,
    pub output_digest: Digest,
    pub context: Digest,
}

/// Unforgeable evidence that `value` passed public settlement for `statement`.
///
/// Distributed decryption takes `&Settled<_>`, never a bare product, so custodians only ever decrypt a value
/// whose integer relation to the ciphertext was checked first (the verify-before-decrypt order of
/// ePrint 2026/3039). Decryption also compares the statement with its own ciphertext and weight hints.
///
/// Fields are private, there is no `Clone`, and the only constructor is crate-private. Crate invariant:
/// `Settled::issue` is called only by [`settle_integer_gemm`], [`settle_gemm_mod_p61`],
/// `bonsai_ternary_pouw::settle_q5_lift`, and `zero_custodian_pouw::ClientSettledSketch::settle` (a client-private
/// check under secret probes, whose token only its own client uses), each after every check passed.
///
/// ```
/// use dark_pouw::proof_freivalds::{settle_integer_gemm, Settled};
/// let (a, w, x) = (vec![3i64, -2], vec![5i8, 7], vec![3i128 * 5 - 2 * 7]);
/// let s: Settled<Vec<i128>> = settle_integer_gemm(&a, &w, &x, 1, 2, 1, 3, &[0u8; 32]).unwrap();
/// assert_eq!(s.value(), &x);
/// assert!(settle_integer_gemm(&a, &w, &[x[0] + 1], 1, 2, 1, 3, &[0u8; 32]).is_none());
/// ```
///
/// Outside the crate a token cannot be built from parts:
/// ```compile_fail,E0451
/// use dark_pouw::proof_freivalds::{Settled, SettledStatement};
/// fn forge(value: Vec<i128>, statement: SettledStatement) -> Settled<Vec<i128>> {
///     Settled { value, statement }
/// }
/// ```
/// nor through the crate-private constructor:
/// ```compile_fail,E0624
/// use dark_pouw::proof_freivalds::{Settled, SettledStatement};
/// fn forge(value: Vec<i128>, statement: SettledStatement) -> Settled<Vec<i128>> {
///     Settled::issue(value, statement)
/// }
/// ```
/// nor duplicated:
/// ```compile_fail,E0277
/// use dark_pouw::proof_freivalds::Settled;
/// fn dup(s: &Settled<Vec<i128>>) -> Settled<Vec<i128>> {
///     <Settled<Vec<i128>> as Clone>::clone(s)
/// }
/// ```
pub struct Settled<T> {
    value: T,
    statement: SettledStatement,
}

impl<T> Settled<T> {
    /// See the type-level invariant: only the three settlement functions call this, on success.
    pub(crate) fn issue(value: T, statement: SettledStatement) -> Self {
        Self { value, statement }
    }

    pub fn value(&self) -> &T {
        &self.value
    }

    pub fn statement(&self) -> &SettledStatement {
        &self.statement
    }

    pub fn into_value(self) -> T {
        self.value
    }
}

impl<T> std::fmt::Debug for Settled<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Settled").field("statement", &self.statement).finish_non_exhaustive()
    }
}

/// Why a distributed decryption refused a settlement token.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SettlementMismatch {
    /// Rows, inner or output dimension, or the operand range differ from what is being decrypted.
    Shape,
    /// The settled left operand is not this ciphertext.
    Ciphertext,
    /// The settled weight is not the one the custodian hints were computed from.
    Weight,
}

// ---------------------------------------------------------------------------------------------------------
// Integer settlement
// ---------------------------------------------------------------------------------------------------------

/// Range bound `K * a_abs_max * 127` on every honest entry of `X = A * W` (`None` on `u128` overflow).
pub fn integer_gemm_bound(k: usize, a_abs_max: u64) -> Option<u128> {
    (k as u128).checked_mul(a_abs_max as u128)?.checked_mul(W_ABS_MAX as u128)
}

/// Fiat-Shamir probes of one integer settlement: hashed from the statement (context and both operand
/// digests), dims, range bound, both primes and every entry of `X`.
fn integer_gemm_probes(st: &SettledStatement, bound: u128, x: &[i128]) -> (Vec<B61Ext5>, Vec<[u64; 3]>) {
    let mut h = Ts::new(ds::FREIVALDS);
    h.absorb(b"dark-pouw/integer-gemm-settlement/v2").absorb(&st.context).absorb(&st.a_digest).absorb(&st.w_digest);
    h.absorb_u64(st.m as u64).absorb_u64(st.k as u64).absorb_u64(st.n as u64).absorb_u64(st.a_abs_max);
    h.absorb(&bound.to_le_bytes()).absorb_u64(P61).absorb_u64(M61);
    let mut raw_buf = [0u8; 4096];
    for chunk in x.chunks(256) {
        for (idx, &v) in chunk.iter().enumerate() {
            raw_buf[16 * idx..16 * (idx + 1)].copy_from_slice(&v.to_le_bytes());
        }
        h.absorb(&raw_buf[..16 * chunk.len()]);
    }
    let mut rd = h.reader();
    let v_p61 = sample_ext5_vec(&mut rd, st.n);
    (v_p61, sample_m61x3_vec(&mut rd, st.n))
}

/// Public integer settlement of `X = A * W` for centered `A` (`|a| <= a_abs_max < p61`) and `INT8` `W`
/// (`|w| <= 127`), `X` given exactly as `i128`. Succeeds iff every `|X_ij| <= K * a_abs_max * 127` and
/// Freivalds holds modulo both `p61` and `M61` under probes hashed from the statement (`context_bind` and the
/// digests of `A` and `W` computed here) and all of `X`. On success returns the settled `X` as a token.
#[allow(clippy::too_many_arguments)]
pub fn settle_integer_gemm(
    a: &[i64], w: &[i8], x: &[i128], m: usize, k: usize, n: usize, a_abs_max: u64, context_bind: &Digest,
) -> Option<Settled<Vec<i128>>> {
    if a.len() != m * k || w.len() != k * n || x.len() != m * n {
        return None;
    }
    // `|a| < p61 < M61` keeps both residue maps of `A` a single conditional add.
    if a_abs_max >= P61 {
        return None;
    }
    let bound = integer_gemm_bound(k, a_abs_max)?;
    // `|X - A W| <= 2 * bound` must stay below `p61 * M61` for the two residues to pin the integer.
    if bound.checked_mul(2).is_none_or(|b2| b2 >= (P61 as u128) * (M61 as u128)) {
        return None;
    }
    if a.iter().any(|&v| v.unsigned_abs() > a_abs_max) || w.iter().any(|&v| v.unsigned_abs() as u64 > W_ABS_MAX) {
        return None;
    }
    if x.iter().any(|&v| v.unsigned_abs() > bound) {
        return None;
    }
    let statement = SettledStatement {
        relation: SettledRelation::IntegerGemm,
        m, k, n, a_abs_max,
        a_digest: signed_operand_digest(a, m, k, a_abs_max),
        w_digest: weight_digest_i8(w, k, n),
        output_digest: integer_output_digest(x, m, n),
        context: *context_bind,
    };
    let (v_p61, v_m61) = integer_gemm_probes(&statement, bound, x);
    let ok = freivalds_leg_p61(a, w, x, m, k, n, &v_p61, |e| small_res(e, P61), |e: i8| small_res(e as i64, P61), res_i128_p61)
        && freivalds_leg_m61(a, w, x, m, k, n, &v_m61, |e| small_res(e, M61), |e: i8| small_res(e as i64, M61), res_i128_m61);
    ok.then(|| Settled::issue(x.to_vec(), statement))
}

/// Public settlement of `C = A * W mod p61` for residue `A` (`< p61`), `INT8` `W` (`|w| <= 127`) and residue `C`,
/// with one `B61Ext5` probe hashed from the statement (`context_bind` and the digests of `A` and `W` computed
/// here) and all of `C`. Binds `C` only modulo `p61`: sound for decryption only where decryption is itself
/// modulo `p61` (Tier-2).
#[allow(clippy::too_many_arguments)]
pub fn settle_gemm_mod_p61(
    a_q: &[u64], w: &[i8], c_q: &[u64], m: usize, k: usize, n: usize, context_bind: &Digest,
) -> Option<Settled<Vec<u64>>> {
    if a_q.len() != m * k || w.len() != k * n || c_q.len() != m * n {
        return None;
    }
    if a_q.iter().chain(c_q).any(|&v| v >= P61) || w.iter().any(|&v| v.unsigned_abs() as u64 > W_ABS_MAX) {
        return None;
    }
    let statement = SettledStatement {
        relation: SettledRelation::GemmModP61,
        m, k, n, a_abs_max: P61 - 1,
        a_digest: residue_operand_digest(a_q, m, k),
        w_digest: weight_digest_i8(w, k, n),
        output_digest: residue_output_digest(c_q, m, n),
        context: *context_bind,
    };
    let mut h = Ts::new(ds::FREIVALDS);
    h.absorb(b"dark-pouw/gemm-mod-p61-settlement/v1").absorb(context_bind).absorb(&statement.a_digest).absorb(&statement.w_digest);
    h.absorb_u64(m as u64).absorb_u64(k as u64).absorb_u64(n as u64).absorb_u64(P61);
    absorb_u64_matrix(&mut h, c_q);
    let v = sample_ext5_vec(&mut h.reader(), n);
    freivalds_leg_p61(a_q, w, c_q, m, k, n, &v, identity_res, |e: i8| small_res(e as i64, P61), identity_res)
        .then(|| Settled::issue(c_q.to_vec(), statement))
}

const M31_U64: u64 = (1u64 << 31) - 1;
const M31_PROBES: usize = 6; // M31^6 > 2^185.9 soundness per Fiat-Shamir query

#[inline(always)]
fn red_m31(x: u64) -> u64 {
    let r = (x & M31_U64) + (x >> 31);
    let r = (r & M31_U64) + (r >> 31);
    if r >= M31_U64 { r - M31_U64 } else { r }
}

#[inline(always)]
fn red_m31_i64(x: i64) -> u64 {
    let r = red_m31(x.unsigned_abs());
    if x < 0 && r != 0 { M31_U64 - r } else { r }
}

fn m31_settlement_probes(st: &SettledStatement, y_m31: &[u32]) -> Vec<[u32; M31_PROBES]> {
    let mut h = Ts::new(ds::FREIVALDS);
    h.absorb(b"dark-pouw/gemm-mod-m31-settlement/v1")
        .absorb(&st.context)
        .absorb(&st.a_digest)
        .absorb(&st.w_digest)
        .absorb_u64(st.m as u64)
        .absorb_u64(st.k as u64)
        .absorb_u64(st.n as u64)
        .absorb_u64(M31_U64);
    let mut raw_buf = [0u8; 4096];
    for chunk in y_m31.chunks(1024) {
        for (idx, &v) in chunk.iter().enumerate() {
            raw_buf[4 * idx..4 * (idx + 1)].copy_from_slice(&v.to_le_bytes());
        }
        h.absorb(&raw_buf[..4 * chunk.len()]);
    }
    let mut rd = h.reader();
    (0..st.n).map(|_| std::array::from_fn(|_| rd.next_below(M31_U64) as u32)).collect()
}

/// Public key-free Freivalds settlement of `Y = B * W mod M31` for `B in [0, M31)^{m x k}`,
/// `INT8` `W in [-127, 127]^{k x n}`, and `Y in [0, M31)^{m x n}`.
///
/// Absorbs the full committed `(B, W, Y)` transcript (`context_bind`, `m31_operand_digest(B)`,
/// `weight_digest_i8(W)`, dims, modulus `M31`, and every entry of `Y`) **before** deriving
/// `6` independent `GF(M31)` challenges (`err <= M31^-6 < 2^-185`), returning an unforgeable
/// [`Settled<Vec<u32>>`] token strictly before any secret custodian share or probe key is touched.
pub fn settle_gemm_mod_m31(
    b_m31: &[u32], w: &[i8], y_m31: &[u32], m: usize, k: usize, n: usize, context_bind: &Digest,
) -> Option<Settled<Vec<u32>>> {
    if m.checked_mul(k) != Some(b_m31.len()) || k.checked_mul(n) != Some(w.len()) || m.checked_mul(n) != Some(y_m31.len()) {
        return None;
    }
    if b_m31.iter().chain(y_m31).any(|&v| v as u64 >= M31_U64) || w.iter().any(|&v| v.unsigned_abs() as u64 > W_ABS_MAX) {
        return None;
    }
    let statement = SettledStatement {
        relation: SettledRelation::GemmModM31,
        m, k, n, a_abs_max: M31_U64 - 1,
        a_digest: m31_operand_digest(b_m31, m, k),
        w_digest: weight_digest_i8(w, k, n),
        output_digest: m31_output_digest(y_m31, m, n),
        context: *context_bind,
    };
    let v = m31_settlement_probes(&statement, y_m31);
    let wv: Vec<[u64; M31_PROBES]> = par_map(k, |kk| {
        let row = &w[kk * n..(kk + 1) * n];
        let mut acc = [0i128; M31_PROBES];
        for (&wv_ij, vx) in row.iter().zip(&v) {
            let s = wv_ij as i128;
            for l in 0..M31_PROBES {
                acc[l] += s * (vx[l] as i128);
            }
        }
        std::array::from_fn(|l| {
            let mag = (acc[l].unsigned_abs() % M31_U64 as u128) as u64;
            if acc[l] < 0 && mag != 0 { M31_U64 - mag } else { mag }
        })
    });
    let rows_ok = par_map(m, |i| {
        let brow = &b_m31[i * k..(i + 1) * k];
        let yrow = &y_m31[i * n..(i + 1) * n];
        let mut lhs = [0u128; M31_PROBES];
        for (&bv, wvx) in brow.iter().zip(&wv) {
            let b = bv as u128;
            for l in 0..M31_PROBES {
                lhs[l] += b * (wvx[l] as u128);
            }
        }
        let mut rhs = [0u128; M31_PROBES];
        for (&yv, vx) in yrow.iter().zip(&v) {
            let y = yv as u128;
            for l in 0..M31_PROBES {
                rhs[l] += y * (vx[l] as u128);
            }
        }
        (0..M31_PROBES).all(|l| (lhs[l] % M31_U64 as u128) == (rhs[l] % M31_U64 as u128))
    });
    let _ = red_m31_i64;
    rows_ok.into_iter().all(|ok| ok).then(|| Settled::issue(y_m31.to_vec(), statement))
}

/// Exact `A * W` over `Z` for centered `|a| < 2^47` and `INT8` `W` (an honest miner's integer output), through one
/// signed 24-bit limb GEMM: `a = a_hi * 2^24 + a_lo`, `0 <= a_lo < 2^24`, `|a_hi| <= 2^23`.
pub fn exact_int_gemm(a: &[i64], w: &[i8], m: usize, k: usize, n: usize) -> Vec<i128> {
    assert_eq!(a.len(), m * k);
    assert_eq!(w.len(), k * n);
    assert!(a.iter().all(|&v| v.unsigned_abs() < 1 << 47), "exact_int_gemm needs |a| < 2^47");
    assert!((k as u128) << (24 + 7) < 1 << 63, "limb sums overflow i64");
    let mut at = vec![0i32; 2 * m * k];
    for (r, row) in a.chunks_exact(k.max(1)).enumerate() {
        for (c, &v) in row.iter().enumerate() {
            at[c * 2 * m + r] = (v & 0xFF_FFFF) as i32;
            at[c * 2 * m + m + r] = (v >> 24) as i32;
        }
    }
    let c: Vec<i64> = crate::limb_gemm::gemm_at_w(&at, 2 * m, k, w, n);
    (0..m * n).map(|idx| c[idx] as i128 + ((c[m * n + idx] as i128) << 24)).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use hfhss_benches::SplitMix64;

    #[test]
    fn m61_transcript_accepts_its_full_residue_range() {
        assert!(freivalds_mod_m61_x3(&[M61 - 1], &[M61 - 1], &[1], 1, 1, 1, &[0; 32]));
        assert!(!freivalds_mod_m61_x3(&[M61 - 1], &[M61 - 2], &[1], 1, 1, 1, &[0; 32]));
    }

    /// Residue materialization and `scale_base` fold that the lazy kernels replaced (reference only).
    fn old_res(vals: &[i64], p: u64) -> Vec<u64> {
        vals.iter().map(|&v| v.rem_euclid(p as i64) as u64).collect()
    }
    fn old_res8(vals: &[i8], p: u64) -> Vec<u64> {
        vals.iter().map(|&v| (v as i64).rem_euclid(p as i64) as u64).collect()
    }
    fn old_res128(vals: &[i128], p: u64) -> Vec<u64> {
        vals.iter().map(|&v| v.rem_euclid(p as i128) as u64).collect()
    }
    fn old_fold_p61(a_q: &[u64], m: usize, k: usize, bv: &[B61Ext5]) -> Vec<B61Ext5> {
        (0..m).map(|i| a_q[i * k..(i + 1) * k].iter().zip(bv).fold(B61Ext5::ZERO, |t, (&s, b)| t + b.mul_base_u64(s))).collect()
    }

    fn rand_case(seed: u64, m: usize, k: usize, n: usize, a_abs_max: u64) -> (Vec<i64>, Vec<i8>, Vec<i128>) {
        let mut rng = SplitMix64::new(seed);
        let mut a: Vec<i64> = (0..m * k).map(|_| (rng.next_u64() % (2 * a_abs_max + 1)) as i64 - a_abs_max as i64).collect();
        let mut w: Vec<i8> = (0..k * n).map(|_| ((rng.next_u64() % 255) as i16 - 127) as i8).collect();
        // Range edges.
        a[0] = a_abs_max as i64;
        a[1] = -(a_abs_max as i64);
        a[2] = 0;
        w[0] = 127;
        w[1] = -127;
        w[2] = 0;
        let x = (0..m * n).map(|idx| (0..k).map(|l| a[(idx / n) * k + l] as i128 * w[l * n + idx % n] as i128).sum()).collect();
        (a, w, x)
    }

    #[test]
    fn lazy_residue_kernels_match_materialized_rem_euclid_formula() {
        let (m, k, n) = (37usize, 131usize, 70usize);
        for (seed, a_abs_max) in [(1u64, (1u64 << 46) + 12345), (2, P61 - 1), (3, 1)] {
            let (a, w, mut x) = rand_case(seed, m, k, n, a_abs_max);
            let bound = integer_gemm_bound(k, a_abs_max).unwrap();
            x[3] = bound as i128;
            x[4] = -(bound as i128);
            x[5] = x[5] + P61 as i128;
            let mut t = Ts::new(ds::FREIVALDS);
            t.absorb_u64(seed);
            let mut rd = t.reader();
            let (vp, vm) = (sample_ext5_vec(&mut rd, n), sample_m61x3_vec(&mut rd, n));

            let (a_p, w_p, x_p) = (old_res(&a, P61), old_res8(&w, P61), old_res128(&x, P61));
            let wv_old = matvec_p61_ext5(&w_p, k, n, &vp, identity_res);
            let wv_new = matvec_p61_ext5(&w, k, n, &vp, |e: i8| small_res(e as i64, P61));
            assert_eq!(wv_new, wv_old);
            assert_eq!(matvec_p61_ext5(&a, m, k, &wv_new, |e| small_res(e, P61)), old_fold_p61(&a_p, m, k, &wv_old));
            assert_eq!(matvec_p61_ext5(&x, m, n, &vp, res_i128_p61), matvec_p61_ext5(&x_p, m, n, &vp, identity_res));

            let (a_m, w_m, x_m) = (old_res(&a, M61), old_res8(&w, M61), old_res128(&x, M61));
            let wm_old = matvec_m61_x3(&w_m, k, n, &vm, identity_res);
            assert_eq!(matvec_m61_x3(&w, k, n, &vm, |e: i8| small_res(e as i64, M61)), wm_old);
            assert_eq!(matvec_m61_x3(&a, m, k, &wm_old, |e| small_res(e, M61)), matvec_m61_x3(&a_m, m, k, &wm_old, identity_res));
            assert_eq!(matvec_m61_x3(&x, m, n, &vm, res_i128_m61), matvec_m61_x3(&x_m, m, n, &vm, identity_res));
            for &v in &x {
                assert_eq!(res_i128_p61(v), v.rem_euclid(P61 as i128) as u64);
                assert_eq!(res_i128_m61(v), v.rem_euclid(M61 as i128) as u64);
            }
        }
    }

    #[test]
    fn operand_width_and_digest_pack_exactly() {
        assert_eq!(operand_width(crate::subring_ct_pt::Q_PT6 / 2), 6);
        assert_eq!(operand_width(crate::bonsai_ternary_pouw::H5), 5);
        assert_eq!(operand_width(127), 1);
        assert_eq!(operand_width(128), 2);
        assert_eq!(operand_width(0), 1);
        assert_eq!(operand_width(u64::MAX), 8);
        // Leaf boundaries and the packing spill: one entry changed anywhere changes the digest; a reshape too.
        let len = OPERAND_LEAF_ENTRIES + 3;
        let a: Vec<i64> = (0..len as i64).map(|i| (i * 7919) % 255 - 127).collect();
        let d0 = signed_operand_digest(&a, 1, len, 127);
        for idx in [0, OPERAND_PACK - 1, OPERAND_PACK, OPERAND_LEAF_ENTRIES - 1, OPERAND_LEAF_ENTRIES, len - 1] {
            let mut b = a.clone();
            b[idx] = if b[idx] == 127 { -127 } else { b[idx] + 1 };
            assert_ne!(signed_operand_digest(&b, 1, len, 127), d0, "entry {idx}");
        }
        assert_ne!(signed_operand_digest(&a, len, 1, 127), d0);
        assert_ne!(signed_operand_digest(&a, 1, len, 128), d0);
        let w: Vec<i8> = a.iter().map(|&v| v as i8).collect();
        assert_ne!(weight_digest_i8(&w, 1, len), d0);
    }

    /// Falsifier H1: the Freivalds probes are functions of `(A, W)`, so a correct `X` settles only for the operands
    /// it was computed from. A changed `A` or `W` entry, with `X` held fixed, is rejected, and each one moves the
    /// challenge itself.
    #[test]
    fn rejects_integer_settlement_challenge_binds_operands() {
        let (m, k, n) = (24usize, 96usize, 40usize);
        let a_abs_max = crate::subring_ct_pt::Q_PT6 / 2;
        let (a, w, x) = rand_case(0xB1, m, k, n, a_abs_max);
        let ctx = [0x5Au8; 32];
        assert_eq!(exact_int_gemm(&a, &w, m, k, n), x);
        let honest = settle_integer_gemm(&a, &w, &x, m, k, n, a_abs_max, &ctx).expect("honest product settles");
        let st = *honest.statement();
        assert_eq!((st.m, st.k, st.n, st.a_abs_max, st.context), (m, k, n, a_abs_max, ctx));
        assert_eq!(st.a_digest, signed_operand_digest(&a, m, k, a_abs_max));
        assert_eq!(st.w_digest, weight_digest_i8(&w, k, n));
        assert_eq!(st.output_digest, integer_output_digest(&x, m, n));
        assert_eq!(honest.value(), &x);

        let mut a_bad = a.clone();
        a_bad[5 * k + 17] += if a_bad[5 * k + 17] > 0 { -1 } else { 1 };
        let mut w_bad = w.clone();
        w_bad[9 * n + 3] = if w_bad[9 * n + 3] == 127 { 126 } else { w_bad[9 * n + 3] + 1 };
        assert!(settle_integer_gemm(&a_bad, &w, &x, m, k, n, a_abs_max, &ctx).is_none(), "modified A settled");
        assert!(settle_integer_gemm(&a, &w_bad, &x, m, k, n, a_abs_max, &ctx).is_none(), "modified W settled");

        let bound = integer_gemm_bound(k, a_abs_max).unwrap();
        let probes = |a: &[i64], w: &[i8]| {
            let s = SettledStatement {
                a_digest: signed_operand_digest(a, m, k, a_abs_max), w_digest: weight_digest_i8(w, k, n), ..st
            };
            integer_gemm_probes(&s, bound, &x)
        };
        let p0 = probes(&a, &w);
        for (label, p) in [("A", probes(&a_bad, &w)), ("W", probes(&a, &w_bad))] {
            assert_ne!(p.0, p0.0, "p61 probe ignores {label}");
            assert_ne!(p.1, p0.1, "M61 probes ignore {label}");
        }
    }

    /// Public `M31` Freivalds settlement absorbs full committed `(B, W, Y)` BEFORE deriving
    /// challenges, rejects any single-entry tamper in `B`, `W`, or `Y`, and moves the challenge.
    #[test]
    fn rejects_m31_settlement_challenge_binds_all_operands_and_output() {
        let (m, k, n) = (8usize, 32usize, 16usize);
        let mut rng = SplitMix64::new(0x3131);
        let b: Vec<u32> = (0..m * k).map(|_| (rng.next_u64() % M31_U64) as u32).collect();
        let w: Vec<i8> = (0..k * n).map(|_| ((rng.next_u64() % 255) as i16 - 127) as i8).collect();
        let y: Vec<u32> = (0..m * n)
            .map(|idx| {
                let (i, j) = (idx / n, idx % n);
                let acc: i128 = (0..k).map(|kk| b[i * k + kk] as i128 * w[kk * n + j] as i128).sum();
                acc.rem_euclid(M31_U64 as i128) as u32
            })
            .collect();
        let ctx = [0xC7u8; 32];
        let settled = settle_gemm_mod_m31(&b, &w, &y, m, k, n, &ctx).expect("honest M31 product settles");
        let st = *settled.statement();
        assert_eq!(st.relation, SettledRelation::GemmModM31);
        assert_eq!(st.a_digest, m31_operand_digest(&b, m, k));
        assert_eq!(st.w_digest, weight_digest_i8(&w, k, n));
        assert_eq!(st.output_digest, m31_output_digest(&y, m, n));

        let mut b_bad = b.clone();
        b_bad[3 * k + 7] = ((b_bad[3 * k + 7] as u64 + 1) % M31_U64) as u32;
        let mut w_bad = w.clone();
        w_bad[5 * n + 2] = if w_bad[5 * n + 2] == 127 { 126 } else { w_bad[5 * n + 2] + 1 };
        let mut y_bad = y.clone();
        y_bad[2 * n + 9] = ((y_bad[2 * n + 9] as u64 + 1) % M31_U64) as u32;

        assert!(settle_gemm_mod_m31(&b_bad, &w, &y, m, k, n, &ctx).is_none());
        assert!(settle_gemm_mod_m31(&b, &w_bad, &y, m, k, n, &ctx).is_none());
        assert!(settle_gemm_mod_m31(&b, &w, &y_bad, m, k, n, &ctx).is_none());

        let p0 = m31_settlement_probes(&st, &y);
        let st_b = SettledStatement { a_digest: m31_operand_digest(&b_bad, m, k), ..st };
        let st_w = SettledStatement { w_digest: weight_digest_i8(&w_bad, k, n), ..st };
        assert_ne!(m31_settlement_probes(&st_b, &y), p0, "M31 probe must absorb B");
        assert_ne!(m31_settlement_probes(&st_w, &y), p0, "M31 probe must absorb W");
        assert_ne!(m31_settlement_probes(&st, &y_bad), p0, "M31 probe must absorb Y");
    }
}
