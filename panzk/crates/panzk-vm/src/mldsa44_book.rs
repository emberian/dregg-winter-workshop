// SPDX-License-Identifier: AGPL-3.0-or-later
//! Prover arena builder for `PanZk.Zkvm.MlDsa44Book` (FIPS 204 ML-DSA-44 verification
//! in 16 SemVM regions: 9 shared verbatim with `MlDsaBook`, 7 specialized to ML-DSA-44).
//!
//! Every word laid here is read-only advice checked by `sig44Prog` and its subregions;
//! any invalid key, message, signature, or witness halts the SemVM run.

use dsig_field::keccak::keccak_f;
use dsig_mldsa::fips204::{
    self, MLDSA_D, MLDSA_N, MLDSA_Q, MlDsaLevel, Poly256,
};
use dsig_mldsa::keccak::Shake256;

/// Cell offsets inside one ML-DSA-44 signature arena (matching `MlDsa44Book/Program.lean`).
pub const A_KEY: usize = 0;
pub const A_MU: usize = 86;
pub const A_HASH: usize = 104;
pub const A_W1: usize = 108;
pub const A_HALVES: usize = 168;
pub const A_POLY: usize = 216;
pub const A_MATRIX: usize = 15_192;
pub const A_OUT: usize = 17_240;
pub const A_HINTS: usize = 18_528;
/// Total two-word cells of one ML-DSA-44 signature arena (`sig44Cells`).
pub const SIG44_CELLS: usize = 19_040;

const LAYERS: usize = 9 * 128;
const SQUEEZED: usize = 11;
const STOP: u64 = 1 << 63;
const K: usize = 4;
const L: usize = 4;
const Q: u64 = MLDSA_Q as u64;

fn fold(x: u64) -> u64 {
    let hi = x >> 23;
    (x ^ (hi << 23)) + (hi << 13) - hi
}

fn reduce(x: u64) -> u64 {
    fold(fold(fold(x)))
}

fn le(b: &[u8]) -> impl Iterator<Item = u64> + '_ {
    b.chunks(8).map(|c| {
        let mut w = [0u8; 8];
        w[..c.len()].copy_from_slice(c);
        u64::from_le_bytes(w)
    })
}

struct Laid<'a> {
    w: Vec<u64>,
    roots: &'a [u64; 256],
}

impl Laid<'_> {
    fn words(&mut self, cell: usize, l: impl IntoIterator<Item = u64>) {
        for (i, x) in l.into_iter().enumerate() {
            self.w[2 * cell + i] = x;
        }
    }

    fn sponge(&mut self, mut st: [u64; 25], blocks: Option<usize>, n: usize, out: usize) {
        for i in 0..n {
            if let Some(cell) = blocks {
                for j in 0..17 {
                    st[j] ^= self.w[2 * cell + 17 * i + j];
                }
            }
            keccak_f(&mut st);
            self.words(A_OUT + out + SQUEEZED * i, st[..21].iter().copied());
        }
    }

    fn transform(&mut self, t: usize, a: impl Fn(usize) -> u64) {
        let base = A_POLY + LAYERS * t;
        for i in 0..128 {
            self.words(base + i, [a(i), a(i + 128)]);
        }
        for l in 0..8 {
            let (from, to) = (2 * (base + 128 * l), 2 * (base + 128 * (l + 1)));
            for i in 0..128 {
                let m = (i & ((1 << l) - 1)) | (1 << l);
                let root = self.roots[if m < 128 { 2 * m } else { 2 * (m - 128) + 1 }];
                let (x, t_val) = (self.w[from + 2 * i], reduce(root * self.w[from + 2 * i + 1]));
                let place = |j: usize| to + 2 * (j % 128) + j / 128;
                self.w[place(2 * i)] = x + t_val;
                self.w[place(2 * i + 1)] = x + 3 * Q - t_val;
            }
        }
    }
}

/// Check that `RejNTTPoly` fits in 6 SHAKE128 blocks (`expandProg`) and
/// `SampleInBall` fits in 2 SHAKE256 blocks (`ballProg`).
fn fits_fixed_shake_prefix(rho: &[u8; 32], c_tilde: &[u8]) -> bool {
    for r in 0..K {
        for s in 0..L {
            let mut st = [0u64; 25];
            for (i, w) in le(rho).enumerate() {
                st[i] = w;
            }
            st[4] = (s as u64) | ((r as u64) << 8) | 0x1F_0000;
            st[20] = STOP;
            let mut count = 0usize;
            for _ in 0..6 {
                keccak_f(&mut st);
                let mut blk = [0u8; 168];
                for j in 0..21 {
                    blk[8 * j..8 * j + 8].copy_from_slice(&st[j].to_le_bytes());
                }
                for chunk in blk.chunks_exact(3) {
                    let v = (chunk[0] as u32) | ((chunk[1] as u32) << 8) | (((chunk[2] & 0x7F) as u32) << 16);
                    if v < MLDSA_Q {
                        count += 1;
                        if count == MLDSA_N {
                            break;
                        }
                    }
                }
                if count == MLDSA_N {
                    break;
                }
            }
            if count < MLDSA_N {
                return false;
            }
        }
    }
    let mut st = [0u64; 25];
    for (i, w) in le(c_tilde).enumerate() {
        st[i] = w;
    }
    st[4] = 0x1F;
    st[16] = STOP;
    let mut buf = [0u8; 272];
    for blk in 0..2 {
        keccak_f(&mut st);
        for j in 0..17 {
            buf[136 * blk + 8 * j..136 * blk + 8 * j + 8].copy_from_slice(&st[j].to_le_bytes());
        }
    }
    let mut idx = 256 - 39;
    for &b in &buf[8..] {
        if (b as usize) <= idx {
            idx += 1;
            if idx == 256 {
                break;
            }
        }
    }
    idx == 256
}

/// Lay the 19,040-cell (`38,080`-word) ML-DSA-44 verification arena checked by
/// `PanZk.Zkvm.MlDsa44Book.sig44Prog`, returning `(arena_words, n_mu_blocks)` where
/// `n_mu_blocks ∈ {1, 2}` is the number of 136-byte SHAKE256 blocks for `tr || M'`.
///
/// Supports any pure FIPS 204 `(msg, ctx)` with `ctx.len() <= 255` and
/// `64 + 2 + ctx.len() + msg.len() < 272` (so `tr || 0x00 || |ctx| || ctx || msg` fits
/// in 1 or 2 SHAKE256 rate blocks, covering all directory contexts and 50-byte statements).
pub fn lay44(
    pk: &[u8],
    msg: &[u8],
    ctx: &[u8],
    sig: &[u8],
    roots: &[u64; 256],
) -> Option<(Vec<u64>, u64)> {
    if msg.len().saturating_add(ctx.len()) >= 2 * 136 - 66
        || !fips204::ml_dsa_verify(MlDsaLevel::MlDsa44, pk, msg, ctx, sig)
    {
        return None;
    }
    comparison_arena(pk, msg, ctx, sig, roots)
}

/// Advice for a refusal. This is never a successful signature witness.
/// A child must bind all signature bytes to the upload and check the
/// indicated condition. An unsupported proof shape supplies no refusal.
#[derive(Debug)]
pub enum Refusal44 {
    HintEncoding,
    ZNorm { row: usize, coefficient: usize },
    Challenge { arena: Vec<u64>, mu_blocks: u64 },
}

/// Only a demonstrated failure is a refusal. In particular, failure to
/// construct a fixed-size sponge trace is not evidence of a bad signature.
pub fn refusal44(pk: &[u8], msg: &[u8], ctx: &[u8], sig: &[u8]) -> Option<Refusal44> {
    let level = MlDsaLevel::MlDsa44;
    let params = level.params();
    if pk.len() != params.pk_bytes || sig.len() != params.sig_bytes || ctx.len() > 255
        || msg.len().saturating_add(ctx.len()) >= 2 * 136 - 66
        || fips204::ml_dsa_verify(level, pk, msg, ctx, sig)
    {
        return None;
    }
    let Some((_, z, _)) = fips204::sig_decode(&params, sig) else {
        return Some(Refusal44::HintEncoding);
    };
    let bound = params.gamma1 - params.beta;
    for (row, p) in z.iter().enumerate() {
        if let Some(coefficient) = p.coeffs.iter().position(|&v| v.min(MLDSA_Q - v) >= bound) {
            return Some(Refusal44::ZNorm { row, coefficient });
        }
    }
    let (arena, mu_blocks) = comparison_arena(pk, msg, ctx, sig, &crate::mldsa_book::roots())?;
    let output = 2 * (A_OUT + 198);
    let input = 2 * A_HASH;
    (arena[output..output + 4] != arena[input..input + 4])
        .then_some(Refusal44::Challenge { arena, mu_blocks })
}

fn comparison_arena(
    pk: &[u8],
    msg: &[u8],
    ctx: &[u8],
    sig: &[u8],
    roots: &[u64; 256],
) -> Option<(Vec<u64>, u64)> {
    let params = MlDsaLevel::MlDsa44.params();
    if pk.len() != params.pk_bytes || sig.len() != params.sig_bytes || ctx.len() > 255 {
        return None;
    }
    let mut m_prime = Vec::with_capacity(2 + ctx.len() + msg.len());
    m_prime.push(0u8);
    m_prime.push(ctx.len() as u8);
    m_prime.extend_from_slice(ctx);
    m_prime.extend_from_slice(msg);
    let mu_len = 64 + m_prime.len();
    let n_mu_blocks = mu_len / 136 + 1;
    if !(1..=2).contains(&n_mu_blocks) {
        return None;
    }
    let (rho, t1) = fips204::pk_decode(&params, pk)?;
    let (c_tilde, z, hints) = fips204::sig_decode(&params, sig)?;
    if !fits_fixed_shake_prefix(&rho, &c_tilde) {
        return None;
    }
    // Check ||z||_inf < gamma1 - beta and hint weight <= omega.
    let bound = params.gamma1 - params.beta;
    if z.iter().any(|p| p.inf_norm() >= bound) {
        return None;
    }
    let hint_wt: usize = hints.iter().flat_map(|r| r.iter()).map(|&b| b as usize).sum();
    if hint_wt > params.omega {
        return None;
    }

    // Recompute tr, mu, A_hat, c, w_approx, w1.
    let mut tr = [0u8; 64];
    let mut xof = Shake256::new();
    xof.absorb(pk);
    xof.finalize(0x1f);
    xof.squeeze(&mut tr);

    let mut mu = [0u8; 64];
    let mut xof_mu = Shake256::new();
    xof_mu.absorb(&tr);
    xof_mu.absorb(&m_prime);
    xof_mu.finalize(0x1f);
    xof_mu.squeeze(&mut mu);

    let a_hat = fips204::expand_a_ntt(&params, &rho);
    let c_poly = fips204::sample_in_ball(&c_tilde, params.tau);
    let mut c_ntt = c_poly.clone();
    c_ntt.ntt();

    let mut z_ntt = z.clone();
    for p in &mut z_ntt {
        p.ntt();
    }
    let az = fips204::mat_vec_mul_ntt(&a_hat, &z_ntt);

    let mut w_approx = Vec::with_capacity(K);
    let mut w1 = Vec::with_capacity(K);
    for r in 0..K {
        let mut t1_scaled = Poly256::zero();
        for j in 0..MLDSA_N {
            t1_scaled.coeffs[j] = (t1[r].coeffs[j] << MLDSA_D) % MLDSA_Q;
        }
        t1_scaled.ntt();
        let ct = c_ntt.pointwise_mul(&t1_scaled);
        let mut w_r = az[r].sub(&ct);
        w_r.inv_ntt();
        let mut w1_r = Poly256::zero();
        for j in 0..MLDSA_N {
            w1_r.coeffs[j] = fips204::use_hint(hints[r][j], w_r.coeffs[j], params.gamma2);
        }
        w_approx.push(w_r);
        w1.push(w1_r);
    }
    let w1_bytes = fips204::w1_encode(&params, &w1);
    debug_assert_eq!(w1_bytes.len(), 768);

    // Lay arena words matching `MlDsa44Book/Program.lean`.
    let mut a = Laid { w: vec![0u64; 2 * SIG44_CELLS], roots };

    // 1. pk (1312 B = 164 words) + SHAKE256 pad to 10 blocks (170 words) -> tr at A_OUT + 99
    a.words(A_KEY, le(pk));
    a.w[2 * A_KEY + 164] = 0x1F;
    a.w[2 * A_KEY + 169] = STOP;
    a.sponge([0; 25], Some(A_KEY), 10, 0);

    // 2. tr || M' + SHAKE256 pad at A_MU (1 or 2 blocks = 17 or 34 words) -> mu at A_OUT + 110 (+11 if 2 blocks)
    let mut mu_padded = vec![0u8; 136 * n_mu_blocks];
    mu_padded[..64].copy_from_slice(&tr);
    mu_padded[64..64 + m_prime.len()].copy_from_slice(&m_prime);
    let pad_pos = 64 + m_prime.len();
    if pad_pos == 136 * n_mu_blocks - 1 {
        mu_padded[pad_pos] = 0x9F;
    } else {
        mu_padded[pad_pos] = 0x1F;
        mu_padded[136 * n_mu_blocks - 1] = 0x80;
    }
    a.words(A_MU, le(&mu_padded));
    a.sponge([0; 25], Some(A_MU), n_mu_blocks, 110);

    // 3. Polynomials (13 total): z[0..4], c, t1[0..4], w[0..4]
    for (t, zp) in z.iter().enumerate() {
        a.transform(t, |j| {
            let v = zp.coeffs[j] as i64;
            let centered = if v <= (MLDSA_Q as i64) / 2 { v } else { v - MLDSA_Q as i64 };
            (MLDSA_Q as i64 + centered) as u64
        });
    }
    a.transform(L, |j| c_poly.coeffs[j] as u64);
    for (r, t1p) in t1.iter().enumerate() {
        a.transform(L + 1 + r, |j| (t1p.coeffs[j] as u64) << MLDSA_D);
    }
    for (r, wp) in w_approx.iter().enumerate() {
        a.transform(L + 1 + K + r, |j| wp.coeffs[j] as u64);
    }

    // 4. Hints, w1 by halves, and mu || w1Encode44 (832 B = 104 words -> 7 SHAKE256 blocks = 119 words)
    for r in 0..K {
        for j in 0..MLDSA_N {
            let (half, i) = (j / 128, j % 128);
            a.w[2 * (A_HINTS + 128 * r + i) + half] = hints[r][j] as u64;
        }
        let row_bytes = &w1_bytes[192 * r..192 * (r + 1)];
        for b in 0..12 {
            let lo_w = u64::from_le_bytes(row_bytes[8 * b..8 * b + 8].try_into().unwrap());
            let hi_w = u64::from_le_bytes(row_bytes[96 + 8 * b..96 + 8 * b + 8].try_into().unwrap());
            a.w[2 * (A_HALVES + 12 * r + b)] = lo_w;
            a.w[2 * (A_HALVES + 12 * r + b) + 1] = hi_w;
        }
    }
    a.words(A_W1, le(&mu));
    a.words(A_W1 + 4, le(&w1_bytes));
    a.w[2 * A_W1 + 104] = 0x1F;
    a.w[2 * A_W1 + 118] = STOP;
    a.sponge([0; 25], Some(A_W1), 7, 132);

    // 5. c_tilde (32 B = 4 words) and 2-block SampleInBall stream
    a.words(A_HASH, le(&c_tilde));
    let mut st = [0u64; 25];
    for (i, w) in le(&c_tilde).enumerate() {
        st[i] = w;
    }
    st[4] = 0x1F;
    st[16] = STOP;
    a.sponge(st, None, 2, 209);

    // 6. ExpandA44 (16 matrix polys, 6 SHAKE128 blocks each)
    for (r, row) in a_hat.iter().enumerate() {
        for (j, p) in row.iter().enumerate() {
            let n = L * r + j;
            let mut st = [0u64; 25];
            for (i, w) in le(&rho).enumerate() {
                st[i] = w;
            }
            st[4] = (j as u64) | ((r as u64) << 8) | 0x1F_0000;
            st[20] = STOP;
            a.sponge(st, None, 6, 231 + 6 * SQUEEZED * n);
            for i in 0..128 {
                a.words(A_MATRIX + 128 * n + i, [p.coeffs[i] as u64, p.coeffs[i + 128] as u64]);
            }
        }
    }

    Some((a.w, n_mu_blocks as u64))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_verified_certificate_has_no_refusal() {
        let (pk, sk) = fips204::ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[0x43; 32]);
        let (msg, ctx) = (&[9; 50][..], &b"DRGDIR/SPUB/v3"[..]);
        let sig = fips204::ml_dsa_sign_deterministic(&sk, msg, ctx).unwrap();
        let roots = crate::mldsa_book::roots();
        assert!(lay44(&pk, msg, ctx, &sig, &roots).is_some());
        assert!(refusal44(&pk, msg, ctx, &sig).is_none());

        let other = &[8; 50];
        assert!(lay44(&pk, other, ctx, &sig, &roots).is_none());
        assert!(matches!(refusal44(&pk, other, ctx, &sig), Some(Refusal44::Challenge { .. })));
        let mut malformed = sig.clone();
        *malformed.last_mut().unwrap() = 81;
        assert!(matches!(refusal44(&pk, msg, ctx, &malformed), Some(Refusal44::HintEncoding)));
        let mut large = sig.clone();
        large[32..35].fill(0);
        assert!(matches!(refusal44(&pk, msg, ctx, &large), Some(Refusal44::ZNorm { row: 0, coefficient: 0 })));
        assert!(refusal44(&pk, msg, ctx, &sig[1..]).is_none());
        assert!(refusal44(&pk, &[0; 300], ctx, &sig).is_none());
    }
}
