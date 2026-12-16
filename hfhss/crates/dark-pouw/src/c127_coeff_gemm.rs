// SPDX-License-Identifier: AGPL-3.0-or-later
//! Plaintext-weight matrix products on C127 ciphertexts as one exact integer GEMM over ciphertext
//! coefficients (the reduction of Liu and Zhang that THEMIS, eprint 2026/2264 section 2.4, and Sylph,
//! arXiv 2601.18511, run on BLAS).
//!
//! Decryption `(b, a) -> b + a s (mod Q)` is `Z`-linear, so for an integer matrix `W` (`K x N_out`) and `K`
//! ciphertexts `ct_k = (b_k, a_k)` the pair `(sum_k W_kj b_k, sum_k W_kj a_k)` decrypts to
//! `sum_k W_kj (m_k + t e_k)`. Nothing in that touches the ring structure: no rotation, no key switch, no
//! NTT. Per RNS prime and per component it is the product of the `(points x K)` residue matrix with `W`, and
//! since an integer times a Montgomery residue is a Montgomery residue, it runs on the stored
//! evaluation-domain words as they are.
//!
//! What it needs from the layout is that the contraction index is the ciphertext index. The `ct x ct` operand
//! layout ([`C127CtCt::encode_x`]) puts 18 channels into the `W`-slots of one ciphertext, and mixing slots
//! takes slot rotations (key switches). The layout here ([`C127CtCt::encode_channels`]) gives every channel its
//! own ciphertext and uses all `18 n` positions of it (`W`-slot `l`, coefficient `X^x`) for tokens
//! `tok = l n + x`. A product then mixes whole ciphertexts, and the `18 n` positions ride along as a batch.
//!
//! Noise: the decrypted integer of output `j` is bounded by `||W_{:,j}||_1` times the input's bound; there is
//! no ring expansion factor, because an integer scalar acts on each coefficient alone. The message itself is
//! exact modulo `t` (so exact over the integers while `|X W| < t / 2`, or `t_0 t_1 / 2` across the two
//! plaintext-prime instances); that magnitude budget is the caller's.
//!
//! `lean/Hfhss/C127CoeffGemm.lean` proves the decryption statement and the arithmetic of the GPU kernel.

use crate::c127_bootstrap::{
    ct_flood_log2_w, garner_centered_exact, sample_bspline4_ct,
    validate_rns_ciphertext_well_formed, BigSigned8, IndCpaDBoundary,
};
use crate::c127_ctct_lora::{
    mod_gemm_abt, zeroize_slice, C127CtCt, C127Ring, KeyShape, KsKey, KsLayout, LoraShape, RVecCt, SecretKey,
    Shape, DEG_W,
};
use crate::compact_mlwe::SampleCapExceeded;
use crate::limb_gemm::gemm_at_w;
use crate::par::{par_chunks_mut, par_map};
use crate::xof::{ds, SeedSource, Ts};
use hfhss_benches::Mont64Ctx;
use std::collections::BTreeMap;
use std::f64::consts::PI;

/// Bits per limb of the CPU GEMM: a residue below `2^54` is `hi 2^27 + lo`.
const LIMB: u32 = 27;
/// Points per GEMM call: bounds the transposed limb operand at `K * 2 CH` words.
const CH: usize = 1024;

/// `K` channels, one `R`-ciphertext each, `t_tok <= 18 n` tokens per ciphertext ([`C127CtCt::encode_channels`]),
/// with a worst-case bound on every coefficient of the decrypted integer `m + t e` (centered modulo `Q`).
pub struct ChannelOperand {
    pub ct: RVecCt,
    pub t_tok: usize,
    pub coeff_bound: f64,
}

/// `out[j][i] = sum_k w[k][j] src[k][i] (mod p)` for residues `src` laid out `[k * rl + i]`, `w` row-major
/// `k x n_out`, output `[j * rl + i]`. Residues may be in Montgomery form: the map is linear.
///
/// For 30-bit primes (`p < 2^30`), each residue fits in a single signed `i32` limb (`|sum| <= K 2^30 128 < 2^63`
/// for `K < 2^26`), running in half the GEMM operations of the 54-bit two-limb split.
/// Wider primes (`p < 2^54`) split into two 27-bit limbs (`hi 2^27 + lo`) through one `i32 x i8 -> i64` GEMM
/// ([`gemm_at_w`]); `|sum| <= K 2^27 128 < 2^63` for `K < 2^29`.
pub fn coeff_gemm_residues(ctx: &Mont64Ctx, p: u64, src: &[u64], k: usize, rl: usize, w: &[i8], n_out: usize) -> Vec<u64> {
    assert_eq!(src.len(), k * rl);
    assert_eq!(w.len(), k * n_out);
    assert!(p < 1 << (2 * LIMB), "residues must fit two {LIMB}-bit limbs");
    if p < (1u64 << 30) && k < (1 << 25) {
        let mut out = vec![0u64; n_out * rl];
        let pi = p as i64;
        for p0 in (0..rl).step_by(CH) {
            let ch = CH.min(rl - p0);
            let mut at = vec![0i32; k * ch];
            par_chunks_mut(&mut at, ch, |kk, row| {
                let s = &src[kk * rl + p0..kk * rl + p0 + ch];
                for (i, &v) in s.iter().enumerate() {
                    debug_assert!(v < p);
                    row[i] = v as i32;
                }
            });
            let acc: Vec<i64> = gemm_at_w(&at, ch, k, w, n_out);
            par_chunks_mut(&mut out, rl, |jj, row| {
                for (i, d) in row[p0..p0 + ch].iter_mut().enumerate() {
                    *d = acc[i * n_out + jj].rem_euclid(pi) as u64;
                }
            });
        }
        return out;
    }
    assert!(k < 1 << 29, "the i64 limb sums need K < 2^29");
    let mask = (1u64 << LIMB) - 1;
    let two_l = ctx.to_mont(1 << LIMB);
    let mut out = vec![0u64; n_out * rl];
    for p0 in (0..rl).step_by(CH) {
        let ch = CH.min(rl - p0);
        let mut at = vec![0i32; k * 2 * ch];
        par_chunks_mut(&mut at, 2 * ch, |kk, row| {
            let s = &src[kk * rl + p0..kk * rl + p0 + ch];
            for (i, &v) in s.iter().enumerate() {
                debug_assert!(v < p);
                row[i] = (v & mask) as i32;
                row[ch + i] = (v >> LIMB) as i32;
            }
        });
        let acc: Vec<i64> = gemm_at_w(&at, 2 * ch, k, w, n_out);
        let pi = p as i64;
        par_chunks_mut(&mut out, rl, |jj, row| {
            for (i, d) in row[p0..p0 + ch].iter_mut().enumerate() {
                let lo = acc[i * n_out + jj].rem_euclid(pi) as u64;
                let hi = ctx.mul(acc[(ch + i) * n_out + jj].rem_euclid(pi) as u64, two_l);
                let s = lo + hi;
                *d = if s >= p { s - p } else { s };
            }
        });
    }
    out
}

/// `max_j sum_k |w_kj|`: the factor by which [`C127CtCt::matmul_plain`] multiplies the noise bound.
pub fn max_col_l1(w: &[i8], k: usize, n_out: usize) -> u64 {
    assert_eq!(w.len(), k * n_out);
    (0..n_out).map(|j| (0..k).map(|kk| w[kk * n_out + j].unsigned_abs() as u64).sum()).max().unwrap_or(0)
}

impl C127CtCt<'_> {
    /// Row-major `t_tok x k` integers to slot form `[kk][l][x]`: channel `kk` is ciphertext `kk`, token
    /// `tok = l n + x` is `W`-slot `l`, coefficient `X^x`.
    pub fn encode_channels(&self, x: &[i64], t_tok: usize, k: usize) -> Vec<i64> {
        let rl = self.ring.rlen();
        assert!(t_tok <= rl, "at most 18 n tokens per channel ciphertext");
        assert_eq!(x.len(), t_tok * k);
        let mut v = vec![0i64; k * rl];
        for tok in 0..t_tok {
            for kk in 0..k {
                v[kk * rl + tok] = x[tok * k + kk];
            }
        }
        v
    }

    /// Inverse of [`Self::encode_channels`] on decrypted slots.
    pub fn decode_channels(&self, slots: &[i64], t_tok: usize, k: usize) -> Vec<i64> {
        let rl = self.ring.rlen();
        assert_eq!(slots.len(), k * rl);
        (0..t_tok * k).map(|i| slots[(i % k) * rl + i / k]).collect()
    }

    /// Encrypts a `t_tok x k` int8 activation in the channel layout.
    pub fn encrypt_channels(&self, x: &[i8], t_tok: usize, k: usize, seeds: &SeedSource) -> ChannelOperand {
        let xi: Vec<i64> = x.iter().map(|&v| v as i64).collect();
        let ct = self.encrypt(&self.encode_channels(&xi, t_tok, k), k, seeds);
        ChannelOperand { ct, t_tok, coeff_bound: 1.5 * self.t() as f64 }
    }

    /// `X W` for a channel-layout operand `X` (`t_tok x K`) and a public integer matrix `W` (`K x n_out`,
    /// row-major): output ciphertext `j` is `sum_k W_kj ct_k`, componentwise, per RNS prime. Refused when the
    /// output's worst-case decrypted integer, `max_j ||W_{:,j}||_1` times the input's, does not stay below `Q / 2`.
    pub fn matmul_plain(&self, x: &ChannelOperand, w: &[i8], n_out: usize) -> Result<ChannelOperand, String> {
        let (k, rl) = (x.ct.k, self.ring.rlen());
        if w.len() != k * n_out {
            return Err(format!("weights hold {} entries, not K x n_out = {k} x {n_out}", w.len()));
        }
        let coeff_bound = max_col_l1(w, k, n_out) as f64 * x.coeff_bound;
        let lq = self.ring.log2_q(x.ct.b.len());
        if !(coeff_bound >= 0.0 && coeff_bound.log2() < lq - 1.0) {
            return Err(format!("output bound 2^{:.1} does not fit Q / 2 = 2^{:.1}", coeff_bound.log2(), lq - 1.0));
        }
        let gemm = |part: &Vec<Vec<u64>>| -> Vec<Vec<u64>> {
            (0..part.len())
                .map(|j| {
                    let pr = &self.ring.pr[j];
                    coeff_gemm_residues(pr.ctx(), pr.p, &part[j], k, rl, w, n_out)
                })
                .collect()
        };
        let ct = RVecCt { k: n_out, b: gemm(&x.ct.b), a: gemm(&x.ct.a), seed_a: None };
        Ok(ChannelOperand { ct, t_tok: x.t_tok, coeff_bound })
    }
}

/// The comparison path: `X W` with the operations the `ct x ct` pass already has. `X` is slot-packed
/// ([`C127CtCt::encode_x`]: `T <= n` tokens on `X`, channel `l k_1 + kk` in `W`-slot `l` of ciphertext `kk`) and
/// `W` enters as a plaintext right operand in the `encode_a` layout (row `l k_1 + kk` in slot `l` of operand
/// `kk`, column `z` at `Z^z`, `z < r <= n`). Per `(prime, slot)` the product is the `(2n x K_1) (K_1 x r)` GEMM
/// of [`C127CtCt::tensor_rank`]'s `c_0, c_1` columns (with no `a_v` there are no `c_2, c_3`), which leaves slot
/// `l` holding the partial product over that slot's channels; the trace over `W` (three hoisted key-switch
/// passes, [`C127CtCt::trace_w_rvec`]) sums the 18 partials. Output ciphertext `z` holds column `z` of `X W`
/// in every slot, tokens on `X`.
impl C127CtCt<'_> {
    /// `W` (`k_in x r`, row-major) as the right operand of [`Self::matmul_plain_slots`]: per prime, the
    /// `encode_a` slots lifted through the normal basis and slot-evaluated, `Z` left in coefficients
    /// (`[kk * 18 n + l n + z]`). Weights are fixed, so this is precomputed once.
    pub fn encode_plain_right(&self, w: &[i8], k_in: usize, r: usize) -> Vec<Vec<u64>> {
        let (n, rl) = (self.ring.n, self.ring.rlen());
        let sh = LoraShape::new(n, n, k_in, r, n);
        let slots = self.encode_a(w, &sh);
        let coeffs: Vec<Vec<i64>> = par_map(sh.k1, |kk| self.tm.encode(&slots[kk * rl..(kk + 1) * rl], n));
        (0..self.ring.l)
            .map(|j| {
                let pr = &self.ring.pr[j];
                let mut v: Vec<u64> = coeffs.iter().flatten().map(|&c| pr.from_i64(c)).collect();
                for blk in v.chunks_exact_mut(rl) {
                    pr.slot_apply(false, blk, n);
                }
                v
            })
            .collect()
    }

    /// The `c_0, c_1` part of `left (x) W` for a plaintext right operand from [`Self::encode_plain_right`]: `r`
    /// `R`-ciphertexts under `s_X`, slot `l` of ciphertext `z` holding `sum_kk x_{l k_1 + kk} W[l k_1 + kk][z]`.
    pub fn tensor_plain_rank(&self, left: &RVecCt, wz: &[Vec<u64>], r: usize) -> RVecCt {
        let ring = self.ring;
        let (n, rl, kdim) = (ring.n, ring.rlen(), left.k);
        let lv = left.b.len();
        assert!(r <= n && wz.len() == lv && wz.iter().all(|v| v.len() == kdim * rl));
        let (n2, rp) = (2 * n, r.next_multiple_of(4));
        let planes = par_map(lv * DEG_W, |jl| {
            let (j, l) = (jl / DEG_W, jl % DEG_W);
            let mut lm = vec![0u64; n2 * kdim];
            let mut rm = vec![0u64; rp * kdim];
            for kk in 0..kdim {
                let off = kk * rl + l * n;
                for x in 0..n {
                    lm[x * kdim + kk] = left.b[j][off + x];
                    lm[(n + x) * kdim + kk] = left.a[j][off + x];
                }
                for zz in 0..r {
                    rm[zz * kdim + kk] = wz[j][off + zz];
                }
            }
            let mut out = vec![0u64; n2 * rp];
            mod_gemm_abt(&ring.pr[j], &lm, &rm, n2, rp, kdim, &mut out);
            (j, l, out)
        });
        let mut c: [Vec<Vec<u64>>; 2] = std::array::from_fn(|_| vec![vec![0u64; r * rl]; lv]);
        for (j, l, out) in planes {
            for xp in 0..n2 {
                let (hx, x) = (xp / n, xp % n);
                for (zz, &v) in out[xp * rp..xp * rp + r].iter().enumerate() {
                    c[hx][j][zz * rl + l * n + x] = v;
                }
            }
        }
        let [b, a] = c;
        RVecCt { k: r, b, a, seed_a: None }
    }

    /// [`Self::tensor_plain_rank`] followed by the trace over `W`: `r <= n` columns of `X W`.
    pub fn matmul_plain_slots(&self, ct_x: &RVecCt, wz: &[Vec<u64>], r: usize) -> RVecCt {
        self.trace_w_rvec(&self.tensor_plain_rank(ct_x, wz, r))
    }
}

/// Positions per channel ciphertext at ring degree `n`.
pub fn tokens_per_ct(n: usize) -> usize {
    DEG_W * n
}

// ============================================================================
// Zero-TMod-lift Channel-Scalar Causal Convolution (Coefficient Mode)
// ============================================================================

impl C127CtCt<'_> {
    /// Per-channel causal 1D convolution on a coefficient-mode [`ChannelOperand`] (`tok = l * n + x`,
    /// 18 independent length-`n` token blocks per channel ciphertext), multiplying channel `c` by the
    /// `Z[X]` scalar polynomial `k_c(X) = sum_{tau < taps} kernels[c * taps + tau] X^tau`.
    ///
    /// Because `k_c(X)` lives in `Z[X]` (identical across all 18 `W`-slots, no `TMod::encode` lift into
    /// `+-t/2` and no `O_W` multiplication), there is **zero `TMod` blowup** and **zero `gamma_W = 239`
    /// ring-expansion factor**: each normal-basis plane convolves independently with noise multiplier
    /// strictly `max_c ||k_c||_1 <= taps * max|k|`.
    pub fn causal_conv_channel_coeff(
        &self,
        x: &ChannelOperand,
        kernels: &[i8],
        taps: usize,
        block_support: usize,
    ) -> Result<ChannelOperand, String> {
        let (n, rl, k) = (self.ring.n, self.ring.rlen(), x.ct.k);
        if taps == 0 || kernels.len() != k * taps {
            return Err(format!("kernels len {} != k * taps = {} * {taps}", kernels.len(), k));
        }
        if block_support + taps - 1 > n {
            return Err(format!("block_support + taps - 1 = {} exceeds n = {n} (negacyclic wrap)", block_support + taps - 1));
        }
        let max_l1 = (0..k)
            .map(|c| kernels[c * taps..(c + 1) * taps].iter().map(|&v| v.unsigned_abs() as u64).sum::<u64>())
            .max()
            .unwrap_or(0);
        let coeff_bound = (max_l1.max(1) as f64) * x.coeff_bound;
        let lq = self.ring.log2_q(x.ct.b.len());
        if !(coeff_bound >= 0.0 && coeff_bound.log2() < lq - 1.0) {
            return Err(format!("channel conv output bound 2^{:.1} exceeds Q / 2 = 2^{:.1}", coeff_bound.log2(), lq - 1.0));
        }
        let lv = x.ct.b.len();
        let (mut b, mut a) = (x.ct.b.clone(), x.ct.a.clone());
        for j in 0..lv {
            let pr = &self.ring.pr[j];
            // Evaluate `k_c(X)` in `Z_{p_j}[X]/(X^n + 1)` once per channel; `1 in O_W` evaluates to `1`
            // in every `W`-slot, so the same length-`n` NTT applies to all 18 `W`-slots of channel `c`.
            let k_eval: Vec<Vec<u64>> = par_map(k, |c| {
                let mut poly = vec![0u64; n];
                for tau in 0..taps {
                    poly[tau] = pr.from_i64(kernels[c * taps + tau] as i64);
                }
                pr.fntt.forward(&mut poly);
                poly
            });
            for part in [&mut b[j], &mut a[j]] {
                par_chunks_mut(part, rl, |c, ct_c| {
                    let ke = &k_eval[c];
                    for slot in ct_c.chunks_exact_mut(n) {
                        for (dst, &kv) in slot.iter_mut().zip(ke) {
                            *dst = pr.ctx().mul(*dst, kv);
                        }
                    }
                });
            }
        }
        Ok(ChannelOperand { ct: RVecCt { k, b, a, seed_a: None }, t_tok: x.t_tok, coeff_bound })
    }
}

// ============================================================================
// 30-Bit Leveled RNS-CKKS Token-Slot Encoder & Composable Server Engine
// ============================================================================

#[derive(Clone, Copy, Default)]
struct C64(f64, f64);

impl C64 {
    #[inline(always)]
    fn add(self, o: Self) -> Self {
        Self(self.0 + o.0, self.1 + o.1)
    }
    #[inline(always)]
    fn sub(self, o: Self) -> Self {
        Self(self.0 - o.0, self.1 - o.1)
    }
    #[inline(always)]
    fn mul(self, o: Self) -> Self {
        Self(self.0 * o.0 - self.1 * o.1, self.0 * o.1 + self.1 * o.0)
    }
    #[inline(always)]
    fn conj(self) -> Self {
        Self(self.0, -self.1)
    }
    #[inline(always)]
    fn scale(self, s: f64) -> Self {
        Self(self.0 * s, self.1 * s)
    }
}

fn pow_mod_u64(mut b: u64, mut e: u64, m: u64) -> u64 {
    let mut acc = 1 % m;
    b %= m;
    while e > 0 {
        if e & 1 == 1 {
            acc = ((acc as u128 * b as u128) % m as u128) as u64;
        }
        b = ((b as u128 * b as u128) % m as u128) as u64;
        e >>= 1;
    }
    acc
}

/// Complex canonical embedding encoder for `R = O_W[X]/(X^n + 1)` (`O_W = C_127^(7)`):
///
/// - The 18 Gaussian-period embeddings satisfy `Phi^* Phi = 127 I - 7 J` (eigenvalues 127 x 17 and 1 x 1),
///   giving closed-form `Phi^{-1}[w][l] = (conj(Phi[l][w]) - 7) / 127` with `||Phi^{-1}||_2 = 1.0`
///   (zero `t/2` blowup!).
/// - Complex conjugation pairs `(l, +5^j)` with `(l + 9, -5^j)` and `(l, -5^j)` with `(l + 9, +5^j)`
///   for `l in 0..9`, `j in 0..n/2`, yielding `18 * (n / 2) = 9 n` real token slots (`18` sequences of
///   length `n / 2`) per channel ciphertext.
/// - The single Galois automorphism `X -> X^{5^{-tau} mod 2n}` shifts ALL 18 sequences causally by `tau`
///   tokens simultaneously, and ring multiplication computes the exact token-wise Hadamard product across
///   all `9 n` token slots simultaneously.
pub struct C127CkksEncoder {
    pub n: usize,
    phi: [[C64; DEG_W]; DEG_W],
    phi_inv: [[C64; DEG_W]; DEG_W],
    /// Orbit root indices `k` in `0..n` where `2k + 1 = 5^j mod 2n` (`pos_k[j]`) and `-5^j mod 2n` (`neg_k[j]`).
    pos_k: Vec<usize>,
    neg_k: Vec<usize>,
    /// Precomputed negacyclic twist `exp(i * pi * idx / n)` and its conjugate.
    twist_fwd: Vec<C64>,
    twist_inv: Vec<C64>,
}

impl C127CkksEncoder {
    pub fn new(n: usize) -> Self {
        assert!(n.is_power_of_two() && n >= 4);
        let h7: [u64; 7] = std::array::from_fn(|i| (1u64 << i) % 127);
        let omega: [C64; DEG_W] = std::array::from_fn(|k| {
            let g = pow_mod_u64(3, k as u64, 127);
            let mut acc = C64(0.0, 0.0);
            for &h in &h7 {
                let ang = 2.0 * PI * (((g * h) % 127) as f64) / 127.0;
                acc = acc.add(C64(ang.cos(), ang.sin()));
            }
            acc
        });
        let phi: [[C64; DEG_W]; DEG_W] = std::array::from_fn(|l| std::array::from_fn(|w| omega[(l + w) % DEG_W]));
        // Exact analytic inverse: `(Phi^* Phi) = 127 I - 7 J` => `Phi^{-1}[w][l] = (conj(Phi[l][w]) - 7) / 127`.
        let phi_inv: [[C64; DEG_W]; DEG_W] = std::array::from_fn(|w| {
            std::array::from_fn(|l| {
                let c = phi[l][w].conj();
                C64((c.0 - 7.0) / 127.0, c.1 / 127.0)
            })
        });
        let half = n / 2;
        let two_n = 2 * n;
        let mut pos_k = Vec::with_capacity(half);
        let mut neg_k = Vec::with_capacity(half);
        let mut cur = 1usize;
        for _ in 0..half {
            pos_k.push((cur - 1) / 2);
            neg_k.push((two_n - cur - 1) / 2);
            cur = (cur * 5) % two_n;
        }
        let twist_fwd: Vec<C64> = (0..n)
            .map(|i| {
                let ang = PI * (i as f64) / (n as f64);
                C64(ang.cos(), ang.sin())
            })
            .collect();
        let twist_inv: Vec<C64> = twist_fwd.iter().map(|&c| c.conj()).collect();
        Self { n, phi, phi_inv, pos_k, neg_k, twist_fwd, twist_inv }
    }

    /// Number of real token slots per ciphertext (`18` sequences x `n / 2` tokens = `9 n`).
    pub fn slot_count(&self) -> usize {
        9 * self.n
    }

    /// Length of each of the `18` cyclic token sequences packed inside one ciphertext (`n / 2`).
    pub fn seq_cap(&self) -> usize {
        self.n / 2
    }

    /// Exact row `l_1` norm (`||Phi||_inf = sum_w |Phi[0][w]| ~ 42.815471`) of the forward `W`-embedding.
    pub fn phi_inf_norm(&self) -> f64 {
        self.phi[0].iter().map(|c| (c.0 * c.0 + c.1 * c.1).sqrt()).sum()
    }

    /// Exact row `l_1` norm (`||Phi^{-1}||_inf = sum_l |Phi^{-1}[0][l]| ~ 1.040010`) of the inverse `W`-embedding:
    /// for every `z in R`, `||z||_{coeff, inf} <= phi_inv_inf_norm() * ||tau(z)||_{slot, inf}`.
    pub fn phi_inv_inf_norm(&self) -> f64 {
        self.phi_inv[0].iter().map(|c| (c.0 * c.0 + c.1 * c.1).sqrt()).sum()
    }

    /// Exact canonical-embedding infinity norm `max_{l in 0..18, k in 0..n} |tau(coeffs)_{l, k}|`
    /// of a real coefficient polynomial `coeffs[w * n + i]`.
    pub fn canonical_inf_norm(&self, coeffs: &[f64]) -> f64 {
        let n = self.n;
        assert_eq!(coeffs.len(), DEG_W * n);
        let mut s = vec![C64::default(); DEG_W * n];
        for i in 0..n {
            for l in 0..DEG_W {
                let mut acc = C64::default();
                for w in 0..DEG_W {
                    acc = acc.add(self.phi[l][w].scale(coeffs[w * n + i]));
                }
                s[l * n + i] = acc.mul(self.twist_fwd[i]);
            }
        }
        for l in 0..DEG_W {
            Self::fft(&mut s[l * n..(l + 1) * n], false);
        }
        s.iter().map(|c| (c.0 * c.0 + c.1 * c.1).sqrt()).fold(0.0f64, f64::max)
    }

    /// Galois exponent `h = 5^{-tau} mod 2n` that shifts every sequence causally by `tau` tokens (`y[t] = x[t - tau]`).
    pub fn causal_shift_galois(&self, tau: usize) -> usize {
        let half = self.n / 2;
        let t = tau % half;
        let exp = (half - t) % half;
        pow_mod_u64(5, exp as u64, (2 * self.n) as u64) as usize
    }

    /// Radix-2 complex FFT (`inverse = false` evaluates `sum_j a[j] exp(+2pi i j k / n)`).
    fn fft(buf: &mut [C64], inverse: bool) {
        let n = buf.len();
        let mut j = 0usize;
        for i in 1..n {
            let mut bit = n >> 1;
            while j & bit != 0 {
                j ^= bit;
                bit >>= 1;
            }
            j ^= bit;
            if i < j {
                buf.swap(i, j);
            }
        }
        let sign = if inverse { -1.0 } else { 1.0 };
        let mut len = 2usize;
        while len <= n {
            let ang = sign * 2.0 * PI / (len as f64);
            let wlen = C64(ang.cos(), ang.sin());
            for start in (0..n).step_by(len) {
                let mut w = C64(1.0, 0.0);
                for k in 0..len / 2 {
                    let u = buf[start + k];
                    let v = buf[start + k + len / 2].mul(w);
                    buf[start + k] = u.add(v);
                    buf[start + k + len / 2] = u.sub(v);
                    w = w.mul(wlen);
                }
            }
            len <<= 1;
        }
        if inverse {
            let inv_n = 1.0 / (n as f64);
            for x in buf.iter_mut() {
                *x = x.scale(inv_n);
            }
        }
    }

    /// Encodes `9 n` real slots (`[seq * (n / 2) + tok]`, `seq in 0..18`, `tok in 0..n/2`) into `18 n`
    /// scaled integer polynomial coefficients `[w * n + i]` at scale `scale`.
    pub fn encode(&self, slots: &[f64], scale: f64) -> Vec<i128> {
        let (n, half) = (self.n, self.n / 2);
        assert_eq!(slots.len(), 9 * n);
        let mut s = vec![C64::default(); DEG_W * n];
        for l in 0..9 {
            let s_even = &slots[(2 * l) * half..(2 * l + 1) * half];
            let s_odd = &slots[(2 * l + 1) * half..(2 * l + 2) * half];
            for j in 0..half {
                let kp = self.pos_k[j];
                let kn = self.neg_k[j];
                s[l * n + kp] = C64(s_even[j], 0.0);
                s[(l + 9) * n + kn] = C64(s_even[j], 0.0);
                s[l * n + kn] = C64(s_odd[j], 0.0);
                s[(l + 9) * n + kp] = C64(s_odd[j], 0.0);
            }
        }
        // Inverse negacyclic DFT along each of the 18 `l` planes.
        for l in 0..DEG_W {
            let row = &mut s[l * n..(l + 1) * n];
            Self::fft(row, true);
            for (i, v) in row.iter_mut().enumerate() {
                *v = v.mul(self.twist_inv[i]);
            }
        }
        // Apply `Phi^{-1}` along `W` at each `X`-index `i`, take real part, round to integer at `scale`.
        let mut coeffs = vec![0i128; DEG_W * n];
        for i in 0..n {
            for w in 0..DEG_W {
                let mut acc = C64::default();
                for l in 0..DEG_W {
                    acc = acc.add(self.phi_inv[w][l].mul(s[l * n + i]));
                }
                debug_assert!(acc.1.abs() < 1e-6 * (1.0 + acc.0.abs()), "non-real canonical inverse: imag = {}", acc.1);
                coeffs[w * n + i] = (acc.0 * scale).round() as i128;
            }
        }
        coeffs
    }

    /// Decodes `18 n` real polynomial coefficients `[w * n + i]` (divided by `scale`) back into the `9 n`
    /// real token slots `[seq * (n / 2) + tok]`.
    pub fn decode(&self, coeffs: &[f64], scale: f64) -> Vec<f64> {
        let (n, half) = (self.n, self.n / 2);
        assert_eq!(coeffs.len(), DEG_W * n);
        let inv_scale = 1.0 / scale;
        let mut s = vec![C64::default(); DEG_W * n];
        for i in 0..n {
            for l in 0..DEG_W {
                let mut acc = C64::default();
                for w in 0..DEG_W {
                    acc = acc.add(self.phi[l][w].scale(coeffs[w * n + i] * inv_scale));
                }
                s[l * n + i] = acc.mul(self.twist_fwd[i]);
            }
        }
        for l in 0..DEG_W {
            Self::fft(&mut s[l * n..(l + 1) * n], false);
        }
        let mut out = vec![0.0f64; 9 * n];
        for l in 0..9 {
            for j in 0..half {
                out[(2 * l) * half + j] = s[l * n + self.pos_k[j]].0;
                out[(2 * l + 1) * half + j] = s[l * n + self.neg_k[j]].0;
            }
        }
        out
    }

    /// Causal mask vector of length `9 n`: `1.0` for `tau <= tok < seq_len` in every one of the 18
    /// sequences, and `0.0` elsewhere (kills wrap-around from cyclic Galois shift `X -> X^{5^{-tau}}`).
    pub fn causal_mask(&self, seq_len: usize, tau: usize) -> Vec<f64> {
        let half = self.n / 2;
        assert!(seq_len <= half);
        let mut m = vec![0.0f64; 9 * self.n];
        for seq in 0..DEG_W {
            for tok in tau..seq_len {
                m[seq * half + tok] = 1.0;
            }
        }
        m
    }
}

/// Evaluation keys for 30-bit leveled RNS-CKKS token-slot server execution: `s^2` relinearization key +
/// causal Galois shift keys `X -> X^{5^{-tau}}` for `tau in 1..max_taps` (`noise_mult = 1`, no `t` factor).
pub struct CkksServerKeys {
    pub layout: KsLayout,
    pub relin: KsKey,
    pub shift_keys: BTreeMap<usize, KsKey>,
}

pub(crate) fn switch_slot_error(ring: &C127Ring, key: &KsKey, phi_inf: f64, s_can: f64, lvl: usize) -> f64 {
    let digits = ring.ks_digit_log2(key, lvl, 1).exp2();
    ring.n as f64 * phi_inf * (key.rounding_factor() * (1.0 + s_can) + digits)
}

impl CkksServerKeys {
    pub fn gen(ring: &C127Ring, sk: &SecretKey, max_taps: usize, seeds: &SeedSource) -> Self {
        Self::try_gen(ring, sk, max_taps, seeds).expect("C127 server-key sample cap")
    }
    pub fn try_gen(ring: &C127Ring, sk: &SecretKey, max_taps: usize, seeds: &SeedSource) -> Result<Self, SampleCapExceeded> {
        let layout = KsLayout::per_prime(ring, ring.l);
        let samples = ring.rlen() as u128 * layout.groups.len() as u128 * max_taps.max(1) as u128;
        sk.charge_samples(u64::try_from(samples).unwrap_or(u64::MAX))?;
        let s2: Vec<Vec<u64>> = (0..ring.pr.len())
            .map(|j| sk.s_eval[j].iter().map(|&v| ring.pr[j].ctx().mul(v, v)).collect())
            .collect();
        let relin = KsKey::gen_layout_reserved(ring, sk, 1, &s2, KeyShape::R, layout.clone(), seeds, b"ckks30/relin");
        let enc = C127CkksEncoder::new(ring.n);
        let mut shift_keys = BTreeMap::new();
        for tau in 1..max_taps {
            let h = enc.causal_shift_galois(tau);
            let tgt = sk.automorphism(ring, h, 0);
            let label = format!("ckks30/shift/{tau}/{h}");
            shift_keys.insert(h, KsKey::gen_layout_reserved(ring, sk, 1, &tgt, KeyShape::R, layout.clone(), seeds, label.as_bytes()));
        }
        Ok(Self { layout, relin, shift_keys })
    }
}

/// Channel-major vector of `k` leveled 30-bit CKKS token-slot ciphertexts (`9 n` real token slots per
/// channel: `18` sequences x `n / 2` tokens), supporting `causal_conv_slots`, `matmul_plain`,
/// `bilinear_gate`, and `lora_branch` end to end on the server with zero client round-trips.
#[derive(Clone)]
pub struct CkksChannelCt {
    pub ct: RVecCt,
    pub seq_len: usize,
    pub scale: f64,
    /// Deterministic upper bound on unscaled canonical-embedding slot magnitude `||m||_{slot, inf}`.
    pub slot_msg_bound: f64,
    /// Deterministic upper bound on canonical-embedding error `||tau(e)||_{slot, inf}` (scaled units).
    /// Tracked directly in canonical slot space (`tau(a * b) = tau(a) ⊙ tau(b)` with factor `1.0`),
    /// avoiding artificial `slot -> coeff -> slot` expansion across layers!
    pub slot_err_bound: f64,
    /// Deterministic worst-case upper bound on coefficient-domain error `||e||_{coeff, inf}` (integer units).
    pub err_bound: f64,
    /// Public ring-dependent upper bound on the canonical-embedding infinity norm `||tau(sk.s)||_{slot, inf}` of the encrypting secret key.
    pub s_can_bound: f64,
}

/// The public bookkeeping of a [`CkksChannelCt`] without its residues. CPU and device evaluators derive every
/// output's bookkeeping from the same `CkksEngine::*_meta` functions, so a device result is compared against the CPU
/// one field by field.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct CtMeta {
    pub k: usize,
    pub level: usize,
    pub seq_len: usize,
    pub scale: f64,
    pub slot_msg_bound: f64,
    pub slot_err_bound: f64,
    pub err_bound: f64,
    pub s_can_bound: f64,
}

impl CtMeta {
    pub fn total_coeff_bound(&self, phi_inv_inf: f64) -> f64 {
        self.scale.abs() * phi_inv_inf * self.slot_msg_bound + self.err_bound
    }
}

impl CkksChannelCt {
    pub fn level(&self) -> usize {
        self.ct.b.len()
    }

    pub fn meta(&self) -> CtMeta {
        CtMeta {
            k: self.ct.k,
            level: self.level(),
            seq_len: self.seq_len,
            scale: self.scale,
            slot_msg_bound: self.slot_msg_bound,
            slot_err_bound: self.slot_err_bound,
            err_bound: self.err_bound,
            s_can_bound: self.s_can_bound,
        }
    }

    /// Residues `ct` with bookkeeping `m` (`m.k`, `m.level` must describe `ct`).
    pub fn with_meta(ct: RVecCt, m: CtMeta) -> Self {
        assert!(ct.k == m.k && ct.b.len() == m.level && ct.a.len() == m.level, "residues do not match their bookkeeping");
        Self {
            ct,
            seq_len: m.seq_len,
            scale: m.scale,
            slot_msg_bound: m.slot_msg_bound,
            slot_err_bound: m.slot_err_bound,
            err_bound: m.err_bound,
            s_can_bound: m.s_can_bound,
        }
    }

    /// Worst-case centered integer coefficient bound `scale * ||Phi^{-1}||_inf * slot_msg_bound + err_bound`.
    pub fn total_coeff_bound(&self, phi_inv_inf: f64) -> f64 {
        self.scale.abs() * phi_inv_inf * self.slot_msg_bound + self.err_bound
    }
}

/// Client-computed expected output state and deterministic error bounds for [`CkksChannelCt`].
/// Computed strictly on the client from `(ring, sk, initial_level, initial_scale, input_slot_bound, circuit)` —
/// **never** read from an untrusted server-returned [`CkksChannelCt`]!
#[derive(Clone, Copy, Debug)]
pub struct ClientChannelBudget {
    pub expected_channels: usize,
    pub expected_level: usize,
    pub expected_scale: f64,
    pub slot_msg_bound: f64,
    pub slot_err_bound: f64,
    pub coeff_err_bound: f64,
}

impl ClientChannelBudget {
    pub fn total_coeff_bound(&self, phi_inv_inf: f64) -> f64 {
        self.expected_scale.abs() * phi_inv_inf * self.slot_msg_bound + self.coeff_err_bound
    }

    pub fn check_fits(&self, ring: &C127Ring, phi_inv_inf: f64) -> Result<f64, String> {
        if self.expected_channels == 0 || self.expected_level == 0 || self.expected_level > ring.l {
            return Err(format!(
                "invalid ClientChannelBudget (channels={}, level={}, ring.l={})",
                self.expected_channels, self.expected_level, ring.l
            ));
        }
        if !self.expected_scale.is_finite()
            || self.expected_scale <= 0.0
            || !self.slot_msg_bound.is_finite()
            || self.slot_msg_bound < 0.0
            || !self.slot_err_bound.is_finite()
            || self.slot_err_bound < 0.0
            || !self.coeff_err_bound.is_finite()
            || self.coeff_err_bound < 0.0
        {
            return Err("non-finite or negative scale / message / error bound in ClientChannelBudget".into());
        }
        let lq_half = ring.log2_q(self.expected_level) - 1.0;
        let tot = self.total_coeff_bound(phi_inv_inf);
        let ltot = if tot <= 0.0 { 0.0 } else { tot.log2() };
        if !(tot == 0.0 || tot.log2() < lq_half) {
            return Err(format!(
                "ClientChannelBudget 2^{:.2} exceeds Q_{} / 2 = 2^{lq_half:.2}",
                tot.log2(),
                self.expected_level
            ));
        }
        Ok(lq_half - ltot)
    }

    /// The static `@ fhe(K; nu)` grade of this budget (see [`C127TropicalNoiseCarrier::from_budget`]).
    pub fn tropical_grade(&self, ring: &C127Ring, phi_inv_inf: f64) -> C127TropicalNoiseCarrier {
        C127TropicalNoiseCarrier::from_budget(ring, phi_inv_inf, self)
    }

    /// Accepts a statically propagated grade (for example one carried by a `dsig-hypergraph` coeffect) when it
    /// names this budget's limb count `K`, its `nu` is at least this budget's own grade (a static grade is an
    /// upper bound, so a smaller one is unsound), and `nu` stays within the decryption headroom at `K` limbs.
    pub fn verify_tropical_grade(&self, ring: &C127Ring, phi_inv_inf: f64, claimed: &C127TropicalNoiseCarrier) -> Result<(), String> {
        self.check_fits(ring, phi_inv_inf)?;
        let own = self.tropical_grade(ring, phi_inv_inf);
        if claimed.limbs != own.limbs {
            return Err(format!("grade names K = {} limbs, budget is at level {}", claimed.limbs, own.limbs));
        }
        match (claimed.nu, own.nu) {
            (None, _) => Err("grade is Inf: no static noise bound".into()),
            (Some(_), None) => Err("budget has no finite noise grade".into()),
            (Some(c), Some(o)) if c < o => Err(format!("grade nu = {c} is below the budget's own nu = {o}")),
            (Some(c), _) if !claimed.within_budget() || c > own.budget_bits => {
                Err(format!("grade nu = {c} exceeds the {}-bit headroom at K = {}", own.budget_bits, own.limbs))
            }
            _ => Ok(()),
        }
    }
}

/// Track 2 `@ fhe(K; nu)` carrier: the static grade of a `C127` ciphertext wire. `K` is the number of 30-bit RNS
/// data limbs left and `nu = ceil(log2(coeff_err_bound))` is the coefficient noise grade, with `None` for `Inf`.
/// `nu` follows the tropical semiring of `dsig-hypergraph` `WidthGrade` (`Finite(nu)` / `Inf`, `max` join,
/// `+` sequence, `Finite(0)` unit), so [`Self::width_grade_bits`] can be handed to that coeffect checker as is.
/// `budget_bits` is the largest `nu` for which `2^nu + scale * ||Phi^-1|| * msg_bound < Q_K / 2`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct C127TropicalNoiseCarrier {
    pub limbs: usize,
    pub nu: Option<u32>,
    pub budget_bits: u32,
}

impl C127TropicalNoiseCarrier {
    /// Grade of a client-computed budget.
    pub fn from_budget(ring: &C127Ring, phi_inv_inf: f64, b: &ClientChannelBudget) -> Self {
        let nu = Self::grade_of(b.coeff_err_bound);
        let msg = b.expected_scale.abs() * phi_inv_inf * b.slot_msg_bound;
        let avail = 2f64.powf(ring.log2_q(b.expected_level.min(ring.l)) - 1.0) - msg;
        let budget_bits = if avail >= 2.0 { avail.log2().floor() as u32 } else { 0 };
        Self { limbs: b.expected_level, nu, budget_bits }
    }

    /// `ceil(log2(e))` for a finite `e >= 0` (`0` for `e <= 1`), `None` otherwise.
    pub fn grade_of(err: f64) -> Option<u32> {
        if !err.is_finite() || err < 0.0 {
            return None;
        }
        let l = if err <= 1.0 { 0.0 } else { err.log2().ceil() };
        (l <= u32::MAX as f64).then_some(l as u32)
    }

    /// `WidthGrade::Finite(nu)` is `Some(nu)`, `WidthGrade::Inf` is `None`.
    pub fn width_grade_bits(&self) -> Option<u32> {
        self.nu
    }

    /// Branch join: `max` on `nu`, the lower limb count, the smaller headroom.
    pub fn join(self, other: Self) -> Self {
        Self {
            limbs: self.limbs.min(other.limbs),
            nu: self.nu.zip(other.nu).map(|(a, b)| a.max(b)),
            budget_bits: self.budget_bits.min(other.budget_bits),
        }
    }

    /// Sequential growth by `delta_bits` (`+` in the semiring); `Inf` on overflow.
    pub fn seq(self, delta_bits: u32) -> Self {
        Self { nu: self.nu.and_then(|n| n.checked_add(delta_bits)), ..self }
    }

    /// Grade after the zero-limb plaintext `int8` GEMM `X W`: `nu + ceil(log2(max column L1 of W))`.
    pub fn after_plain_gemm(self, w_i8: &[i8], k: usize, n_out: usize) -> Self {
        self.seq(Self::grade_of(max_col_l1(w_i8, k, n_out).max(1) as f64).unwrap_or(u32::MAX))
    }

    /// Sum of two wires: `max(nu_a, nu_b) + 1`.
    pub fn after_add(self, other: Self) -> Self {
        self.join(other).seq(1)
    }

    pub fn within_budget(&self) -> bool {
        self.nu.is_some_and(|n| n <= self.budget_bits)
    }
}

/// Server + client context for 30-bit leveled RNS-CKKS composable matrix-FHE.
pub struct CkksEngine<'r> {
    pub ring: &'r C127Ring,
    pub enc: C127CkksEncoder,
    phi_inf: f64,
    phi_inv_inf: f64,
}

impl<'r> CkksEngine<'r> {
    pub fn new(ring: &'r C127Ring) -> Self {
        assert!(ring.is_rns30(), "CkksEngine requires a 30-bit RNS chain (all primes < 2^30)");
        let enc = C127CkksEncoder::new(ring.n);
        let phi_inf = enc.phi_inf_norm();
        let phi_inv_inf = enc.phi_inv_inf_norm();
        Self { ring, enc, phi_inf, phi_inv_inf }
    }

    /// Default single-limb fixed-point scale (`q_{l-1} ~ 2^30`) matched to the chain's rescaling primes.
    pub fn default_scale(&self) -> f64 {
        self.ring.pr[self.ring.l - 1].p as f64
    }

    /// High-precision double-limb fixed-point scale (`q_{l-2} * q_{l-1} ~ 2^60`) over pure 30-bit primes,
    /// providing ~43 bits of unflooded precision so 40-64 bit Li-Micciancio `IND-CPA^D` noise flooding
    /// preserves high plaintext accuracy.
    pub fn double_limb_scale(&self) -> f64 {
        assert!(self.ring.l >= 3, "double_limb_scale requires at least 3 data primes");
        (self.ring.pr[self.ring.l - 2].p as f64) * (self.ring.pr[self.ring.l - 1].p as f64)
    }

    /// Verifies that the ciphertext's worst-case centered integer magnitude stays strictly below `Q_lvl / 2`,
    /// returning the remaining worst-case headroom in bits (`log2(Q_lvl / 2) - log2(total_coeff_bound)`).
    pub fn check_modulus_budget(&self, x: &CkksChannelCt) -> Result<f64, String> {
        if x.ct.a.len() != x.level() {
            return Err(format!("invalid ciphertext level {} for ring with l = {}", x.level(), self.ring.l));
        }
        self.check_meta_budget(&x.meta())
    }

    /// [`Self::check_modulus_budget`] on bookkeeping alone.
    pub fn check_meta_budget(&self, x: &CtMeta) -> Result<f64, String> {
        let lvl = x.level;
        if lvl == 0 || lvl > self.ring.l {
            return Err(format!("invalid ciphertext level {lvl} for ring with l = {}", self.ring.l));
        }
        if !x.scale.is_finite()
            || x.scale <= 0.0
            || !x.slot_msg_bound.is_finite()
            || x.slot_msg_bound < 0.0
            || !x.err_bound.is_finite()
            || x.err_bound < 0.0
        {
            return Err("non-finite or negative scale / message / error bound".into());
        }
        let lq_half = self.ring.log2_q(lvl) - 1.0;
        let tot = x.total_coeff_bound(self.phi_inv_inf);
        let ltot = if tot <= 0.0 { 0.0 } else { tot.log2() };
        if !(tot == 0.0 || tot.log2() < lq_half) {
            return Err(format!(
                "CkksChannelCt bound 2^{:.2} exceeds Q_{lvl} / 2 = 2^{lq_half:.2}",
                tot.log2()
            ));
        }
        Ok(lq_half - ltot)
    }

    /// For a ternary secret each coefficient has magnitude at most one.
    /// Each of the 18 Gaussian periods sums seven unit roots, with n coefficients per period.
    pub(crate) fn public_secret_norm_bound(&self) -> f64 {
        (7 * DEG_W * self.ring.n) as f64
    }

    /// Canonical-embedding expansion factor `n * ||Phi||_inf * ||Phi^{-1}||_inf` mapping `(slot_msg * coeff_err)`
    /// back to `coeff_err` (`~ 44.53 * n`, `5.37x` tighter than `n * gamma_W = 239 * n` with zero heuristics).
    #[inline]
    fn can_coeff_factor(&self) -> f64 {
        (self.ring.n as f64) * self.phi_inf * self.phi_inv_inf
    }

    /// Evaluates scaled integer coefficients `[w * n + i]` into the evaluation domain modulo primes `primes`.
    fn eval_plain(&self, coeffs: &[i128], primes: &[usize]) -> Vec<Vec<u64>> {
        primes
            .iter()
            .map(|&j| {
                let pr = &self.ring.pr[j];
                let mut v: Vec<u64> = coeffs.iter().map(|&c| pr.from_i128(c)).collect();
                self.ring.fwd_r(j, &mut v);
                v
            })
            .collect()
    }

    /// Fallible channel encryption enforcing [`SecretKey::charge_samples`] (`C127_SAMPLE_CAP`), `BatchCounter`,
    /// 4-per-byte `CBD(1)` noise sampling, secret seed zeroization, and `Q_lvl / 2` headroom validation.
    pub fn try_encrypt_channels(
        &self,
        sk: &SecretKey,
        x_ch_slots: &[f64],
        k: usize,
        seq_len: usize,
        scale: f64,
        lvl: usize,
        seeds: &SeedSource,
    ) -> Result<CkksChannelCt, SampleCapExceeded> {
        let (rl, sc) = (self.ring.rlen(), self.enc.slot_count());
        assert!(x_ch_slots.len() == k * sc && seq_len <= self.enc.seq_cap() && lvl >= 1 && lvl <= self.ring.l);
        assert!(scale.is_finite() && scale > 0.0 && x_ch_slots.iter().all(|v| v.is_finite()));
        let slot_msg_bound = x_ch_slots.iter().map(|v| v.abs()).fold(0.0f64, f64::max);
        let lq_half = self.ring.log2_q(lvl) - 1.0;
        let pre_tot = scale * self.phi_inv_inf * slot_msg_bound + 1.5;
        assert!(
            pre_tot <= 0.0 || pre_tot.log2() < lq_half,
            "encrypt_channels input 2^{:.2} exceeds Q_{lvl} / 2 = 2^{lq_half:.2}",
            pre_tot.log2()
        );

        sk.charge_samples((k * rl) as u64)?;
        let batch = sk.next_batch();
        let (raw_a, mut raw_e) = (seeds.draw(b"c127ckks30/seed_a"), seeds.draw(b"c127ckks30/seed_e"));
        let mut ha = Ts::new(ds::SEED);
        ha.absorb(&raw_a).absorb(b"c127ckks30/batch_a").absorb_u64(lvl as u64).absorb_u64(batch);
        let seed_a = ha.digest();
        let mut he = Ts::new(ds::NOISE);
        he.absorb(&raw_e).absorb(b"c127ckks30/batch_e").absorb_u64(lvl as u64).absorb_u64(batch).absorb(&seed_a);
        let mut seed_e = he.digest();
        zeroize_slice(&mut raw_e, 0u8);

        let mut coeffs: Vec<Vec<i128>> = par_map(k, |c| {
            let mut m = self.enc.encode(&x_ch_slots[c * sc..(c + 1) * sc], scale);
            let mut h = Ts::new(ds::NOISE);
            h.absorb(&seed_e).absorb(b"c127ckks30_e").absorb_u64(batch).absorb_u64(c as u64);
            let mut st = h.reader();
            for ch in m.chunks_mut(4) {
                let byte = st.next_byte();
                for (idx, v) in ch.iter_mut().enumerate() {
                    let e = ((byte >> (2 * idx)) & 1) as i128 - ((byte >> (2 * idx + 1)) & 1) as i128;
                    *v += e;
                }
            }
            m
        });
        zeroize_slice(&mut seed_e, 0u8);

        let a = RVecCt::expand_a_level(self.ring, &seed_a, k, lvl);
        let b = (0..lvl)
            .map(|j| {
                let pr = &self.ring.pr[j];
                let mut bj = vec![0u64; k * rl];
                par_chunks_mut(&mut bj, rl, |c, row| {
                    let mut v: Vec<u64> = coeffs[c].iter().map(|&z| pr.from_i128(z)).collect();
                    self.ring.fwd_r(j, &mut v);
                    let ac = &a[j][c * rl..(c + 1) * rl];
                    for ((d, &cv), (&av, &sv)) in row.iter_mut().zip(&v).zip(ac.iter().zip(&sk.s_eval[j])) {
                        let prod = pr.ctx().mul(av, sv);
                        *d = if cv >= prod { cv - prod } else { cv + pr.p - prod };
                    }
                    zeroize_slice(&mut v, 0u64);
                });
                bj
            })
            .collect();
        for row in &mut coeffs {
            zeroize_slice(row, 0i128);
        }
        // Account for IEEE-754 f64 mantissa rounding at scales > 2^53 (`0.5 * scale * 2^-52` + 0.5 round + 1.0 CBD).
        let enc_ulp = (0.5 * scale * self.phi_inv_inf * slot_msg_bound * f64::EPSILON).max(0.0);
        let coeff_err = 1.5 + enc_ulp;
        let s_can_bound = self.public_secret_norm_bound();
        let slot_err_bound = (self.ring.n as f64) * self.phi_inf * coeff_err;
        let ct = CkksChannelCt {
            ct: RVecCt { k, b, a, seed_a: Some(seed_a) },
            seq_len,
            scale,
            slot_msg_bound,
            slot_err_bound,
            err_bound: coeff_err,
            s_can_bound,
        };
        self.check_modulus_budget(&ct).expect("checked above");
        Ok(ct)
    }

    /// Encrypts `k` channels, where `x` holds `k` contiguous slices of `9 n` real token slots
    /// (`[c * (9 n) + seq * (n / 2) + tok]`), at level `lvl` and scale `scale`.
    pub fn encrypt_channels(
        &self,
        sk: &SecretKey,
        x_ch_slots: &[f64],
        k: usize,
        seq_len: usize,
        scale: f64,
        lvl: usize,
        seeds: &SeedSource,
    ) -> CkksChannelCt {
        self.try_encrypt_channels(sk, x_ch_slots, k, seq_len, scale, lvl, seeds)
            .expect("C127 SecretKey sample cap exceeded")
    }

    /// Validates structural well-formedness & canonical residues (`< p_j`) of `(b, a)` **before** touching `sk`,
    /// then reconstructs per-channel exact centered integers `round_center(b_c + a_c s)` over `Z` (`BigSigned8`,
    /// up to `16` x 30-bit limbs = `480` bits with `0` truncation!).
    pub(crate) fn decrypt_exact_channel_integers_checked(
        &self,
        sk: &SecretKey,
        b: &[Vec<u64>],
        a: &[Vec<u64>],
        expected_level: usize,
        expected_channels: usize,
    ) -> Result<Vec<Vec<BigSigned8>>, String> {
        let rl = self.ring.rlen();
        validate_rns_ciphertext_well_formed(self.ring, b, a, expected_level, expected_channels * rl)?;
        if expected_level > 16 {
            return Err(format!("exact integer Garner supports up to 16 active limbs, got {expected_level}"));
        }
        let res: Vec<Vec<u64>> = (0..expected_level)
            .map(|j| {
                let pr = &self.ring.pr[j];
                let mut out = vec![0u64; expected_channels * rl];
                par_chunks_mut(&mut out, rl, |c, dst| {
                    let mut m: Vec<u64> = (0..rl)
                        .map(|i| {
                            let prod = pr.ctx().mul(a[j][c * rl + i], sk.s_eval[j][i]);
                            let s = b[j][c * rl + i] + prod;
                            if s >= pr.p { s - pr.p } else { s }
                        })
                        .collect();
                    self.ring.inv_r(j, &mut m);
                    for (d, v) in dst.iter_mut().zip(m) {
                        *d = pr.ctx().from_mont(v);
                    }
                });
                out
            })
            .collect();
        let q: Vec<u64> = self.ring.pr[..expected_level].iter().map(|p| p.p).collect();
        Ok(par_map(expected_channels, |c| {
            let ch_slices: Vec<Vec<u64>> = (0..expected_level)
                .map(|j| res[j][c * rl..(c + 1) * rl].to_vec())
                .collect();
            garner_centered_exact(&ch_slices, &q, rl)
        }))
    }

    /// Reconstructs per-channel centered polynomial coefficients `round_center(b_c + a_c s)` as `f64` (unscaled)
    /// for local-owner diagnostics.
    pub(crate) fn try_decrypt_raw_channel_coeffs(&self, sk: &SecretKey, x: &CkksChannelCt) -> Result<Vec<Vec<f64>>, String> {
        self.check_modulus_budget(x)?;
        let ints = self.decrypt_exact_channel_integers_checked(sk, &x.ct.b, &x.ct.a, x.level(), x.ct.k)?;
        Ok(ints
            .into_iter()
            .map(|ch| ch.into_iter().map(BigSigned8::to_f64).collect())
            .collect())
    }

    /// Fallible local-owner diagnostic decryption into `k * 9 n` real token slots, checking `Q_lvl / 2` headroom.
    ///
    /// **Security warning (`IND-CPA^D`)**: Never expose unrounded/unflooded approximate decryptions or trust
    /// `x.err_bound` at external boundaries — call [`Self::decrypt_channels_indcpad`] with a client-computed
    /// [`ClientChannelBudget`]!
    pub fn try_decrypt_channels(&self, sk: &SecretKey, x: &CkksChannelCt) -> Result<Vec<f64>, String> {
        let sc = self.enc.slot_count();
        let coef_ch = self.try_decrypt_raw_channel_coeffs(sk, x)?;
        let decoded: Vec<Vec<f64>> = par_map(x.ct.k, |c| self.enc.decode(&coef_ch[c], x.scale));
        let mut out = Vec::with_capacity(x.ct.k * sc);
        for d in decoded {
            out.extend_from_slice(&d);
        }
        Ok(out)
    }

    /// Local-owner diagnostic decryption into `k * 9 n` real token slots.
    pub fn decrypt_channels(&self, sk: &SecretKey, x: &CkksChannelCt) -> Vec<f64> {
        self.try_decrypt_channels(sk, x).expect("decrypt_channels failed modulus budget check")
    }

    /// `IND-CPA^D`-safe channel decryption (`ePrint 2020/1533`):
    /// 1. Enforces `x.ct.k == client_budget.expected_channels`, `x.level() == client_budget.expected_level`,
    ///    and canonical RNS residues `< p_j` **before** touching `sk`, **completely ignoring** unauthenticated
    ///    `x.err_bound`, `x.slot_err_bound`, `x.slot_msg_bound`, and `x.scale`!
    /// 2. Reconstructs exact multi-limb integers `c_int in Z` (`BigSigned8`, up to 480 bits).
    /// 3. Applies either certified `QuantizedGrid` rounding or constant-time order-4 B-spline integer smudging
    ///    `c_int + z_flood` (width set by [`ct_flood_log2_w`] for the whole `channels * 18 * ring_n` vector) **over
    ///    `Z` before `f64` conversion and slot decoding**.
    pub fn decrypt_channels_indcpad(
        &self,
        sk: &SecretKey,
        x: &CkksChannelCt,
        client_budget: &ClientChannelBudget,
        boundary: IndCpaDBoundary,
        seeds: &SeedSource,
    ) -> Result<Vec<f64>, String> {
        if x.ct.k != client_budget.expected_channels {
            return Err(format!(
                "ciphertext channel count {} does not match client-expected {}",
                x.ct.k, client_budget.expected_channels
            ));
        }
        client_budget.check_fits(self.ring, self.phi_inv_inf)?;
        let (rl, sc, k) = (self.ring.rlen(), self.enc.slot_count(), client_budget.expected_channels);
        match boundary {
            IndCpaDBoundary::OneShotEphemeral => Err(
                "OneShotEphemeral requires consuming EphemeralSessionClient::decrypt_once_indcpad by value (rejected on borrowed &SecretKey)".into(),
            ),
            IndCpaDBoundary::QuantizedGrid { step } => {
                if !step.is_finite() || step <= 0.0 {
                    return Err("QuantizedGrid step must be finite and positive".into());
                }
                let worst_slot_err = client_budget.slot_err_bound / client_budget.expected_scale;
                if !(worst_slot_err < 0.25 * step) {
                    return Err(format!(
                        "QuantizedGrid insufficient client-certified slot headroom: worst_slot_err {:.3e} >= 0.25 * step ({:.3e})",
                        worst_slot_err,
                        0.25 * step
                    ));
                }
                let ints_ch = self.decrypt_exact_channel_integers_checked(
                    sk,
                    &x.ct.b,
                    &x.ct.a,
                    client_budget.expected_level,
                    k,
                )?;
                let decoded: Vec<Vec<f64>> = par_map(k, |c| {
                    let coef_f64: Vec<f64> = ints_ch[c].iter().copied().map(BigSigned8::to_f64).collect();
                    self.enc
                        .decode(&coef_f64, client_budget.expected_scale)
                        .into_iter()
                        .map(|v| {
                            let q = (v / step).round() * step;
                            if q == 0.0 { 0.0 } else { q }
                        })
                        .collect()
                });
                let mut out = Vec::with_capacity(k * sc);
                for d in decoded {
                    out.extend_from_slice(&d);
                }
                Ok(out)
            }
            IndCpaDBoundary::NoiseFlooding { stat_sec_bits } => {
                // One width for the whole joint vector of `channels * 18 * ring_n` exposed coefficients.
                let (log2_w, z_max) = ct_flood_log2_w(stat_sec_bits, k.checked_mul(rl).ok_or("coefficient count overflow")?, client_budget.coeff_err_bound)?;
                let lq_half = self.ring.log2_q(client_budget.expected_level) - 1.0;
                let flooded_bound = client_budget.total_coeff_bound(self.phi_inv_inf) + z_max;
                if !flooded_bound.is_finite() || flooded_bound.log2() >= lq_half {
                    return Err(format!(
                        "NoiseFlooding bound 2^{:.2} (W = 2^{log2_w}) exceeds Q_{}/2 = 2^{lq_half:.2}",
                        flooded_bound.log2(),
                        client_budget.expected_level
                    ));
                }
                let ints_ch = self.decrypt_exact_channel_integers_checked(
                    sk,
                    &x.ct.b,
                    &x.ct.a,
                    client_budget.expected_level,
                    k,
                )?;
                let batch = sk.next_batch();
                let mut raw_seed = seeds.draw(b"c127ckks30/indcpad_flood");
                let mut h = Ts::new(ds::NOISE);
                h.absorb(&raw_seed)
                    .absorb(b"c127ckks30/flood_bspline4_master")
                    .absorb_u64(stat_sec_bits as u64)
                    .absorb_u64(log2_w as u64)
                    .absorb_u64(client_budget.expected_level as u64)
                    .absorb_u64(batch);
                let mut master = h.digest();
                zeroize_slice(&mut raw_seed, 0u8);
                let decoded: Vec<Vec<f64>> = par_map(k, |c| {
                    let mut hc = Ts::new(ds::NOISE);
                    hc.absorb(&master)
                        .absorb(b"c127ckks30/flood_bspline4_ch")
                        .absorb_u64(batch)
                        .absorb_u64(c as u64);
                    let mut st = hc.reader();
                    let mut flooded_f64 = Vec::with_capacity(rl);
                    for i in 0..rl {
                        let z_flood = sample_bspline4_ct(&mut st, log2_w);
                        flooded_f64.push(ints_ch[c][i].add_i128_ct(z_flood).to_f64());
                    }
                    self.enc.decode(&flooded_f64, client_budget.expected_scale)
                });
                zeroize_slice(&mut master, 0u8);
                let mut out = Vec::with_capacity(k * sc);
                for d in decoded {
                    out.extend_from_slice(&d);
                }
                Ok(out)
            }
        }
    }

    /// Rescales a [`CkksChannelCt`] by dividing out its top `k_drop` active 30-bit primes
    /// (`k_drop = 1` for ~30-bit rescaling, `k_drop = 2` for ~60-bit double-limb rescaling) via RNS `ModDown`
    /// (`0` client round-trips, `0` key switches).
    pub fn rescale_limbs(&self, x: &CkksChannelCt, k_drop: usize) -> CkksChannelCt {
        self.rescale_limbs_owned(x.clone(), k_drop)
    }

    pub(crate) fn rescale_limbs_owned(&self, x: CkksChannelCt, k_drop: usize) -> CkksChannelCt {
        self.check_modulus_budget(&x).expect("rescale_limbs input overflowed Q_lvl / 2");
        let lvl = x.level();
        assert!(k_drop >= 1 && lvl > k_drop, "cannot drop {k_drop} limbs from level {lvl}");
        let drop_idx: Vec<usize> = (lvl - k_drop..lvl).collect();
        let sh = Shape::RVec(x.ct.k);
        let meta = self.rescale_meta(&x.meta(), k_drop);
        let b = self.ring.mod_down(x.ct.b, sh, 1, &drop_idx);
        let a = self.ring.mod_down(x.ct.a, sh, 1, &drop_idx);
        let out = CkksChannelCt::with_meta(RVecCt { k: x.ct.k, b, a, seed_a: None }, meta);
        self.check_modulus_budget(&out).expect("rescale_limbs output overflowed Q / 2");
        out
    }

    /// Bookkeeping of [`Self::rescale_limbs`].
    pub fn rescale_meta(&self, x: &CtMeta, k_drop: usize) -> CtMeta {
        let lvl = x.level;
        assert!(k_drop >= 1 && lvl > k_drop, "cannot drop {k_drop} limbs from level {lvl}");
        let q_div: f64 = (lvl - k_drop..lvl).map(|j| self.ring.pr[j].p as f64).product();
        // Fast centered basis-conversion rounding error for `k_drop` dropped primes: `(1 + k_drop) / 2` for `k_drop > 1`, `0.5` for `k_drop == 1`.
        let c_round = if k_drop == 1 { 0.5 } else { 0.5 * (1.0 + k_drop as f64) };
        let round_coeff_err = c_round * (1.0 + self.ring.mul_factor());
        let round_slot_err = c_round * (self.ring.n as f64) * self.phi_inf * (1.0 + x.s_can_bound);
        let slot_err = x.slot_err_bound / q_div + round_slot_err;
        let coeff_err = (x.err_bound / q_div + round_coeff_err).min(self.phi_inv_inf * slot_err);
        CtMeta {
            k: x.k,
            level: lvl - k_drop,
            seq_len: x.seq_len,
            scale: x.scale / q_div,
            slot_msg_bound: x.slot_msg_bound,
            slot_err_bound: slot_err,
            err_bound: coeff_err,
            s_can_bound: x.s_can_bound,
        }
    }

    /// Rescales a [`CkksChannelCt`] by dividing out its top active 30-bit prime `q_{lvl-1}` via a single
    /// RNS `ModDown` (`0` client round-trips, `0` key switches).
    pub fn rescale(&self, x: &CkksChannelCt) -> CkksChannelCt {
        self.rescale_limbs(x, 1)
    }

    /// Drops top primes without scaling (only for aligning levels between two operands at the same
    /// scale, via plain RNS restriction `mod Q_{target_lvl}`), verifying `Q_{target_lvl} / 2` headroom.
    pub fn drop_level_to(&self, x: &CkksChannelCt, target_lvl: usize) -> CkksChannelCt {
        assert!(target_lvl >= 1 && target_lvl <= x.level());
        let out = CkksChannelCt {
            ct: RVecCt {
                k: x.ct.k,
                b: x.ct.b[..target_lvl].to_vec(),
                a: x.ct.a[..target_lvl].to_vec(),
                seed_a: None,
            },
            seq_len: x.seq_len,
            scale: x.scale,
            slot_msg_bound: x.slot_msg_bound,
            slot_err_bound: x.slot_err_bound,
            err_bound: x.err_bound,
            s_can_bound: x.s_can_bound,
        };
        self.check_modulus_budget(&out).expect("drop_level_to overflowed target modulus Q / 2");
        out
    }

    /// Public `int8` plaintext-weight GEMM `Y = X W` (`W`: `K x N_out`, quantized at `w_quant`) with
    /// optional `k_drop`-limb scale-grafted rescaling back onto `target_scale`: multiplies by
    /// `s_int = round((target_scale * q_div) / (x.scale * w_quant))` before `rescale_limbs(k_drop)`,
    /// eliminating cross-layer scale drift with `0` key switches!
    pub fn matmul_plain_grafted(
        &self,
        x: &CkksChannelCt,
        w_i8: &[i8],
        n_out: usize,
        w_quant: f64,
        rescale_spec: Option<(usize, f64)>,
    ) -> CkksChannelCt {
        self.check_modulus_budget(x).expect("matmul_plain input overflowed Q_lvl / 2");
        let (k, rl, lvl) = (x.ct.k, self.ring.rlen(), x.level());
        assert_eq!(w_i8.len(), k * n_out);
        let l1 = max_col_l1(w_i8, k, n_out);
        let (graft, raw_meta) = self.plain_gemm_meta(&x.meta(), l1, n_out, w_quant, rescale_spec);
        let gemm_part = |part: &[Vec<u64>]| -> Vec<Vec<u64>> {
            par_map(lvl, |j| {
                let pr = &self.ring.pr[j];
                coeff_gemm_residues(pr.ctx(), pr.p, &part[j], k, rl, w_i8, n_out)
            })
        };
        let mut b = gemm_part(&x.ct.b);
        let mut a = gemm_part(&x.ct.a);
        if let (Some((k_drop, _)), Some(s_int)) = (rescale_spec, graft) {
            for j in 0..lvl {
                let pr = &self.ring.pr[j];
                let sm = pr.from_i64(s_int);
                for part in [&mut b[j], &mut a[j]] {
                    par_chunks_mut(part, 1 << 14, |_, ch| {
                        for v in ch {
                            *v = pr.ctx().mul(*v, sm);
                        }
                    });
                }
            }
            let raw = CkksChannelCt::with_meta(RVecCt { k: n_out, b, a, seed_a: None }, raw_meta);
            self.rescale_limbs_owned(raw, k_drop)
        } else {
            let out = CkksChannelCt::with_meta(RVecCt { k: n_out, b, a, seed_a: None }, raw_meta);
            self.check_modulus_budget(&out).expect("unrescaled matmul_plain overflowed Q_lvl / 2");
            out
        }
    }

    /// Bookkeeping of [`Self::matmul_plain_grafted`] before its rescale, for a weight of max column `L1` norm `l1`:
    /// the grafting integer `s_int` (when `rescale_spec` is set) and the output's metadata after the GEMM and graft.
    pub fn plain_gemm_meta(
        &self,
        x: &CtMeta,
        l1: u64,
        n_out: usize,
        w_quant: f64,
        rescale_spec: Option<(usize, f64)>,
    ) -> (Option<i64>, CtMeta) {
        assert!(w_quant.is_finite() && w_quant > 0.0);
        let lvl = x.level;
        let l1 = l1.max(1) as f64;
        let out_slot_msg = x.slot_msg_bound * (l1 / w_quant);
        if let Some((k_drop, target_scale)) = rescale_spec {
            assert!(k_drop >= 1 && lvl > k_drop, "matmul_plain_grafted needs lvl > {k_drop}");
            let q_div: f64 = (lvl - k_drop..lvl).map(|j| self.ring.pr[j].p as f64).product();
            let ratio = (target_scale * q_div) / (x.scale * w_quant);
            assert!(ratio >= 0.5 && ratio < (i64::MAX as f64), "grafting scalar {ratio} out of i64 range");
            let s_int = ratio.round().max(1.0) as i64;
            let sf = s_int as f64;
            let raw_slot_err = x.slot_err_bound * l1 * sf;
            let raw = CtMeta {
                k: n_out,
                level: lvl,
                seq_len: x.seq_len,
                scale: x.scale * sf * w_quant,
                slot_msg_bound: out_slot_msg,
                slot_err_bound: raw_slot_err,
                err_bound: (x.err_bound * l1 * sf).min(self.phi_inv_inf * raw_slot_err),
                s_can_bound: x.s_can_bound,
            };
            (Some(s_int), raw)
        } else {
            let out_slot_err = x.slot_err_bound * l1;
            let out = CtMeta {
                k: n_out,
                level: lvl,
                seq_len: x.seq_len,
                scale: x.scale * w_quant,
                slot_msg_bound: out_slot_msg,
                slot_err_bound: out_slot_err,
                err_bound: (x.err_bound * l1).min(self.phi_inv_inf * out_slot_err),
                s_can_bound: x.s_can_bound,
            };
            (None, out)
        }
    }

    /// Public `int8` plaintext-weight GEMM `Y = X W` (`W`: `K x N_out`, quantized at `w_quant`) across
    /// all `9 n` token slots simultaneously, followed by optional single-limb rescaling.
    pub fn matmul_plain(
        &self,
        x: &CkksChannelCt,
        w_i8: &[i8],
        n_out: usize,
        w_quant: f64,
        rescale_after: bool,
    ) -> CkksChannelCt {
        let spec = rescale_after.then_some((1, x.scale));
        self.matmul_plain_grafted(x, w_i8, n_out, w_quant, spec)
    }

    /// Adds a public per-channel scalar bias `bias[c]` across all `9 n` token slots of channel `c`
    /// (`0` key switches, `0` limb consumption, `< 0.5` coefficient rounding error).
    pub fn add_bias_plain(&self, x: &CkksChannelCt, bias: &[f64]) -> CkksChannelCt {
        self.add_bias_owned(x.clone(), bias)
    }

    pub(crate) fn add_bias_owned(&self, x: CkksChannelCt, bias: &[f64]) -> CkksChannelCt {
        let meta = self.bias_meta(&x.meta(), bias);
        assert_eq!(bias.len(), x.ct.k);
        let (rl, lvl) = (self.ring.rlen(), x.level());
        let pt = par_map(bias.len(), |c| self.bias_planes(bias[c], x.scale, lvl));
        let mut b = x.ct.b;
        for j in 0..lvl {
            let pr = &self.ring.pr[j];
            par_chunks_mut(&mut b[j], rl, |c, row| {
                for (plane, &v) in row.chunks_exact_mut(self.ring.n).zip(&pt[c][j]) {
                    for dst in plane {
                        let s = *dst + v;
                        *dst = if s >= pr.p { s - pr.p } else { s };
                    }
                }
            });
        }
        let out = CkksChannelCt::with_meta(RVecCt { k: x.ct.k, b, a: x.ct.a, seed_a: x.ct.seed_a }, meta);
        self.check_modulus_budget(&out).expect("add_bias_plain overflowed Q_lvl / 2");
        out
    }

    /// Bookkeeping of [`Self::add_bias_plain`].
    pub fn bias_meta(&self, x: &CtMeta, bias: &[f64]) -> CtMeta {
        let max_b = bias.iter().map(|v| v.abs()).fold(0.0f64, f64::max);
        let slot_round = 0.5 * (self.ring.n as f64) * self.phi_inf;
        CtMeta {
            slot_msg_bound: x.slot_msg_bound + max_b,
            slot_err_bound: x.slot_err_bound + slot_round,
            err_bound: x.err_bound + 0.5,
            ..*x
        }
    }

    /// An FFT of equal real slots has only a zero-frequency term.
    /// Reproduce the original power-of-two scaling and W inverse in the
    /// original order, including independent rounding at 60-bit scales.
    pub(crate) fn bias_planes(&self, value: f64, scale: f64, lvl: usize) -> Vec<[u64; DEG_W]> {
        let n = self.enc.n;
        assert!(value.is_finite() && value.abs() <= f64::MAX / n as f64);
        let dc = C64((value * n as f64) / n as f64, 0.0);
        let coeff = std::array::from_fn(|w| {
            let mut acc = C64::default();
            for l in 0..DEG_W {
                acc = acc.add(self.enc.phi_inv[w][l].mul(dc));
            }
            (acc.0 * scale).round() as i128
        });
        self.ring.pr[..lvl].iter().map(|pr| pr.eval_constant_x(&coeff)).collect()
    }

    /// The evaluation-domain plaintext [`Self::add_bias_plain`] adds to one channel with bias `value` at `scale`,
    /// over primes `0..lvl`.
    pub fn bias_plain_eval(&self, value: f64, scale: f64, lvl: usize) -> Vec<Vec<u64>> {
        let slots = vec![value; self.enc.slot_count()];
        let coef = self.enc.encode(&slots, scale);
        self.eval_plain(&coef, &(0..lvl).collect::<Vec<_>>())
    }

    /// Zero-level causal Galois token shift `X -> X^{5^{-tau}}` across all `18` packed sequences
    /// simultaneously (`0` RNS limbs consumed!). When leading `tau` slots per sequence are zero-padded,
    /// cyclic wraparound is identically zero without needing a multiplicative mask.
    pub fn shift_causal_zero_level(&self, x: &CkksChannelCt, tau: usize, keys: &CkksServerKeys) -> CkksChannelCt {
        if tau == 0 {
            return x.clone();
        }
        self.shift_nonzero(x, std::iter::once(tau), keys).pop().unwrap()
    }

    /// Several nonzero offsets share the same ModUp. The caller bounds the
    /// rotation batch to avoid retaining a whole window of QP accumulators.
    pub(crate) fn shift_nonzero(
        &self, x: &CkksChannelCt, offsets: impl IntoIterator<Item=usize>, keys: &CkksServerKeys,
    ) -> Vec<CkksChannelCt> {
        let requests: Vec<_> = offsets.into_iter().map(|tau| {
            let h = self.enc.causal_shift_galois(tau);
            let key = keys.shift_keys.get(&h).expect("missing Galois shift key for tau");
            (h, key)
        }).collect();
        self.ring.switch_rvec(&x.ct.a, x.ct.k, &keys.layout, &requests)
            .into_iter().zip(requests).map(|([b,a],(h,key))| {
                self.finish_shift(x, h, key, b, a)
            }).collect()
    }

    fn finish_shift(&self, x:&CkksChannelCt, h:usize, gkey:&crate::c127_ctct_lora::KsKey,
                    mut b: Vec<Vec<u64>>, a: Vec<Vec<u64>>) -> CkksChannelCt {
        let (k, rl, lvl) = (x.ct.k, self.ring.rlen(), x.level());
        for j in 0..lvl {
            let pr = &self.ring.pr[j];
            par_chunks_mut(&mut b[j], rl, |c, dst| {
                let rot_b = self.ring.automorphism_eval(j, &x.ct.b[j][c * rl..(c + 1) * rl], h, 0);
                for (d, &rb) in dst.iter_mut().zip(&rot_b) {
                    let s = *d + rb;
                    *d = if s >= pr.p { s - pr.p } else { s };
                }
            });
        }
        let ks_coeff_err = 2f64.powf(self.ring.ks_bound(gkey, lvl, 1, 1));
        let ks_slot_err = switch_slot_error(&self.ring, gkey, self.phi_inf, x.s_can_bound, lvl);
        let out = CkksChannelCt {
            ct: RVecCt { k, b, a, seed_a: None },
            seq_len: x.seq_len,
            scale: x.scale,
            slot_msg_bound: x.slot_msg_bound,
            slot_err_bound: x.slot_err_bound + ks_slot_err,
            err_bound: x.err_bound + ks_coeff_err,
            s_can_bound: x.s_can_bound,
        };
        self.check_modulus_budget(&out).expect("shift_causal_zero_level overflowed Q_lvl / 2");
        out
    }

    /// Per-channel causal 1D convolution in CKKS token-slot mode across ALL `18` sequences x `seq_len`
    /// tokens simultaneously:
    /// `y[c][seq][t] = sum_{tau=0..taps, tau <= t} kernels[c * taps + tau] * x[c][seq][t - tau]`
    /// using hoisted Galois shifts `X -> X^{5^{-tau}}` (one `ModUp` per channel shared across all taps,
    /// one `ModDown` for the sum) + causal 0/1 mask `M_tau` + one `rescale` (zero `TMod` lift!).
    pub fn causal_conv_slots(
        &self,
        x: &CkksChannelCt,
        kernels: &[f64],
        taps: usize,
        keys: &CkksServerKeys,
    ) -> CkksChannelCt {
        self.causal_conv_slots_limbs(x, kernels, taps, keys, 1)
    }

    /// [`Self::causal_conv_slots`] with `k_drop`-limb rescaling (`1` for 30-bit scale, `2` for 60-bit scale).
    pub fn causal_conv_slots_limbs(
        &self,
        x: &CkksChannelCt,
        kernels: &[f64],
        taps: usize,
        keys: &CkksServerKeys,
        k_drop: usize,
    ) -> CkksChannelCt {
        self.check_modulus_budget(x).expect("causal_conv_slots input overflowed Q_lvl / 2");
        let (k, rl, lvl) = (x.ct.k, self.ring.rlen(), x.level());
        assert!(taps >= 1 && kernels.len() == k * taps && k_drop >= 1 && lvl > k_drop);
        let q_div: f64 = (lvl - k_drop..lvl).map(|j| self.ring.pr[j].p as f64).product();
        let lay = &keys.layout;
        let qp = lay.qp(lvl);
        let n_sp = lay.specials.len();
        let sh = Shape::RVec(k);

        let p_mod: Vec<u64> = (0..lvl)
            .map(|j| {
                let pj = self.ring.pr[j].p;
                let prod = lay.specials.iter().fold(1u64, |acc, &s| {
                    ((acc as u128 * (self.ring.pr[s].p % pj) as u128) % pj as u128) as u64
                });
                self.ring.pr[j].ctx().to_mont(prod)
            })
            .collect();

        let digits = (taps > 1).then(|| self.ring.mod_up(&x.ct.a, sh, lay));
        let mut u = self.ring.zero_qp(sh, lvl, n_sp);

        for tau in 0..taps {
            let mask = self.enc.causal_mask(x.seq_len, tau);
            let pt_ch: Vec<Vec<Vec<u64>>> = par_map(k, |c| {
                let kt = kernels[c * taps + tau];
                let scaled_mask: Vec<f64> = mask.iter().map(|&mv| mv * kt).collect();
                let coef = self.enc.encode(&scaled_mask, q_div);
                self.eval_plain(&coef, &qp)
            });

            if tau == 0 {
                for j in 0..lvl {
                    let pr = &self.ring.pr[j];
                    let pm = p_mod[j];
                    for c in 0..k {
                        let off = c * rl;
                        let ptv = &pt_ch[c][j];
                        for i in 0..rl {
                            let ps = pr.ctx().mul(ptv[i], pm);
                            let tb = pr.ctx().mul(x.ct.b[j][off + i], ps);
                            let ta = pr.ctx().mul(x.ct.a[j][off + i], ps);
                            let sb = u[0][j][off + i] + tb;
                            u[0][j][off + i] = if sb >= pr.p { sb - pr.p } else { sb };
                            let sa = u[1][j][off + i] + ta;
                            u[1][j][off + i] = if sa >= pr.p { sa - pr.p } else { sa };
                        }
                    }
                }
            } else {
                let h = self.enc.causal_shift_galois(tau);
                let gkey = keys.shift_keys.get(&h).expect("missing Galois shift key for tap");
                for j in 0..lvl {
                    let pr = &self.ring.pr[j];
                    let pm = p_mod[j];
                    for c in 0..k {
                        let off = c * rl;
                        let tb_c = self.ring.automorphism_eval(j, &x.ct.b[j][off..off + rl], h, 0);
                        let ptv = &pt_ch[c][j];
                        for i in 0..rl {
                            let term = pr.ctx().mul(pr.ctx().mul(tb_c[i], ptv[i]), pm);
                            let s = u[0][j][off + i] + term;
                            u[0][j][off + i] = if s >= pr.p { s - pr.p } else { s };
                        }
                    }
                }
                let mut tmp = self.ring.zero_qp(sh, lvl, n_sp);
                self.ring.ks_acc_rkey(digits.as_ref().unwrap(), sh, (h, 0), |_| Some(gkey), &mut tmp);
                for comp in 0..2 {
                    for (pos, &j) in qp.iter().enumerate() {
                        let pr = &self.ring.pr[j];
                        for c in 0..k {
                            let off = c * rl;
                            let ptv = &pt_ch[c][pos];
                            for i in 0..rl {
                                let term = pr.ctx().mul(tmp[comp][pos][off + i], ptv[i]);
                                let s = u[comp][pos][off + i] + term;
                                u[comp][pos][off + i] = if s >= pr.p { s - pr.p } else { s };
                            }
                        }
                    }
                }
            }
        }
        let [u0, u1] = u;
        let b = self.ring.mod_down(u0, sh, 1, &lay.specials);
        let a = self.ring.mod_down(u1, sh, 1, &lay.specials);
        let max_k_l1 = (0..k)
            .map(|c| kernels[c * taps..(c + 1) * taps].iter().map(|v| v.abs()).sum::<f64>())
            .fold(0.0f64, f64::max);
        let ks_err = 2f64.powf(self.ring.ks_bound(&keys.relin, lvl, 1, 1));
        let n_f = self.ring.n as f64;
        let ks_slot = switch_slot_error(&self.ring, &keys.relin, self.phi_inf, x.s_can_bound, lvl);
        let pt_slot_round = (taps as f64) * 0.5 * n_f * self.phi_inf * (x.scale * x.slot_msg_bound + x.slot_err_bound);
        let raw_slot_err = max_k_l1 * q_div * (x.slot_err_bound + ks_slot) + pt_slot_round + ks_slot;
        let raw = CkksChannelCt {
            ct: RVecCt { k, b, a, seed_a: None },
            seq_len: x.seq_len,
            scale: x.scale * q_div,
            slot_msg_bound: x.slot_msg_bound * max_k_l1,
            slot_err_bound: raw_slot_err,
            err_bound: self.phi_inv_inf * raw_slot_err + ks_err,
            s_can_bound: x.s_can_bound,
        };
        self.rescale_limbs_owned(raw, k_drop)
    }

    /// Elementwise token-wise bilinear gate `u (x) v` (`(X W_1) ⊙ (X W_2)`) across all `k` channels and
    /// all `9 n` token slots simultaneously with `k_drop`-limb rescaling (`1` for 30-bit, `2` for 60-bit).
    pub fn bilinear_gate_limbs(
        &self,
        u: &CkksChannelCt,
        v: &CkksChannelCt,
        keys: &CkksServerKeys,
        k_drop: usize,
    ) -> CkksChannelCt {
        self.check_modulus_budget(u).expect("bilinear_gate left operand overflowed Q / 2");
        self.check_modulus_budget(v).expect("bilinear_gate right operand overflowed Q / 2");
        let lvl = u.level().min(v.level());
        assert!(u.ct.k == v.ct.k && k_drop >= 1 && lvl > k_drop);
        let (k, rl) = (u.ct.k, self.ring.rlen());
        let triples: Vec<(Vec<u64>, Vec<u64>, Vec<u64>)> = par_map(lvl, |j| {
            let pr = &self.ring.pr[j];
            let mut dj0 = vec![0u64; k * rl];
            let mut dj1 = vec![0u64; k * rl];
            let mut dj2 = vec![0u64; k * rl];
            for i in 0..k * rl {
                let (b1, a1, b2, a2) = (u.ct.b[j][i], u.ct.a[j][i], v.ct.b[j][i], v.ct.a[j][i]);
                dj0[i] = pr.ctx().mul(b1, b2);
                let c1 = pr.ctx().mul(b1, a2) + pr.ctx().mul(a1, b2);
                dj1[i] = if c1 >= pr.p { c1 - pr.p } else { c1 };
                dj2[i] = pr.ctx().mul(a1, a2);
            }
            (dj0, dj1, dj2)
        });
        let (mut d0, mut d1, mut d2) = (Vec::with_capacity(lvl), Vec::with_capacity(lvl), Vec::with_capacity(lvl));
        for (x0, x1, x2) in triples {
            d0.push(x0);
            d1.push(x1);
            d2.push(x2);
        }
        let [ks0, ks1] = self.ring.switch_rvec(&d2, k, &keys.layout, &[(1, &keys.relin)])
            .pop().unwrap();
        drop(d2);
        for j in 0..lvl {
            let pr = &self.ring.pr[j];
            par_chunks_mut(&mut d0[j], 1 << 14, |cidx, ch| {
                let off = cidx << 14;
                for (t, dst) in ch.iter_mut().enumerate() {
                    let s0 = *dst + ks0[j][off + t];
                    *dst = if s0 >= pr.p { s0 - pr.p } else { s0 };
                }
            });
            par_chunks_mut(&mut d1[j], 1 << 14, |cidx, ch| {
                let off = cidx << 14;
                for (t, dst) in ch.iter_mut().enumerate() {
                    let s1 = *dst + ks1[j][off + t];
                    *dst = if s1 >= pr.p { s1 - pr.p } else { s1 };
                }
            });
        }
        let raw = CkksChannelCt::with_meta(RVecCt { k, b: d0, a: d1, seed_a: None }, self.bilinear_raw_meta(&u.meta(), &v.meta(), keys));
        self.rescale_limbs_owned(raw, k_drop)
    }

    /// Bookkeeping of the relinearized tensor of [`Self::bilinear_gate_limbs`] before its rescale.
    pub fn bilinear_raw_meta(&self, u: &CtMeta, v: &CtMeta, keys: &CkksServerKeys) -> CtMeta {
        let lvl = u.level.min(v.level);
        let s_can = u.s_can_bound.max(v.s_can_bound);
        let ks_coeff_err = 2f64.powf(self.ring.ks_bound(&keys.relin, lvl, 1, 1));
        let ks_slot_err = switch_slot_error(&self.ring, &keys.relin, self.phi_inf, s_can, lvl);
        // Exact canonical homomorphism (`tau(a * b) = tau(a) ⊙ tau(b)`, factor = 1.0!):
        let raw_slot_err = (u.scale * u.slot_msg_bound) * v.slot_err_bound
            + (v.scale * v.slot_msg_bound) * u.slot_err_bound
            + u.slot_err_bound * v.slot_err_bound
            + ks_slot_err;
        let c_fac = self.can_coeff_factor();
        let coeff_direct = c_fac * ((u.scale * u.slot_msg_bound) * v.err_bound + (v.scale * v.slot_msg_bound) * u.err_bound)
            + self.ring.mul_factor() * u.err_bound * v.err_bound
            + ks_coeff_err;
        CtMeta {
            k: u.k,
            level: lvl,
            seq_len: u.seq_len.min(v.seq_len),
            scale: u.scale * v.scale,
            slot_msg_bound: u.slot_msg_bound * v.slot_msg_bound,
            slot_err_bound: raw_slot_err,
            err_bound: coeff_direct.min(self.phi_inv_inf * raw_slot_err),
            s_can_bound: s_can,
        }
    }

    /// Elementwise token-wise bilinear gate `u (x) v` (`(X W_1) ⊙ (X W_2)`) across all `k` channels and
    /// all `9 n` token slots simultaneously: tensor `(d0, d1, d2)` -> 30-bit relinearization -> `rescale`.
    pub fn bilinear_gate(&self, u: &CkksChannelCt, v: &CkksChannelCt, keys: &CkksServerKeys) -> CkksChannelCt {
        self.bilinear_gate_limbs(u, v, keys, 1)
    }

    /// MOAI-style (`ePrint 2025/991`) rotation-free cross-channel inner product `sum_{c=0}^{k-1} u_c ⊙ v_c`
    /// producing `1` channel ciphertext across all `9 n` token slots simultaneously, hoisting BOTH
    /// `u128` lazy accumulation AND relinearization (`1` single `ModUp + ks_acc + ModDown` instead of `k`,
    /// and **ZERO** slot rotations!).
    pub fn inner_product_hoisted_limbs(
        &self,
        u: &CkksChannelCt,
        v: &CkksChannelCt,
        keys: &CkksServerKeys,
        k_drop: usize,
    ) -> CkksChannelCt {
        self.check_modulus_budget(u).expect("inner_product_hoisted left operand overflowed Q / 2");
        self.check_modulus_budget(v).expect("inner_product_hoisted right operand overflowed Q / 2");
        let lvl = u.level().min(v.level());
        let k = u.ct.k;
        assert!(k >= 1 && v.ct.k == k && k_drop >= 1 && lvl > k_drop);
        let rl = self.ring.rlen();
        let triples: Vec<(Vec<u64>, Vec<u64>, Vec<u64>)> = par_map(lvl, |j| {
            let pr = &self.ring.pr[j];
            let mut dj0 = vec![0u64; rl];
            let mut dj1 = vec![0u64; rl];
            let mut dj2 = vec![0u64; rl];
            for i in 0..rl {
                let (mut s0, mut s1, mut s2) = (0u128, 0u128, 0u128);
                for c in 0..k {
                    let idx = c * rl + i;
                    let (b1, a1) = (u.ct.b[j][idx] as u128, u.ct.a[j][idx] as u128);
                    let (b2, a2) = (v.ct.b[j][idx] as u128, v.ct.a[j][idx] as u128);
                    s0 += b1 * b2;
                    s1 += b1 * a2 + a1 * b2;
                    s2 += a1 * a2;
                }
                dj0[i] = pr.ctx().redc(s0);
                dj1[i] = pr.ctx().redc(s1);
                dj2[i] = pr.ctx().redc(s2);
            }
            (dj0, dj1, dj2)
        });
        let (mut d0, mut d1, mut d2) = (Vec::with_capacity(lvl), Vec::with_capacity(lvl), Vec::with_capacity(lvl));
        for (x0, x1, x2) in triples {
            d0.push(x0);
            d1.push(x1);
            d2.push(x2);
        }
        let [ks0, ks1] = self.ring.switch_rvec(&d2, 1, &keys.layout, &[(1, &keys.relin)])
            .pop().unwrap();
        drop(d2);
        for j in 0..lvl {
            let pr = &self.ring.pr[j];
            for i in 0..rl {
                let s0 = d0[j][i] + ks0[j][i];
                d0[j][i] = if s0 >= pr.p { s0 - pr.p } else { s0 };
                let s1 = d1[j][i] + ks1[j][i];
                d1[j][i] = if s1 >= pr.p { s1 - pr.p } else { s1 };
            }
        }
        let raw = CkksChannelCt::with_meta(RVecCt { k: 1, b: d0, a: d1, seed_a: None }, self.inner_product_raw_meta(&u.meta(), &v.meta(), keys));
        self.rescale_limbs_owned(raw, k_drop)
    }

    /// Bookkeeping of the relinearized `1`-channel sum of [`Self::inner_product_hoisted_limbs`] before its rescale.
    pub fn inner_product_raw_meta(&self, u: &CtMeta, v: &CtMeta, keys: &CkksServerKeys) -> CtMeta {
        let lvl = u.level.min(v.level);
        let k = u.k;
        let s_can = u.s_can_bound.max(v.s_can_bound);
        let ks_coeff_err = 2f64.powf(self.ring.ks_bound(&keys.relin, lvl, 1, 1));
        let ks_slot_err = switch_slot_error(&self.ring, &keys.relin, self.phi_inf, s_can, lvl);
        let kf = k as f64;
        let raw_slot_err = kf
            * ((u.scale * u.slot_msg_bound) * v.slot_err_bound
                + (v.scale * v.slot_msg_bound) * u.slot_err_bound
                + u.slot_err_bound * v.slot_err_bound)
            + ks_slot_err;
        let c_fac = self.can_coeff_factor();
        let coeff_direct = kf * c_fac * ((u.scale * u.slot_msg_bound) * v.err_bound + (v.scale * v.slot_msg_bound) * u.err_bound)
            + kf * self.ring.mul_factor() * u.err_bound * v.err_bound
            + ks_coeff_err;
        CtMeta {
            k: 1,
            level: lvl,
            seq_len: u.seq_len.min(v.seq_len),
            scale: u.scale * v.scale,
            slot_msg_bound: kf * u.slot_msg_bound * v.slot_msg_bound,
            slot_err_bound: raw_slot_err,
            err_bound: coeff_direct.min(self.phi_inv_inf * raw_slot_err),
            s_can_bound: s_can,
        }
    }

    /// Encrypted `ct x ct` matrix product `Y = X * W_enc` (`X`: `k` channels, `W_enc`: `k * n_out`
    /// constant-slot ciphertexts laid out `[kk * n_out + j]`) with **hoisted relinearization** (only
    /// `n_out` relinearizations instead of `k * n_out`), lazy `u128` accumulation (`1` `redc` per `k` sum!),
    /// and one `rescale`. Composes two stages directly for encrypted low-rank LoRA `((X A) B)`!
    pub fn ct_ct_matmul(&self, x: &CkksChannelCt, w_enc: &CkksChannelCt, n_out: usize, keys: &CkksServerKeys) -> CkksChannelCt {
        self.check_modulus_budget(x).expect("ct_ct_matmul left operand overflowed Q / 2");
        self.check_modulus_budget(w_enc).expect("ct_ct_matmul right operand overflowed Q / 2");
        let k = x.ct.k;
        let lvl = x.level().min(w_enc.level());
        assert!(w_enc.ct.k == k * n_out && lvl >= 2);
        let rl = self.ring.rlen();
        let triples: Vec<(usize, usize, Vec<u64>, Vec<u64>, Vec<u64>)> = par_map(lvl * n_out, |jo| {
            let (j, o) = (jo / n_out, jo % n_out);
            let pr = &self.ring.pr[j];
            let mut r0 = vec![0u64; rl];
            let mut r1 = vec![0u64; rl];
            let mut r2 = vec![0u64; rl];
            for i in 0..rl {
                let (mut s0, mut s1, mut s2) = (0u128, 0u128, 0u128);
                for kk in 0..k {
                    let x_idx = kk * rl + i;
                    let w_idx = (kk * n_out + o) * rl + i;
                    let (xb, xa) = (x.ct.b[j][x_idx] as u128, x.ct.a[j][x_idx] as u128);
                    let (wb, wa) = (w_enc.ct.b[j][w_idx] as u128, w_enc.ct.a[j][w_idx] as u128);
                    s0 += xb * wb;
                    s1 += xb * wa + xa * wb;
                    s2 += xa * wa;
                }
                r0[i] = pr.ctx().redc(s0);
                r1[i] = pr.ctx().redc(s1);
                r2[i] = pr.ctx().redc(s2);
            }
            (j, o, r0, r1, r2)
        });
        let mut d0 = vec![vec![0u64; n_out * rl]; lvl];
        let mut d1 = vec![vec![0u64; n_out * rl]; lvl];
        let mut d2 = vec![vec![0u64; n_out * rl]; lvl];
        for (j, o, r0, r1, r2) in triples {
            let dst = o * rl..(o + 1) * rl;
            d0[j][dst.clone()].copy_from_slice(&r0);
            d1[j][dst.clone()].copy_from_slice(&r1);
            d2[j][dst].copy_from_slice(&r2);
        }
        let [ks0, ks1] = self.ring.switch_rvec(&d2, n_out, &keys.layout, &[(1, &keys.relin)])
            .pop().unwrap();
        drop(d2);
        for j in 0..lvl {
            let pr = &self.ring.pr[j];
            for i in 0..n_out * rl {
                let s0 = d0[j][i] + ks0[j][i];
                d0[j][i] = if s0 >= pr.p { s0 - pr.p } else { s0 };
                let s1 = d1[j][i] + ks1[j][i];
                d1[j][i] = if s1 >= pr.p { s1 - pr.p } else { s1 };
            }
        }
        let s_can = x.s_can_bound.max(w_enc.s_can_bound);
        let ks_coeff_err = 2f64.powf(self.ring.ks_bound(&keys.relin, lvl, 1, 1));
        let ks_slot_err = switch_slot_error(&self.ring, &keys.relin, self.phi_inf, s_can, lvl);
        let kf = k as f64;
        let raw_slot_err = kf
            * ((x.scale * x.slot_msg_bound) * w_enc.slot_err_bound
                + (w_enc.scale * w_enc.slot_msg_bound) * x.slot_err_bound
                + x.slot_err_bound * w_enc.slot_err_bound)
            + ks_slot_err;
        let c_fac = self.can_coeff_factor();
        let coeff_direct = kf * c_fac * ((x.scale * x.slot_msg_bound) * w_enc.err_bound + (w_enc.scale * w_enc.slot_msg_bound) * x.err_bound)
            + kf * self.ring.mul_factor() * x.err_bound * w_enc.err_bound
            + ks_coeff_err;
        let raw = CkksChannelCt {
            ct: RVecCt { k: n_out, b: d0, a: d1, seed_a: None },
            seq_len: x.seq_len,
            scale: x.scale * w_enc.scale,
            slot_msg_bound: kf * x.slot_msg_bound * w_enc.slot_msg_bound,
            slot_err_bound: raw_slot_err,
            err_bound: coeff_direct.min(self.phi_inv_inf * raw_slot_err),
            s_can_bound: s_can,
        };
        self.rescale(&raw)
    }

    /// Encrypts a private matrix `M` (`rows x cols`) as constant-slot ciphertexts (same scalar `M[r, c]`
    /// broadcast across all `9 n` token slots) for [`Self::ct_ct_matmul`].
    pub fn encrypt_const_matrix(
        &self,
        sk: &SecretKey,
        mat: &[f64],
        rows: usize,
        cols: usize,
        scale: f64,
        lvl: usize,
        seeds: &SeedSource,
    ) -> CkksChannelCt {
        assert_eq!(mat.len(), rows * cols);
        let sc = self.enc.slot_count();
        let mut slots = Vec::with_capacity(rows * cols * sc);
        for &v in mat {
            slots.extend(std::iter::repeat_n(v, sc));
        }
        self.encrypt_channels(sk, &slots, rows * cols, self.enc.seq_cap(), scale, lvl, seeds)
    }

    /// Fallible residual addition `x + y`: rejects mismatched channel counts, mismatched fixed-point scales
    /// (`|x.scale - y.scale| > 2%` of `max`), or target-level `Q_min / 2` overflow!
    pub fn try_add_channels(&self, x: &CkksChannelCt, y: &CkksChannelCt) -> Result<CkksChannelCt, String> {
        if x.ct.a.len() != x.level() || y.ct.a.len() != y.level() {
            return Err("add_channels: malformed operand".into());
        }
        let m = self.add_meta(&x.meta(), &y.meta())?;
        let lvl = m.level;
        let rl = self.ring.rlen();
        let pairs: Vec<(Vec<u64>, Vec<u64>)> = par_map(lvl, |j| {
            let pr = &self.ring.pr[j];
            let mut bj = vec![0u64; x.ct.k * rl];
            let mut aj = vec![0u64; x.ct.k * rl];
            for i in 0..x.ct.k * rl {
                let sb = x.ct.b[j][i] + y.ct.b[j][i];
                bj[i] = if sb >= pr.p { sb - pr.p } else { sb };
                let sa = x.ct.a[j][i] + y.ct.a[j][i];
                aj[i] = if sa >= pr.p { sa - pr.p } else { sa };
            }
            (bj, aj)
        });
        let (b, a): (Vec<_>, Vec<_>) = pairs.into_iter().unzip();
        Ok(CkksChannelCt::with_meta(RVecCt { k: x.ct.k, b, a, seed_a: None }, m))
    }

    /// Bookkeeping and admission checks of [`Self::try_add_channels`] (the output is at the lower level).
    pub fn add_meta(&self, x: &CtMeta, y: &CtMeta) -> Result<CtMeta, String> {
        if x.k != y.k {
            return Err(format!("add_channels channel mismatch: {} vs {}", x.k, y.k));
        }
        self.check_meta_budget(x)?;
        self.check_meta_budget(y)?;
        let max_scale = x.scale.max(y.scale);
        let scale_diff = (x.scale - y.scale).abs();
        if scale_diff > 0.02 * max_scale {
            return Err(format!(
                "add_channels scale mismatch: x.scale = {:.4e} vs y.scale = {:.4e} (diff {:.2}%)",
                x.scale,
                y.scale,
                100.0 * scale_diff / max_scale
            ));
        }
        let avg_scale = 0.5 * (x.scale + y.scale);
        let drift_slot = 0.5 * scale_diff * (x.slot_msg_bound + y.slot_msg_bound);
        let drift_err = self.phi_inv_inf * drift_slot;
        let slot_err = x.slot_err_bound + y.slot_err_bound + drift_slot;
        let out = CtMeta {
            k: x.k,
            level: x.level.min(y.level),
            seq_len: x.seq_len.min(y.seq_len),
            scale: avg_scale,
            slot_msg_bound: x.slot_msg_bound + y.slot_msg_bound,
            slot_err_bound: slot_err,
            err_bound: (x.err_bound + y.err_bound + drift_err).min(self.phi_inv_inf * slot_err),
            s_can_bound: x.s_can_bound.max(y.s_can_bound),
        };
        self.check_meta_budget(&out)?;
        Ok(out)
    }

    /// Bookkeeping of [`Self::drop_level_to`].
    pub fn drop_meta(&self, x: &CtMeta, target_lvl: usize) -> Result<CtMeta, String> {
        if target_lvl == 0 || target_lvl > x.level {
            return Err(format!("drop_level_to {target_lvl} from level {}", x.level));
        }
        let out = CtMeta { level: target_lvl, ..*x };
        self.check_meta_budget(&out)?;
        Ok(out)
    }

    pub fn phi_inf(&self) -> f64 {
        self.phi_inf
    }

    pub fn phi_inv_inf(&self) -> f64 {
        self.phi_inv_inf
    }

    /// Residual addition `x + y` (aligning levels by dropping top limbs when scales match closely).
    pub fn add_channels(&self, x: &CkksChannelCt, y: &CkksChannelCt) -> CkksChannelCt {
        self.try_add_channels(x, y).expect("add_channels failed scale or modulus budget check")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The `@ fhe(K; nu)` grade follows the tropical semiring and `verify_tropical_grade` refuses a grade that
    /// understates the noise, names another level, is `Inf`, or overruns the headroom.
    #[test]
    fn tropical_noise_carrier_grades_and_budget_verification() {
        let ring = C127Ring::with_chain(16, &crate::c127_ctct_lora::Chain::rns30(16, 4, 2));
        let eng = CkksEngine::new(&ring);
        let phi = eng.enc.phi_inv_inf_norm();
        let b = ClientChannelBudget {
            expected_channels: 2,
            expected_level: 3,
            expected_scale: eng.default_scale(),
            slot_msg_bound: 1.0,
            slot_err_bound: 100.0,
            coeff_err_bound: 1000.0,
        };
        let g = b.tropical_grade(&ring, phi);
        assert_eq!((g.limbs, g.nu), (3, Some(10)));
        assert!(g.within_budget() && g.budget_bits > 40);
        assert!(b.verify_tropical_grade(&ring, phi, &g).is_ok());
        assert!(b.verify_tropical_grade(&ring, phi, &g.seq(5)).is_ok());
        assert!(b.verify_tropical_grade(&ring, phi, &C127TropicalNoiseCarrier { nu: Some(9), ..g }).is_err());
        assert!(b.verify_tropical_grade(&ring, phi, &C127TropicalNoiseCarrier { limbs: 2, ..g }).is_err());
        assert!(b.verify_tropical_grade(&ring, phi, &C127TropicalNoiseCarrier { nu: None, ..g }).is_err());
        assert!(b.verify_tropical_grade(&ring, phi, &g.seq(g.budget_bits)).is_err());
        // Semiring laws: `max` join, `+` sequence, `Inf` absorbing, `0` unit.
        let h = C127TropicalNoiseCarrier { limbs: 2, nu: Some(14), budget_bits: 50 };
        assert_eq!(g.join(h).nu, Some(14));
        assert_eq!(g.join(h).limbs, 2);
        assert_eq!(g.seq(0), g);
        assert_eq!(g.seq(u32::MAX).nu, None);
        assert_eq!(g.after_add(h).nu, Some(15));
        let w: Vec<i8> = vec![100, -100, 27, 3, 0, -1];
        assert_eq!(g.after_plain_gemm(&w, 3, 2).nu, Some(10 + 7));
        assert_eq!(C127TropicalNoiseCarrier::grade_of(0.5), Some(0));
        assert_eq!(C127TropicalNoiseCarrier::grade_of(f64::NAN), None);
    }
    use crate::c127_ctct_lora::{crt_t, C127Ring, RelinMode, T_PRIMES};

    fn rnd(seed: &mut u64, m: i64) -> i64 {
        *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        ((*seed >> 33) as i64 % (2 * m + 1)) - m
    }

    fn clear_matmul(x: &[i8], w: &[i8], t_tok: usize, k: usize, n_out: usize) -> Vec<i64> {
        (0..t_tok * n_out)
            .map(|i| (0..k).map(|kk| x[(i / n_out) * k + kk] as i64 * w[kk * n_out + i % n_out] as i64).sum())
            .collect()
    }

    #[test]
    fn coeff_gemm_residues_matches_u128_reference_at_extreme_residues() {
        let ring = C127Ring::new(4);
        let pr = &ring.pr[0];
        let (k, rl, n_out) = (37, 72, 5);
        let mut s = 3u64;
        // residues at 0, 1, p - 1 and random, weights at -128, 127 and random
        let src: Vec<u64> = (0..k * rl)
            .map(|i| match i % 4 {
                0 => 0,
                1 => pr.p - 1,
                2 => 1,
                _ => (rnd(&mut s, 1 << 40).unsigned_abs() * 7919) % pr.p,
            })
            .collect();
        let w: Vec<i8> = (0..k * n_out).map(|i| if i % 3 == 0 { -128 } else if i % 3 == 1 { 127 } else { rnd(&mut s, 127) as i8 }).collect();
        let got = coeff_gemm_residues(pr.ctx(), pr.p, &src, k, rl, &w, n_out);
        for j in 0..n_out {
            for i in 0..rl {
                let want = (0..k).fold(0i128, |a, kk| a + w[kk * n_out + j] as i128 * src[kk * rl + i] as i128).rem_euclid(pr.p as i128);
                assert_eq!(got[j * rl + i] as i128, want, "j {j} i {i}");
            }
        }
    }

    /// Both plaintext primes, CRT: the decrypted output is the exact integer product, at full occupancy
    /// (`t_tok = 18 n`), with signed int8 activations and weights including ternary columns.
    #[test]
    fn matmul_plain_decrypts_to_the_exact_integer_product() {
        let ring = C127Ring::new(16);
        let rl = ring.rlen();
        let (t_tok, n_out) = (rl, 9);
        let mut s = 0xC0EFu64;
        // Token 0 is all 127, token 1 all -127, column 3 all 127: outputs (0, 3) and (1, 3) are +-80 * 127^2 =
        // +-1,290,320, past t_0 / 2 = 1,048,004, so the CRT across both plaintext primes is needed.
        let k = 80;
        let mut x: Vec<i8> = (0..t_tok * k).map(|_| rnd(&mut s, 127) as i8).collect();
        x[..k].fill(127);
        x[k..2 * k].fill(-127);
        let mut w: Vec<i8> = (0..k * n_out).map(|i| if i % n_out < 3 { rnd(&mut s, 1) as i8 } else { rnd(&mut s, 127) as i8 }).collect();
        for kk in 0..k {
            w[kk * n_out + 3] = 127;
        }
        let want = clear_matmul(&x, &w, t_tok, k, n_out);
        assert!(want.iter().any(|&v| 2 * v.unsigned_abs() > T_PRIMES[0]), "some output must need both plaintext primes");
        let seeds = SeedSource::FixedForBenchmark(b"c127-coeff-gemm-test");
        let dec: Vec<Vec<i64>> = T_PRIMES
            .iter()
            .map(|&t| {
                let fhe = C127CtCt::keygen(&ring, t, RelinMode::HybridR2, &seeds);
                let y = fhe.matmul_plain(&fhe.encrypt_channels(&x, t_tok, k, &seeds), &w, n_out).expect("fits");
                let (slots, noise) = fhe.decrypt_rvec(&y.ct);
                assert!(noise <= y.coeff_bound.log2(), "measured 2^{noise:.1} above the bound 2^{:.1}", y.coeff_bound.log2());
                fhe.decode_channels(&slots, t_tok, n_out)
            })
            .collect();
        assert_eq!(crt_t(&dec[0], &dec[1]), want);
    }

    /// The comparison path decrypts to the same product (slot-packed input, `T <= n`), in every slot.
    #[test]
    fn matmul_plain_slots_decrypts_to_the_product_in_every_slot() {
        let ring = C127Ring::new(16);
        let (n, rl) = (ring.n, ring.rlen());
        let (t_tok, k_in, r) = (n, 54, 9);
        let sh = LoraShape::new(n, t_tok, k_in, r, n);
        let mut s = 0x51075u64;
        let x: Vec<i8> = (0..t_tok * k_in).map(|_| rnd(&mut s, 127) as i8).collect();
        let w: Vec<i8> = (0..k_in * r).map(|_| rnd(&mut s, 127) as i8).collect();
        let want = clear_matmul(&x, &w, t_tok, k_in, r);
        let seeds = SeedSource::FixedForBenchmark(b"c127-coeff-gemm-slots");
        let fhe = C127CtCt::keygen(&ring, T_PRIMES[0], RelinMode::HybridR2, &seeds);
        let tt = fhe.t() as i64;
        let ct_x = fhe.encrypt(&fhe.encode_x(&x, &sh), sh.k1, &seeds);
        let y = fhe.matmul_plain_slots(&ct_x, &fhe.encode_plain_right(&w, k_in, r), r);
        let (d, _) = fhe.decrypt_rvec(&y);
        for z in 0..r {
            for l in 0..DEG_W {
                for tok in 0..t_tok {
                    assert_eq!((d[z * rl + l * n + tok] - want[tok * r + z]).rem_euclid(tt), 0, "col {z} slot {l} tok {tok}");
                }
            }
        }
    }

    /// A weight column with `||W_j||_1 1.5 t >= Q / 2` would decrypt to garbage; the call must refuse it.
    /// `2^85.4` is the largest column norm that fits: `K = 2^78` int8 entries would be needed, so the test
    /// raises the input's bound instead, which is the same check.
    #[test]
    fn matmul_plain_refuses_an_output_bound_above_q_over_2() {
        let ring = C127Ring::new(4);
        let seeds = SeedSource::FixedForBenchmark(b"c127-coeff-gemm-refuse");
        let fhe = C127CtCt::keygen(&ring, T_PRIMES[0], RelinMode::HybridR2, &seeds);
        let (t_tok, k) = (8, 3);
        let mut x = fhe.encrypt_channels(&vec![1i8; t_tok * k], t_tok, k, &seeds);
        let w = vec![127i8; k];
        x.coeff_bound = 2f64.powi(107) / (3.0 * 127.0) * 1.01;
        assert!(fhe.matmul_plain(&x, &w, 1).is_err());
        x.coeff_bound = 2f64.powi(107) / (3.0 * 127.0) * 0.99;
        assert!(fhe.matmul_plain(&x, &w, 1).is_ok());
        x.coeff_bound = f64::NAN;
        assert!(fhe.matmul_plain(&x, &w, 1).is_err(), "a NaN bound");
        x.coeff_bound = -1.0;
        assert!(fhe.matmul_plain(&x, &w, 1).is_err(), "a negative bound");
        x.coeff_bound = 2f64.powi(106) / (3.0 * 127.0) * 0.99;
        assert!(fhe.matmul_plain(&x, &w[..2], 1).is_err(), "a weight matrix of the wrong size");
    }

    #[test]
    fn causal_conv_channel_coeff_is_exact_with_zero_tmod_lift_or_gamma_w_blowup() {
        let ring = C127Ring::new(16);
        let (n, rl) = (ring.n, ring.rlen());
        let (k, taps, block_sup) = (6usize, 4usize, 10usize);
        let mut s = 0xCA05_C0EFu64;
        // Fill 18 independent token blocks of length `block_sup <= n - taps + 1` per channel.
        let mut x = vec![0i8; rl * k];
        for l in 0..DEG_W {
            for pos in 0..block_sup {
                let tok = l * n + pos;
                for c in 0..k {
                    x[tok * k + c] = rnd(&mut s, 60) as i8;
                }
            }
        }
        let kernels: Vec<i8> = (0..k * taps).map(|_| rnd(&mut s, 8) as i8).collect();
        let seeds = SeedSource::FixedForBenchmark(b"c127-channel-scalar-conv");
        let fhe = C127CtCt::keygen(&ring, T_PRIMES[0], RelinMode::HybridR2, &seeds);
        let xo = fhe.encrypt_channels(&x, rl, k, &seeds);
        let yo = fhe.causal_conv_channel_coeff(&xo, &kernels, taps, block_sup).expect("fits");
        // Noise bound must grow ONLY by `max_c ||k_c||_1 <= 4 * 8 = 32` (zero `t/2` lift, zero `gamma_W = 239`!).
        assert!(yo.coeff_bound <= 32.0 * xo.coeff_bound + 1e-6);
        let (slots, noise) = fhe.decrypt_rvec(&yo.ct);
        assert!(noise <= yo.coeff_bound.log2() + 1e-6, "measured 2^{noise:.2} > bound 2^{:.2}", yo.coeff_bound.log2());
        let dec = fhe.decode_channels(&slots, rl, k);
        let tt = fhe.t() as i64;
        for l in 0..DEG_W {
            for pos in 0..block_sup + taps - 1 {
                let tok = l * n + pos;
                for c in 0..k {
                    let mut want = 0i64;
                    for tau in 0..taps {
                        if pos >= tau && pos - tau < block_sup {
                            want += kernels[c * taps + tau] as i64 * x[(l * n + pos - tau) * k + c] as i64;
                        }
                    }
                    assert_eq!((dec[tok * k + c] - want).rem_euclid(tt), 0, "l={l} pos={pos} c={c}");
                }
            }
        }
        // Falsifier: support exceeding `n - taps + 1` is rejected before wraparound.
        assert!(fhe.causal_conv_channel_coeff(&xo, &kernels, taps, n - taps + 2).is_err());
    }

    #[test]
    fn ckks30_end_to_end_conv_gemm_bilinear_gate_and_lora_zero_client_rtts() {
        use crate::c127_ctct_lora::Chain;
        let n = 16;
        let chain = Chain::rns30(n, 6, 2);
        let ring = C127Ring::with_chain(n, &chain);
        let eng = CkksEngine::new(&ring);
        let seeds = SeedSource::FixedForBenchmark(b"ckks30-e2e-composable");
        let sk = SecretKey::keygen_with_tag(&ring, 3030, &seeds);
        let taps = 3usize;
        let keys = CkksServerKeys::gen(&ring, &sk, taps, &seeds);

        let (k_in, d_mid, r_lora, n_out) = (4usize, 3usize, 2usize, 3usize);
        let (sc, half) = (eng.enc.slot_count(), eng.enc.seq_cap());
        let seq_len = half; // full occupancy: 18 sequences x (n/2) tokens = 9n tokens!
        let mut st = 0x30B1_7F4Eu64;
        let frnd = |s: &mut u64, amp: f64| -> f64 { (rnd(s, 1000) as f64 / 1000.0) * amp };

        // Input activations X in [-0.5, 0.5] across k_in channels x 9n token slots.
        let x_clear: Vec<f64> = (0..k_in * sc).map(|_| frnd(&mut st, 0.5)).collect();
        let kernels: Vec<f64> = (0..k_in * taps).map(|_| frnd(&mut st, 0.4)).collect();
        let w1_i8: Vec<i8> = (0..k_in * d_mid).map(|_| rnd(&mut st, 64) as i8).collect();
        let w2_i8: Vec<i8> = (0..k_in * d_mid).map(|_| rnd(&mut st, 64) as i8).collect();
        let w_down_i8: Vec<i8> = (0..d_mid * n_out).map(|_| rnd(&mut st, 64) as i8).collect();
        let w_quant = 128.0f64;
        let a_clear: Vec<f64> = (0..k_in * r_lora).map(|_| frnd(&mut st, 0.35)).collect();
        let b_clear: Vec<f64> = (0..r_lora * n_out).map(|_| frnd(&mut st, 0.35)).collect();

        // Cleartext reference:
        //   X1 = causal_conv(X, kernels)
        //   U  = X1 * (W1 / 128),  V = X1 * (W2 / 128)
        //   G  = U (x) V   (elementwise bilinear gate across all 9n tokens!)
        //   Y_base = G * (W_down / 128)
        //   Y_lora = (X1 * A) * B
        //   Y  = Y_base + Y_lora
        let mut x1_ref = vec![0.0f64; k_in * sc];
        for c in 0..k_in {
            for seq in 0..DEG_W {
                for t in 0..seq_len {
                    let mut sum = 0.0;
                    for tau in 0..taps {
                        if t >= tau {
                            sum += kernels[c * taps + tau] * x_clear[c * sc + seq * half + (t - tau)];
                        }
                    }
                    x1_ref[c * sc + seq * half + t] = sum;
                }
            }
        }
        let matmul_ref = |inp: &[f64], k: usize, w: &[i8], m: usize| -> Vec<f64> {
            let mut out = vec![0.0f64; m * sc];
            for j in 0..m {
                for p in 0..sc {
                    let mut s = 0.0;
                    for c in 0..k {
                        s += inp[c * sc + p] * (w[c * m + j] as f64 / w_quant);
                    }
                    out[j * sc + p] = s;
                }
            }
            out
        };
        let u_ref = matmul_ref(&x1_ref, k_in, &w1_i8, d_mid);
        let v_ref = matmul_ref(&x1_ref, k_in, &w2_i8, d_mid);
        let g_ref: Vec<f64> = u_ref.iter().zip(&v_ref).map(|(a, b)| a * b).collect();
        let y_base_ref = matmul_ref(&g_ref, d_mid, &w_down_i8, n_out);
        let mut h_lora_ref = vec![0.0f64; r_lora * sc];
        for r in 0..r_lora {
            for p in 0..sc {
                for c in 0..k_in {
                    h_lora_ref[r * sc + p] += x1_ref[c * sc + p] * a_clear[c * r_lora + r];
                }
            }
        }
        let mut y_ref = y_base_ref.clone();
        for o in 0..n_out {
            for p in 0..sc {
                for r in 0..r_lora {
                    y_ref[o * sc + p] += h_lora_ref[r * sc + p] * b_clear[r * n_out + o];
                }
            }
        }

        // Server-side encrypted pass: ZERO client round-trips, L = 6 30-bit limbs!
        let scale0 = eng.default_scale();
        let ct_x = eng.encrypt_channels(&sk, &x_clear, k_in, seq_len, scale0, 6, &seeds);
        let ct_a = eng.encrypt_const_matrix(&sk, &a_clear, k_in, r_lora, scale0, 5, &seeds);
        let ct_b = eng.encrypt_const_matrix(&sk, &b_clear, r_lora, n_out, scale0, 4, &seeds);

        // Layer 1: Token-slot causal conv (level 6 -> 5)
        let ct_x1 = eng.causal_conv_slots(&ct_x, &kernels, taps, &keys);
        assert_eq!(ct_x1.level(), 5);
        let err_conv = eng.decrypt_channels(&sk, &ct_x1).iter().zip(&x1_ref).map(|(a, b)| (a - b).abs()).fold(0.0f64, f64::max);
        assert!(err_conv < 1e-3, "causal_conv_slots max err {err_conv}");

        // Layer 2: Dual plaintext-weight GEMMs W_1, W_2 (level 5 -> 4)
        let ct_u = eng.matmul_plain(&ct_x1, &w1_i8, d_mid, w_quant, true);
        let ct_v = eng.matmul_plain(&ct_x1, &w2_i8, d_mid, w_quant, true);
        assert_eq!((ct_u.level(), ct_v.level()), (4, 4));

        // Layer 3: Elementwise token-wise bilinear gate U (x) V (level 4 -> 3)
        let ct_g = eng.bilinear_gate(&ct_u, &ct_v, &keys);
        assert_eq!(ct_g.level(), 3);
        let err_gate = eng.decrypt_channels(&sk, &ct_g).iter().zip(&g_ref).map(|(a, b)| (a - b).abs()).fold(0.0f64, f64::max);
        assert!(err_gate < 1e-3, "bilinear_gate max err {err_gate}");

        // Layer 4: Public down-projection G * W_down (level 3 -> 2)
        let ct_base = eng.matmul_plain(&ct_g, &w_down_i8, n_out, w_quant, true);
        assert_eq!(ct_base.level(), 2);

        // Parallel private LoRA branch: (X1 * A_enc) * B_enc (level 5 -> 4 -> 3 -> aligned to 2)
        let ct_h = eng.ct_ct_matmul(&ct_x1, &ct_a, r_lora, &keys);
        let ct_lora = eng.ct_ct_matmul(&ct_h, &ct_b, n_out, &keys);
        assert_eq!(ct_lora.level(), 3);

        // Residual sum Y = Y_base + Y_lora at level 2 -> client decrypts ONCE at the very end!
        let ct_y = eng.add_channels(&ct_base, &ct_lora);
        assert_eq!(ct_y.level(), 2);
        let y_dec = eng.decrypt_channels(&sk, &ct_y);
        let err_y = y_dec.iter().zip(&y_ref).map(|(a, b)| (a - b).abs()).fold(0.0f64, f64::max);
        assert!(err_y < 2e-3, "end-to-end 30-bit multi-layer max err {err_y}");
    }

    /// 128-bit secure parameter smoke check: `n = 1024` (`N = 18,432`), `L = 6` data + `2` special 30-bit
    /// primes (`log2(QP) = 240` bits), verifying multi-layer `matmul_plain` + `bilinear_gate` + `rescale`
    /// with zero client round-trips across `9,216` token slots per channel!
    #[test]
    fn ckks30_n1024_secure_chain_composes_matmul_and_bilinear_gate() {
        use crate::c127_ctct_lora::Chain;
        let n = 1024;
        let chain = Chain::rns30(n, 6, 2);
        let ring = C127Ring::with_chain(n, &chain);
        assert!(ring.is_rns30());
        assert_eq!(ring.rlen(), 18_432);
        let qp_bits: f64 = ring.pr.iter().map(|p| (p.p as f64).log2()).sum();
        assert!(qp_bits > 235.0 && qp_bits < 240.0, "expected 8 x 30-bit chain, got {qp_bits:.1} bits");

        let eng = CkksEngine::new(&ring);
        let seeds = SeedSource::FixedForBenchmark(b"ckks30-n1024-secure");
        let sk = SecretKey::keygen_with_tag(&ring, 1024, &seeds);
        let keys = CkksServerKeys::gen(&ring, &sk, 1, &seeds);

        let sc = eng.enc.slot_count(); // 9,216 tokens per channel!
        assert_eq!(sc, 9_216);
        let scale0 = eng.default_scale();
        let x: Vec<f64> = (0..2 * sc).map(|i| (((i * 37) % 200) as f64 - 100.0) / 250.0).collect();
        let w1: Vec<i8> = vec![64, -32]; // 2 x 1
        let w2: Vec<i8> = vec![-48, 80]; // 2 x 1
        let ct_x = eng.encrypt_channels(&sk, &x, 2, eng.enc.seq_cap(), scale0, 6, &seeds);
        let ct_u = eng.matmul_plain(&ct_x, &w1, 1, 128.0, true);
        let ct_v = eng.matmul_plain(&ct_x, &w2, 1, 128.0, true);
        let ct_g = eng.bilinear_gate(&ct_u, &ct_v, &keys);
        assert_eq!(ct_g.level(), 4);
        let dec = eng.decrypt_channels(&sk, &ct_g);
        let mut max_err = 0.0f64;
        for p in 0..sc {
            let u = x[p] * (64.0 / 128.0) + x[sc + p] * (-32.0 / 128.0);
            let v = x[p] * (-48.0 / 128.0) + x[sc + p] * (80.0 / 128.0);
            max_err = max_err.max((dec[p] - u * v).abs());
        }
        assert!(max_err < 1e-3, "n=1024 bilinear gate max_err = {max_err}");
    }

    #[test]
    fn ckks_engine_rejects_scale_mismatch_modulus_overflow_and_bounds_large_messages() {
        use crate::c127_ctct_lora::Chain;
        let n = 16;
        let chain = Chain::rns30(n, 5, 2);
        let ring = C127Ring::with_chain(n, &chain);
        let eng = CkksEngine::new(&ring);
        let seeds = SeedSource::FixedForBenchmark(b"ckks30-budget-falsifiers");
        let sk = SecretKey::keygen_with_tag(&ring, 4242, &seeds);
        let keys = CkksServerKeys::gen(&ring, &sk, 2, &seeds);
        let sc = eng.enc.slot_count();
        let scale0 = eng.default_scale();

        // 1. Adding an unrescaled (`Delta * w_quant`) ciphertext to a `Delta` ciphertext is rejected!
        let x: Vec<f64> = (0..2 * sc).map(|i| ((i as f64 * 0.21).cos()) * 0.7).collect();
        let ct_x = eng.encrypt_channels(&sk, &x, 2, eng.enc.seq_cap(), scale0, 5, &seeds);
        let w: Vec<i8> = vec![64, -32, 16, 48];
        let ct_unrescaled = eng.matmul_plain(&ct_x, &w, 2, 128.0, false);
        assert!(
            eng.try_add_channels(&ct_x, &ct_unrescaled).is_err(),
            "try_add_channels must reject 128x scale mismatch"
        );

        // 2. Dropping levels below the active scale + noise budget (`lvl = 1`, `Q_1 ~ 2^30`, while `ct_unrescaled`
        //    sits at `scale = 128 * 2^30 ~ 2^37`) is caught by `check_modulus_budget`!
        let mut forged = ct_unrescaled.clone();
        forged.ct.b.truncate(1);
        forged.ct.a.truncate(1);
        assert!(eng.check_modulus_budget(&forged).is_err(), "modulus wrap must be rejected");
        assert!(eng.try_decrypt_channels(&sk, &forged).is_err(), "decrypt must refuse wrapped ct");

        // 3. Large-amplitude (`|m| = 8.0 > 1.0`) and zero-amplitude (`m = 0`) bilinear gate error bounds stay sound!
        let big: Vec<f64> = (0..sc).map(|i| if i % 2 == 0 { 8.0 } else { -7.5 }).collect();
        let zero = vec![0.0f64; sc];
        let ct_big = eng.encrypt_channels(&sk, &big, 1, eng.enc.seq_cap(), scale0, 5, &seeds);
        let ct_zero = eng.encrypt_channels(&sk, &zero, 1, eng.enc.seq_cap(), scale0, 5, &seeds);
        let ct_sq = eng.bilinear_gate(&ct_big, &ct_big, &keys);
        let raw_sq = eng.try_decrypt_raw_channel_coeffs(&sk, &ct_sq).unwrap();
        let want_sq: Vec<f64> = big.iter().map(|v| v * v).collect();
        let want_coef = eng.enc.encode(&want_sq, ct_sq.scale);
        let max_coef_err = raw_sq[0]
            .iter()
            .zip(&want_coef)
            .map(|(&g, &w)| (g - w as f64).abs())
            .fold(0.0f64, f64::max);
        assert!(
            max_coef_err <= ct_sq.err_bound,
            "large-message coeff error {max_coef_err:.1} exceeded tracked bound {:.1}",
            ct_sq.err_bound
        );
        let ct_zz = eng.bilinear_gate(&ct_zero, &ct_zero, &keys);
        let raw_zz = eng.try_decrypt_raw_channel_coeffs(&sk, &ct_zz).unwrap();
        let max_zz = raw_zz[0].iter().map(|v| v.abs()).fold(0.0f64, f64::max);
        assert!(max_zz <= ct_zz.err_bound, "zero-message error {max_zz:.1} exceeded bound {:.1}", ct_zz.err_bound);
    }
}

#[cfg(test)]
mod constant_bias_tests {
    use super::*;

    #[test]
    fn compact_bias_planes_match_full_inverse_embedding() {
        for n in [16, 64, 1024, 2048] {
            let ring = C127Ring::with_chain(n, &crate::c127_ctct_lora::Chain::rns30(n, 4, 2));
            let eng = CkksEngine::new(&ring);
            for scale in [2f64.powi(30), 2f64.powi(60), 1.004e18] {
                for v in [0., -0., 0.5 / scale, -1.5 / scale, 0.01, -0.03125, 0.37123456789] {
                    let old = eng.bias_plain_eval(v, scale, 4);
                    let compact = eng.bias_planes(v, scale, 4);
                    for (limb, planes) in old.iter().zip(compact) {
                        for (run, expected) in limb.chunks_exact(n).zip(planes) {
                            assert!(run.iter().all(|&x| x == expected), "n={n}, scale={scale}, value={v}");
                        }
                    }
                }
            }
        }
    }
}
