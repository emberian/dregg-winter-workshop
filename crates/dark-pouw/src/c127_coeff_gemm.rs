// SPDX-License-Identifier: Apache-2.0 OR MIT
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

use crate::c127_ctct_lora::{
    mod_gemm_abt, C127CtCt, C127Ring, KeyShape, KsKey, KsLayout, LoraShape, RVecCt, SecretKey, Shape, DEG_W,
};
use crate::par::par_map;
use crate::limb_gemm::gemm_at_w;
use crate::par::par_chunks_mut;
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

fn inv_mod_prime(a: u64, p: u64) -> u64 {
    pow_mod_u64(a, p - 2, p)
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

impl CkksServerKeys {
    pub fn gen(ring: &C127Ring, sk: &SecretKey, max_taps: usize, seeds: &SeedSource) -> Self {
        let layout = KsLayout::per_prime(ring, ring.l);
        let s2: Vec<Vec<u64>> = (0..ring.pr.len())
            .map(|j| sk.s_eval[j].iter().map(|&v| ring.pr[j].ctx().mul(v, v)).collect())
            .collect();
        let relin = KsKey::gen_layout(ring, sk, 1, &s2, KeyShape::R, layout.clone(), seeds, b"ckks30/relin");
        let enc = C127CkksEncoder::new(ring.n);
        let mut shift_keys = BTreeMap::new();
        for tau in 1..max_taps {
            let h = enc.causal_shift_galois(tau);
            let tgt = sk.automorphism(ring, h, 0);
            let label = format!("ckks30/shift/{tau}/{h}");
            shift_keys.insert(h, KsKey::gen_layout(ring, sk, 1, &tgt, KeyShape::R, layout.clone(), seeds, label.as_bytes()));
        }
        Self { layout, relin, shift_keys }
    }
}

/// Channel-major vector of `k` leveled 30-bit CKKS token-slot ciphertexts (`9 n` real token slots per
/// channel: `18` sequences x `n / 2` tokens), supporting `causal_conv_slots`, `matmul_plain`,
/// `bilinear_gate`, and `lora_branch` end to end on the server with zero client round-trips.
pub struct CkksChannelCt {
    pub ct: RVecCt,
    pub seq_len: usize,
    pub scale: f64,
    pub err_bound: f64,
}

impl CkksChannelCt {
    pub fn level(&self) -> usize {
        self.ct.b.len()
    }
}

/// Server + client context for 30-bit leveled RNS-CKKS composable matrix-FHE.
pub struct CkksEngine<'r> {
    pub ring: &'r C127Ring,
    pub enc: C127CkksEncoder,
}

impl<'r> CkksEngine<'r> {
    pub fn new(ring: &'r C127Ring) -> Self {
        assert!(ring.is_rns30(), "CkksEngine requires a 30-bit RNS chain (all primes < 2^30)");
        Self { ring, enc: C127CkksEncoder::new(ring.n) }
    }

    /// Default fixed-point scale (`q_{l-1} ~ 2^30`) matched to the chain's rescaling primes.
    pub fn default_scale(&self) -> f64 {
        self.ring.pr[self.ring.l - 1].p as f64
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
        let (rl, sc) = (self.ring.rlen(), self.enc.slot_count());
        assert!(x_ch_slots.len() == k * sc && seq_len <= self.enc.seq_cap() && lvl >= 1 && lvl <= self.ring.l);
        sk.charge_samples((k * rl) as u64).expect("C127 SecretKey sample cap exceeded");
        let batch = sk.next_batch();
        let (raw_a, raw_e) = (seeds.draw(b"c127ckks30/seed_a"), seeds.draw(b"c127ckks30/seed_e"));
        let mut ha = Ts::new(ds::SEED);
        ha.absorb(&raw_a).absorb(b"c127ckks30/batch_a").absorb_u64(lvl as u64).absorb_u64(batch);
        let seed_a = ha.digest();
        let mut he = Ts::new(ds::NOISE);
        he.absorb(&raw_e).absorb(b"c127ckks30/batch_e").absorb_u64(lvl as u64).absorb_u64(batch).absorb(&seed_a);
        let seed_e = he.digest();

        let coeffs: Vec<Vec<i128>> = par_map(k, |c| {
            let mut m = self.enc.encode(&x_ch_slots[c * sc..(c + 1) * sc], scale);
            let mut h = Ts::new(ds::NOISE);
            h.absorb(&seed_e).absorb(b"c127ckks30_e").absorb_u64(batch).absorb_u64(c as u64);
            let mut st = h.reader();
            for v in &mut m {
                let byte = st.next_byte();
                let e = ((byte & 1) as i128) - (((byte >> 1) & 1) as i128);
                *v += e;
            }
            m
        });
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
                });
                bj
            })
            .collect();
        CkksChannelCt {
            ct: RVecCt { k, b, a, seed_a: Some(seed_a) },
            seq_len,
            scale,
            err_bound: 1.5,
        }
    }

    /// Decrypts a [`CkksChannelCt`] into `k * 9 n` real token slots `[c * (9 n) + seq * (n / 2) + tok]`.
    pub fn decrypt_channels(&self, sk: &SecretKey, x: &CkksChannelCt) -> Vec<f64> {
        let (lvl, rl, k, sc) = (x.level(), self.ring.rlen(), x.ct.k, self.enc.slot_count());
        let res: Vec<Vec<u64>> = (0..lvl)
            .map(|j| {
                let pr = &self.ring.pr[j];
                let mut out = vec![0u64; k * rl];
                par_chunks_mut(&mut out, rl, |c, dst| {
                    let mut m: Vec<u64> = (0..rl)
                        .map(|i| {
                            let prod = pr.ctx().mul(x.ct.a[j][c * rl + i], sk.s_eval[j][i]);
                            let s = x.ct.b[j][c * rl + i] + prod;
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
        let q: Vec<u64> = self.ring.pr[..lvl].iter().map(|p| p.p).collect();
        let mut pre = vec![vec![1u64; lvl]; lvl];
        for j in 0..lvl {
            for i in 1..lvl {
                pre[j][i] = ((pre[j][i - 1] as u128 * (q[i - 1] % q[j]) as u128) % q[j] as u128) as u64;
            }
        }
        let inv_pre: Vec<u64> = (0..lvl).map(|j| inv_mod_prime(pre[j][j], q[j])).collect();
        let garner = |r: &dyn Fn(usize) -> u64| -> Vec<u64> {
            let mut v = vec![0u64; lvl];
            for j in 0..lvl {
                let mut acc = 0u64;
                for i in 0..j {
                    acc = (acc + ((v[i] % q[j]) as u128 * pre[j][i] as u128 % q[j] as u128) as u64) % q[j];
                }
                v[j] = (((r(j) + q[j] - acc) % q[j]) as u128 * inv_pre[j] as u128 % q[j] as u128) as u64;
            }
            v
        };
        let half = garner(&|j| q[j] - inv_mod_prime(2, q[j]));
        let to_f64 = |v: &[u64]| -> f64 {
            let mut acc = 0.0f64;
            let mut w = 1.0f64;
            for (&vk, &qk) in v.iter().zip(&q) {
                acc += (vk as f64) * w;
                w *= qk as f64;
            }
            acc
        };
        let decoded: Vec<Vec<f64>> = par_map(k, |c| {
            let coef_f64: Vec<f64> = (0..rl)
                .map(|i| {
                    let idx = c * rl + i;
                    if lvl == 1 {
                        let v = res[0][idx];
                        let p0 = q[0];
                        if v > p0 / 2 { (v as i64 - p0 as i64) as f64 } else { v as f64 }
                    } else {
                        let v = garner(&|j| res[j][idx]);
                        let above = (0..lvl).rev().find(|&t| v[t] != half[t]).is_some_and(|t| v[t] > half[t]);
                        if above {
                            -to_f64(&garner(&|j| (q[j] - res[j][idx]) % q[j]))
                        } else {
                            to_f64(&v)
                        }
                    }
                })
                .collect();
            self.enc.decode(&coef_f64, x.scale)
        });
        let mut out = Vec::with_capacity(k * sc);
        for d in decoded {
            out.extend_from_slice(&d);
        }
        out
    }

    /// Rescales a [`CkksChannelCt`] by dividing out its top active 30-bit prime `q_{lvl-1}` via a single
    /// RNS `ModDown` (`0` client round-trips, `0` key switches).
    pub fn rescale(&self, x: &CkksChannelCt) -> CkksChannelCt {
        let lvl = x.level();
        assert!(lvl >= 2, "cannot rescale below level 1");
        let q_top = self.ring.pr[lvl - 1].p as f64;
        let ct = self.ring.rescale_mod_down_rvec(&x.ct);
        let round_err = 0.5 * (1.0 + self.ring.mul_factor());
        CkksChannelCt {
            ct,
            seq_len: x.seq_len,
            scale: x.scale / q_top,
            err_bound: x.err_bound / q_top + round_err,
        }
    }

    /// Drops the top prime without scaling (only for aligning levels between two operands at the same
    /// scale, via plain RNS restriction `mod Q_{lvl-1}`).
    pub fn drop_level_to(&self, x: &CkksChannelCt, target_lvl: usize) -> CkksChannelCt {
        assert!(target_lvl >= 1 && target_lvl <= x.level());
        CkksChannelCt {
            ct: RVecCt {
                k: x.ct.k,
                b: x.ct.b[..target_lvl].to_vec(),
                a: x.ct.a[..target_lvl].to_vec(),
                seed_a: None,
            },
            seq_len: x.seq_len,
            scale: x.scale,
            err_bound: x.err_bound,
        }
    }

    /// Public `int8` plaintext-weight GEMM `Y = X W` (`W`: `K x N_out`, quantized at `w_scale`) across
    /// all `9 n` token slots simultaneously, followed by optional rescaling (`rescale_after = true`
    /// divides by `q_top`, keeping activation magnitude invariant with `0` key switches!).
    ///
    /// To preserve the scale `Delta ~ q_top` after rescaling by `q_top`, each quantized `int8` weight `w`
    /// represents the real weight `w / w_quant` scaled onto `q_top` via the scalar multiplier
    /// `round(q_top / w_quant)` folded into the output (or exact `int8` `w` when `rescale_after = false`).
    pub fn matmul_plain(
        &self,
        x: &CkksChannelCt,
        w_i8: &[i8],
        n_out: usize,
        w_quant: f64,
        rescale_after: bool,
    ) -> CkksChannelCt {
        let (k, rl, lvl) = (x.ct.k, self.ring.rlen(), x.level());
        assert_eq!(w_i8.len(), k * n_out);
        let l1 = max_col_l1(w_i8, k, n_out).max(1) as f64;
        // Single-limb 30-bit exact integer GEMM per prime & component (`0` key switches, `0` ring expansion!).
        let gemm_part = |part: &[Vec<u64>]| -> Vec<Vec<u64>> {
            (0..lvl)
                .map(|j| {
                    let pr = &self.ring.pr[j];
                    coeff_gemm_residues(pr.ctx(), pr.p, &part[j], k, rl, w_i8, n_out)
                })
                .collect()
        };
        let mut b = gemm_part(&x.ct.b);
        let mut a = gemm_part(&x.ct.a);
        if rescale_after {
            assert!(lvl >= 2, "matmul_plain rescale needs level >= 2");
            let q_top = self.ring.pr[lvl - 1].p as f64;
            // Scale by `s_int = round(q_top / w_quant)` so dividing by `q_top` yields effective factor `1 / w_quant`
            // and leaves `scale` invariant!
            let s_int = (q_top / w_quant).round().max(1.0) as i64;
            for j in 0..lvl {
                let pr = &self.ring.pr[j];
                let sm = pr.from_i64(s_int);
                for v in b[j].iter_mut().chain(a[j].iter_mut()) {
                    *v = pr.ctx().mul(*v, sm);
                }
            }
            let raw = CkksChannelCt {
                ct: RVecCt { k: n_out, b, a, seed_a: None },
                seq_len: x.seq_len,
                scale: x.scale * (s_int as f64) * w_quant,
                err_bound: x.err_bound * l1 * (s_int as f64),
            };
            self.rescale(&raw)
        } else {
            CkksChannelCt {
                ct: RVecCt { k: n_out, b, a, seed_a: None },
                seq_len: x.seq_len,
                scale: x.scale * w_quant,
                err_bound: x.err_bound * l1,
            }
        }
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
        let (k, rl, lvl) = (x.ct.k, self.ring.rlen(), x.level());
        assert!(taps >= 1 && kernels.len() == k * taps && lvl >= 2);
        let q_top = self.ring.pr[lvl - 1].p as f64;
        let lay = &keys.layout;
        let qp = lay.qp(lvl);
        let n_sp = lay.specials.len();
        let sh = Shape::RVec(k);

        // Precompute `P mod q_j` for each data prime `j < lvl`.
        let p_mod: Vec<u64> = (0..lvl)
            .map(|j| {
                let pj = self.ring.pr[j].p;
                let prod = lay.specials.iter().fold(1u64, |acc, &s| {
                    ((acc as u128 * (self.ring.pr[s].p % pj) as u128) % pj as u128) as u64
                });
                self.ring.pr[j].ctx().to_mont(prod)
            })
            .collect();

        // Hoisted `ModUp` of `x.ct.a` once for all taps `tau >= 1`.
        let digits = (taps > 1).then(|| self.ring.mod_up(&x.ct.a, sh, lay));
        let mut u = self.ring.zero_qp(sh, lvl, n_sp);
        let sc = self.enc.slot_count();

        for tau in 0..taps {
            let mask = self.enc.causal_mask(x.seq_len, tau);
            // Encode `k_{c, tau} * M_tau` per channel at scale `q_top`.
            let pt_ch: Vec<Vec<Vec<u64>>> = par_map(k, |c| {
                let kt = kernels[c * taps + tau];
                let scaled_mask: Vec<f64> = mask.iter().map(|&mv| mv * kt).collect();
                let coef = self.enc.encode(&scaled_mask, q_top);
                self.eval_plain(&coef, &qp)
            });

            if tau == 0 {
                // Identity shift: add `P * pt * (b, a)` directly into `u` over data primes.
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
                // Add `P * pt * auto_h(b)` to `u[0]` over data primes.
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
                // Key-switch `auto_h(digits)` with `gkey` into `tmp`, multiply by `pt`, accumulate into `u`.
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
        let _ = sc;
        let [u0, u1] = u;
        let b = self.ring.mod_down(u0, sh, 1, &lay.specials);
        let a = self.ring.mod_down(u1, sh, 1, &lay.specials);
        let max_k_l1 = (0..k)
            .map(|c| kernels[c * taps..(c + 1) * taps].iter().map(|v| v.abs()).sum::<f64>())
            .fold(0.0f64, f64::max)
            .max(1.0);
        let ks_err = 2f64.powf(self.ring.ks_bound(&keys.relin, lvl, 1, 1));
        let raw = CkksChannelCt {
            ct: RVecCt { k, b, a, seed_a: None },
            seq_len: x.seq_len,
            scale: x.scale * q_top,
            err_bound: max_k_l1 * q_top * self.ring.mul_factor() * (x.err_bound + ks_err),
        };
        self.rescale(&raw)
    }

    /// Elementwise token-wise bilinear gate `u (x) v` (`(X W_1) ⊙ (X W_2)`) across all `k` channels and
    /// all `9 n` token slots simultaneously: tensor `(d0, d1, d2)` -> 30-bit relinearization -> `rescale`.
    pub fn bilinear_gate(&self, u: &CkksChannelCt, v: &CkksChannelCt, keys: &CkksServerKeys) -> CkksChannelCt {
        let lvl = u.level().min(v.level());
        assert!(u.ct.k == v.ct.k && lvl >= 2);
        let (k, rl) = (u.ct.k, self.ring.rlen());
        let sh = Shape::RVec(k);
        let mut d0 = vec![vec![0u64; k * rl]; lvl];
        let mut d1 = vec![vec![0u64; k * rl]; lvl];
        let mut d2 = vec![vec![0u64; k * rl]; lvl];
        for j in 0..lvl {
            let pr = &self.ring.pr[j];
            for i in 0..k * rl {
                let (b1, a1, b2, a2) = (u.ct.b[j][i], u.ct.a[j][i], v.ct.b[j][i], v.ct.a[j][i]);
                d0[j][i] = pr.ctx().mul(b1, b2);
                let c1 = pr.ctx().mul(b1, a2) + pr.ctx().mul(a1, b2);
                d1[j][i] = if c1 >= pr.p { c1 - pr.p } else { c1 };
                d2[j][i] = pr.ctx().mul(a1, a2);
            }
        }
        let digits = self.ring.mod_up(&d2, sh, &keys.layout);
        let mut acc = self.ring.zero_qp(sh, lvl, keys.layout.specials.len());
        self.ring.ks_acc_rkey(&digits, sh, (1, 0), |_| Some(&keys.relin), &mut acc);
        let [u0, u1] = acc;
        let ks0 = self.ring.mod_down(u0, sh, 1, &keys.layout.specials);
        let ks1 = self.ring.mod_down(u1, sh, 1, &keys.layout.specials);
        for j in 0..lvl {
            let pr = &self.ring.pr[j];
            for i in 0..k * rl {
                let s0 = d0[j][i] + ks0[j][i];
                d0[j][i] = if s0 >= pr.p { s0 - pr.p } else { s0 };
                let s1 = d1[j][i] + ks1[j][i];
                d1[j][i] = if s1 >= pr.p { s1 - pr.p } else { s1 };
            }
        }
        let ks_err = 2f64.powf(self.ring.ks_bound(&keys.relin, lvl, 1, 1));
        let raw = CkksChannelCt {
            ct: RVecCt { k, b: d0, a: d1, seed_a: None },
            seq_len: u.seq_len.min(v.seq_len),
            scale: u.scale * v.scale,
            err_bound: self.ring.mul_factor() * (u.scale * v.err_bound + v.scale * u.err_bound) + ks_err,
        };
        self.rescale(&raw)
    }

    /// Encrypted `ct x ct` matrix product `Y = X * W_enc` (`X`: `k` channels, `W_enc`: `k * n_out`
    /// constant-slot ciphertexts laid out `[kk * n_out + j]`) with **hoisted relinearization** (only
    /// `n_out` relinearizations instead of `k * n_out`) + one `rescale`. Composes two stages directly
    /// for encrypted low-rank LoRA `((X A) B)`!
    pub fn ct_ct_matmul(&self, x: &CkksChannelCt, w_enc: &CkksChannelCt, n_out: usize, keys: &CkksServerKeys) -> CkksChannelCt {
        let k = x.ct.k;
        let lvl = x.level().min(w_enc.level());
        assert!(w_enc.ct.k == k * n_out && lvl >= 2);
        let rl = self.ring.rlen();
        let sh = Shape::RVec(n_out);
        let mut d0 = vec![vec![0u64; n_out * rl]; lvl];
        let mut d1 = vec![vec![0u64; n_out * rl]; lvl];
        let mut d2 = vec![vec![0u64; n_out * rl]; lvl];
        for j in 0..lvl {
            let pr = &self.ring.pr[j];
            for o in 0..n_out {
                let dst_off = o * rl;
                for kk in 0..k {
                    let x_off = kk * rl;
                    let w_off = (kk * n_out + o) * rl;
                    for i in 0..rl {
                        let (xb, xa) = (x.ct.b[j][x_off + i], x.ct.a[j][x_off + i]);
                        let (wb, wa) = (w_enc.ct.b[j][w_off + i], w_enc.ct.a[j][w_off + i]);
                        let p0 = pr.ctx().mul(xb, wb);
                        let p1a = pr.ctx().mul(xb, wa);
                        let p1b = pr.ctx().mul(xa, wb);
                        let p1 = if p1a + p1b >= pr.p { p1a + p1b - pr.p } else { p1a + p1b };
                        let p2 = pr.ctx().mul(xa, wa);
                        let s0 = d0[j][dst_off + i] + p0;
                        d0[j][dst_off + i] = if s0 >= pr.p { s0 - pr.p } else { s0 };
                        let s1 = d1[j][dst_off + i] + p1;
                        d1[j][dst_off + i] = if s1 >= pr.p { s1 - pr.p } else { s1 };
                        let s2 = d2[j][dst_off + i] + p2;
                        d2[j][dst_off + i] = if s2 >= pr.p { s2 - pr.p } else { s2 };
                    }
                }
            }
        }
        let digits = self.ring.mod_up(&d2, sh, &keys.layout);
        let mut acc = self.ring.zero_qp(sh, lvl, keys.layout.specials.len());
        self.ring.ks_acc_rkey(&digits, sh, (1, 0), |_| Some(&keys.relin), &mut acc);
        let [u0, u1] = acc;
        let ks0 = self.ring.mod_down(u0, sh, 1, &keys.layout.specials);
        let ks1 = self.ring.mod_down(u1, sh, 1, &keys.layout.specials);
        for j in 0..lvl {
            let pr = &self.ring.pr[j];
            for i in 0..n_out * rl {
                let s0 = d0[j][i] + ks0[j][i];
                d0[j][i] = if s0 >= pr.p { s0 - pr.p } else { s0 };
                let s1 = d1[j][i] + ks1[j][i];
                d1[j][i] = if s1 >= pr.p { s1 - pr.p } else { s1 };
            }
        }
        let ks_err = 2f64.powf(self.ring.ks_bound(&keys.relin, lvl, 1, 1));
        let raw = CkksChannelCt {
            ct: RVecCt { k: n_out, b: d0, a: d1, seed_a: None },
            seq_len: x.seq_len,
            scale: x.scale * w_enc.scale,
            err_bound: (k as f64) * self.ring.mul_factor() * (x.scale * w_enc.err_bound + w_enc.scale * x.err_bound) + ks_err,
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

    /// Residual addition `x + y` (aligning levels by dropping top limbs when scales match closely).
    pub fn add_channels(&self, x: &CkksChannelCt, y: &CkksChannelCt) -> CkksChannelCt {
        assert_eq!(x.ct.k, y.ct.k);
        let lvl = x.level().min(y.level());
        let rl = self.ring.rlen();
        let mut b = vec![vec![0u64; x.ct.k * rl]; lvl];
        let mut a = vec![vec![0u64; x.ct.k * rl]; lvl];
        for j in 0..lvl {
            let pr = &self.ring.pr[j];
            for i in 0..x.ct.k * rl {
                let sb = x.ct.b[j][i] + y.ct.b[j][i];
                b[j][i] = if sb >= pr.p { sb - pr.p } else { sb };
                let sa = x.ct.a[j][i] + y.ct.a[j][i];
                a[j][i] = if sa >= pr.p { sa - pr.p } else { sa };
            }
        }
        CkksChannelCt {
            ct: RVecCt { k: x.ct.k, b, a, seed_a: None },
            seq_len: x.seq_len.min(y.seq_len),
            scale: 0.5 * (x.scale + y.scale),
            err_bound: x.err_bound + y.err_bound,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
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
        // Tooth: support exceeding `n - taps + 1` is rejected before wraparound.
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
}
