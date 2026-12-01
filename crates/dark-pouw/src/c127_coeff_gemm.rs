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

use crate::c127_ctct_lora::{mod_gemm_abt, C127CtCt, LoraShape, RVecCt, DEG_W, RNS_PRIMES};
use crate::par::par_map;
use crate::limb_gemm::gemm_at_w;
use crate::par::par_chunks_mut;
use crate::xof::SeedSource;
use hfhss_benches::Mont64Ctx;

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
/// Each residue is split into two 27-bit limbs and both limb planes go through one `i32 x i8 -> i64` GEMM
/// ([`gemm_at_w`]); `|sum| <= K 2^27 128 < 2^63` for `K < 2^29`. The two sums are reduced modulo `p` and
/// recombined as `hi 2^27 + lo`.
pub fn coeff_gemm_residues(ctx: &Mont64Ctx, p: u64, src: &[u64], k: usize, rl: usize, w: &[i8], n_out: usize) -> Vec<u64> {
    assert_eq!(src.len(), k * rl);
    assert_eq!(w.len(), k * n_out);
    assert!(k < 1 << 29, "the i64 limb sums need K < 2^29");
    assert!(p < 1 << (2 * LIMB), "residues must fit two {LIMB}-bit limbs");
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
        let lq = (self.ring.q_data() as f64).log2();
        if !(coeff_bound >= 0.0 && coeff_bound.log2() < lq - 1.0) {
            return Err(format!("output bound 2^{:.1} does not fit Q / 2 = 2^{:.1}", coeff_bound.log2(), lq - 1.0));
        }
        let gemm = |part: &Vec<Vec<u64>>| -> Vec<Vec<u64>> {
            (0..part.len())
                .map(|j| {
                    let pr = &self.ring.pr[j];
                    debug_assert_eq!(pr.p, RNS_PRIMES[j]);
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
}
