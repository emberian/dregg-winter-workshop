// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `SandwichPIR` / `InsPIRe` ring packing for the zero-custodian session upload
//! (Sabhnani-Wu 2026, ePrint 2026/1816 §2-3; InsPIRe packing = Chen-Li-Paglialonga, Fig. 1).
//!
//! # The problem
//! A zero-custodian session uploads `D` LWE ciphertexts `(a_k, b_k)`, `b_k = -<s, a_k> + Delta*m_k + e_k`
//! over `Z_q`, where the `a_k` are `100% public` (columns of the server's `H = A*W`; the client never
//! transmits them). The scalar-per-polynomial baseline spends one `n*8`-byte polynomial per scalar per
//! gadget digit: `D = 1536` scalars at `t = 5` digits over `n = 2048` is `~120 MiB` per session.
//!
//! # The packing (Theorem 2.2, Fig. 1)
//! Lift `s` to `s(X) = sum_i s_i X^i` in `R_q = Z_q[X]/(X^n + 1)` (`n` a power of two, `gcd(n, q) = 1`)
//! and `a_k` to `a~_k = sum_i a_{k,i} X^{-i}`, so the constant coefficient of `s * a~_k` is exactly
//! `<s, a_k>` and `b_k + s*a~_k = Delta*m_k + e_k + r_k` with `(r_k)_0 = 0`. The power-of-two trace
//! `Tr = sum_{j<n/2} (tau_5^j + tau_{2n-1} tau_5^j)` projects onto the constant coefficient
//! (`Tr(r) = n*r_0`, so `Tr(r_k) = 0` exactly), and the server folds all `n` slots into ONE RLWE
//! ciphertext `(a*, b*)` encrypting `sum_k m_k X^k` under `s(X)`. The client's per-session upload is
//! then only the two automorphism key-switching keys `b_{ks,tau_5}, b_{ks,tau_{2n-1}} in R_q^t`
//! (`2*t*n*8` bytes) plus the packed `b`-column `sum_k n^{-1} b_k X^k` (`n*8` bytes per `n`-slot
//! chunk): `~160-320 KiB` once per session, a `D*t/(2t+1)` (`~350x-730x` at `D = 1536`) reduction.
//!
//! # The `U_hat` linearity (why online packing is a pure NTT mat-vec)
//! Every query-dependent quantity in the Fig. 1 Horner recursion enters **additively**: unrolling the
//! two chains against the invariant `V_l = beta_l + tau_5^l(s) * alpha_l` gives the exact flat form
//! ```text
//! b* = b~_agg + sum_{i<n/2-1} tau_{5^i}(b_{ks,5}) * c_i
//!                  + sum_{i<n/2-1} tau_{(2n-1)5^i}(b_{ks,5}) * c'_i
//!                  + b_{ks,2} * c'' ,   c_i = g_z^{-1}(alpha_{i+1}) in R^t ,
//! a* = alpha_0 + a_{ks,tau_{2n-1}} * g_z^{-1}(alpha_{n/2}) ,
//! ```
//! where the `alpha` recursion (`alpha_{l-1} = a~_{agg,l-1} + tau(a_{ks,5}) * g_z^{-1}(alpha_l)`)
//! consumes only public inputs. So the server precomputes `a*` and all digit constants `c` offline
//! (once per model) and the online phase is a sum of independent NTT pointwise products between the
//! client's compact `(b_{ks,5}, b_{ks,2})` and the precomputed constants: **zero sequential
//! data-dependent loops** (§3.1 "ring packing as a matrix multiplication", with the `U_hat` matrix
//! stored factored as per-automorphism `i8` digit rows).
//!
//! NTT-slot convention used throughout: `(tau_l r)^ [sigma'] = r^ [SRC[l][sigma']]` with
//! `SRC[l][sigma'] = ((l*(2*sigma'+1) - 1) / 2) mod n` for odd `l` (`zeta_sigma'` = `psi^(2 sigma'+1)`,
//! `tau_l` sends `zeta_sigma'^l = zeta_SRC`). All slot-table uses below are *gathers* by `SRC`.
//!
//! # Verify before decrypt (ePrint 2026/3039 immunity)
//! `client_settled_sketch` derives a Fiat-Shamir ring challenge `chi` from the claimed `(a*, b*)`,
//! transcript and upload, and computes the adjoint sketch `V_U = U_hat^dag * chi` (`psi_5`, `psi_2`).
//! `verify_packed` recomputes `chi` from the claimed ciphertext (binding the digest) and checks the
//! Plancherel identity `sum_sigma chi^[sigma] b*^[sigma] = sum_sigma chi^ b~^ +` `sum_j <psi_{5,j}^,
//! b_{ks,5,j}^> + sum_j <psi_{2,j}^, b_{ks,2,j}^>`; a wrong `(a*, b*)` or a server-side `U_hat` tamper
//! survives with probability `<= 1/q` per attempt (the hash-to-uniform step is not mechanized; the
//! algebra is: `lean/Hfhss/SandwichPack.lean`). `decrypt_verified` enforces the order — decryption
//! never runs on an unverified ciphertext — and sentinel slots (`k in [D, n)` carrying PRG-known
//! plaintext) catch anything the sketch misses.
//!
//! # Parameters
//! `q = 0xFFFFFDC001` (`40`-bit prime, `q = 1 mod 8192`, covers `n in {2048, 4096}`), gadget base
//! `z = 256`, `t = ceil(log_z q) = 5` digits (balanced digits in `(-128, 128]`; `q < 2^40 = z^t`, so
//! every centered residue in `(-q/2, q/2]` decomposes exactly), upload `2*5*n*8 = 160 KiB` at
//! `n = 2048` / `320 KiB` at `n = 4096`. Noise (`Theorem 2.2`):
//! `sigma_out^2 <= sigma_in^2/n + t*n^2*z^2*sigma_ks^2/4` with CBD(8) keys (`sigma^2 = eta/2 = 4`):
//! `sigma_out <= sqrt(5)*2^19 ~ 1.2e6`, ~`18x` under the `Delta/2` headroom at `p_bits = 12`.

use crate::par::par_map;
use crate::xof::{ds, Digest, FieldStream, SeedSource, Ts};
use hfhss_benches::NegacyclicNtt;

/// NTT-friendly upload modulus: `40`-bit prime, `q = 1 (mod 8192)` (so `2n | q-1` for `n <= 4096`).
pub const SANDWICH_Q: u64 = 0xFFFF_FDC0_01;
/// Gadget decomposition base `z` (`t = ceil(log_z q) = 5` digits at `SANDWICH_Q`).
pub const SANDWICH_Z: u64 = 256;
/// Gadget length `t = ceil(log_256 q) = 5`.
pub const SANDWICH_T: usize = 5;
/// CBD noise width for both the session LWE encryption and the key-switching keys.
pub const SANDWICH_ETA: usize = 8;

#[derive(Clone, Copy, Debug)]
pub struct SandwichParams {
    /// Ring dimension `n` (power of two, `8 <= n <= 4096`).
    pub n: usize,
    /// Plaintext scaling bits: payload `|m| <= 2^(p_bits-1) - 1`.
    pub p_bits: u32,
}

impl SandwichParams {
    /// Deployed compact session ring (`160 KiB` key-switching upload).
    pub const fn n2048() -> Self {
        Self {
            n: 2048,
            p_bits: 12,
        }
    }
    /// Deployed wide session ring (`320 KiB` key-switching upload).
    pub const fn n4096() -> Self {
        Self {
            n: 4096,
            p_bits: 12,
        }
    }
    /// Fast test ring (same modulus; `q = 1 mod 8192` covers every smaller power of two).
    pub const fn n256() -> Self {
        Self { n: 256, p_bits: 12 }
    }

    pub fn validate(&self) {
        assert!(
            self.n.is_power_of_two() && self.n >= 8 && self.n <= 4096,
            "n must be in 8..=4096, power of two"
        );
        assert_eq!(
            (SANDWICH_Q - 1) % (2 * self.n as u64),
            0,
            "q must be 1 mod 2n"
        );
        assert!((4..=14).contains(&self.p_bits), "p_bits out of range");
    }

    /// `Delta = floor(q / 2^p_bits)`. At `p_bits = 12`, `q = 1 (mod 4096)` makes `Delta = (q-1)/4096`,
    /// so the payload bound is `|m| <= 2^(p_bits-1) - 1`, leaving a full `Delta` of noise room.
    pub fn delta(&self) -> u64 {
        SANDWICH_Q >> self.p_bits
    }

    /// Plaintext range bound (inclusive): `|m| <= p_half()`.
    pub fn p_half(&self) -> i64 {
        (1i64 << (self.p_bits - 1)) - 1
    }

    /// Theorem 2.2 RMS noise bound `sigma_out = sqrt(sigma_in^2/n + t*n^2*z^2*sigma_ks^2/4)` with
    /// CBD(`SANDWICH_ETA`) widths (`sigma^2 = eta/2` each).
    pub fn sigma_out(&self) -> f64 {
        let sig_sq = SANDWICH_ETA as f64 / 2.0;
        (sig_sq / self.n as f64
            + SANDWICH_T as f64 * (self.n as f64).powi(2) * (SANDWICH_Z as f64).powi(2) * sig_sq
                / 4.0)
            .sqrt()
    }

    /// Baseline scalar-per-polynomial upload for `d` scalars (`t` digits, one `n*8`-byte `b`-polynomial
    /// plus a `40`-byte seed header per digit ciphertext; the `a`-masks ride PRG seeds).
    pub fn naive_upload_bytes(&self, d: usize) -> usize {
        d * SANDWICH_T * (self.n * 8 + 40)
    }
}

fn inv_mod(a: u64, m: u64) -> u64 {
    let (mut old_r, mut r) = (a as i128, m as i128);
    let (mut old_s, mut s) = (1i128, 0i128);
    while r != 0 {
        let q = old_r / r;
        (old_r, r) = (r, old_r - q * r);
        (old_s, s) = (s, old_s - q * s);
    }
    (old_s.rem_euclid(m as i128)) as u64
}

pub(crate) fn mod_pow(mut b: u64, mut e: u64, m: u64) -> u64 {
    let mut acc = 1u64;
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

fn cbd(st: &mut FieldStream, eta: usize) -> i64 {
    let mut acc = 0i64;
    for _ in 0..eta {
        let x = st.next_u64();
        acc += 2 * (x & 1) as i64 - 1;
        acc += 2 * ((x >> 1) & 1) as i64 - 1;
    }
    acc
}

fn bit_reverse(mut x: usize, log: u32) -> usize {
    let mut r = 0usize;
    for _ in 0..log {
        r = (r << 1) | (x & 1);
        x >>= 1;
    }
    r
}

/// NTT slot-source table for `tau_l` under the bit-reversed-output negacyclic NTT:
/// `(tau_l r)^[sp] = r^[src[sp]]` with `src[sp] = br((l*(2*br(sp)+1) - 1)/2 mod n)` (`l` odd).
fn slot_src_table(l: u64, n: usize) -> Vec<u32> {
    let log = n.trailing_zeros();
    let two_n = (2 * n) as u64;
    (0..n)
        .map(|sp| {
            let bsp = bit_reverse(sp, log) as u64;
            let pos = (l * (2 * bsp + 1)) % two_n; // odd because l is odd
            bit_reverse(((pos - 1) / 2) as usize, log) as u32
        })
        .collect()
}

/// One `R_q = Z_q[X]/(X^n+1)` context: negacyclic NTT (`hfhss_benches::NegacyclicNtt`), the full
/// trace orbit `{5^i, (2n-1)5^i : i < n/2}` and its NTT slot-source tables `SRC[l]`.
pub struct SandwichCtx {
    pub params: SandwichParams,
    pub n: usize,
    pub q: u64,
    pub ntt: NegacyclicNtt,
    /// `orbit[oi] = 5^oi mod 2n` for `oi < n/2`, `(2n-1)*5^(oi-n/2) mod 2n` above.
    pub orbit: Vec<u64>,
    /// `orbit_inv[oi]^-1 = 1 (mod 2n)` (for the adjoint sketch).
    pub orbit_inv: Vec<u64>,
    /// `src[oi][sigma'] = ((orbit[oi]*(2*sigma'+1) - 1)/2) mod n`: `(tau_{orbit[oi]} r)^[sigma'] = r^[src[oi][sigma']]`.
    pub src: Vec<Vec<u32>>,
    /// `n^{-1} mod q` (the trace pre-scaling).
    pub n_inv: u64,
}

impl SandwichCtx {
    pub fn new(params: SandwichParams) -> Self {
        params.validate();
        let n = params.n;
        let q = SANDWICH_Q;
        let two_n = (2 * n) as u64;
        let mut orbit = Vec::with_capacity(n);
        let mut cur = 1u64;
        for _ in 0..n / 2 {
            orbit.push(cur);
            cur = (cur * 5) % two_n;
        }
        for i in 0..n / 2 {
            orbit.push((two_n - orbit[i]) % two_n);
        }
        let orbit_inv = orbit.iter().map(|&l| inv_mod(l, two_n)).collect();
        let src = orbit.iter().map(|&l| slot_src_table(l, n)).collect();
        Self {
            params,
            n,
            q,
            ntt: NegacyclicNtt::new(n, q),
            orbit,
            orbit_inv,
            src,
            n_inv: mod_pow(n as u64, q - 2, q),
        }
    }

    #[inline]
    pub fn addq(&self, a: u64, b: u64) -> u64 {
        let s = a + b;
        if s >= self.q {
            s - self.q
        } else {
            s
        }
    }

    #[inline]
    pub fn mulq(&self, a: u64, b: u64) -> u64 {
        ((a as u128 * b as u128) % self.q as u128) as u64
    }

    pub fn negq(&self, a: u64) -> u64 {
        if a == 0 {
            0
        } else {
            self.q - a
        }
    }

    /// `tau_l` on coefficient vectors: `X^i -> X^{l*i mod 2n}` with `X^n = -1`.
    pub fn tau_coeff(&self, l: u64, a: &[u64]) -> Vec<u64> {
        assert_eq!(a.len(), self.n);
        let n = self.n as u64;
        let two_n = 2 * n;
        let mut out = vec![0u64; self.n];
        for (i, &v) in a.iter().enumerate() {
            let pos = ((i as u64) * l) % two_n;
            if pos < n {
                out[pos as usize] = self.addq(out[pos as usize], v);
            } else {
                let j = (pos - n) as usize;
                out[j] = self.addq(out[j], self.negq(v));
            }
        }
        out
    }

    /// Coefficient-domain negacyclic multiply by `X^k`.
    fn mul_xk(&self, a: &[u64], k: usize) -> Vec<u64> {
        let n = self.n;
        let mut out = vec![0u64; n];
        for (i, &v) in a.iter().enumerate() {
            let j = i + k;
            if j < n {
                out[j] = self.addq(out[j], v);
            } else {
                out[j - n] = self.addq(out[j - n], self.negq(v));
            }
        }
        out
    }

    /// Plain NTT of a coefficient vector, Montgomery form.
    pub fn ntt_mont(&self, a: &[u64]) -> Vec<u64> {
        let mut f = vec![0u64; self.n];
        for i in 0..self.n {
            f[i] = self.ntt.ctx.to_mont(a[i] % self.q);
        }
        self.ntt.forward(&mut f);
        f
    }

    /// Inverse NTT of a Montgomery-form vector back to coefficients.
    pub fn intt_coeff(&self, f: &[u64]) -> Vec<u64> {
        let mut f = f.to_vec();
        self.ntt.inverse(&mut f);
        f.iter().map(|&v| self.ntt.ctx.from_mont(v)).collect()
    }

    /// Negacyclic ring product via NTT.
    pub fn poly_mul(&self, a: &[u64], b: &[u64]) -> Vec<u64> {
        let mut fa = self.ntt_mont(a);
        let fb = self.ntt_mont(b);
        for i in 0..self.n {
            fa[i] = self.ntt.ctx.mul(fa[i], fb[i]);
        }
        self.intt_coeff(&fa)
    }

    /// Balanced base-`z` gadget decomposition of the *centered* residue: returns `t` digit
    /// polynomials with coefficients in `[-z/2, z/2]` and `sum_j d_j z^j = centered(a)` exactly.
    /// The first `t-1` digits are the balanced greedy residues; the last digit is the remaining
    /// quotient, which satisfies `|d_{t-1}| <= z/2` because `|centered(a)| <= (q-1)/2 < z^t/2`
    /// and the greedy rounding error accumulates to `< 0.499` (integer bound `|v_{t-1}| < 128.5`).
    pub fn decompose_centered(&self, a: &[u64]) -> Vec<Vec<i16>> {
        assert_eq!(a.len(), self.n);
        let half_q = self.q / 2;
        let mut digits: Vec<Vec<i16>> = (0..SANDWICH_T)
            .map(|_| Vec::with_capacity(self.n))
            .collect();
        for &c in a {
            let mut v = if c > half_q {
                c as i128 - self.q as i128
            } else {
                c as i128
            };
            for (j, d) in digits.iter_mut().enumerate() {
                if j + 1 == SANDWICH_T {
                    debug_assert!((-128..=128).contains(&v), "last digit |{v}| > z/2");
                    d.push(v as i16);
                    v = 0;
                } else {
                    let m = v.rem_euclid(SANDWICH_Z as i128);
                    let dig = if m > SANDWICH_Z as i128 / 2 {
                        m - SANDWICH_Z as i128
                    } else {
                        m
                    };
                    d.push(dig as i16);
                    v = (v - dig) / SANDWICH_Z as i128;
                }
            }
            debug_assert_eq!(v, 0);
        }
        digits
    }

    /// Recompose `g^T g^{-1}(a)`: checks the decomposition is exact modulo `q`.
    pub fn decompose_recompose(&self, digits: &[Vec<i16>]) -> Vec<u64> {
        let mut out = vec![0u64; self.n];
        let mut pow = 1i128;
        for d in digits {
            for (o, &dig) in out.iter_mut().zip(d) {
                *o = (*o as i128 + dig as i128 * pow).rem_euclid(self.q as i128) as u64;
            }
            pow *= SANDWICH_Z as i128;
        }
        out
    }
}

/// Client secret: ternary `s in {-1,0,1}^n`.
pub struct SandwichSecret {
    pub s: Vec<u64>,
}

pub fn keygen(ctx: &SandwichCtx, seeds: &SeedSource) -> SandwichSecret {
    let seed = seeds.draw(b"sandwich/keygen");
    let mut h = Ts::new(ds::KEYGEN);
    h.absorb(&seed).absorb(b"sk");
    let mut st = h.reader();
    let s = (0..ctx.n)
        .map(|_| match st.next_mod(3) {
            0 => ctx.q - 1,
            1 => 0,
            _ => 1,
        })
        .collect();
    SandwichSecret { s }
}

/// Public `a`-matrix columns (`H = A*W` in production; PRG-expanded here from the model seed).
/// Covers all `n` slots per chunk: payload columns `k < d` and sentinel columns `k >= d`.
pub fn public_a_cols(ctx: &SandwichCtx, model_seed: &Digest, slots: usize) -> Vec<Vec<u64>> {
    par_map(slots, |k| {
        let mut h = Ts::new(ds::KEYGEN);
        h.absorb(model_seed).absorb(b"a_col").absorb_u32(k as u32);
        let mut st = h.reader();
        (0..ctx.n).map(|_| st.next_below(ctx.q)).collect()
    })
}

/// Public key-switching `a`-parts `a_{ks,tau} in R_q^t`, "fixed as part of the public parameters"
/// (derived from the model seed so client and server expand identical copies).
pub fn public_ks_a(ctx: &SandwichCtx, model_seed: &Digest) -> (Vec<Vec<u64>>, Vec<Vec<u64>>) {
    let gen = |label: &[u8]| -> Vec<Vec<u64>> {
        (0..SANDWICH_T)
            .map(|j| {
                let mut h = Ts::new(ds::KEYGEN);
                h.absorb(model_seed).absorb(label).absorb_u32(j as u32);
                let mut st = h.reader();
                (0..ctx.n).map(|_| st.next_below(ctx.q)).collect()
            })
            .collect()
    };
    (gen(b"ks_a5"), gen(b"ks_a2"))
}

/// The once-per-session client upload: two automorphism key-switching `b`-parts (`2*t` polynomials,
/// `2*t*n*8` bytes) and one packed `b`-column `sum_k n^{-1} b_k X^k` per `n`-slot chunk.
pub struct SessionUpload {
    pub nonce: u64,
    pub b_ks5: Vec<Vec<u64>>,
    pub b_ks2: Vec<Vec<u64>>,
    pub b_chunks: Vec<Vec<u64>>,
    /// Payload scalars `D`; slots `k in [D, chunks*n)` carry sentinels.
    pub d_payload: usize,
}

impl SessionUpload {
    /// Exact transmitted bytes (key-switching keys + packed `b`-columns + `8`-byte nonce).
    pub fn upload_bytes(&self) -> usize {
        let n = self.b_ks5[0].len();
        8 + (2 * SANDWICH_T + self.b_chunks.len()) * n * 8
    }
}

/// Sentinel plaintext at slot `k >= D` (PRG-known to the client; checked after decryption).
fn sentinel(ctx: &SandwichCtx, nonce: u64, k: usize) -> i64 {
    let mut h = Ts::new(ds::NOISE);
    h.absorb(b"sandwich/sentinel")
        .absorb_u64(nonce)
        .absorb_u32(k as u32);
    let mut st = h.reader();
    st.next_below((2 * ctx.params.p_half() + 1) as u64) as i64 - ctx.params.p_half()
}

/// Client-side session encryption + key-switching key generation.
///
/// For each slot `k < slots` (payload `k < d`, sentinels above) it emits the LWE `b_k` under the
/// public `a_k` and packs `b~ = sum_k n^{-1} b_k X^k` per chunk. The key-switching keys are
/// `b_{ks,tau}^{(j)} = -s*a_{ks,tau}^{(j)} + e_{ks} + z^j * tau(s)` for `tau_5` and `tau_{2n-1}`.
pub fn session_upload(
    ctx: &SandwichCtx,
    secret: &SandwichSecret,
    scalars: &[i64],
    a_cols: &[Vec<u64>],
    ks_a: &(Vec<Vec<u64>>, Vec<Vec<u64>>),
    seeds: &SeedSource,
) -> SessionUpload {
    let n = ctx.n;
    let d = scalars.len();
    assert!(d > 0, "empty session");
    let slots = d.div_ceil(n) * n;
    assert_eq!(
        a_cols.len(),
        slots,
        "a_cols must cover all n slots per chunk (payload + sentinels)"
    );
    let p_half = ctx.params.p_half();
    assert!(
        scalars.iter().all(|&m| m.abs() <= p_half),
        "payload outside plaintext range"
    );
    let (seed_e, seed_ks, seed_nonce) = (
        seeds.draw(b"sandwich/e"),
        seeds.draw(b"sandwich/ks"),
        seeds.draw(b"sandwich/nonce"),
    );
    let mut hn = Ts::new(ds::SEED);
    hn.absorb(&seed_nonce).absorb(b"nonce");
    let nonce = hn.reader().next_u64();
    let chunks = slots / n;
    let mut b_chunks = vec![vec![0u64; n]; chunks];
    let mut he = Ts::new(ds::NOISE);
    he.absorb(&seed_e).absorb(b"lwe").absorb_u64(nonce);
    let mut ste = he.reader();
    for k in 0..slots {
        let m = if k < d {
            scalars[k]
        } else {
            sentinel(ctx, nonce, k)
        };
        let mut dot = 0u128;
        for i in 0..n {
            if secret.s[i] != 0 {
                // s_i in {q-1, 1} maps to {-1, +1}
                let si = if secret.s[i] == ctx.q - 1 {
                    -1i128
                } else {
                    1i128
                };
                dot += (si * a_cols[k][i] as i128).rem_euclid(ctx.q as i128) as u128;
            }
        }
        let e = cbd(&mut ste, SANDWICH_ETA);
        let b = ((ctx.params.delta() as i128 * m as i128 + e as i128).rem_euclid(ctx.q as i128)
            as u128
            + ctx.q as u128
            - (dot % ctx.q as u128))
            % ctx.q as u128;
        // b~_agg is the UNSCALED sum: the n^{-1} lives on the a-side (a~_agg), so the trace's
        // -n*b_k/... and this b_k cancel exactly (Fig. 1's tilde: b~ = n*b_agg unprescaled).
        b_chunks[k / n][k % n] = b as u64;
    }
    // Key-switching keys: b_ks = -s*a_ks + e_ks + z^j * tau_l(s) for l in {5, 2n-1}.
    let ks_gen = |orbit_idx: usize, a_part: &Vec<Vec<u64>>, label: &[u8]| -> Vec<Vec<u64>> {
        let tau_s = ctx.tau_coeff(ctx.orbit[orbit_idx], &secret.s);
        let mut hk = Ts::new(ds::NOISE);
        hk.absorb(&seed_ks).absorb(label);
        let mut stk = hk.reader();
        (0..SANDWICH_T)
            .map(|j| {
                let sa = ctx.poly_mul(&secret.s, &a_part[j]);
                let e = cbd(&mut stk, SANDWICH_ETA);
                let g = mod_pow(SANDWICH_Z, j as u64, ctx.q);
                (0..ctx.n)
                    .map(|i| {
                        let v = (ctx.q as i128 - sa[i] as i128 + e as i128)
                            .rem_euclid(ctx.q as i128) as u64;
                        ctx.addq(v, ctx.mulq(g, tau_s[i]))
                    })
                    .collect::<Vec<u64>>()
            })
            .collect()
    };
    let b_ks5 = ks_gen(1, &ks_a.0, b"ks5");
    let b_ks2 = ks_gen(n / 2, &ks_a.1, b"ks2");
    SessionUpload {
        nonce,
        b_ks5,
        b_ks2,
        b_chunks,
        d_payload: d,
    }
}

/// Server-side offline precompute (public inputs only; once per model): the Horner `alpha` chains,
/// the per-automorphism digit constants `c` (the factored `U_hat`), and the public output `a*`.
pub struct ServerOffline {
    /// Chain-1 digit constants `c_i = g^{-1}(alpha_{i+1})` for `tau_{5^i}(b_{ks,5})`, `i < n/2 - 1`.
    pub c1: Vec<Vec<Vec<i16>>>,
    /// Chain-2 digit constants `c'_i = g^{-1}(alpha_{n/2+i+1})` for `tau_{(2n-1)5^i}(b_{ks,5})`.
    pub c2: Vec<Vec<Vec<i16>>>,
    /// Final constant `c'' = g^{-1}(alpha_{n/2})` multiplying `b_{ks,2}` (no automorphism).
    pub c_fin: Vec<Vec<i16>>,
    /// Public output `a*` (chunk-independent: depends only on the public `a`-columns and `a_ks`).
    pub a_star: Vec<u64>,
}

/// Lift one digit polynomial into `R_q` coefficients.
fn lift_digits(ctx: &SandwichCtx, d: &[i16]) -> Vec<u64> {
    d.iter()
        .map(|&x| (x as i64).rem_euclid(ctx.q as i64) as u64)
        .collect()
}

/// `sum_j tau_{orbit[oi]}(a_ks[j]) * d_j` computed in NTT domain from precomputed `NTT(a_ks[j])`
/// (the automorphism is a slot *gather* by `src[oi]`). Returns the NTT-domain Montgomery sum.
fn ks_a_step(ctx: &SandwichCtx, a_hat: &[Vec<u64>], oi: usize, digits: &[Vec<i16>]) -> Vec<u64> {
    let mut acc = vec![0u64; ctx.n];
    for (j, d) in digits.iter().enumerate() {
        let dh = ctx.ntt_mont(&lift_digits(ctx, d));
        let src = &ctx.src[oi];
        for sp in 0..ctx.n {
            let v = ctx.ntt.ctx.mul(a_hat[j][src[sp] as usize], dh[sp]);
            acc[sp] = ctx.addq(acc[sp], v);
        }
    }
    acc
}

/// Aggregate `a~_agg[oi] = n^{-1} sum_k X^k tau_{orbit[oi]}(a~_k)` over all `n` slots (parallel over
/// the `n` orbit elements).
fn aggregate_a_tilde(ctx: &SandwichCtx, a_cols: &[Vec<u64>]) -> Vec<Vec<u64>> {
    let n = ctx.n;
    let d = a_cols.len();
    assert!(
        d > 0 && d <= n,
        "one ServerOffline per n-slot chunk group (slots <= n)"
    );
    let a_tilde: Vec<Vec<u64>> = (0..d)
        .map(|k| {
            let mut t = vec![0u64; n];
            t[0] = a_cols[k][0];
            for j in 1..n {
                t[j] = ctx.negq(a_cols[k][n - j]); // X^{-j} = -X^{n-j}
            }
            t
        })
        .collect();
    par_map(n, |oi| {
        let l = ctx.orbit[oi];
        let mut out = vec![0u64; n];
        for k in 0..d {
            let ta = ctx.tau_coeff(l, &a_tilde[k]);
            let sh = ctx.mul_xk(&ta, k);
            for i in 0..n {
                out[i] = ctx.addq(out[i], sh[i]);
            }
        }
        out.iter().map(|&v| ctx.mulq(v, ctx.n_inv)).collect()
    })
}

pub fn server_precompute(
    ctx: &SandwichCtx,
    a_cols: &[Vec<u64>],
    ks_a: &(Vec<Vec<u64>>, Vec<Vec<u64>>),
) -> ServerOffline {
    let n = ctx.n;
    let a_agg = aggregate_a_tilde(ctx, a_cols);
    let a5_hat: Vec<Vec<u64>> = ks_a.0.iter().map(|p| ctx.ntt_mont(p)).collect();
    // Chain 1: alpha_{n/2-1} = a~_agg[n/2-1];  alpha_{l-1} = a~_agg[l-1] + tau_5^{l-1}(a_ks5) * g^{-1}(alpha_l).
    let mut alpha = vec![vec![0u64; n]; n];
    alpha[n / 2 - 1] = a_agg[n / 2 - 1].clone();
    let mut c1: Vec<Vec<Vec<i16>>> = Vec::with_capacity(n / 2 - 1);
    for l in (1..n / 2).rev() {
        let digits = ctx.decompose_centered(&alpha[l]);
        c1.push(digits.clone());
        let sum = ks_a_step(ctx, &a5_hat, l - 1, &digits);
        let mut next = ctx.intt_coeff(&sum);
        for i in 0..n {
            next[i] = ctx.addq(next[i], a_agg[l - 1][i]);
        }
        alpha[l - 1] = next;
    }
    c1.reverse(); // c1[i] = g^{-1}(alpha_{i+1})
                  // Chain 2: alpha_{n-1} = a~_agg[n-1];  alpha_{n/2+l-1} = a~_agg[...] + tau_{(2n-1)5^{l-1}}(a_ks5) * g^{-1}(alpha_{n/2+l}).
    alpha[n - 1] = a_agg[n - 1].clone();
    let mut c2: Vec<Vec<Vec<i16>>> = Vec::with_capacity(n / 2 - 1);
    for l in (1..n / 2).rev() {
        let idx = n / 2 + l;
        let digits = ctx.decompose_centered(&alpha[idx]);
        c2.push(digits.clone());
        let sum = ks_a_step(ctx, &a5_hat, n / 2 + l - 1, &digits);
        let mut next = ctx.intt_coeff(&sum);
        for i in 0..n {
            next[i] = ctx.addq(next[i], a_agg[idx - 1][i]);
        }
        alpha[idx - 1] = next;
    }
    c2.reverse(); // c2[i] = g^{-1}(alpha_{n/2+i+1})
                  // Final: c'' = g^{-1}(alpha_{n/2});  a* = alpha_0 + a_{ks,tau_{2n-1}} * c''.
    let c_fin = ctx.decompose_centered(&alpha[n / 2]);
    let mut a_star = alpha[0].clone();
    for (j, dv) in c_fin.iter().enumerate() {
        let prod = ctx.poly_mul(&ks_a.1[j], &lift_digits(ctx, dv));
        for i in 0..n {
            a_star[i] = ctx.addq(a_star[i], prod[i]);
        }
    }
    ServerOffline {
        c1,
        c2,
        c_fin,
        a_star,
    }
}

/// The packed RLWE ciphertext (one per `n`-slot chunk; `a*` is shared across chunks).
#[derive(Clone)]
pub struct PackedCt {
    pub a_star: Vec<u64>,
    pub b_star: Vec<u64>,
    pub chunk: usize,
}

impl SandwichCtx {
    /// Online packing: pure NTT matrix-vector evaluation of the flat `U_hat` form. Every orbit
    /// constant contributes an independent pointwise product (parallel over orbit indices); there
    /// are **zero sequential data-dependent loops**. Inputs: the client's `(b_{ks,5}, b_{ks,2})` and
    /// the packed `b`-column of this chunk; everything else is precomputed.
    pub fn pack_online(&self, off: &ServerOffline, up: &SessionUpload, chunk: usize) -> PackedCt {
        let n = self.n;
        let b5_hat: Vec<Vec<u64>> = up.b_ks5.iter().map(|p| self.ntt_mont(p)).collect();
        let b2_hat: Vec<Vec<u64>> = up.b_ks2.iter().map(|p| self.ntt_mont(p)).collect();
        let contrib = |c: &[Vec<i16>], oi: usize, acc: &mut Vec<u64>| {
            for (j, dv) in c.iter().enumerate() {
                let dh = self.ntt_mont(&lift_digits(self, dv));
                let src = &self.src[oi];
                for sp in 0..n {
                    // (tau b5[j])^[sp] = b5^[src[sp]]; product with c^[sp] pointwise.
                    let v = self.ntt.ctx.mul(b5_hat[j][src[sp] as usize], dh[sp]);
                    acc[sp] = self.addq(acc[sp], v);
                }
            }
        };
        let parts1 = par_map(off.c1.len(), |i| {
            let mut acc = vec![0u64; n];
            contrib(&off.c1[i], i, &mut acc);
            acc
        });
        let parts2 = par_map(off.c2.len(), |i| {
            let mut acc = vec![0u64; n];
            contrib(&off.c2[i], n / 2 + i, &mut acc);
            acc
        });
        let mut total = vec![0u64; n];
        for p in parts1.iter().chain(parts2.iter()) {
            for (t, &v) in total.iter_mut().zip(p.iter()) {
                *t = self.addq(*t, v);
            }
        }
        // Final term b_{ks,2} * c'' (no automorphism).
        for (j, dv) in off.c_fin.iter().enumerate() {
            let dh = self.ntt_mont(&lift_digits(self, dv));
            for sp in 0..n {
                let v = self.ntt.ctx.mul(b2_hat[j][sp], dh[sp]);
                total[sp] = self.addq(total[sp], v);
            }
        }
        let mut b_star = self.intt_coeff(&total);
        for (b, &bs) in b_star.iter_mut().zip(up.b_chunks[chunk].iter()) {
            *b = self.addq(*b, bs);
        }
        PackedCt {
            a_star: off.a_star.clone(),
            b_star,
            chunk,
        }
    }

    /// Literal Fig. 1 reference: the two interleaved Horner chains with the `beta` recursion, starting
    /// from the aggregate `(a~_agg, b~_agg)`. Coefficient-domain only (unambiguous ground truth used
    /// to cross-check `pack_online` bit-exactly).
    pub fn pack_reference(
        &self,
        a_cols: &[Vec<u64>],
        ks_a: &(Vec<Vec<u64>>, Vec<Vec<u64>>),
        up: &SessionUpload,
        chunk: usize,
    ) -> PackedCt {
        let n = self.n;
        let a_agg = aggregate_a_tilde(self, a_cols);
        // One key-switching step in coefficient domain: sum_j tau_{orbit[oi]}(key[j]) * g^{-1}(alpha)[j].
        let ks_step = |key: &[Vec<u64>], oi: usize, digits: &[Vec<i16>]| -> Vec<u64> {
            let mut sum = vec![0u64; n];
            for (j, dv) in digits.iter().enumerate() {
                let ka = self.tau_coeff(self.orbit[oi], &key[j]);
                let prod = self.poly_mul(&ka, &lift_digits(self, dv));
                for i in 0..n {
                    sum[i] = self.addq(sum[i], prod[i]);
                }
            }
            sum
        };
        let mut alpha = vec![vec![0u64; n]; n];
        let mut beta = up.b_chunks[chunk].clone();
        // Chain 1: beta_{n/2-1} = b~_agg; alpha_{n/2-1} = a~_agg[n/2-1]; step l = n/2-1 .. 1.
        alpha[n / 2 - 1] = a_agg[n / 2 - 1].clone();
        for l in (1..n / 2).rev() {
            let digits = self.decompose_centered(&alpha[l]);
            let b_add = ks_step(&up.b_ks5, l - 1, &digits);
            let a_add = ks_step(&ks_a.0, l - 1, &digits);
            for i in 0..n {
                beta[i] = self.addq(beta[i], b_add[i]);
            }
            let mut next = a_agg[l - 1].clone();
            for i in 0..n {
                next[i] = self.addq(next[i], a_add[i]);
            }
            alpha[l - 1] = next;
        }
        // Chain 2: alpha_{n-1} = a~_agg[n-1]; beta_{n-1} = beta_0 (the running beta); step l = n/2-1 .. 1.
        alpha[n - 1] = a_agg[n - 1].clone();
        for l in (1..n / 2).rev() {
            let idx = n / 2 + l;
            let digits = self.decompose_centered(&alpha[idx]);
            let b_add = ks_step(&up.b_ks5, n / 2 + l - 1, &digits);
            let a_add = ks_step(&ks_a.0, n / 2 + l - 1, &digits);
            for i in 0..n {
                beta[i] = self.addq(beta[i], b_add[i]);
            }
            let mut next = a_agg[idx - 1].clone();
            for i in 0..n {
                next[i] = self.addq(next[i], a_add[i]);
            }
            alpha[idx - 1] = next;
        }
        let c_fin = self.decompose_centered(&alpha[n / 2]);
        let b_add = ks_step_no_tau(self, &up.b_ks2, &c_fin);
        let a_add = ks_step_no_tau(self, &ks_a.1, &c_fin);
        let mut b_star = beta;
        for i in 0..n {
            b_star[i] = self.addq(b_star[i], b_add[i]);
        }
        let mut a_star = alpha[0].clone();
        for i in 0..n {
            a_star[i] = self.addq(a_star[i], a_add[i]);
        }
        PackedCt {
            a_star,
            b_star,
            chunk,
        }
    }
}

/// `sum_j key[j] * d_j` with no automorphism (the final `tau_{2n-1}` key-switch).
fn ks_step_no_tau(ctx: &SandwichCtx, key: &[Vec<u64>], digits: &[Vec<i16>]) -> Vec<u64> {
    let mut sum = vec![0u64; ctx.n];
    for (j, dv) in digits.iter().enumerate() {
        let prod = ctx.poly_mul(&key[j], &lift_digits(ctx, dv));
        for i in 0..ctx.n {
            sum[i] = ctx.addq(sum[i], prod[i]);
        }
    }
    sum
}

/// White-box settled sketch: `V_U = U_hat^dag * chi` (adjoint of the packing map at the Fiat-Shamir
/// challenge) plus the challenge. Binds the claimed `(a*, b*)` through the transcript hash.
pub struct ClientSettledSketch {
    pub chi: Vec<u64>,
    /// `NTT(chi)` (Montgomery).
    pub chi_hat: Vec<u64>,
    /// `NTT(b~_agg)` of the sketch's chunk (Montgomery).
    pub b_tilde_hat: Vec<u64>,
    /// Adjoint sketch: `psi_{5,j}` then `psi_{2,j}`, all NTT-Montgomery.
    pub v_u: Vec<Vec<u64>>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum PackVerifyError {
    /// The Fiat-Shamir challenge does not reproduce from the claimed ciphertext.
    Challenge,
    /// The Plancherel identity `sum chi^ b*^ = sum chi^ b~^ + <psi^, b_ks^>` failed.
    Sketch,
    /// Sentinel slots decrypted to unexpected plaintext.
    Sentinel { slot: usize },
}

fn ct_digest(
    ctx: &SandwichCtx,
    a_star: &[u64],
    b_star: &[u64],
    up: &SessionUpload,
    chunk: usize,
) -> Digest {
    let mut h = Ts::new(ds::FREIVALDS);
    h.absorb(b"sandwich/ct/v1")
        .absorb_u64(ctx.q)
        .absorb_u32(ctx.n as u32)
        .absorb_u32(chunk as u32)
        .absorb_u64(up.nonce);
    for &v in a_star.iter().chain(b_star.iter()) {
        h.absorb_u64(v);
    }
    for c in &up.b_chunks {
        for &v in c {
            h.absorb_u64(v);
        }
    }
    for p in up.b_ks5.iter().chain(up.b_ks2.iter()) {
        for &v in p {
            h.absorb_u64(v);
        }
    }
    h.digest()
}

fn challenge_chi(ctx: &SandwichCtx, dg: &Digest) -> Vec<u64> {
    let mut hc = Ts::new(ds::FREIVALDS);
    hc.absorb(dg).absorb(b"chi");
    let mut st = hc.reader();
    (0..ctx.n).map(|_| st.next_below(ctx.q)).collect()
}

impl SandwichCtx {
    /// Client-side adjoint sketch. `chi = FS(a*, b*, upload)`; `psi_{5,j} = sum_{oi in orbit}
    /// tau_{oi^-1}(chi * c_{oi,j})`, `psi_{2,j} = chi * c''_j`. Uses the *client's own* offline
    /// constants (recomputed from public data), so a server-side `U_hat` tamper desynchronizes
    /// `psi` from the packed output and fails the identity.
    pub fn client_settled_sketch(
        &self,
        off: &ServerOffline,
        up: &SessionUpload,
        ct: &PackedCt,
    ) -> ClientSettledSketch {
        let n = self.n;
        let dg = ct_digest(self, &ct.a_star, &ct.b_star, up, ct.chunk);
        let chi = challenge_chi(self, &dg);
        let chi_hat = self.ntt_mont(&chi);
        // (tau_{l^{-1}} w)^[sp] = w^[src_{l^{-1}}[sp]] — a gather by the inverse automorphism's
        // table; every orbit constant contributes independently (parallel, like pack_online).
        let psi_part = |c: &[Vec<i16>], oi: usize| -> Vec<Vec<u64>> {
            let inv_src = slot_src_table(self.orbit_inv[oi], n);
            let mut psi = vec![vec![0u64; n]; SANDWICH_T];
            for (j, dv) in c.iter().enumerate() {
                let dh = self.ntt_mont(&lift_digits(self, dv));
                for sp in 0..n {
                    let s0 = inv_src[sp] as usize;
                    psi[j][sp] = self.ntt.ctx.mul(chi_hat[s0], dh[s0]);
                }
            }
            psi
        };
        let parts1 = par_map(off.c1.len(), |i| psi_part(&off.c1[i], i));
        let parts2 = par_map(off.c2.len(), |i| psi_part(&off.c2[i], n / 2 + i));
        let mut psi5 = vec![vec![0u64; n]; SANDWICH_T];
        for p in parts1.iter().chain(parts2.iter()) {
            for j in 0..SANDWICH_T {
                for sp in 0..n {
                    psi5[j][sp] = self.addq(psi5[j][sp], p[j][sp]);
                }
            }
        }
        let mut psi2: Vec<Vec<u64>> = (0..SANDWICH_T).map(|_| vec![0u64; n]).collect();
        for (j, dv) in off.c_fin.iter().enumerate() {
            let dh = self.ntt_mont(&lift_digits(self, dv));
            for sp in 0..n {
                psi2[j][sp] = self.ntt.ctx.mul(chi_hat[sp], dh[sp]);
            }
        }
        ClientSettledSketch {
            chi,
            chi_hat,
            b_tilde_hat: self.ntt_mont(&up.b_chunks[ct.chunk]),
            v_u: psi5.into_iter().chain(psi2).collect(),
        }
    }

    /// Verify a claimed packed ciphertext against the sketch **before** any secret-key work
    /// (`ePrint 2026/3039` selective-failure immunity: a wrong `(a*, b*)` or `U_hat` passes with
    /// probability `<= 1/q` per attempt; decryption never runs on an unverified ciphertext).
    pub fn verify_packed(
        &self,
        up: &SessionUpload,
        ct: &PackedCt,
        sk: &ClientSettledSketch,
    ) -> Result<(), PackVerifyError> {
        let dg = ct_digest(self, &ct.a_star, &ct.b_star, up, ct.chunk);
        if challenge_chi(self, &dg) != sk.chi {
            return Err(PackVerifyError::Challenge);
        }
        let b_hat = self.ntt_mont(&ct.b_star);
        let mut lhs = 0u128;
        for sp in 0..self.n {
            lhs += self.ntt.ctx.mul(sk.chi_hat[sp], b_hat[sp]) as u128;
        }
        let mut rhs = 0u128;
        for sp in 0..self.n {
            rhs += self.ntt.ctx.mul(sk.chi_hat[sp], sk.b_tilde_hat[sp]) as u128;
        }
        let b5_hat: Vec<Vec<u64>> = up.b_ks5.iter().map(|p| self.ntt_mont(p)).collect();
        let b2_hat: Vec<Vec<u64>> = up.b_ks2.iter().map(|p| self.ntt_mont(p)).collect();
        for j in 0..SANDWICH_T {
            for sp in 0..self.n {
                rhs += self.ntt.ctx.mul(sk.v_u[j][sp], b5_hat[j][sp]) as u128;
                rhs += self.ntt.ctx.mul(sk.v_u[SANDWICH_T + j][sp], b2_hat[j][sp]) as u128;
            }
        }
        if lhs % self.q as u128 == rhs % self.q as u128 {
            Ok(())
        } else {
            Err(PackVerifyError::Sketch)
        }
    }

    /// Decrypt a packed ciphertext: `m_k = round((b* + s*a*)_k / Delta)` for all `n` slots.
    /// Returns `(values, max_noise)`; the caller checks payload range and sentinels.
    pub fn decrypt_packed(&self, secret: &SandwichSecret, ct: &PackedCt) -> (Vec<i64>, u64) {
        let sa = self.poly_mul(&secret.s, &ct.a_star);
        let half_q = self.q / 2;
        let delta = self.params.delta() as i128;
        let mut out = vec![0i64; self.n];
        let mut max_err = 0u64;
        for i in 0..self.n {
            let phase = self.addq(ct.b_star[i], sa[i]);
            let centered = if phase > half_q {
                phase as i128 - self.q as i128
            } else {
                phase as i128
            };
            let msg = if centered >= 0 {
                (centered + delta / 2) / delta
            } else {
                (centered - delta / 2) / delta
            };
            let err = (centered - msg * delta).unsigned_abs() as u64;
            max_err = max_err.max(err);
            out[i] = msg as i64;
        }
        (out, max_err)
    }

    /// Verified decrypt: sketch check first, then `s(X)` decryption, then sentinel check.
    /// Sentinels live at global slots `[D, chunks*n)`: chunk-local range
    /// `[max(D - chunk*n, 0), n)`.
    pub fn decrypt_verified(
        &self,
        secret: &SandwichSecret,
        up: &SessionUpload,
        ct: &PackedCt,
        sk: &ClientSettledSketch,
    ) -> Result<(Vec<i64>, u64), PackVerifyError> {
        self.verify_packed(up, ct, sk)?;
        let (vals, max_err) = self.decrypt_packed(secret, ct);
        let start = up.d_payload.saturating_sub(ct.chunk * self.n);
        for local in start..self.n {
            let k = ct.chunk * self.n + local;
            if vals[local] != sentinel(self, up.nonce, k) {
                return Err(PackVerifyError::Sentinel { slot: k });
            }
        }
        Ok((vals, max_err))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test_seed(label: &[u8]) -> Digest {
        let mut h = Ts::new(ds::SEED);
        h.absorb(label);
        h.digest()
    }

    fn seedsource(label: &'static [u8]) -> SeedSource<'static> {
        SeedSource::FixedForBenchmark(label)
    }

    fn random_poly(ctx: &SandwichCtx, seed: &[u8]) -> Vec<u64> {
        let mut h = Ts::new(ds::NOISE);
        h.absorb(seed);
        let mut st = h.reader();
        (0..ctx.n).map(|_| st.next_below(ctx.q)).collect()
    }

    #[test]
    fn ntt_roundtrip_and_tau_cross_check() {
        let ctx = SandwichCtx::new(SandwichParams::n256());
        let a = random_poly(&ctx, b"tau/a");
        // NTT roundtrip
        assert_eq!(ctx.intt_coeff(&ctx.ntt_mont(&a)), a);
        // tau via NTT slot gather == tau via coefficient scatter, for every orbit element.
        let a_hat = ctx.ntt_mont(&a);
        for oi in 0..ctx.n {
            let want = ctx.tau_coeff(ctx.orbit[oi], &a);
            let mut got_hat = vec![0u64; ctx.n];
            for sp in 0..ctx.n {
                got_hat[sp] = a_hat[ctx.src[oi][sp] as usize];
            }
            assert_eq!(
                ctx.intt_coeff(&got_hat),
                want,
                "orbit idx {oi} (l = {})",
                ctx.orbit[oi]
            );
        }
        // tau_l(X^1 * X^1) = tau_l(X^2): the monomial scatter is multiplicative.
        let mut x1 = vec![0u64; ctx.n];
        x1[1] = 1;
        let xx = ctx.poly_mul(&x1, &x1);
        for &l in &ctx.orbit {
            assert_eq!(
                ctx.tau_coeff(l, &xx),
                ctx.poly_mul(&ctx.tau_coeff(l, &x1), &ctx.tau_coeff(l, &x1))
            );
        }
    }

    #[test]
    fn decompose_is_exact() {
        let ctx = SandwichCtx::new(SandwichParams::n256());
        let a = random_poly(&ctx, b"decomp/a");
        let digits = ctx.decompose_centered(&a);
        assert_eq!(ctx.decompose_recompose(&digits), a);
        for d in &digits {
            assert!(
                d.iter().all(|&x| (-128..=128).contains(&x)),
                "digit out of [-z/2, z/2]"
            );
        }
        // Edge cases: 0, q-1, q/2 (top of the centered range).
        for probe in [0u64, ctx.q - 1, ctx.q / 2, ctx.q / 2 + 1, 549_755_740_160] {
            let mut v = vec![0u64; ctx.n];
            v[3] = probe;
            assert_eq!(
                ctx.decompose_recompose(&ctx.decompose_centered(&v)),
                v,
                "probe {probe}"
            );
        }
    }

    /// The trace projection on monomials: `sum_{oi} tau_orbit[oi](X^i) = 0` for `0 < i < n`, `= n` for `i = 0`.
    #[test]
    fn trace_projection_monomials() {
        let ctx = SandwichCtx::new(SandwichParams::n256());
        for i in [0usize, 1, 2, 3, 4, 5, 63, 127, 128, 129, 200, 254, 255] {
            let mut mono = vec![0u64; ctx.n];
            mono[i] = 1;
            let mut sum = vec![0u64; ctx.n];
            for oi in 0..ctx.n {
                let t = ctx.tau_coeff(ctx.orbit[oi], &mono);
                for j in 0..ctx.n {
                    sum[j] = ctx.addq(sum[j], t[j]);
                }
            }
            if i == 0 {
                assert_eq!(sum[0], ctx.n as u64 % ctx.q);
                assert!(sum[1..].iter().all(|&v| v == 0));
            } else {
                assert!(
                    sum.iter().all(|&v| v == 0),
                    "monomial X^{i} trace nonzero: {sum:?}"
                );
            }
        }
    }

    /// Full pipeline at the deployed compact shape: `D = 1536` scalars, `n = 2048` (`5120 x 17408`
    /// and `2048 x 4096` GEMM shapes' session analogue). Measures upload bytes vs the
    /// scalar-per-polynomial baseline, server precompute/eval and client decrypt times, and exact
    /// recovery with a sketch verify and sentinel pass.
    #[test]
    fn packed_upload_exact_recovery_n2048() {
        let params = SandwichParams::n2048();
        let ctx = SandwichCtx::new(params);
        let d = 1536usize;
        let seeds = seedsource(b"sandwich/test/n2048");
        let model_seed = test_seed(b"sandwich/model/n2048");
        let secret = keygen(&ctx, &seeds);
        let scalars: Vec<i64> = {
            let mut h = Ts::new(ds::NOISE);
            h.absorb(b"scalars");
            let mut st = h.reader();
            (0..d)
                .map(|_| st.next_below((2 * params.p_half() + 1) as u64) as i64 - params.p_half())
                .collect()
        };
        let t0 = std::time::Instant::now();
        let a_cols = public_a_cols(&ctx, &model_seed, ctx.n);
        let ks_a = public_ks_a(&ctx, &model_seed);
        let t_pub = t0.elapsed();
        let t1 = std::time::Instant::now();
        let up = session_upload(&ctx, &secret, &scalars, &a_cols, &ks_a, &seeds);
        let t_up = t1.elapsed();
        let t2 = std::time::Instant::now();
        let off = server_precompute(&ctx, &a_cols, &ks_a);
        let t_off = t2.elapsed();
        let t3 = std::time::Instant::now();
        let ct = ctx.pack_online(&off, &up, 0);
        let t_pack = t3.elapsed();
        let t4 = std::time::Instant::now();
        let sk = ctx.client_settled_sketch(&off, &up, &ct);
        let t_sketch = t4.elapsed();
        let t5 = std::time::Instant::now();
        let (vals, max_noise) = ctx
            .decrypt_verified(&secret, &up, &ct, &sk)
            .expect("verified decrypt");
        let t_dec = t5.elapsed();
        // Exact recovery of all payload slots.
        assert_eq!(&vals[..d], &scalars[..], "payload mismatch");
        assert!(
            max_noise < params.delta() / 2,
            "noise {max_noise} exceeds Delta/2"
        );
        let sigma_bound = params.sigma_out();
        println!(
            "sandwich n=2048 D={d}: pub {t_pub:?} upload {t_up:?} precompute {t_off:?} pack {t_pack:?} \
             sketch {t_sketch:?} decrypt {t_dec:?} | max_noise {max_noise} sigma_bound {sigma_bound:.3} \
             Delta/2 {} | upload {} B vs naive {} B ({:.1}x)",
            params.delta() / 2,
            up.upload_bytes(),
            params.naive_upload_bytes(d),
            params.naive_upload_bytes(d) as f64 / up.upload_bytes() as f64
        );
    }

    /// `pack_online` (flat `U_hat` form, NTT gathers) is bit-exact against the literal Fig. 1
    /// Horner reference (coefficient domain).
    #[test]
    fn pack_online_matches_reference() {
        let ctx = SandwichCtx::new(SandwichParams::n256());
        let seeds = seedsource(b"sandwich/test/ref");
        let model_seed = test_seed(b"sandwich/model/ref");
        let secret = keygen(&ctx, &seeds);
        let d = 100usize;
        let scalars: Vec<i64> = (0..d).map(|k| (k as i64 % 2001) - 1000).collect();
        let a_cols = public_a_cols(&ctx, &model_seed, ctx.n);
        let ks_a = public_ks_a(&ctx, &model_seed);
        let up = session_upload(&ctx, &secret, &scalars, &a_cols, &ks_a, &seeds);
        let off = server_precompute(&ctx, &a_cols, &ks_a);
        let fast = ctx.pack_online(&off, &up, 0);
        let reference = ctx.pack_reference(&a_cols, &ks_a, &up, 0);
        assert_eq!(fast.a_star, reference.a_star, "a* mismatch");
        assert_eq!(fast.b_star, reference.b_star, "b* mismatch");
        // And the reference itself decrypts exactly.
        let sk = ctx.client_settled_sketch(&off, &up, &reference);
        let (vals, _) = ctx
            .decrypt_verified(&secret, &up, &reference, &sk)
            .expect("verified decrypt");
        assert_eq!(&vals[..d], &scalars[..]);
    }

    /// White-box tamper rejection: flipping one coefficient of `b*`, of `a*`, or of one server-side
    /// `U_hat` digit constant must fail the sketch (or the challenge rebind) before any decryption.
    #[test]
    fn tamper_rejected_before_decrypt() {
        let ctx = SandwichCtx::new(SandwichParams::n256());
        let seeds = seedsource(b"sandwich/test/tamper");
        let model_seed = test_seed(b"sandwich/model/tamper");
        let secret = keygen(&ctx, &seeds);
        let d = 100usize;
        let scalars: Vec<i64> = (0..d).map(|k| (k as i64 % 101) - 50).collect();
        let a_cols = public_a_cols(&ctx, &model_seed, ctx.n);
        let ks_a = public_ks_a(&ctx, &model_seed);
        let up = session_upload(&ctx, &secret, &scalars, &a_cols, &ks_a, &seeds);
        let off = server_precompute(&ctx, &a_cols, &ks_a);
        let honest = ctx.pack_online(&off, &up, 0);
        let sk = ctx.client_settled_sketch(&off, &up, &honest);
        assert_eq!(ctx.verify_packed(&up, &honest, &sk), Ok(()));

        // (a) b* tamper: a sketch rebuilt from the *received* tampered ciphertext (the honest protocol
        // flow) fails the Plancherel identity; a stale sketch fails the challenge rebind.
        let mut bad_b = honest.clone();
        bad_b.b_star[17] = ctx.addq(bad_b.b_star[17], 1);
        let sk_bad = ctx.client_settled_sketch(&off, &up, &bad_b);
        assert_eq!(
            ctx.verify_packed(&up, &bad_b, &sk_bad),
            Err(PackVerifyError::Sketch)
        );
        assert_eq!(
            ctx.verify_packed(&up, &bad_b, &sk),
            Err(PackVerifyError::Challenge)
        );

        // (b) a* tamper: the challenge no longer reproduces (digest binding).
        let mut bad_a = honest.clone();
        bad_a.a_star[5] = ctx.addq(bad_a.a_star[5], 3);
        assert_eq!(
            ctx.verify_packed(&up, &bad_a, &sk),
            Err(PackVerifyError::Challenge)
        );

        // (c) server-side U_hat tamper: the ciphertext re-packed from one flipped digit constant
        // fails the Plancherel identity against the client's own psi (sketch built from the claimed
        // ciphertext, honest client constants).
        let mut evil_off_c1 = off.c1.clone();
        evil_off_c1[7][2][9] += 1;
        let evil_off = ServerOffline {
            c1: evil_off_c1,
            c2: off.c2.clone(),
            c_fin: off.c_fin.clone(),
            a_star: off.a_star.clone(),
        };
        let evil_ct = ctx.pack_online(&evil_off, &up, 0);
        let sk_evil = ctx.client_settled_sketch(&off, &up, &evil_ct);
        assert_eq!(
            ctx.verify_packed(&up, &evil_ct, &sk_evil),
            Err(PackVerifyError::Sketch)
        );
    }

    /// `D > n` chunking at the wide deployed shape `n = 4096`, `D = 5120` (the `5120 x 17408`
    /// session analogue): two chunks share one offline precompute and one key-switching upload.
    #[test]
    #[ignore]
    fn packed_upload_chunked_d5120_n4096() {
        let params = SandwichParams::n4096();
        let ctx = SandwichCtx::new(params);
        let d = 5120usize;
        let seeds = seedsource(b"sandwich/test/n4096");
        let model_seed = test_seed(b"sandwich/model/n4096");
        let secret = keygen(&ctx, &seeds);
        let scalars: Vec<i64> = {
            let mut h = Ts::new(ds::NOISE);
            h.absorb(b"scalars4096");
            let mut st = h.reader();
            (0..d)
                .map(|_| st.next_below((2 * params.p_half() + 1) as u64) as i64 - params.p_half())
                .collect()
        };
        let t0 = std::time::Instant::now();
        let a_cols = public_a_cols(&ctx, &model_seed, 2 * ctx.n);
        let ks_a = public_ks_a(&ctx, &model_seed);
        let t_pub = t0.elapsed();
        let t1 = std::time::Instant::now();
        let up = session_upload(&ctx, &secret, &scalars, &a_cols, &ks_a, &seeds);
        let t_up = t1.elapsed();
        let t2 = std::time::Instant::now();
        let off0 = server_precompute(&ctx, &a_cols[..ctx.n], &ks_a);
        let off1 = server_precompute(&ctx, &a_cols[ctx.n..], &ks_a);
        let t_off = t2.elapsed();
        let t3 = std::time::Instant::now();
        let ct0 = ctx.pack_online(&off0, &up, 0);
        let ct1 = ctx.pack_online(&off1, &up, 1);
        let t_pack = t3.elapsed();
        let t4 = std::time::Instant::now();
        let sk0 = ctx.client_settled_sketch(&off0, &up, &ct0);
        let sk1 = ctx.client_settled_sketch(&off1, &up, &ct1);
        let t_sketch = t4.elapsed();
        let t5 = std::time::Instant::now();
        let (v0, n0) = ctx
            .decrypt_verified(&secret, &up, &ct0, &sk0)
            .expect("chunk 0 verified");
        let (v1, n1) = ctx
            .decrypt_verified(&secret, &up, &ct1, &sk1)
            .expect("chunk 1 verified");
        let t_dec = t5.elapsed();
        let mut vals = v0;
        vals.extend_from_slice(&v1[..d - ctx.n]);
        assert_eq!(&vals[..d], &scalars[..], "payload mismatch");
        assert!(n0.max(n1) < params.delta() / 2);
        println!(
            "sandwich n=4096 D={d} (2 chunks): pub {t_pub:?} upload {t_up:?} precompute {t_off:?} \
             pack {t_pack:?} sketch {t_sketch:?} decrypt {t_dec:?} | max_noise {} sigma_bound {:.3} \
             | upload {} B vs naive {} B ({:.1}x)",
            n0.max(n1),
            params.sigma_out(),
            up.upload_bytes(),
            params.naive_upload_bytes(d),
            params.naive_upload_bytes(d) as f64 / up.upload_bytes() as f64
        );
    }
}
