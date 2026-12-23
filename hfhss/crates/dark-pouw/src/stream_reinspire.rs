// SPDX-License-Identifier: AGPL-3.0-or-later
//! `StreamReinsPIRe-PTQ1`: zero-custodian linear layers with a session upload of one Galois key and no
//! server-resident hint.
//!
//! [`crate::zero_custodian_pouw`] encrypts every scalar of the client secret as its own ring element, so a
//! session uploads `D * 5 * n * 61` bits per row and the miner keeps `H = A * W` in NTT form for every
//! registered matrix. Here the public matrix is block-negacyclic, `A_l = [N(a_{l,0}) | ... | N(a_{l,B-1})]`
//! with `N(a)[r][c] = coeff_c(X^r * a)`, so
//!
//! * the **scan** `Y = b * W` is the plain integer GEMM of `PTQ1_0` weights against the query, with no NTT at
//!   all: `Y[j] = coeff_0(sum_b b_b(X) * w~_{b,j}(X))` ([`weight_poly`]);
//! * the **mask** of output column `j` is `f_j = sum_b a_b * w~_{b,j} in R_q`, so `(A W)[:, j]` is the first row
//!   of the negacyclic matrix of `f_j`. It costs `ceil(K / n)` ring products per column and is consumed the
//!   moment it is produced: nothing is stored across layers ([`StreamServerLayer::setup`] and
//!   [`StreamServerLayer::respond`] hold one block of `n` columns at a time).
//!
//! The `n` LWE ciphertexts of a block (all under the coefficient vector of the RLWE secret `s`) are packed into
//! one ring ciphertext with a **single Galois key** `ksk = (b_l = -a_l s + e_l + z^l tau_5(s))_{l < ell}` and no
//! other key material. With `V_g = sum_i X^i tau_g(f_i)` and `Tr = sum_{g in Z_{2n}^*} tau_g`,
//! `n * coeff_0(s f_i) = sum_g tau_g(s) tau_g(f_i)` gives
//!
//! `Y(X) + n^{-1} sum_g tau_g(s) V_g(X) = Delta * (x W)(X) + noise`,
//!
//! where `n^{-1}` is taken in `Z_q` (`q` is an odd prime) and multiplies the *public* `V_g`, so the LWE noise is
//! not amplified. The group is `<5> u -<5>`: the `<5>` half is evaluated by Horner steps
//! `Z_k = W_k u + tau_5(Z_{k+1})` with one key switch `tau_5(u) -> u` per step, and the `-<5>` half is the same
//! chain for `u = tau_{-1}(s)` with the key `tau_{-1}(ksk)`, which the miner derives from the uploaded one. The
//! result is `(b*, A_1, A_2)` with phase `b* + A_1 s + A_2 tau_{-1}(s)`: the client decrypts with `s` and
//! `tau_{-1}(s)` and needs no key besides `ksk`. `A_1, A_2` depend only on `(seed, W)`.
//!
//! This is the ReinsPIRe two-mask packing re-derived from the algebra above; it was not transcribed from the
//! paper. Block-level mask evaluation uses the identity `W_k = sum_i X^{i 5^{-k}} f_i`, computed for all `k`
//! at once as one negacyclic transform over the column index in every NTT slot (only odd powers are needed).
//! The server's block engine lives in the slot domain of the native `Z_q` NTT: the public chains keep their
//! digit spectra and every session, probe and `H'` read-out is a contraction over them (`Engine`).
//!
//! ## Exact arithmetic over `Z_q`
//!
//! `q ~ 2^58` ([`Q_STREAM`]) is a 58-bit `Delta`-aligned NTT-friendly prime (`2^58 - 9 * 2^28 + 1 = (2^30 - 9) * 2^28 + 1`,
//! `2^28 | (q - 1)`, Lucas primality certified in Lean `Hfhss.StreamReinsPire.qStream58_prime`),
//! so `Z_q` natively has primitive `2n`-th roots of unity for every `n <= 4096`: the block engine, the `H'_W`
//! extractors and the sketch work directly mod `q` in that transform (`NttQ`). `q % Delta == 1` for every
//! power-of-two `Delta = 2^d` with `1 <= d <= 28`. The client's few ring products, and the coefficient-domain
//! reference (`mask_polys`, `chain_inputs`) that the Vulkan kernels mirror, are computed exactly over `Z`
//! in the 61-bit auxiliary field `P_AUX = Q_RLWE` and reduced mod `q`: an operand mod `q` is split into two
//! centered 29-bit limbs, the other operand is small, and [`exact_bound_ok`] checks that no coefficient of an
//! accumulated product can leave `(-P_AUX/2, P_AUX/2)`.
//!
//! ## One query modulus, one exact relation
//!
//! The query is encrypted directly over `Z_q` (`B_in = -S A + E + Delta X mod q`, centered), so the scan
//! `Y = B_in W mod q` is exactly linear over the field and the response satisfies
//! `b* = Y + H' * vec(ksk_b)` with `H'` public and linear in the uploaded key. The client checks it from
//! `(B_in, ksk_b, b*)` alone with [`DirectStreamSketch`]: `tau` field probes `rho_t`, each with the precomputed
//! `u_t = W rho_t` and `c_t = H'^T rho_t`, so `<rho_t, b*> = <u_t, B_in> + <c_t, ksk_b>` costs `O(K + n_cols + ell n)`
//! multiplications and reads no weight and no mask. A wrong `b*` passes one probe with probability `1 / q`. The
//! happy-path response carries `b*` and a Merkle root over `Y`; `Y` is opened only for a challenge. ePrint
//! 2026/3039: the verdict is a function of public values and the client's own upload, never of `s`, and the
//! decryption entry point is reached only after it.
//!
//! The relation is exact over `Z_q`, so it cannot be combined with a modulus switch of `b*`: a switched
//! response differs from `b*` by a rounding error whose probe image is bounded only for small probes, and small
//! probes are fooled by `delta = (q + 1) / 2` placed on two coordinates (`rho_a + rho_b` even makes
//! `(rho_a + rho_b) delta` small). The response is therefore sent at the full `58` bits of `q`.

use crate::bonsai_ternary_pouw::{IntWeight, Q5};
use crate::par::par_map;
use crate::proof_freivalds::{exact_int_gemm, weight_digest_i8};
use crate::xof::{ds, merkle_verify, Digest, FieldStream, Merkle, SeedSource, Ts};
use dregg_id::ed448;
use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock, RwLock};
use zeroize::{Zeroize, ZeroizeOnDrop, Zeroizing};

pub mod colshard;
mod adjoint_tiles;
mod compile_fast;
mod coeff_fold;
pub mod digit_cache;
pub mod epoch_batch;
mod epoch_check;
pub use epoch_check::{BsgsCheckKey, BsgsCheckTable};
mod epoch_client;
pub use epoch_client::BsgsEpochClient;
mod phase32;
mod window_client;
pub use window_client::{BsgsWindowClient, BsgsWindowPlan};
pub mod sketch_io;
pub mod cpp_header;
pub mod ntt_q_simd;

// ---------------------------------------------------------------------------------------------------------
// Moduli
// ---------------------------------------------------------------------------------------------------------

/// Ciphertext modulus: the 58-bit `Delta`-aligned NTT-friendly prime `(1 << 58) - 9 * (1 << 28) + 1`.
/// Prime (`2^28 | (q - 1)`, Lucas-certified in Lean `Hfhss.StreamReinsPire.qStream58_prime`), so Freivalds
/// probes over `Z_q` are field probes, `n` is invertible, primitive `2n`-th roots of unity exist for
/// `n <= 4096`, and `q % 2^d == 1` for all `1 <= d <= 28`.
pub const Q_STREAM: u64 = 288_230_373_735_792_641;
/// Bit width of canonical residues modulo [`Q_STREAM`].
pub const STREAM_Q_BITS: u32 = 58;
/// Fold constant `2^58 - Q_STREAM = 9 * 2^28 - 1` (`2^58 == STREAM_Q_FOLD mod Q_STREAM`).
pub const STREAM_Q_FOLD: u64 = (1u64 << STREAM_Q_BITS) - Q_STREAM;
/// Maximum power-of-two `Delta = 2^d` exponent with exact `Delta`-alignment `Q_STREAM % Delta == 1`.
pub const STREAM_PROTH_MAX_DELTA_BITS: u32 = 28;
const STREAM_M58: u64 = (1u64 << STREAM_Q_BITS) - 1;
/// Auxiliary prime `1 + 8192 * 333 * Q5` (`~2^60.87`, `= 1 mod 8192`): exact products are computed here.
pub(crate) const P_AUX: u64 = 1 + 8192 * 333 * Q5;
/// Largest ring degree the auxiliary field supports (`2n | P_AUX - 1`, `8192 | P_AUX - 1`).
pub const STREAM_RING_N_MAX: usize = 4096;
/// Limb width of the centered split of an operand mod `q`.
const LIMB_BITS: u32 = 29;
/// Default (`Everyday80`, `n <= 2048`) centered binomial error parameter `CBD(eta)`: variance
/// `eta / 2 = 256` (`sigma = 16`). With the [`STREAM_SECRET_CBD_ETA`] secret, kernel-proved in Lean
/// `Hfhss.ConcreteSecurity.Shipped.streamEv80_58b_eta512.quantum.atLeast84` (`84.2` bits hybrid under
/// `validationQuantum` `0.257 * beta`, `85.6` bits primal `beta >= 333`, `85.5` bits dual; `86.6` bits
/// under `spikeQuantum` `0.265 * beta`; `96.3` bits Lean classical) while keeping `Delta <= 2^28`
/// (`Q_STREAM % Delta == 1`) at `delta_bits = 28`.
pub const STREAM_CBD_ETA: u32 = 512;
/// `Standard128` (`n >= 4096`) centered binomial error parameter `CBD(256)`: variance `128`
/// (`sigma = sqrt(128) ~ 11.31`). With the [`STREAM_SECRET_CBD_ETA`] secret, kernel-proved in Lean
/// `Hfhss.ConcreteSecurity.Shipped.streamStd128_58b.quantum.atLeast212` (`212.7` bits hybrid,
/// `215.9` bits primal `beta >= 840`, `215.3` bits dual) while keeping `Standard128` strictly
/// Proth-aligned at `delta_bits = 28` (`Q_STREAM % 2^28 == 1`, `< STREAM_FAIL_LOG2_MAX` failure).
pub const STREAM_CBD_ETA_STD128: u32 = 256;
/// Centered binomial parameter of every session's RLWE secret `s`: `CBD(8)`, variance `4` (`sigma_s = 2`,
/// `|s_i| <= 8`, ~3.05 bits of entropy per coefficient). The secret is as dense as the error is wide, so
/// guess-and-reduce hybrids (probability-ordered dual, MitM, drop-zeros) and the `2n` signed-monomial
/// isometry hybrids of ePrint 2026/279 and 2026/366 gain no more than on a dense secret: at the uniform
/// ternary secret this replaced, the ordered dual hybrid was the cheapest attack (`80.1` Lean / `81.2`
/// estimator bits at `0.257 * beta`). The secret multiplies no noise term (the scan noise is `E W`, the
/// packing noise `sum_l D_l e_l` over the exact `z^ell > q` gadget), so the width leaves every
/// decryption bound of [`StreamParams::window`] unchanged.
pub const STREAM_SECRET_CBD_ETA: u32 = 8;
/// Bits subtracted from every Core-SVP estimate for the ring-isometry hybrids of ePrint 2026/279
/// (Ogilvie) and 2026/366 (Hou et al.): one BKZ preprocessing serves the `2n` derived guesses of the
/// signed monomial isometries of `Z_q[X] / (X^n + 1)`, about one bit on a dense secret.
pub const STREAM_ISOMETRY_SHAVE_BITS: f64 = 1.0;
/// Quantum Core-SVP floor `Everyday80` must keep after [`STREAM_ISOMETRY_SHAVE_BITS`].
pub const STREAM_EV80_QUANTUM_FLOOR_BITS: f64 = 83.0;
/// Per-layer failure budget (`log2`) of the noise tails.
pub const STREAM_FAIL_LOG2_MAX: f64 = -64.0;
/// Freivalds probes of one [`DirectStreamSketch`]: each field probe misses a wrong answer with `1 / q`, so two probes
/// leave `2^-116`.
pub const STREAM_SKETCH_TAU: usize = 2;
/// Minimum number of independent field probes in any persistent or production sketch.
pub const STREAM_MIN_SKETCH_TAU: usize = 2;

/// Unit tests may construct one-probe algebraic fixtures; production builders and all persistent
/// records use the two-probe floor above.
fn sketch_build_probe_floor() -> usize {
    if cfg!(test) { 1 } else { STREAM_MIN_SKETCH_TAU }
}
/// Ring degree of the `Everyday80` shipping profile.
pub const STREAM_EVERYDAY80_N: usize = 2048;
/// Ring degree of the `Standard128` shipping profiles.
pub const STREAM_STANDARD128_N: usize = 4096;
/// Digit width `z` of the gadget every shipping profile uses (`Delta = 2^z`).
pub const STREAM_DEFAULT_Z_BITS: u32 = 8;
/// Digit count `ell` of the gadget every shipping profile uses (`z * ell > q_bits`).
pub const STREAM_DEFAULT_ELL: usize = 8;

/// TurboSHAKE256 transcript tags, absorbed without a NUL terminator. [`cpp_header`] pins each to
/// its name in `dark-pouw/stream_reinspire_constants.h`.
pub const STREAM_TAG_A_BLOCK: &[u8] = b"dark-pouw/stream-reinspire/a-block/v1";
pub const STREAM_TAG_PACKED_A_BLOCK: &[u8] = b"dark-pouw/stream-reinspire/packed-a-block/v1";
pub const STREAM_TAG_KSK_A: &[u8] = b"dark-pouw/stream-reinspire/ksk-a/v1";
pub const STREAM_TAG_CLIENT: &[u8] = b"dark-pouw/stream-reinspire/client/v1";
/// Labels of the three client noise streams, absorbed after [`STREAM_TAG_CLIENT`].
pub const STREAM_TAG_CLIENT_SECRET: &[u8] = b"secret";
pub const STREAM_TAG_CLIENT_KSK_NOISE: &[u8] = b"ksk-noise";
pub const STREAM_TAG_CLIENT_QUERY_NOISE: &[u8] = b"query-noise";
pub const STREAM_TAG_LAYER: &[u8] = b"dark-pouw/stream-reinspire/layer/v1";
pub const STREAM_TAG_PACKED_LAYER: &[u8] = b"dark-pouw/stream-reinspire/packed-layer/v1";
pub const STREAM_TAG_QUERY: &[u8] = b"dark-pouw/stream-reinspire/query/v1";
pub const STREAM_TAG_PACKED_QUERY: &[u8] = b"dark-pouw/stream-reinspire/packed-query/v1";
pub const STREAM_TAG_MASK: &[u8] = b"dark-pouw/stream-reinspire/mask/v1";
pub const STREAM_TAG_PACKED_MASK: &[u8] = b"dark-pouw/stream-reinspire/packed-mask/v1";
pub const STREAM_TAG_Y_LEAF: &[u8] = b"dark-pouw/stream-reinspire/y-leaf/v1";
pub const STREAM_TAG_PROBE: &[u8] = b"dark-pouw/stream-reinspire/probe/v2";
pub const STREAM_TAG_PACKED_PROBE: &[u8] = b"dark-pouw/stream-reinspire/packed-probe/v1";

#[cfg(test)]
const fn neg_inv_mod_2_64(q: u64) -> u64 {
    let mut inv = q;
    let mut i = 0;
    while i < 6 {
        inv = inv.wrapping_mul(2u64.wrapping_sub(q.wrapping_mul(inv)));
        i += 1;
    }
    inv.wrapping_neg()
}

#[cfg(test)]
const fn pow2_mod(e: u32, q: u64) -> u64 {
    let mut r = 1u128;
    let mut i = 0;
    while i < e {
        r = (r << 1) % q as u128;
        i += 1;
    }
    r as u64
}

#[cfg(test)]
pub(crate) const PINV_NEG: u64 = neg_inv_mod_2_64(P_AUX);
#[cfg(test)]
const R2_AUX: u64 = pow2_mod(128, P_AUX);

#[cfg(test)]
#[inline(always)]
fn redc(t: u128) -> u64 {
    let m = (t as u64).wrapping_mul(PINV_NEG);
    let u = ((t.wrapping_add((m as u128).wrapping_mul(P_AUX as u128))) >> 64) as u64;
    if u >= P_AUX { u.wrapping_sub(P_AUX) } else { u }
}

/// `a * b mod P_AUX` for `a, b < P_AUX`.
#[cfg(test)]
#[inline(always)]
pub(crate) fn mulp(a: u64, b: u64) -> u64 {
    redc((redc((a as u128).wrapping_mul(b as u128)) as u128).wrapping_mul(R2_AUX as u128))
}

#[cfg(test)]
#[inline(always)]
fn addp(a: u64, b: u64) -> u64 {
    let s = a.wrapping_add(b);
    if s >= P_AUX { s.wrapping_sub(P_AUX) } else { s }
}

#[cfg(test)]
#[inline(always)]
fn subp(a: u64, b: u64) -> u64 {
    if a >= b { a.wrapping_sub(b) } else { a.wrapping_add(P_AUX).wrapping_sub(b) }
}

#[cfg(test)]
fn powp(mut b: u64, mut e: u64) -> u64 {
    let mut r = 1u64;
    while e > 0 {
        if e & 1 == 1 {
            r = mulp(r, b);
        }
        b = mulp(b, b);
        e >>= 1;
    }
    r
}

/// Exact branchless reduction `v mod Q_STREAM` for any `v: u128`, using `2^58 == STREAM_Q_FOLD (mod Q_STREAM)`.
#[inline(always)]
pub(crate) fn reduce_u128_q(v: u128) -> u64 {
    let f = STREAM_Q_FOLD as u128;
    let t1 = ((v as u64 & STREAM_M58) as u128).wrapping_add((v >> STREAM_Q_BITS).wrapping_mul(f));
    let t2 = ((t1 as u64 & STREAM_M58) as u128).wrapping_add((t1 >> STREAM_Q_BITS).wrapping_mul(f));
    let s = (t2 as u64 & STREAM_M58).wrapping_add(((t2 >> STREAM_Q_BITS) as u64).wrapping_mul(STREAM_Q_FOLD));
    red_q(s)
}

/// Exact branchless reduction `v.rem_euclid(Q_STREAM)` for any `v: i128`.
#[inline(always)]
fn reduce_i128_q(v: i128) -> u64 {
    let mag = reduce_u128_q(v.unsigned_abs());
    if v < 0 { negq(mag) } else { mag }
}

/// Exact division-free product `a * b mod Q_STREAM` for canonical `a, b < Q_STREAM` (`< 2^58`).
#[inline(always)]
pub(crate) fn mulq(a: u64, b: u64) -> u64 {
    debug_assert!(a < Q_STREAM && b < Q_STREAM);
    let prod = (a as u128).wrapping_mul(b as u128);
    let x1 = (prod >> STREAM_Q_BITS) as u64;
    let x0 = (prod as u64) & STREAM_M58;
    let y = (x1 as u128).wrapping_mul(STREAM_Q_FOLD as u128);
    let y_hi = (y >> STREAM_Q_BITS) as u64;
    let t = y_hi.wrapping_mul(STREAM_Q_FOLD).wrapping_add((y as u64) & STREAM_M58).wrapping_add(x0);
    let t2 = (t >> STREAM_Q_BITS).wrapping_mul(STREAM_Q_FOLD).wrapping_add(t & STREAM_M58);
    red_q(t2)
}

/// `x mod q` for `x < 2q`.
#[inline(always)]
pub(crate) fn red_q(x: u64) -> u64 {
    x.min(x.wrapping_sub(Q_STREAM))
}

/// `x mod 2q` for `x < 4q`.
#[inline(always)]
fn red_2q(x: u64) -> u64 {
    x.min(x.wrapping_sub(2 * Q_STREAM))
}

// Canonical residues are uniform, so every conditional subtraction is a select (`min` with the wrapped
// difference), never a branch that would be mispredicted half the time.

#[inline(always)]
pub(crate) fn addq(a: u64, b: u64) -> u64 {
    red_q(a.wrapping_add(b))
}

#[inline(always)]
pub(crate) fn subq(a: u64, b: u64) -> u64 {
    let d = a.wrapping_sub(b);
    d.min(d.wrapping_add(Q_STREAM))
}

#[inline(always)]
pub(crate) fn negq(a: u64) -> u64 {
    red_q(Q_STREAM.wrapping_sub(a))
}

pub(crate) fn powq(mut b: u64, mut e: u64) -> u64 {
    let mut r = 1u64;
    while e > 0 {
        if e & 1 == 1 {
            r = mulq(r, b);
        }
        b = mulq(b, b);
        e >>= 1;
    }
    r
}

#[inline(always)]
pub(crate) fn center_q(v: u64) -> i64 {
    (v as i64).wrapping_sub((Q_STREAM & 0u64.wrapping_sub((v > Q_STREAM / 2) as u64)) as i64)
}

#[inline(always)]
pub(crate) fn res_q(v: i128) -> u64 {
    reduce_i128_q(v)
}

#[cfg(test)]
#[inline]
fn to_aux(v: i64) -> u64 {
    if v >= 0 { v as u64 } else { P_AUX - v.unsigned_abs() }
}

#[cfg(test)]
#[inline]
fn from_aux(v: u64) -> i128 {
    if v > P_AUX / 2 { v as i128 - P_AUX as i128 } else { v as i128 }
}

/// Largest `T` such that `T` accumulated products of a centered 29-bit limb with a coefficient of absolute
/// value `<= dmax` over a ring of degree `n` stay inside `(-P_AUX / 2, P_AUX / 2)`.
pub fn exact_bound_ok(n: usize, terms: usize, dmax: u64) -> bool {
    let limb = 1u128 << (LIMB_BITS - 1);
    (terms as u128) * (n as u128) * limb * (dmax as u128) < (P_AUX as u128) / 2
}

// ---------------------------------------------------------------------------------------------------------
// The auxiliary-field transform
// ---------------------------------------------------------------------------------------------------------

/// Negacyclic NTT and length-`2n` DFT over `P_AUX` with slot `j` holding the value at `psi^(2j + 1)`.
#[cfg(test)]
pub struct Aux {
    pub(crate) n: usize,
    pub(crate) psi_pow: Vec<u64>,
    pub(crate) n_inv: u64,
}

#[cfg(test)]
impl Aux {
    fn new(n: usize) -> Self {
        assert!(n.is_power_of_two() && (4..=STREAM_RING_N_MAX).contains(&n), "ring degree {n} outside 4..={STREAM_RING_N_MAX}");
        let exp = (P_AUX - 1) / (2 * n as u64);
        let psi = (2u64..).map(|g| powp(g, exp)).find(|&p| powp(p, n as u64) == P_AUX - 1).expect("2n-th root");
        let mut psi_pow = vec![1u64; 2 * n];
        for i in 1..2 * n {
            psi_pow[i] = mulp(psi_pow[i - 1], psi);
        }
        Self { n, psi_pow, n_inv: powp(n as u64, P_AUX - 2) }
    }

    pub fn for_degree(n: usize) -> Arc<Self> {
        static TABLES: OnceLock<Mutex<Vec<Arc<Aux>>>> = OnceLock::new();
        let mut tables = TABLES.get_or_init(|| Mutex::new(Vec::new())).lock().expect("aux table lock");
        if let Some(t) = tables.iter().find(|t| t.n == n) {
            return t.clone();
        }
        let t = Arc::new(Self::new(n));
        tables.push(t.clone());
        t
    }

    fn cyc(&self, a: &mut [u64], inverse: bool) {
        let l = a.len();
        let two_n = 2 * self.n;
        debug_assert!(l.is_power_of_two() && l <= two_n && l >= 2);
        let bits = l.trailing_zeros();
        for i in 0..l {
            let j = i.reverse_bits() >> (usize::BITS - bits);
            if i < j {
                a.swap(i, j);
            }
        }
        let mut len = 2;
        while len <= l {
            let (stride, half) = (two_n / len, len / 2);
            for start in (0..l).step_by(len) {
                for j in 0..half {
                    let idx = j * stride;
                    let w = if inverse { self.psi_pow[(two_n - idx) % two_n] } else { self.psi_pow[idx] };
                    let (u, v) = (a[start + j], mulp(a[start + j + half], w));
                    a[start + j] = addp(u, v);
                    a[start + j + half] = subp(u, v);
                }
            }
            len <<= 1;
        }
    }

    /// Coefficients to slots: `a_hat[j] = a(psi^(2j + 1))`.
    pub fn fwd(&self, a: &mut [u64]) {
        assert_eq!(a.len(), self.n);
        for (x, &t) in a.iter_mut().zip(&self.psi_pow) {
            *x = mulp(*x, t);
        }
        self.cyc(a, false);
    }

    /// Slots to coefficients.
    pub fn inv(&self, a: &mut [u64]) {
        assert_eq!(a.len(), self.n);
        self.cyc(a, true);
        let two_n = 2 * self.n;
        for (i, x) in a.iter_mut().enumerate() {
            *x = mulp(mulp(*x, self.n_inv), self.psi_pow[(two_n - i) % two_n]);
        }
    }

    /// `out[e] = sum_i v[i] psi^(e i)` for a length-`2n` vector.
    fn dft2n(&self, v: &mut [u64]) {
        assert_eq!(v.len(), 2 * self.n);
        self.cyc(v, false);
    }
}

/// Aux-field NTT of the two centered limbs of a polynomial mod `q`.
#[cfg(test)]
#[derive(Clone)]
pub struct Spec {
    pub(crate) lo: Vec<u64>,
    pub(crate) hi: Vec<u64>,
}

#[cfg(test)]
fn split_limbs(c: i64) -> (i64, i64) {
    let half = 1i64 << (LIMB_BITS - 1);
    let lo = (c + half).rem_euclid(1 << LIMB_BITS) - half;
    (lo, (c - lo) >> LIMB_BITS)
}

#[cfg(test)]
pub(crate) fn spec_of(aux: &Aux, p: &[u64]) -> Spec {
    let (mut lo, mut hi): (Vec<u64>, Vec<u64>) = (Vec::with_capacity(p.len()), Vec::with_capacity(p.len()));
    for &v in p {
        let (l, h) = split_limbs(center_q(v));
        lo.push(to_aux(l));
        hi.push(to_aux(h));
    }
    aux.fwd(&mut lo);
    aux.fwd(&mut hi);
    Spec { lo, hi }
}

#[cfg(test)]
pub(crate) fn spec_small(aux: &Aux, d: &[i64]) -> Vec<u64> {
    let mut v: Vec<u64> = d.iter().map(|&x| to_aux(x)).collect();
    aux.fwd(&mut v);
    v
}

/// Accumulator of products `spec * small` in the aux slots.
#[cfg(test)]
pub(crate) struct Acc {
    lo: Vec<u64>,
    hi: Vec<u64>,
}

#[cfg(test)]
impl Acc {
    pub(crate) fn new(n: usize) -> Self {
        Self { lo: vec![0; n], hi: vec![0; n] }
    }

    pub(crate) fn mul_add(&mut self, s: &Spec, d: &[u64]) {
        for ((a, &x), &y) in self.lo.iter_mut().zip(&s.lo).zip(d) {
            *a = addp(*a, mulp(x, y));
        }
        for ((a, &x), &y) in self.hi.iter_mut().zip(&s.hi).zip(d) {
            *a = addp(*a, mulp(x, y));
        }
    }

    pub(crate) fn finish(mut self, aux: &Aux) -> Vec<u64> {
        aux.inv(&mut self.lo);
        aux.inv(&mut self.hi);
        self.lo.iter().zip(&self.hi).map(|(&l, &h)| res_q(from_aux(l) + (from_aux(h) << LIMB_BITS))).collect()
    }
}

/// `p * d mod (X^n + 1, q)` for `d` small, exactly.
#[cfg(test)]
pub(crate) fn ring_mul_small(aux: &Aux, p: &[u64], d: &[i64]) -> Vec<u64> {
    let (sp, sd) = (spec_of(aux, p), spec_small(aux, d));
    let mut acc = Acc::new(p.len());
    acc.mul_add(&sp, &sd);
    acc.finish(aux)
}

// ---------------------------------------------------------------------------------------------------------
// Polynomials over Z_q
// ---------------------------------------------------------------------------------------------------------

/// The automorphism `X -> X^g` (`g` odd) of `Z_q[X] / (X^n + 1)`.
pub fn tau(g: usize, p: &[u64]) -> Vec<u64> {
    let n = p.len();
    debug_assert!(g % 2 == 1);
    let mut out = vec![0u64; n];
    for (i, &v) in p.iter().enumerate() {
        let idx = (i * g) % (2 * n);
        if idx < n {
            out[idx] = v;
        } else {
            out[idx - n] = negq(v);
        }
    }
    out
}

#[cfg(test)]
fn tau_small(g: usize, p: &[i64]) -> Vec<i64> {
    let n = p.len();
    let mut out = vec![0i64; n];
    for (i, &v) in p.iter().enumerate() {
        let idx = (i * g) % (2 * n);
        if idx < n {
            out[idx] = v;
        } else {
            out[idx - n] = -v;
        }
    }
    out
}

#[cfg(test)]
fn add_poly(a: &mut [u64], b: &[u64]) {
    for (x, &y) in a.iter_mut().zip(b) {
        *x = addq(*x, y);
    }
}

/// Reference negacyclic product mod `q` (`O(n^2)`), used by tests and by [`secrets_related`]-free checks.
pub fn ring_mul_naive(a: &[u64], b: &[u64]) -> Vec<u64> {
    let n = a.len();
    let mut out = vec![0u64; n];
    for i in 0..n {
        for j in 0..n {
            let t = mulq(a[i], b[j]);
            let k = i + j;
            if k < n {
                out[k] = addq(out[k], t);
            } else {
                out[k - n] = subq(out[k - n], t);
            }
        }
    }
    out
}

/// Balanced base-`2^z_bits` digits of a residue: `sum_l d_l 2^(z_bits l) = c mod q`, `|d_l| <= 2^(z_bits - 1)`.
pub fn decompose(c: u64, z_bits: u32, ell: usize) -> Vec<i64> {
    let (half, modulus) = (1i64 << (z_bits - 1), 1i64 << z_bits);
    let mut v = center_q(c);
    let mut out = Vec::with_capacity(ell);
    for l in 0..ell {
        if l + 1 == ell {
            out.push(v);
        } else {
            let d = (v + half).rem_euclid(modulus) - half;
            out.push(d);
            v = (v - d) >> z_bits;
        }
    }
    out
}

// ---------------------------------------------------------------------------------------------------------
// Profiles and parameters
// ---------------------------------------------------------------------------------------------------------

/// Shipping profiles. `Everyday80` is the default: `>= 80` bit quantum Core-SVP. `Standard128` is kept beside
/// it so every report carries both.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum StreamReinsPireProfile {
    /// `(n, q, z, ell) = (2048, ~2^58, 2^8, 8)`.
    #[default]
    Everyday80,
    /// `(n, q, z, ell) = (4096, ~2^58, 2^8, 8)`.
    Standard128,
    /// `(4096, Q_RLWE ~ 2^60.9, 2^8, 8)`: sizing and noise row only. The arithmetic of this module is fixed to
    /// [`Q_STREAM`], so [`StreamParams::executable`] is `false` for it.
    Std128L127,
}

/// Lattice-estimator & Lean-certified concrete security for a profile (`validation/concrete_lattice_estimator.py`
/// and `Hfhss.ConcreteSecurity.Shipped.StreamReinsPire58`: minimum of primal, dual and probability-ordered dual
/// hybrid with `|Aut| = 2n`, [`STREAM_SECRET_CBD_ETA`] secret, `CBD(512)` error on `Everyday80` / `CBD(256)` on
/// `Standard128`, `m <= 2^24`, `0.292 * beta` classical, `0.257 * beta` quantum). [`StreamParams::core_svp`]
/// recomputes the primal and dual parts from the parameters.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct StreamSecurity {
    pub classical_bits: f64,
    pub quantum_bits: f64,
}

/// Every security-relevant parameter of one stream deployment: ring degree `n`, modulus width `q_bits`, gadget
/// base `2^z_bits`, gadget length `ell`, error `CBD(cbd_eta)` and secret `CBD(secret_cbd_eta)`. The shipping
/// constants live only in [`StreamReinsPireProfile::canonical`]; [`StreamReinsPireProfile::params`] builds from
/// it and [`StreamParams::is_production`] / `StreamParams::validate` compare against it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StreamProfileTuple {
    pub n: usize,
    pub q_bits: u32,
    pub z_bits: u32,
    pub ell: usize,
    pub cbd_eta: u32,
    pub secret_cbd_eta: u32,
}

impl StreamReinsPireProfile {
    pub const ALL: [Self; 3] = [Self::Everyday80, Self::Standard128, Self::Std128L127];

    /// The single source of each profile's parameter tuple (the Lean-certified rows named on
    /// [`StreamParams::cbd_eta`]).
    pub const fn canonical(self) -> StreamProfileTuple {
        match self {
            Self::Everyday80 => StreamProfileTuple {
                n: STREAM_EVERYDAY80_N,
                q_bits: STREAM_Q_BITS,
                z_bits: STREAM_DEFAULT_Z_BITS,
                ell: STREAM_DEFAULT_ELL,
                cbd_eta: STREAM_CBD_ETA,
                secret_cbd_eta: STREAM_SECRET_CBD_ETA,
            },
            Self::Standard128 => StreamProfileTuple {
                n: STREAM_STANDARD128_N,
                q_bits: STREAM_Q_BITS,
                z_bits: STREAM_DEFAULT_Z_BITS,
                ell: STREAM_DEFAULT_ELL,
                cbd_eta: STREAM_CBD_ETA_STD128,
                secret_cbd_eta: STREAM_SECRET_CBD_ETA,
            },
            Self::Std128L127 => StreamProfileTuple {
                n: STREAM_STANDARD128_N,
                q_bits: 61,
                z_bits: STREAM_DEFAULT_Z_BITS,
                ell: STREAM_DEFAULT_ELL,
                cbd_eta: STREAM_CBD_ETA_STD128,
                secret_cbd_eta: STREAM_SECRET_CBD_ETA,
            },
        }
    }

    /// Whether this profile can run on this module's arithmetic (`Std128L127` is a sizing row only).
    pub const fn is_executable(self) -> bool {
        matches!(self, Self::Everyday80 | Self::Standard128)
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::Everyday80 => "Everyday80",
            Self::Standard128 => "Standard128",
            Self::Std128L127 => "Std128L127",
        }
    }

    pub fn params(self) -> StreamParams {
        let t = self.canonical();
        StreamParams { n: t.n, q_bits: t.q_bits, z_bits: t.z_bits, ell: t.ell, profile: Some(self) }
    }

    pub fn security(self) -> StreamSecurity {
        match self {
            Self::Everyday80 => StreamSecurity { classical_bits: 96.3, quantum_bits: 84.2 },
            Self::Standard128 => StreamSecurity { classical_bits: 242.3, quantum_bits: 212.7 },
            Self::Std128L127 => StreamSecurity { classical_bits: 219.6, quantum_bits: 191.2 },
        }
    }
}

/// Core-SVP sieving exponent: `2^(0.292 beta)` classical.
pub const CORE_SVP_CLASSICAL: f64 = 0.292;
/// Core-SVP sieving exponent: `2^(0.265 beta)` quantum (Laarhoven).
pub const CORE_SVP_QUANTUM: f64 = 0.265;
/// Core-SVP sieving exponent: `2^(0.257 beta)` quantum, the more conservative figure the Lean rows use.
pub const CORE_SVP_QUANTUM_CONSERVATIVE: f64 = 0.257;
/// `log2` of the number of short vectors one sieve in dimension `beta` returns, per `beta`.
const CORE_SVP_SIEVE_VECTORS: f64 = 0.2075;

/// Primal and dual Core-SVP costs (`log2`) of an RLWE instance, see [`core_svp_estimate`].
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct CoreSvpEstimate {
    pub primal_beta: usize,
    pub primal_bits: f64,
    pub dual_beta: usize,
    pub dual_bits: f64,
}

impl CoreSvpEstimate {
    pub fn bits(&self) -> f64 {
        self.primal_bits.min(self.dual_bits)
    }
}

/// BKZ-`beta` root-Hermite factor (Chen 2013 asymptotic, `beta > 40`).
fn bkz_delta0(beta: f64) -> f64 {
    ((beta / (2.0 * std::f64::consts::PI * std::f64::consts::E)) * (std::f64::consts::PI * beta).powf(1.0 / beta))
        .powf(1.0 / (2.0 * (beta - 1.0)))
}

/// Core-SVP estimate of ring-LWE in dimension `n` modulo `q` with secret variance `var_s` and error variance
/// `var_e`, at sieving exponent `coeff`:
/// - primal uSVP: Kannan embedding of `m` samples with the secret rescaled by `nu = sigma_e / sigma_s`, GSA
///   profile, success when `sigma_e sqrt(beta) <= delta0^(2 beta - d) vol^(1/d)` (ADPS16), minimised over `m`;
///   cost `coeff * beta`;
/// - dual: a short vector of the rescaled dual lattice of length `l = delta0^d (q / nu)^(n / d)` distinguishes
///   with advantage `eps = exp(-2 pi^2 (sigma_e l / q)^2)`; one sieve yields `2^(0.2075 beta)` vectors and the
///   attack repeats until `1 / eps^2` of them, minimised over `(beta, m)`.
pub fn core_svp_estimate(n: usize, q: u64, var_s: f64, var_e: f64, coeff: f64) -> CoreSvpEstimate {
    let (ln_q, sigma_s, sigma_e) = ((q as f64).ln(), var_s.sqrt(), var_e.sqrt());
    let ln_nu = (sigma_e / sigma_s).ln();
    let mut primal = (usize::MAX, 0usize);
    for m in (n / 4..=2 * n).step_by(16) {
        let d = n + m + 1;
        let ln_vol_d = (m as f64 * ln_q + n as f64 * ln_nu) / d as f64;
        let ok = |beta: usize| {
            let b = beta as f64;
            sigma_e.ln() + 0.5 * b.ln() <= (2.0 * b - d as f64) * bkz_delta0(b).ln() + ln_vol_d
        };
        let (mut lo, mut hi) = (50usize, d - 1);
        if !ok(hi) {
            continue;
        }
        while hi - lo > 1 {
            let mid = (lo + hi) / 2;
            if ok(mid) { hi = mid } else { lo = mid }
        }
        if hi < primal.0 {
            primal = (hi, m);
        }
    }
    let mut dual = (f64::INFINITY, 0usize);
    for beta in (60..=3 * n).step_by(2) {
        let b = beta as f64;
        if coeff * b >= dual.0 {
            break;
        }
        let ld = bkz_delta0(b).ln();
        for m in (n / 4..=2 * n).step_by(16) {
            let d = (n + m) as f64;
            let ln_l = d * ld + n as f64 * (ln_q - ln_nu) / d;
            let x = (ln_l + sigma_e.ln() - ln_q).exp();
            let log2_inv_eps2 = 4.0 * std::f64::consts::PI.powi(2) * x * x / std::f64::consts::LN_2;
            let bits = coeff * b + (log2_inv_eps2 - CORE_SVP_SIEVE_VECTORS * b).max(0.0);
            if bits < dual.0 {
                dual = (bits, beta);
            }
        }
    }
    CoreSvpEstimate { primal_beta: primal.0, primal_bits: coeff * primal.0 as f64, dual_beta: dual.1, dual_bits: dual.0 }
}

/// Ring and gadget dimensions of one deployment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StreamParams {
    pub n: usize,
    pub q_bits: u32,
    pub z_bits: u32,
    pub ell: usize,
    profile: Option<StreamReinsPireProfile>,
}

impl StreamParams {
    /// Small ring for tests. Not secure; [`Self::is_production`] is `false`.
    pub fn insecure_test(n: usize) -> Self {
        assert!(n.is_power_of_two() && (4..=STREAM_RING_N_MAX).contains(&n));
        Self { n, q_bits: STREAM_Q_BITS, z_bits: STREAM_DEFAULT_Z_BITS, ell: STREAM_DEFAULT_ELL, profile: None }
    }

    /// `true` iff the struct is tagged with an executable shipping profile (`Everyday80` / `Standard128`) AND
    /// every security-relevant parameter ([`Self::tuple`]) equals that profile's
    /// [`StreamReinsPireProfile::canonical`] tuple. The dimension fields are `pub`, so a tag alone proves nothing:
    /// a tagged struct whose `n`, `q_bits`, `z_bits` or `ell` was edited is not production.
    pub fn is_production(&self) -> bool {
        self.profile.is_some_and(|p| p.is_executable() && self.tuple() == p.canonical())
    }

    /// The security-relevant parameter tuple these fields denote (`cbd_eta` follows from `n`, see
    /// [`Self::cbd_eta`]; the secret distribution is fixed at [`STREAM_SECRET_CBD_ETA`]).
    pub const fn tuple(&self) -> StreamProfileTuple {
        StreamProfileTuple {
            n: self.n,
            q_bits: self.q_bits,
            z_bits: self.z_bits,
            ell: self.ell,
            cbd_eta: self.cbd_eta(),
            secret_cbd_eta: STREAM_SECRET_CBD_ETA,
        }
    }

    pub fn profile(&self) -> Option<StreamReinsPireProfile> {
        self.profile
    }

    /// Whether the arithmetic of this module can run these parameters (`q = Q_STREAM`).
    pub fn executable(&self) -> bool {
        self.q_bits == STREAM_Q_BITS
    }

    /// Steps of the Horner chain: `|<5>| = n / 2`.
    pub fn chain_len(&self) -> usize {
        self.n / 2
    }

    pub fn blocks(&self, n_cols: usize) -> usize {
        n_cols.div_ceil(self.n)
    }

    /// Session upload per row: `ell` ring elements at `q_bits` each. One Galois key for every layer.
    pub fn upload_bytes_per_row(&self) -> usize {
        (self.ell * self.n * self.q_bits as usize).div_ceil(8)
    }

    /// Bytes of one row of `b*` for `n_cols` output columns.
    pub fn response_row_bytes(&self, n_cols: usize) -> usize {
        (self.blocks(n_cols) * self.n * self.q_bits as usize).div_ceil(8)
    }

    /// Bytes of the public `A_1, A_2` of one layer (session independent, cacheable).
    pub fn mask_public_bytes(&self, n_cols: usize) -> usize {
        2 * self.response_row_bytes(n_cols)
    }

    /// Bytes of the packing half of one [`DirectStreamSketch`]: `tau` probes of `ell` ring elements at `q_bits`
    /// per coefficient. The scan half adds `tau * K` residues ([`Self::sketch_scan_bytes`]).
    pub fn sketch_bytes(&self) -> usize {
        (STREAM_SKETCH_TAU * self.ell * self.n * self.q_bits as usize).div_ceil(8)
    }

    /// Bytes of `u_t = W rho_t` for a layer with `k` inputs.
    pub fn sketch_scan_bytes(&self, k: usize) -> usize {
        (STREAM_SKETCH_TAU * k * self.q_bits as usize).div_ceil(8)
    }

    /// Working set of one block while a session is packed: the digit spectra of both public chains (`ell` words
    /// per slot and step, `n * n * ell` words in all) and the slot-domain chain inputs and mask spectra (`n * n`
    /// words each), 8 bytes a word. There is no permanent hint.
    pub fn block_scratch_bytes(&self) -> usize {
        (self.ell + 2) * self.n * self.n * 8
    }

    fn absorb(&self, h: &mut Ts) {
        h.absorb_u64(self.n as u64).absorb_u64(self.q_bits as u64).absorb_u64(self.z_bits as u64).absorb_u64(self.ell as u64);
        h.absorb(&[self.is_production() as u8]);
    }

    /// Check a profile tag names exactly these parameters, the gadget covers `q`, and the exact-product bounds
    /// of every product the protocol forms. Untagged (research) parameters skip only the tag check and are
    /// never [`Self::is_production`].
    fn validate(&self) -> Result<(), StreamError> {
        if let Some(p) = self.profile {
            if !p.is_executable() || self.tuple() != p.canonical() {
                return Err(StreamError::Params);
            }
        }
        // `ell <= 64`: the block engine sums `2 ell` products below `2^116` per step in a `u128`
        let z_ok = (6..=16).contains(&self.z_bits) && (1..=64).contains(&self.ell);
        let covers = (self.z_bits as usize) * self.ell >= (STREAM_Q_BITS as usize) + 1;
        // digit x key polynomial: ell terms; weight x mask: ceil(K / n) * n terms, bounded per layer in `derive`;
        // operand x secret: one term with `|s| <= STREAM_SECRET_CBD_ETA`.
        let ks_ok = z_ok && exact_bound_ok(self.n, self.ell, 1 << (self.z_bits - 1));
        let sk_ok = exact_bound_ok(self.n, 1, STREAM_SECRET_CBD_ETA as u64);
        if !self.executable() || !z_ok || !covers || !ks_ok || !sk_ok {
            return Err(StreamError::Params);
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------------------------------------
// Public randomness
// ---------------------------------------------------------------------------------------------------------

/// Derive the public CRS for one cluster and rotation epoch.
///
/// Epoch zero with a zero genesis returns `base_crs` unchanged, preserving the original deployment.
/// Every other pair is separated by an explicit TurboSHAKE256 domain, so preprocessing against one
/// cluster/epoch's public matrices cannot be amortized over another's sessions.
pub fn derive_epoch_stream_crs(
    base_crs: &Digest,
    cluster_genesis: &Digest,
    crs_epoch: u64,
) -> Digest {
    if crs_epoch == 0 && cluster_genesis == &[0u8; 32] {
        return *base_crs;
    }
    let mut h = Ts::new(ds::KEYGEN);
    h.absorb(b"stream-reinspire/crs-epoch/v1");
    h.absorb(base_crs);
    h.absorb(cluster_genesis);
    h.absorb_u64(crs_epoch);
    h.digest()
}

/// Block `b` of the public block-negacyclic matrix `A_l`: the polynomial `a_{l,b}`.
pub fn expand_a_block(seed: &Digest, p: &StreamParams, layer: u64, b: usize) -> Vec<u64> {
    let mut h = Ts::new(ds::KEYGEN);
    h.absorb(seed).absorb(STREAM_TAG_A_BLOCK);
    p.absorb(&mut h);
    h.absorb_u64(layer).absorb_u64(b as u64);
    let mut st = h.reader();
    (0..p.n).map(|_| st.next_below(Q_STREAM)).collect()
}

/// The public `a_l` parts of the Galois key switching key (`tau_5(s) -> s`).
pub fn expand_ksk_a(seed: &Digest, p: &StreamParams) -> Vec<Vec<u64>> {
    (0..p.ell)
        .map(|l| {
            let mut h = Ts::new(ds::KEYGEN);
            h.absorb(seed).absorb(STREAM_TAG_KSK_A);
            p.absorb(&mut h);
            h.absorb_u64(l as u64);
            let mut st = h.reader();
            (0..p.n).map(|_| st.next_below(Q_STREAM)).collect()
        })
        .collect()
}

/// `w~_{b,j}(X) = sum_c W[b n + c][j] X^{-c}` as aux residues (`0` beyond `K` or `N`).
#[cfg(test)]
fn weight_poly(w: &IntWeight, n: usize, b: usize, col: usize) -> Vec<u64> {
    let mut out = vec![0u64; n];
    if col >= w.n {
        return out;
    }
    for c in 0..n {
        let k = b * n + c;
        if k >= w.k {
            break;
        }
        let v = w.w[k * w.n + col] as i64;
        if c == 0 {
            out[0] = to_aux(v);
        } else {
            out[n - c] = to_aux(-v);
        }
    }
    out
}

// ---------------------------------------------------------------------------------------------------------
// Errors, layer record
// ---------------------------------------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StreamError {
    Params,
    /// The weight does not fit the encoding (no `Delta` holds the noise, or an exact product could overflow).
    Weight,
    MessageRange,
    /// A secret row met this layer's `A` before, or secrets of two rows are related by a shift or automorphism.
    SecretReuse,
    Shape,
    /// A Merkle-authenticated record or mask commitment failed verification against the pinned root.
    MerkleMismatch,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StreamReject {
    Shape,
    /// The `A_1, A_2` digest differs from the registered layer.
    MaskPublic,
    /// The direct relation `b* = B_in W + H' ksk_b` failed.
    Direct,
}

/// Public per-layer record: no weights, no hint.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StreamLayerParams {
    pub params: StreamParams,
    pub seed: Digest,
    pub layer: u64,
    pub k: usize,
    pub n_cols: usize,
    /// `Delta = 2^delta_bits` of the activation encoding.
    pub delta_bits: u32,
    pub msg_abs_max: i64,
    pub col_l1_max: u64,
    pub col_l2sq_max: u64,
    pub max_rows: usize,
    pub w_digest: Digest,
    /// Digest of `A_1, A_2` of every block; fixed by `(seed, W, params)`.
    pub mask_digest: Digest,
    /// Ceiling of the derived total noise bound (`< Delta / 2`): `Delta / 2 - noise_bound` is the slack a
    /// modulus switch of `b*` may spend.
    pub noise_bound: u64,
}

/// Bernstein bound on `|sum_k w_k e_k| >= tau` (`log2`) for independent zero-mean `e_k`, `|e_k| <= emax`,
/// `Var(e_k) = var`, `sum w_k^2 = l2sq`, `|w_k| <= wmax`.
fn bernstein_log2(var: f64, l2sq: f64, bound: f64, tau: f64) -> f64 {
    let v = var * l2sq;
    1.0 - tau * tau / (2.0 * (v + bound * tau / 3.0)) / std::f64::consts::LN_2
}

fn tau_for(var: f64, l2sq: f64, bound: f64, budget_log2: f64) -> f64 {
    let (mut lo, mut hi) = (0.0f64, 1.0f64);
    while bernstein_log2(var, l2sq, bound, hi) > budget_log2 {
        hi *= 2.0;
        assert!(hi < 1e30);
    }
    for _ in 0..200 {
        let mid = 0.5 * (lo + hi);
        if bernstein_log2(var, l2sq, bound, mid) > budget_log2 { lo = mid } else { hi = mid }
    }
    hi
}

impl StreamParams {
    /// Centered binomial parameter `eta` (`CBD(eta)`, variance `eta / 2`) for this parameter set:
    /// - `Everyday80` (`n <= 2048`): [`STREAM_CBD_ETA`] = `512` (`Hfhss.ConcreteSecurity.Shipped.streamEv80_58b_eta512.quantum.atLeast84`),
    /// - `Standard128` (`n >= 4096`): [`STREAM_CBD_ETA_STD128`] = `256` (`Hfhss.ConcreteSecurity.Shipped.streamStd128_58b.quantum.atLeast212`).
    #[inline]
    pub const fn cbd_eta(&self) -> u32 {
        if self.n >= 4096 { STREAM_CBD_ETA_STD128 } else { STREAM_CBD_ETA }
    }

    /// Ciphertext modulus: [`Q_STREAM`] for the executable profiles, `P_AUX` for the `Std128L127` sizing row.
    pub const fn modulus(&self) -> u64 {
        if self.q_bits == STREAM_Q_BITS { Q_STREAM } else { P_AUX }
    }

    /// [`core_svp_estimate`] of this parameter set's RLWE instance: secret `CBD(STREAM_SECRET_CBD_ETA)`, error
    /// `CBD(cbd_eta())`, modulus [`Self::modulus`].
    pub fn core_svp(&self, coeff: f64) -> CoreSvpEstimate {
        core_svp_estimate(self.n, self.modulus(), STREAM_SECRET_CBD_ETA as f64 / 2.0, self.cbd_eta() as f64 / 2.0, coeff)
    }

    /// `(delta_bits, msg_abs_max, noise_bound)` of a layer whose worst column has `max |w| = wmax` and
    /// `sum w^2 = col_l2sq_max`, for `entries` outputs per call: the smallest `Delta = 2^delta_bits` whose half
    /// holds the scan noise `E W`, the packing noise and the rounding, each within a `2^-66` budget per call,
    /// and the plaintext window `|x W| <= msg_abs_max` that leaves. `None` if no `Delta` leaves a window.
    pub fn window(&self, wmax: u64, col_l2sq_max: u64, entries: usize) -> Option<(u32, i64, u64)> {
        let log_e = (entries as f64).log2();
        let eta = self.cbd_eta() as f64;
        let tau_scan = tau_for(eta / 2.0, col_l2sq_max as f64, eta * wmax as f64, -66.0 - log_e);
        let total = tau_scan + self.packing_noise_bound(entries) + 2.0;
        let delta_bits = (4..=STREAM_PROTH_MAX_DELTA_BITS).find(|&d| total < (1u64 << d) as f64 / 2.0)?;
        let delta = (1u64 << delta_bits) as f64;
        let msg = (((Q_STREAM / 2) as f64 - delta / 2.0 - total) / delta).floor() as i64 - 1;
        (msg >= 1).then(|| (delta_bits, msg, total.ceil() as u64))
    }

    /// The fewest K-chunks (each its own layer id, query and response) that carry `x W` in one residue per
    /// output for every `i8` activation row with `|x| <= act_abs_max` and every weight with `|w| <= weight_abs_max`:
    /// with `kc = ceil(k / c)` inputs per chunk, the worst column (`|w| = weight_abs_max` throughout) must pass the
    /// exact-product bound of the mask and its derived window must hold `kc * act_abs_max * weight_abs_max`.
    /// `None` if `act_abs_max` exceeds the `i8` encoding or no chunking fits.
    pub fn k_chunks(&self, k: usize, n_cols: usize, act_abs_max: u32, weight_abs_max: u32, max_rows: usize) -> Option<usize> {
        if act_abs_max > i8::MAX as u32 || weight_abs_max > i8::MAX as u32 || k == 0 {
            return None;
        }
        let entries = max_rows.checked_mul(n_cols)?;
        let (a, w) = (act_abs_max as u64, weight_abs_max as u64);
        (1..=k).find(|&c| {
            let kc = k.div_ceil(c) as u64;
            exact_bound_ok(self.n, (kc as usize).div_ceil(self.n), w)
                && self.window(w, kc * w * w, entries).is_some_and(|(_, msg, _)| (kc * a * w) as i64 <= msg)
        })
    }

    /// Bound on the packing noise `sum_steps sum_l D_l e_l` of one coefficient (`n` key switches, `ell` digit
    /// polynomials of `n` terms each, `|D| <= 2^(z_bits - 1)` uniform-like, `|e| <= eta`).
    pub fn packing_noise_bound(&self, entries: usize) -> f64 {
        let terms = (self.n * self.ell * self.n) as f64;
        let z = (1u64 << self.z_bits) as f64;
        let eta = self.cbd_eta() as f64;
        let var = (eta / 2.0) * z * z / 12.0;
        let budget = STREAM_FAIL_LOG2_MAX - 2.0 - (entries.max(1) as f64).log2();
        tau_for(var, terms, eta * z / 2.0, budget)
    }
}

impl StreamLayerParams {
    /// Derive the record from `W`: the smallest `Delta` whose half holds the packing noise, the scan noise
    /// `E W` and the sandwich rounding noise, each within a `2^-66` budget per call of `max_rows` rows.
    pub fn derive(params: &StreamParams, seed: &Digest, layer: u64, w: &IntWeight, max_rows: usize, mask_digest: Digest) -> Result<Self, StreamError> {
        params.validate()?;
        if max_rows == 0 || w.w.iter().any(|&v| v == i8::MIN) {
            return Err(StreamError::Weight);
        }
        let blocks = w.k.div_ceil(params.n);
        // mask polynomial: `blocks * n` accumulated products of a limb with a weight.
        if !exact_bound_ok(params.n, blocks, w.wmax as u64) {
            return Err(StreamError::Weight);
        }
        let entries = max_rows.checked_mul(w.n).ok_or(StreamError::Weight)?;
        let (delta_bits, msg_abs_max, noise_bound) = params.window(w.wmax as u64, w.col_l2sq_max, entries).ok_or(StreamError::Weight)?;
        let lp = Self {
            params: *params, seed: *seed, layer, k: w.k, n_cols: w.n, delta_bits, msg_abs_max,
            col_l1_max: w.col_l1_max, col_l2sq_max: w.col_l2sq_max, max_rows,
            w_digest: weight_digest_i8(&w.w, w.k, w.n), mask_digest,
            noise_bound,
        };
        lp.check_ranges()?;
        Ok(lp)
    }

    pub fn delta(&self) -> u64 {
        1 << self.delta_bits
    }

    /// Range check for a record that did not come from [`Self::derive`] (wire or file): executable
    /// parameters, non-empty shape within the `2^24` caps, and the kernel's exact Proth-aligned
    /// `4 <= delta_bits <= 28` ceiling. The centered plaintext plus all noise must remain below `q / 2`,
    /// so rounding cannot wrap a hostile layer record into a different integer message.
    pub fn check_ranges(&self) -> Result<(), StreamError> {
        self.params.validate()?;
        if !(self.params.n.is_power_of_two() && (4..=STREAM_RING_N_MAX).contains(&self.params.n))
            || self.k == 0
            || self.n_cols == 0
            || self.max_rows == 0
            || self.k > 1 << 24
            || self.n_cols > 1 << 24
            || !(4..=STREAM_PROTH_MAX_DELTA_BITS).contains(&self.delta_bits)
            || self.msg_abs_max < 1
            || self.noise_bound > (1u64 << self.delta_bits) / 2
        {
            return Err(StreamError::Params);
        }
        let scaled = (self.msg_abs_max as u128) * (self.delta() as u128) + self.noise_bound as u128;
        if scaled >= (Q_STREAM / 2) as u128 {
            return Err(StreamError::Params);
        }
        Ok(())
    }

    /// Whether `Delta = 2^delta_bits` satisfies exact Proth alignment `Q_STREAM % Delta == 1` (`r_Q == 1`),
    /// eliminating wrap-around flips in split-key local rounding (`Okada-Takagi`).
    pub fn delta_is_proth_aligned(&self) -> bool {
        self.delta_bits <= STREAM_PROTH_MAX_DELTA_BITS && Q_STREAM % self.delta() == 1
    }

    pub fn x_abs_max(&self) -> i64 {
        if self.col_l1_max == 0 { i8::MAX as i64 } else { (self.msg_abs_max / self.col_l1_max as i64).min(i8::MAX as i64) }
    }

    pub fn digest(&self) -> Digest {
        let mut h = Ts::new(ds::FREIVALDS);
        h.absorb(STREAM_TAG_LAYER).absorb(&self.seed).absorb_u64(self.layer);
        self.params.absorb(&mut h);
        h.absorb_u64(self.k as u64).absorb_u64(self.n_cols as u64).absorb_u32(self.delta_bits).absorb_u64(self.msg_abs_max as u64);
        h.absorb_u64(self.col_l1_max).absorb_u64(self.col_l2sq_max).absorb_u64(self.max_rows as u64);
        h.absorb(&self.w_digest).absorb(&self.mask_digest).absorb_u64(self.noise_bound);
        h.digest()
    }

    /// Per row of `x`: the sup-norm bound or the Cauchy-Schwarz bound keeps `|x . W_n|` inside the window.
    pub fn check_window(&self, x: &[i8]) -> Result<(), StreamError> {
        let window = self.msg_abs_max as u128;
        for row in x.chunks_exact(self.k) {
            let sup = row.iter().map(|&v| v.unsigned_abs() as u128).max().unwrap_or(0);
            let l2sq: u128 = row.iter().map(|&v| (v as i64 * v as i64) as u128).sum();
            if sup * self.col_l1_max as u128 > window && l2sq * self.col_l2sq_max as u128 > window * window {
                return Err(StreamError::MessageRange);
            }
        }
        Ok(())
    }

    /// Per row of `x` (`i16`): the sup-norm bound or the Cauchy-Schwarz bound keeps `|x . W_n|` inside the window.
    pub fn check_window_i16(&self, x: &[i16]) -> Result<(), StreamError> {
        if self.k == 0 || x.len() % self.k != 0 {
            return Err(StreamError::Shape);
        }
        let window = self.msg_abs_max as u128;
        for row in x.chunks_exact(self.k) {
            let sup = row.iter().map(|&v| v.unsigned_abs() as u128).max().unwrap_or(0);
            let l2sq: u128 = row.iter().map(|&v| (v as i64 * v as i64) as u128).sum();
            if sup * self.col_l1_max as u128 > window && l2sq * self.col_l2sq_max as u128 > window * window {
                return Err(StreamError::MessageRange);
            }
        }
        Ok(())
    }

    pub fn query_context(&self, rows: usize) -> Digest {
        let mut h = Ts::new(ds::FREIVALDS);
        h.absorb(STREAM_TAG_QUERY).absorb(&self.digest()).absorb_u64(rows as u64);
        h.digest()
    }

    pub fn blocks(&self) -> usize {
        self.params.blocks(self.n_cols)
    }
}

// ---------------------------------------------------------------------------------------------------------
// Block engine: f', chain inputs, Horner
// ---------------------------------------------------------------------------------------------------------

/// The `n` mask polynomials `f'_i = n^{-1} sum_b a_b * w~_{b, jb n + i}` of block `jb`.
#[cfg(test)]
pub(crate) fn mask_polys(aux: &Aux, p: &StreamParams, a_specs: &[Spec], w: &IntWeight, jb: usize) -> Vec<Vec<u64>> {
    let n = p.n;
    let n_inv = powq(n as u64, Q_STREAM - 2);
    par_map(n, |i| {
        let col = jb * n + i;
        let mut acc = Acc::new(n);
        for (b, sp) in a_specs.iter().enumerate() {
            let mut wp = weight_poly(w, n, b, col);
            aux.fwd(&mut wp);
            acc.mul_add(sp, &wp);
        }
        let mut f = acc.finish(aux);
        for v in &mut f {
            *v = mulq(*v, n_inv);
        }
        f
    })
}

/// `5^{-k} mod 2n` for `k < n / 2`.
pub(crate) fn inv5_powers(n: usize, count: usize) -> Vec<usize> {
    let two_n = 2 * n;
    // 5^{-1} mod 2n = 5^(n/2 - 1) because 5 has order n / 2 in Z_{2n}^*.
    let (mut inv5, mut e, mut base) = (1usize, n / 2 - 1, 5usize);
    while e > 0 {
        if e & 1 == 1 {
            inv5 = inv5 * base % two_n;
        }
        base = base * base % two_n;
        e >>= 1;
    }
    let mut out = Vec::with_capacity(count);
    let mut h = 1usize;
    for _ in 0..count {
        out.push(h);
        h = h * inv5 % two_n;
    }
    out
}

/// `W^+_k = sum_i X^{i 5^{-k}} f'_i` and `W^-_k = sum_i X^{i 5^{-k}} tau_{-1}(f'_i)` for `k < n / 2`, both
/// exact mod `q`, from one length-`2n` DFT over the column index per NTT slot.
#[cfg(test)]
pub(crate) fn chain_inputs(aux: &Aux, p: &StreamParams, f: &[Vec<u64>]) -> (Vec<Vec<u64>>, Vec<Vec<u64>>) {
    let (n, m) = (p.n, p.chain_len());
    let hk = inv5_powers(n, m);
    let two_n = 2 * n;
    let mut plus: Vec<Vec<u64>> = vec![vec![0u64; n]; m];
    let mut minus: Vec<Vec<u64>> = vec![vec![0u64; n]; m];
    for limb in 0..2 {
        // Transposed spectral limbs: `s[r * n + i] = f'_i^{limb}(psi^(2r + 1))`.
        let mut s = vec![0u64; n * n];
        let cols = par_map(n, |i| {
            let mut v: Vec<u64> = f[i]
                .iter()
                .map(|&c| {
                    let (l, h) = split_limbs(center_q(c));
                    to_aux(if limb == 0 { l } else { h })
                })
                .collect();
            aux.fwd(&mut v);
            v
        });
        for (i, col) in cols.iter().enumerate() {
            for (r, &v) in col.iter().enumerate() {
                s[r * n + i] = v;
            }
        }
        drop(cols);
        let mut hat_plus = vec![vec![0u64; n]; m];
        let mut hat_minus = vec![vec![0u64; n]; m];
        let mut v = vec![0u64; two_n];
        for r in 0..n {
            v[..n].copy_from_slice(&s[r * n..(r + 1) * n]);
            v[n..].fill(0);
            aux.dft2n(&mut v);
            let u = 2 * r + 1;
            for k in 0..m {
                let e = u * hk[k] % two_n;
                hat_plus[k][r] = v[e];
                hat_minus[k][n - 1 - r] = v[(two_n - e) % two_n];
            }
        }
        drop(s);
        let mul = if limb == 0 { 1u64 } else { (1u64 << LIMB_BITS) % Q_STREAM };
        for k in 0..m {
            for (hat, out) in [(&mut hat_plus[k], &mut plus[k]), (&mut hat_minus[k], &mut minus[k])] {
                aux.inv(hat);
                for (o, &x) in out.iter_mut().zip(hat.iter()) {
                    *o = addq(*o, mulq(res_q(from_aux(x)), mul));
                }
            }
        }
    }
    (plus, minus)
}

/// The layer's `A`-block spectra over the auxiliary prime: what [`mask_polys`] and the Vulkan kernels read.
#[cfg(test)]
#[allow(dead_code)]
pub(crate) struct Ctx<'a> {
    pub(crate) aux: Arc<Aux>,
    pub(crate) p: StreamParams,
    pub(crate) a_specs: Vec<Spec>,
    pub(crate) w: &'a IntWeight,
}

#[cfg(test)]
impl<'a> Ctx<'a> {
    pub(crate) fn new(p: &StreamParams, seed: &Digest, layer: u64, w: &'a IntWeight) -> Self {
        let aux = Aux::for_degree(p.n);
        let a_specs = (0..w.k.div_ceil(p.n)).map(|b| spec_of(&aux, &expand_a_block(seed, p, layer, b))).collect();
        Self { aux, p: *p, a_specs, w }
    }
}

/// A small signed value as a residue mod `q`.
#[inline(always)]
fn res_small(v: i64) -> u64 {
    (v as u64).wrapping_add(Q_STREAM & (v >> 63) as u64)
}

/// Advise Linux THP (`MADV_HUGEPAGE`) on multi-megabyte buffers so parallel first-touch and streaming avoid
/// 4 KiB `mmap_lock` page-fault storms and L2 TLB thrashing on systems with `transparent_hugepage = [madvise]`.
#[inline]
pub(crate) fn advise_hugepages(ptr: *mut u8, bytes: usize) {
    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))]
    {
        if bytes >= (2 << 20) {
            extern "C" {
                fn madvise(addr: *mut core::ffi::c_void, len: usize, advice: core::ffi::c_int) -> core::ffi::c_int;
            }
            const MADV_HUGEPAGE: core::ffi::c_int = 14;
            let addr = ptr as usize;
            let aligned = (addr + 4095) & !4095usize;
            if aligned < addr + bytes {
                unsafe {
                    let _ = madvise(aligned as *mut core::ffi::c_void, (addr + bytes) - aligned, MADV_HUGEPAGE);
                }
            }
        }
    }
    #[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64"))))]
    {
        let _ = (ptr, bytes);
    }
}

/// Native negacyclic NTT over `Z_{Q_STREAM}[X] / (X^n + 1)` (`2^28 | (Q_STREAM - 1)` gives primitive
/// `2n`-th roots of unity for every power-of-two `4 <= n <= STREAM_RING_N_MAX`), in natural slot order:
/// `hat[r] = p(psi_q^(2r + 1))`. Cooley-Tukey forward and Gentleman-Sande inverse with the `psi` twist merged
/// into the twiddles (no twist pass) and runtime-dispatched AVX-512F/AVX2/ASIMD 62-bit Shoup butterflies; one bit-reversal
/// permutation per transform.
pub(crate) struct NttQ {
    n: usize,
    /// `psi^i` for `i < 2n` as 62-bit Shoup pairs `(w, ws62)`.
    psi_pow: Vec<(u64, u64)>,
    n_inv: (u64, u64),
    /// Shared SIMD-prepacked 62-bit Shoup twiddle tables.
    simd: Arc<ntt_q_simd::NttQTables>,
    /// The transpositions `(i, brv(i))`, `i < brv(i)`, of the bit-reversal permutation.
    swaps: Vec<(u32, u32)>,
}

impl NttQ {
    fn new(n: usize) -> Self {
        assert!(n.is_power_of_two() && (4..=STREAM_RING_N_MAX).contains(&n), "ring degree {n} outside 4..={STREAM_RING_N_MAX}");
        let two_n = 2 * n;
        let exp = (Q_STREAM - 1) / two_n as u64;
        let psi = (2u64..)
            .map(|g| powq(g, exp))
            .find(|&p| powq(p, n as u64) == Q_STREAM - 1)
            .expect("primitive 2n-th root in Z_{Q_STREAM}");
        let mut raw = vec![1u64; two_n];
        for i in 1..two_n {
            raw[i] = mulq(raw[i - 1], psi);
        }
        let bits = n.trailing_zeros();
        let brv = |i: usize| i.reverse_bits() >> (usize::BITS - bits);
        let simd = ntt_q_simd::NttQTables::for_degree(n);
        Self {
            n,
            psi_pow: raw.iter().map(|&w| ntt_q_simd::shoup62_q(w)).collect(),
            n_inv: simd.n_inv,
            simd,
            swaps: (0..n).filter_map(|i| (i < brv(i)).then(|| (i as u32, brv(i) as u32))).collect(),
        }
    }

    pub(crate) fn for_degree(n: usize) -> Arc<Self> {
        static TABLES: OnceLock<Mutex<Vec<Arc<NttQ>>>> = OnceLock::new();
        let mut tables = TABLES.get_or_init(|| Mutex::new(Vec::new())).lock().expect("ntt_q table lock");
        if let Some(t) = tables.iter().find(|t| t.n == n) {
            return t.clone();
        }
        let t = Arc::new(Self::new(n));
        tables.push(t.clone());
        t
    }

    fn bit_reverse(&self, a: &mut [u64]) {
        for &(i, j) in &self.swaps {
            a.swap(i as usize, j as usize);
        }
    }

    /// Forward negacyclic NTT: `out[r] = sum_i a[i] * psi_q^((2r + 1) * i)` (canonical residues in and out).
    /// Harvey butterflies keep every value in `[0, 4q)` (`4q < 2^60`), fusing the final reduction into `t == 1`.
    pub(crate) fn fwd(&self, a: &mut [u64]) {
        ntt_q_simd::forward_bitrev(a, &self.simd);
        self.bit_reverse(a);
    }

    /// `n` times the inverse transform, Gentleman-Sande with values in `[0, 2q)`; the output is left in `[0, 2q)`.
    fn inv_unscaled_lazy(&self, a: &mut [u64]) {
        self.bit_reverse(a);
        ntt_q_simd::inverse_bitrev_unscaled_lazy(a, &self.simd);
    }

    /// Inverse negacyclic NTT: `out[j] = n^{-1} * sum_r a[r] * psi_q^(-(2r + 1) * j)`, fusing `n^{-1}` scaling
    /// into the last Gentleman-Sande stage (`m == 2`).
    pub(crate) fn inv(&self, a: &mut [u64]) {
        self.bit_reverse(a);
        ntt_q_simd::inverse_bitrev_scaled(a, &self.simd);
    }

    /// Parallel Gentleman-Sande inverse NTT on an ALREADY bit-reversed `a` (`team` a power of two `<= n / 2`).
    /// Stages with `h >= team` run strictly inside each worker's contiguous L1-resident slice with zero barriers.
    unsafe fn inv_from_bitrev_parallel(&self, a_ptr: *mut u64, wid: usize, team: usize, bar: &SpinBarrier) {
        let n = self.n;
        let simd = &self.simd;
        let (mut m, mut t) = (n, 1usize);
        while (m >> 1) >= team && m > 2 {
            let h = m >> 1;
            let i_per = h / team;
            let i0 = wid * i_per;
            let i1 = i0 + i_per;
            if t == 1 {
                let slice = std::slice::from_raw_parts_mut(a_ptr.add(2 * i0), 2 * i_per);
                ntt_q_simd::gs_stage_t1_slice(slice, simd, i0);
            } else if t == 2 {
                let slice = std::slice::from_raw_parts_mut(a_ptr.add(4 * i0), 4 * i_per);
                ntt_q_simd::gs_stage_t2_slice(slice, simd, i0);
            } else {
                for i in i0..i1 {
                    let (w, ws) = simd.inv_tw[h + i];
                    let lo = std::slice::from_raw_parts_mut(a_ptr.add(2 * t * i), t);
                    let hi = std::slice::from_raw_parts_mut(a_ptr.add(2 * t * i + t), t);
                    ntt_q_simd::gs_block(lo, hi, w, ws);
                }
            }
            m = h;
            t <<= 1;
        }
        let half_n = n >> 1;
        let bf_per = half_n / team;
        let bf0 = wid * bf_per;
        let bf1 = bf0 + bf_per;
        while m > 2 {
            bar.wait();
            let h = m >> 1;
            let t_mask = t - 1;
            let t_shift = t.trailing_zeros();
            let mut bf = bf0;
            while bf < bf1 {
                let i = bf >> t_shift;
                let j0 = bf & t_mask;
                let run = (t - j0).min(bf1 - bf);
                let (w, ws) = simd.inv_tw[h + i];
                let lo = std::slice::from_raw_parts_mut(a_ptr.add(2 * t * i + j0), run);
                let hi = std::slice::from_raw_parts_mut(a_ptr.add(2 * t * i + t + j0), run);
                ntt_q_simd::gs_block(lo, hi, w, ws);
                bf += run;
            }
            m = h;
            t <<= 1;
        }
        bar.wait();
        let lo = std::slice::from_raw_parts_mut(a_ptr.add(bf0), bf_per);
        let hi = std::slice::from_raw_parts_mut(a_ptr.add(t + bf0), bf_per);
        ntt_q_simd::gs_last_scaled_block(lo, hi, simd.n_inv, simd.w1_n_inv);
    }

    /// Transpose of [`Self::fwd`]: `out[i] = sum_s a[s] * psi_q^((2s + 1) * i)`, which is `n * inv(reverse(a))`
    /// because `psi^((2 (n - 1 - s) + 1) i) = psi^(-(2s + 1) i)`.
    pub(crate) fn fwd_transpose(&self, a: &mut [u64]) {
        a.reverse();
        self.inv_unscaled_lazy(a);
        for x in a.iter_mut() {
            *x = red_q(*x);
        }
    }
}

// ---------------------------------------------------------------------------------------------------------
// Block engine over Z_q: mask spectra, chain inputs, the public chains, rows and probes
// ---------------------------------------------------------------------------------------------------------
//
// Everything stays in the slot domain of [`NttQ`] (`slot r = value at psi^(2r + 1)`), where `tau_g` is the
// slot permutation `r -> (g (2r + 1) - 1) / 2` and a product is pointwise. The only sequential work is the
// public Horner chain `c1 <- sum_l a_l * D_l(tau_5(c1)) + W_k`, which needs the coefficient domain once per
// step to cut digits: `ell` forward transforms and one inverse. Its digit spectra `D^_{k,l}` are kept, and
// the session part of the packing is then the unrolled sum
//
// `c0^[r] = sum_k sum_l D^_{k,l}[s] b^_l[s]`, `2s + 1 = (2r + 1) 5^k`
//
// (the `-` chain reads `b^_l[n - 1 - s]`, the slots of `tau_{-1}(b_l)`), independent per output slot and per
// row, with one inverse transform per row at the end. The probe adjoint is the same sum read the other way.

/// Bytes of block state the engine keeps resident across a batch of blocks.
const ENGINE_RESIDENT_BYTES: usize = 2 << 30;

/// Output columns per task of [`Engine::mask_spectra`].
const MASK_GROUP: usize = 16;

/// Slot-domain chain state of one output block.
pub(crate) struct BlockChains {
    /// Final `c1` of the `+` and `-` chain: the public `A_1`, `A_2` of the block (coefficients).
    a: [Vec<u64>; 2],
    /// Digit spectra of both chains, `d[ch][(k * n + s) * ell + l]` (empty when not kept).
    d: [Vec<u64>; 2],
}

/// Everything about a layer the block engine reads: SoA 62-bit Shoup spectra of `NTT(a_b)` of every `A` block
/// and of `NTT(a_l)` of the key's public parts, slot-reversed for the `-` chain.
pub(crate) struct Engine<'a> {
    ntt: Arc<NttQ>,
    p: StreamParams,
    a_hat: Vec<ntt_q_simd::ShoupPoly>,
    ksk_a_hat: [Vec<ntt_q_simd::ShoupPoly>; 2],
    w: &'a IntWeight,
}

impl<'a> Engine<'a> {
    pub(crate) fn new(p: &StreamParams, seed: &Digest, layer: u64, w: &'a IntWeight) -> Self {
        let ntt = NttQ::for_degree(p.n);
        let a_hat = par_map(w.k.div_ceil(p.n), |b| {
            let mut a = expand_a_block(seed, p, layer, b);
            ntt.fwd(&mut a);
            ntt_q_simd::ShoupPoly::from_canonical(&a)
        });
        let plus: Vec<ntt_q_simd::ShoupPoly> = expand_ksk_a(seed, p)
            .into_iter()
            .map(|mut a| {
                ntt.fwd(&mut a);
                ntt_q_simd::ShoupPoly::from_canonical(&a)
            })
            .collect();
        let minus = plus.iter().map(ntt_q_simd::ShoupPoly::reversed).collect();
        Self { ntt, p: *p, a_hat, ksk_a_hat: [plus, minus], w }
    }

    /// Engine for pipelined external producers (e.g. Vulkan GPU) that already produce `chain_inputs_hat`,
    /// skipping redundant CPU expansion of `a_hat`.
    pub(crate) fn new_for_chains(p: &StreamParams, seed: &Digest, w: &'a IntWeight) -> Self {
        let ntt = NttQ::for_degree(p.n);
        let plus: Vec<ntt_q_simd::ShoupPoly> = expand_ksk_a(seed, p)
            .into_iter()
            .map(|mut a| {
                ntt.fwd(&mut a);
                ntt_q_simd::ShoupPoly::from_canonical(&a)
            })
            .collect();
        let minus = plus.iter().map(ntt_q_simd::ShoupPoly::reversed).collect();
        Self { ntt, p: *p, a_hat: Vec::new(), ksk_a_hat: [plus, minus], w }
    }

    /// Slot spectra of the block's mask polynomials, `f'_i^ = n^{-1} sum_b a_b^ . NTT(w~_{b, jb n + i})`, one
    /// vector per column `i` (zero past the last column). Columns go in groups of [`MASK_GROUP`] so that each
    /// weight row is read as one contiguous run.
    pub(crate) fn mask_spectra(&self, jb: usize) -> Vec<Vec<u64>> {
        let (n, w) = (self.p.n, self.w);
        let (ni, nis) = self.ntt.simd.n_inv;
        let groups = par_map(n.div_ceil(MASK_GROUP), |g| {
            let c0 = jb * n + g * MASK_GROUP;
            let cols = MASK_GROUP.min(w.n.saturating_sub(c0)).min(n - g * MASK_GROUP);
            let mut acc = vec![vec![0u64; n]; MASK_GROUP.min(n - g * MASK_GROUP)];
            if cols == 0 {
                return acc;
            }
            let mut wp = vec![vec![0u64; n]; cols];
            for (b, a) in self.a_hat.iter().enumerate() {
                let rows_b = n.min(w.k.saturating_sub(b * n));
                if rows_b < n {
                    let z_start = usize::from(rows_b > 0);
                    let z_end = n - rows_b + z_start;
                    for v in &mut wp {
                        v[z_start..z_end.min(n)].fill(0);
                    }
                }
                if rows_b > 0 {
                    let at0 = (b * n) * w.n + c0;
                    for (v, &x) in wp.iter_mut().zip(&w.w[at0..at0 + cols]) {
                        v[0] = res_small(x as i64);
                    }
                    for c in 1..rows_b {
                        let at = (b * n + c) * w.n + c0;
                        let dst = n - c;
                        for (v, &x) in wp.iter_mut().zip(&w.w[at..at + cols]) {
                            v[dst] = res_small(-(x as i64));
                        }
                    }
                }
                for (o, v) in acc.iter_mut().zip(&mut wp) {
                    self.ntt.fwd(v);
                    ntt_q_simd::pointwise_mul_shoup_acc_lazy(o, v, &a.w, &a.ws62);
                }
            }
            for o in acc.iter_mut().take(cols) {
                ntt_q_simd::mul_scalar_shoup_q_inplace(o, ni, nis);
            }
            acc
        });
        groups.into_iter().flatten().collect()
    }

    /// Slot spectra of the chain inputs, `[plus, minus][k * n + r]`, from the mask spectra:
    /// `W^+_k(psi^u) = sum_i f'_i(psi^u) psi^(u i 5^-k)` with `u = 2r + 1` odd, so for each slot `r` all `2n`
    /// needed powers are the negacyclic transform of `(f'_i^[r])_i`; `W^-_k(psi^-u)` reads the conjugate power.
    pub(crate) fn chain_inputs_hat(&self, f: &[Vec<u64>]) -> [Vec<u64>; 2] {
        let (n, m) = (self.p.n, self.p.chain_len());
        let mask2n = 2 * n - 1;
        let tile = 32.min(n);
        // SAFETY: every element of `v`, `plus`, and `minus` is written in full before any read.
        let mut v = Vec::<u64>::with_capacity(n * n);
        unsafe { v.set_len(n * n); }
        crate::par::par_chunks_mut(&mut v, tile * n, |rc, rows| {
            for (i, fi) in f.iter().enumerate() {
                for (rr, &x) in fi[rc * tile..(rc + 1) * tile].iter().enumerate() {
                    rows[rr * n + i] = x;
                }
            }
            for row in rows.chunks_exact_mut(n) {
                self.ntt.fwd(row);
            }
        });
        let hk = inv5_powers(n, m);
        let mut plus = Vec::<u64>::with_capacity(m * n);
        let mut minus = Vec::<u64>::with_capacity(m * n);
        unsafe {
            plus.set_len(m * n);
            minus.set_len(m * n);
        }
        crate::par::par_chunks_mut(&mut plus, n, |k, out| {
            let h = hk[k];
            for (r, o) in out.iter_mut().enumerate() {
                let idx = (((2 * r + 1).wrapping_mul(h)) & mask2n) >> 1;
                *o = v[r * n + idx];
            }
        });
        crate::par::par_chunks_mut(&mut minus, n, |k, out| {
            let h = hk[k];
            for r in 0..n {
                let idx = (((2 * r + 1).wrapping_mul(h)) & mask2n) >> 1;
                out[n - 1 - r] = v[r * n + (n - 1 - idx)];
            }
        });
        [plus, minus]
    }

    /// One public Horner chain, `k = m - 1 .. 0`: `c1 <- INTT(sum_l a_l^ . NTT(D_l(tau_5(c1))) + W_k^)`. Returns
    /// the final `c1` and, if `keep`, every step's digit spectra `[(k * n + s) * ell + l]`.
    fn chain_with_team(&self, ch: usize, w_hat: &[u64], keep: bool, team: usize) -> (Vec<u64>, Vec<u64>) {
        let p = &self.p;
        let (n, m, ell) = (p.n, p.chain_len(), p.ell);
        let a = &self.ksk_a_hat[ch];
        let (half, mask) = (1i64 << (p.z_bits - 1), (1i64 << p.z_bits) - 1);
        let z_bits = p.z_bits;
        let mut tau5_src = vec![0u32; n];
        for i in 0..n {
            let e = (5 * i) & (2 * n - 1);
            tau5_src[e & (n - 1)] = (i as u32) | (((e >= n) as u32) << 31);
        }
        // SAFETY: `d` is written completely on every step `k = m - 1 .. 0` before return.
        let mut d = if keep {
            let mut buf = Vec::<u64>::with_capacity(m * n * ell);
            advise_hugepages(buf.as_mut_ptr() as *mut u8, m * n * ell * 8);
            unsafe { buf.set_len(m * n * ell); }
            buf
        } else {
            Vec::new()
        };
        let mut c1 = vec![0u64; n];
        let mut dig = vec![0u64; ell * n];

        if team <= 1 || !team.is_power_of_two() || ell % team != 0 || n % team != 0 || team * team > n {
            c1.copy_from_slice(&w_hat[(m - 1) * n..m * n]);
            self.ntt.inv(&mut c1);
            if keep {
                d[(m - 1) * n * ell..m * n * ell].fill(0);
            }
            for k in (0..m - 1).rev() {
                for j in 0..n {
                    let entry = tau5_src[j];
                    let raw = c1[(entry & 0x7FFF_FFFF) as usize];
                    let v0 = if entry >> 31 == 0 { raw } else { negq(raw) };
                    let mut v = center_q(v0);
                    for l in 0..ell - 1 {
                        let digit = ((v.wrapping_add(half)) & mask).wrapping_sub(half);
                        dig[l * n + j] = res_small(digit);
                        v = v.wrapping_sub(digit) >> z_bits;
                    }
                    dig[(ell - 1) * n + j] = res_small(v);
                }
                c1.copy_from_slice(&w_hat[k * n..(k + 1) * n]);
                for (l, dl) in dig.chunks_exact_mut(n).enumerate() {
                    self.ntt.fwd(dl);
                    ntt_q_simd::pointwise_mul_shoup_acc_lazy(&mut c1, dl, &a[l].w, &a[l].ws62);
                }
                self.ntt.inv(&mut c1);
                if keep {
                    let step = &mut d[k * n * ell..(k + 1) * n * ell];
                    if ell == 8 {
                        // 8x8 tiled transpose avoids 8-way power-of-two L1D set conflicts on `dig[l * n + s]`.
                        for s0 in (0..n).step_by(8) {
                            let mut blk = [[0u64; 8]; 8];
                            for l in 0..8 {
                                let src = &dig[l * n + s0..l * n + s0 + 8];
                                for i in 0..8 {
                                    blk[i][l] = src[i];
                                }
                            }
                            for i in 0..8 {
                                step[(s0 + i) * 8..(s0 + i + 1) * 8].copy_from_slice(&blk[i]);
                            }
                        }
                    } else {
                        for (l, dl) in dig.chunks_exact(n).enumerate() {
                            for (s, &x) in dl.iter().enumerate() {
                                step[s * ell + l] = x;
                            }
                        }
                    }
                }
            }
            return (c1, d);
        }

        #[derive(Copy, Clone)]
        struct SyncPtr(*mut u64);
        impl SyncPtr {
            #[inline(always)]
            fn ptr(self) -> *mut u64 { self.0 }
        }
        unsafe impl Send for SyncPtr {}
        unsafe impl Sync for SyncPtr {}

        let c1_ptr = SyncPtr(c1.as_mut_ptr());
        let dig_ptr = SyncPtr(dig.as_mut_ptr());
        let d_ptr = SyncPtr(d.as_mut_ptr());
        let bar = SpinBarrier::new(team);
        let l_per = ell / team;
        let i_per = n / team;
        let ntt = &*self.ntt;
        let tau5_ref = &tau5_src;

        std::thread::scope(|scope| {
            let worker = |wid: usize| {
                let c1p = c1_ptr.ptr();
                let digp = dig_ptr.ptr();
                let dp = d_ptr.ptr();
                let i_lo = wid * i_per;
                let i_hi = i_lo + i_per;
                let l_lo = wid * l_per;
                let l_hi = l_lo + l_per;

                // Initial step `k = m - 1`: `c1 == 0`, so all digit NTTs are zero.
                if wid == 0 {
                    unsafe {
                        std::ptr::copy_nonoverlapping(w_hat.as_ptr().add((m - 1) * n), c1p, n);
                        ntt.inv(std::slice::from_raw_parts_mut(c1p, n));
                    }
                }
                if keep {
                    unsafe {
                        std::ptr::write_bytes(dp.add(((m - 1) * n + i_lo) * ell), 0, i_per * ell);
                    }
                }
                bar.wait();

                for k in (0..m - 1).rev() {
                    // Phase 1: parallel digit-cut across `i_lo..i_hi` (unrolled when `ell == 8`).
                    if ell == 8 {
                        for j in i_lo..i_hi {
                            let entry = tau5_ref[j];
                            let raw = unsafe { *c1p.add((entry & 0x7FFF_FFFF) as usize) };
                            let v0 = if entry >> 31 == 0 { raw } else { negq(raw) };
                            let mut v = center_q(v0);
                            for l in 0..7 {
                                let digit = ((v.wrapping_add(half)) & mask).wrapping_sub(half);
                                unsafe { *digp.add(l * n + j) = res_small(digit); }
                                v = v.wrapping_sub(digit) >> z_bits;
                            }
                            unsafe { *digp.add(7 * n + j) = res_small(v); }
                        }
                    } else {
                        for j in i_lo..i_hi {
                            let entry = tau5_ref[j];
                            let raw = unsafe { *c1p.add((entry & 0x7FFF_FFFF) as usize) };
                            let v0 = if entry >> 31 == 0 { raw } else { negq(raw) };
                            let mut v = center_q(v0);
                            for l in 0..ell - 1 {
                                let digit = ((v.wrapping_add(half)) & mask).wrapping_sub(half);
                                unsafe { *digp.add(l * n + j) = res_small(digit); }
                                v = v.wrapping_sub(digit) >> z_bits;
                            }
                            unsafe { *digp.add((ell - 1) * n + j) = res_small(v); }
                        }
                    }
                    bar.wait();

                    // Phase 2: parallel forward NTTs.
                    for l in l_lo..l_hi {
                        let dl = unsafe { std::slice::from_raw_parts_mut(digp.add(l * n), n) };
                        ntt.fwd(dl);
                    }
                    bar.wait();

                    // Phase 3: parallel fused single-pass contiguous `c1` accum + 8x8 tiled `d` scatter.
                    let wk = &w_hat[k * n..(k + 1) * n];
                    if keep && ell == 8 && (i_per & 7) == 0 {
                        let d_base = k * n * 8;
                        for s0 in (i_lo..i_hi).step_by(8) {
                            let mut acc = [0u64; 8];
                            acc.copy_from_slice(&wk[s0..s0 + 8]);
                            let mut blk = [[0u64; 8]; 8];
                            for l in 0..8 {
                                let dl = unsafe { std::slice::from_raw_parts(digp.add(l * n + s0), 8) };
                                ntt_q_simd::pointwise_mul_shoup_acc_lazy(
                                    &mut acc,
                                    dl,
                                    &a[l].w[s0..s0 + 8],
                                    &a[l].ws62[s0..s0 + 8],
                                );
                                for i in 0..8 {
                                    blk[i][l] = dl[i];
                                }
                            }
                            unsafe {
                                for i in 0..8 {
                                    *c1p.add(s0 + i) = red_q(acc[i]);
                                    std::ptr::copy_nonoverlapping(blk[i].as_ptr(), dp.add(d_base + (s0 + i) * 8), 8);
                                }
                            }
                        }
                    } else {
                        let c1_part = unsafe { std::slice::from_raw_parts_mut(c1p.add(i_lo), i_per) };
                        c1_part.copy_from_slice(&wk[i_lo..i_hi]);
                        for l in 0..ell {
                            let dl = unsafe { std::slice::from_raw_parts(digp.add(l * n + i_lo), i_per) };
                            ntt_q_simd::pointwise_mul_shoup_acc_lazy(
                                c1_part,
                                dl,
                                &a[l].w[i_lo..i_hi],
                                &a[l].ws62[i_lo..i_hi],
                            );
                        }
                        for o in c1_part.iter_mut() {
                            *o = red_q(*o);
                        }
                        if keep {
                            let d_base = k * n * ell;
                            for s in i_lo..i_hi {
                                let dst = unsafe { dp.add(d_base + s * ell) };
                                for l in 0..ell {
                                    unsafe { *dst.add(l) = *digp.add(l * n + s); }
                                }
                            }
                        }
                    }
                    bar.wait();

                    // Phase 4: L1-local bit-reverse on worker 0, then 100%-parallel Gentleman-Sande inverse NTT.
                    if wid == 0 {
                        let c1_slice = unsafe { std::slice::from_raw_parts_mut(c1p, n) };
                        ntt.bit_reverse(c1_slice);
                    }
                    bar.wait();
                    unsafe { ntt.inv_from_bitrev_parallel(c1p, wid, team, &bar); }
                    bar.wait();
                }
            };
            for wid in 1..team {
                scope.spawn(move || worker(wid));
            }
            worker(0);
        });
        (c1, d)
    }

    /// Advance one public Horner chain `ch in {0, 1}` over steps `k in (k_lo..k_hi).rev()`, fusing
    /// [`Self::adjoint_hat`]'s vectorized 29-bit limb slot-major accumulation directly into each Horner step
    /// with **zero** `bc.d` allocation (reusing the `ell * n` digit buffer `dig` every step and applying the
    /// zero-mul Proth-58 fold into `c_hat_slot_major` every `32` active steps).
    ///
    /// When `rho_p` is empty, performs zero adjoint work and leaves `acc_*` / `c_hat_slot_major` untouched.
    #[allow(clippy::too_many_arguments)]
    fn chain_adjoint_streaming(
        &self,
        ch: usize,
        w_chunk: &[u64],
        k_lo: usize,
        k_hi: usize,
        hk: &[usize],
        tau5_src: &[u32],
        rho_p: &[Vec<u64>],
        c1: &mut [u64],
        dig: &mut [u64],
        acc_lo: &mut [u64],
        acc_mid: &mut [u64],
        acc_hi: &mut [u64],
        c_hat_slot_major: &mut [u64],
        steps_since_fold: &mut usize,
        team: usize,
    ) {
        let p = &self.p;
        let (n, m, ell) = (p.n, p.chain_len(), p.ell);
        let a = &self.ksk_a_hat[ch];
        let (half, mask_z) = (1i64 << (p.z_bits - 1), (1i64 << p.z_bits) - 1);
        let z_bits = p.z_bits;
        let mask2n = 2 * n - 1;
        let probes = rho_p.len();
        debug_assert_eq!(w_chunk.len(), (k_hi - k_lo) * n);
        debug_assert_eq!(c1.len(), n);
        debug_assert_eq!(dig.len(), ell * n);
        if probes > 0 {
            let need = probes * n * ell;
            debug_assert_eq!(acc_lo.len(), need);
            debug_assert_eq!(acc_mid.len(), need);
            debug_assert_eq!(acc_hi.len(), need);
            debug_assert_eq!(c_hat_slot_major.len(), need);
        }

        if team <= 1 || !team.is_power_of_two() || ell % team != 0 || n % team != 0 || team * team > n {
            let mut dv_scratch = if ell == 8 && (n & 7) == 0 { Vec::new() } else { vec![0u64; ell] };
            for k in (k_lo..k_hi).rev() {
                let wk = &w_chunk[(k - k_lo) * n..(k - k_lo + 1) * n];
                if k == m - 1 {
                    c1.copy_from_slice(wk);
                    self.ntt.inv(c1);
                    continue;
                }
                for j in 0..n {
                    let entry = tau5_src[j];
                    let raw = c1[(entry & 0x7FFF_FFFF) as usize];
                    let v0 = if entry >> 31 == 0 { raw } else { negq(raw) };
                    let mut v = center_q(v0);
                    for l in 0..ell - 1 {
                        let digit = ((v.wrapping_add(half)) & mask_z).wrapping_sub(half);
                        dig[l * n + j] = res_small(digit);
                        v = v.wrapping_sub(digit) >> z_bits;
                    }
                    dig[(ell - 1) * n + j] = res_small(v);
                }

                if ell == 8 && (n & 7) == 0 {
                    for dl in dig.chunks_exact_mut(n) {
                        self.ntt.fwd(dl);
                    }
                    let a_w: [&[u64]; 8] = std::array::from_fn(|l| a[l].w.as_slice());
                    let a_ws: [&[u64]; 8] = std::array::from_fn(|l| a[l].ws62.as_slice());
                    // SAFETY: `0..n` is 8-aligned, `dig` has `8 * n` elements, `c1` has `n` elements,
                    // and `acc_*` have `probes * n * 8` elements whenever `probes > 0`.
                    unsafe {
                        ntt_q_simd::chain_phase3_ell8_fused_raw(
                            wk,
                            dig.as_ptr(),
                            a_w,
                            a_ws,
                            c1.as_mut_ptr(),
                            n,
                            0,
                            n,
                            ch,
                            hk[k],
                            rho_p,
                            acc_lo.as_mut_ptr(),
                            acc_mid.as_mut_ptr(),
                            acc_hi.as_mut_ptr(),
                        );
                    }
                    self.ntt.inv(c1);
                } else {
                    c1.copy_from_slice(wk);
                    for (l, dl) in dig.chunks_exact_mut(n).enumerate() {
                        self.ntt.fwd(dl);
                        ntt_q_simd::pointwise_mul_shoup_acc_lazy(c1, dl, &a[l].w, &a[l].ws62);
                    }
                    self.ntt.inv(c1);
                    if probes > 0 {
                        let h = hk[k];
                        for s in 0..n {
                            let r = (((2 * s + 1).wrapping_mul(h)) & mask2n) >> 1;
                            let so = if ch == 0 { s } else { n - 1 - s };
                            for l in 0..ell {
                                dv_scratch[l] = dig[l * n + s];
                            }
                            for (p_idx, rp) in rho_p.iter().enumerate() {
                                let off = (p_idx * n + so) * ell;
                                ntt_q_simd::adjoint_mac_slice_limb29(
                                    &mut acc_lo[off..off + ell],
                                    &mut acc_mid[off..off + ell],
                                    &mut acc_hi[off..off + ell],
                                    rp[r],
                                    &dv_scratch,
                                );
                            }
                        }
                    }
                }

                if probes > 0 {
                    *steps_since_fold += 1;
                    if *steps_since_fold == 32 {
                        ntt_q_simd::fold_limb29_acc_add_q_zero(c_hat_slot_major, acc_lo, acc_mid, acc_hi);
                        *steps_since_fold = 0;
                    }
                }
            }
            return;
        }

        #[derive(Copy, Clone)]
        struct SyncPtrU64(*mut u64);
        impl SyncPtrU64 {
            #[inline(always)]
            fn ptr(self) -> *mut u64 { self.0 }
        }
        unsafe impl Send for SyncPtrU64 {}
        unsafe impl Sync for SyncPtrU64 {}

        let c1_ptr = SyncPtrU64(c1.as_mut_ptr());
        let dig_ptr = SyncPtrU64(dig.as_mut_ptr());
        let acc_lo_ptr = SyncPtrU64(acc_lo.as_mut_ptr());
        let acc_mid_ptr = SyncPtrU64(acc_mid.as_mut_ptr());
        let acc_hi_ptr = SyncPtrU64(acc_hi.as_mut_ptr());
        let chat_ptr = SyncPtrU64(c_hat_slot_major.as_mut_ptr());
        let bar = SpinBarrier::new(team);
        let l_per = ell / team;
        let i_per = n / team;
        let ntt = &*self.ntt;
        let init_fold = *steps_since_fold;

        std::thread::scope(|scope| {
            let worker = |wid: usize| {
                let c1p = c1_ptr.ptr();
                let digp = dig_ptr.ptr();
                let acc_lop = acc_lo_ptr.ptr();
                let acc_midp = acc_mid_ptr.ptr();
                let acc_hip = acc_hi_ptr.ptr();
                let chatp = chat_ptr.ptr();
                let i_lo = wid * i_per;
                let i_hi = i_lo + i_per;
                let (so_lo, so_hi) = if ch == 0 { (i_lo, i_hi) } else { (n - i_hi, n - i_lo) };
                let l_lo = wid * l_per;
                let l_hi = l_lo + l_per;
                let mut local_fold = init_fold;
                let mut dv_scratch = if ell == 8 && (i_per & 7) == 0 { Vec::new() } else { vec![0u64; ell] };

                for k in (k_lo..k_hi).rev() {
                    let wk = &w_chunk[(k - k_lo) * n..(k - k_lo + 1) * n];
                    if k == m - 1 {
                        if wid == 0 {
                            unsafe {
                                std::ptr::copy_nonoverlapping(wk.as_ptr(), c1p, n);
                                ntt.inv(std::slice::from_raw_parts_mut(c1p, n));
                            }
                        }
                        bar.wait();
                        continue;
                    }

                    // Phase 1: parallel digit-cut across `i_lo..i_hi`.
                    if ell == 8 {
                        for j in i_lo..i_hi {
                            let entry = tau5_src[j];
                            let raw = unsafe { *c1p.add((entry & 0x7FFF_FFFF) as usize) };
                            let v0 = if entry >> 31 == 0 { raw } else { negq(raw) };
                            let mut v = center_q(v0);
                            for l in 0..7 {
                                let digit = ((v.wrapping_add(half)) & mask_z).wrapping_sub(half);
                                unsafe { *digp.add(l * n + j) = res_small(digit); }
                                v = v.wrapping_sub(digit) >> z_bits;
                            }
                            unsafe { *digp.add(7 * n + j) = res_small(v); }
                        }
                    } else {
                        for j in i_lo..i_hi {
                            let entry = tau5_src[j];
                            let raw = unsafe { *c1p.add((entry & 0x7FFF_FFFF) as usize) };
                            let v0 = if entry >> 31 == 0 { raw } else { negq(raw) };
                            let mut v = center_q(v0);
                            for l in 0..ell - 1 {
                                let digit = ((v.wrapping_add(half)) & mask_z).wrapping_sub(half);
                                unsafe { *digp.add(l * n + j) = res_small(digit); }
                                v = v.wrapping_sub(digit) >> z_bits;
                            }
                            unsafe { *digp.add((ell - 1) * n + j) = res_small(v); }
                        }
                    }
                    bar.wait();

                    // Phase 2: parallel forward NTTs.
                    for l in l_lo..l_hi {
                        let dl = unsafe { std::slice::from_raw_parts_mut(digp.add(l * n), n) };
                        ntt.fwd(dl);
                    }
                    bar.wait();

                    // Phase 3: fused vectorized `c1` accum + zero-alloc streaming slot-major 29-bit limb adjoint.
                    let h = hk[k];
                    if ell == 8 && (i_per & 7) == 0 {
                        let a_w: [&[u64]; 8] = std::array::from_fn(|l| a[l].w.as_slice());
                        let a_ws: [&[u64]; 8] = std::array::from_fn(|l| a[l].ws62.as_slice());
                        // SAFETY: each worker owns disjoint `i_lo..i_hi` on `c1p` and disjoint
                        // `so_lo..so_hi` on `acc_{lo,mid,hi}p`.
                        unsafe {
                            ntt_q_simd::chain_phase3_ell8_fused_raw(
                                wk,
                                digp,
                                a_w,
                                a_ws,
                                c1p,
                                n,
                                i_lo,
                                i_hi,
                                ch,
                                h,
                                rho_p,
                                acc_lop,
                                acc_midp,
                                acc_hip,
                            );
                        }
                    } else {
                        let c1_part = unsafe { std::slice::from_raw_parts_mut(c1p.add(i_lo), i_per) };
                        c1_part.copy_from_slice(&wk[i_lo..i_hi]);
                        for l in 0..ell {
                            let dl = unsafe { std::slice::from_raw_parts(digp.add(l * n + i_lo), i_per) };
                            ntt_q_simd::pointwise_mul_shoup_acc_lazy(
                                c1_part,
                                dl,
                                &a[l].w[i_lo..i_hi],
                                &a[l].ws62[i_lo..i_hi],
                            );
                        }
                        for o in c1_part.iter_mut() {
                            *o = red_q(*o);
                        }
                        if probes > 0 {
                            for s in i_lo..i_hi {
                                let r = (((2 * s + 1).wrapping_mul(h)) & mask2n) >> 1;
                                let so = if ch == 0 { s } else { n - 1 - s };
                                for l in 0..ell {
                                    dv_scratch[l] = unsafe { *digp.add(l * n + s) };
                                }
                                for (p_idx, rp) in rho_p.iter().enumerate() {
                                    let off = (p_idx * n + so) * ell;
                                    let lo_sl = unsafe { std::slice::from_raw_parts_mut(acc_lop.add(off), ell) };
                                    let mid_sl = unsafe { std::slice::from_raw_parts_mut(acc_midp.add(off), ell) };
                                    let hi_sl = unsafe { std::slice::from_raw_parts_mut(acc_hip.add(off), ell) };
                                    ntt_q_simd::adjoint_mac_slice_limb29(lo_sl, mid_sl, hi_sl, rp[r], &dv_scratch);
                                }
                            }
                        }
                    }
                    if probes > 0 {
                        local_fold += 1;
                        if local_fold == 32 {
                            for p_idx in 0..probes {
                                let base = (p_idx * n + so_lo) * ell;
                                let count = (so_hi - so_lo) * ell;
                                let lo_sl = unsafe { std::slice::from_raw_parts_mut(acc_lop.add(base), count) };
                                let mid_sl = unsafe { std::slice::from_raw_parts_mut(acc_midp.add(base), count) };
                                let hi_sl = unsafe { std::slice::from_raw_parts_mut(acc_hip.add(base), count) };
                                let c_sl = unsafe { std::slice::from_raw_parts_mut(chatp.add(base), count) };
                                ntt_q_simd::fold_limb29_acc_add_q_zero(c_sl, lo_sl, mid_sl, hi_sl);
                            }
                            local_fold = 0;
                        }
                    }
                    bar.wait();

                    // Phase 4: L1-local bit-reverse on worker 0, then parallel Gentleman-Sande inverse NTT.
                    if wid == 0 {
                        let c1_slice = unsafe { std::slice::from_raw_parts_mut(c1p, n) };
                        ntt.bit_reverse(c1_slice);
                    }
                    bar.wait();
                    unsafe { ntt.inv_from_bitrev_parallel(c1p, wid, team, &bar); }
                    bar.wait();
                }
            };
            for wid in 1..team {
                scope.spawn(move || worker(wid));
            }
            worker(0);
        });

        if probes > 0 {
            let active_steps = k_hi.min(m - 1).saturating_sub(k_lo);
            *steps_since_fold = (*steps_since_fold + active_steps) % 32;
        }
    }

    /// Both chains of block `jb`, the two in parallel.
    fn block_chains(&self, jb: usize, keep: bool) -> BlockChains {
        for_units(std::slice::from_ref(self), &[(0, jb)], keep, |_, _, bc| bc).pop().expect("one block")
    }

    /// Runs `f(jb, chains)` for every block of this layer in order ([`for_layer_blocks`]).
    fn for_blocks(&self, keep: bool, mut f: impl FnMut(usize, BlockChains)) {
        for_layer_blocks(std::slice::from_ref(self), keep, |_, jb, bc| f(jb, bc));
    }

    /// Session keys in the slot domain: `out[t][s * ell + l] = NTT(b_l)[s]`.
    fn key_slots(&self, upload: &[KskUpload]) -> Vec<Vec<u64>> {
        let (n, ell) = (self.p.n, self.p.ell);
        par_map(upload.len(), |t| {
            let mut out = vec![0u64; n * ell];
            let mut v = vec![0u64; n];
            for (l, b) in upload[t].b.iter().enumerate() {
                v.copy_from_slice(b);
                self.ntt.fwd(&mut v);
                for (s, &x) in v.iter().enumerate() {
                    out[s * ell + l] = x;
                }
            }
            out
        })
    }

    /// `c0^+ + c0^-` of one block for every row, as coefficients: `rows x n`. The digit spectra are streamed in
    /// storage order (step `k`, slot `s`) and each product lands in output slot `r` with `2r + 1 = (2s + 1) 5^-k`;
    /// every task owns a run of steps and its own accumulators for a group of at most `4 MiB / (16 n)` rows.
    fn pack_rows(&self, bc: &BlockChains, keys: &[Vec<u64>]) -> Vec<Vec<u64>> {
        let group = ((1usize << 22) / (16 * self.p.n)).max(1);
        keys.chunks(group).flat_map(|ks| self.pack_row_group(bc, ks)).collect()
    }

    fn pack_row_group(&self, bc: &BlockChains, keys: &[Vec<u64>]) -> Vec<Vec<u64>> {
        let (n, m, ell, rows) = (self.p.n, self.p.chain_len(), self.p.ell, keys.len());
        let mask = 2 * n - 1;
        let hk = inv5_powers(n, m);
        // `2 ell` products below `2^116` per step and accumulator: at most `2^11` per run keeps a `u128` exact
        let run = (2048 / (2 * ell)).clamp(1, 32);
        let parts = par_map(m.div_ceil(run), |c| {
            let mut acc = vec![0u128; rows * n];
            for k in c * run..((c + 1) * run).min(m) {
                let h = hk[k];
                let (dp, dm) = (&bc.d[0][k * n * ell..(k + 1) * n * ell], &bc.d[1][k * n * ell..(k + 1) * n * ell]);
                if ell == 8 {
                    for s in 0..n {
                        let r = (((2 * s + 1).wrapping_mul(h)) & mask) >> 1;
                        let dps: &[u64; 8] = dp[s * 8..s * 8 + 8].try_into().unwrap();
                        let dms: &[u64; 8] = dm[s * 8..s * 8 + 8].try_into().unwrap();
                        let ns = n - 1 - s;
                        for (t, key) in keys.iter().enumerate() {
                            let kp: &[u64; 8] = key[s * 8..s * 8 + 8].try_into().unwrap();
                            let km: &[u64; 8] = key[ns * 8..ns * 8 + 8].try_into().unwrap();
                            let mut x = 0u128;
                            for l in 0..8 {
                                x = x
                                    .wrapping_add((dps[l] as u128).wrapping_mul(kp[l] as u128))
                                    .wrapping_add((dms[l] as u128).wrapping_mul(km[l] as u128));
                            }
                            let a = &mut acc[t * n + r];
                            *a = a.wrapping_add(x);
                        }
                    }
                } else {
                    for s in 0..n {
                        let r = (((2 * s + 1).wrapping_mul(h)) & mask) >> 1;
                        let (dps, dms) = (&dp[s * ell..(s + 1) * ell], &dm[s * ell..(s + 1) * ell]);
                        for (t, key) in keys.iter().enumerate() {
                            let (kp, km) = (&key[s * ell..(s + 1) * ell], &key[(n - 1 - s) * ell..(n - s) * ell]);
                            let mut x = 0u128;
                            for l in 0..ell {
                                x = x
                                    .wrapping_add((dps[l] as u128).wrapping_mul(kp[l] as u128))
                                    .wrapping_add((dms[l] as u128).wrapping_mul(km[l] as u128));
                            }
                            let a = &mut acc[t * n + r];
                            *a = a.wrapping_add(x);
                        }
                    }
                }
            }
            acc.into_iter().map(reduce_u128_q).collect::<Vec<u64>>()
        });
        par_map(rows, |t| {
            let mut v = vec![0u64; n];
            for part in &parts {
                for (o, &x) in v.iter_mut().zip(&part[t * n..(t + 1) * n]) {
                    *o = addq(*o, x);
                }
            }
            self.ntt.inv(&mut v);
            v
        })
    }

    /// Adds the slot-domain adjoint of this block's packing on each probe to `c_hat[t][l * n + s]`: with
    /// `rho'_t = n^{-1} reverse(NTT(rho_t))` (the transpose of the inverse transform),
    /// `c^_l[s] += sum_k rho'[r_k(s)] D^+_{k,l}[s] + sum_k rho'[r_k(n-1-s)] D^-_{k,l}[n-1-s]`, `2 r_k(s) + 1 = (2s+1) 5^-k`.
    /// The digit spectra are streamed in storage order, a run of steps per task.
    fn adjoint_hat(&self, bc: &BlockChains, rhos: &[Vec<u64>], c_hat: &mut [Vec<u64>]) {
        let (n, m, ell, probes) = (self.p.n, self.p.chain_len(), self.p.ell, rhos.len());
        let mask = 2 * n - 1;
        let hk = inv5_powers(n, m);
        let (ni, nis) = self.ntt.n_inv;
        let rho_p: Vec<Vec<u64>> = rhos
            .iter()
            .map(|rho| {
                let mut v = rho.clone();
                self.ntt.fwd(&mut v);
                v.reverse();
                ntt_q_simd::mul_scalar_shoup_q_inplace(&mut v, ni, nis);
                v
            })
            .collect();
        // two products below `2^116` per step and accumulator, at most `2^11` per run
        let run = 32;
        let parts = par_map(m.div_ceil(run), |c| {
            // Accumulate in slot-major `[t * n + so][l]` layout so all `ell` updates hit one cache line.
            let mut acc = vec![0u128; probes * n * ell];
            for k in c * run..((c + 1) * run).min(m) {
                let h = hk[k];
                for (ch, d) in bc.d.iter().enumerate() {
                    let dk = &d[k * n * ell..(k + 1) * n * ell];
                    if ell == 8 {
                        for s in 0..n {
                            let r = (((2 * s + 1).wrapping_mul(h)) & mask) >> 1;
                            let so = if ch == 0 { s } else { n - 1 - s };
                            let dv: &[u64; 8] = dk[s * 8..s * 8 + 8].try_into().unwrap();
                            for (t, rp) in rho_p.iter().enumerate() {
                                let x = rp[r] as u128;
                                let dst = &mut acc[(t * n + so) * 8..(t * n + so) * 8 + 8];
                                for l in 0..8 {
                                    dst[l] = dst[l].wrapping_add(x.wrapping_mul(dv[l] as u128));
                                }
                            }
                        }
                    } else {
                        for s in 0..n {
                            let r = (((2 * s + 1).wrapping_mul(h)) & mask) >> 1;
                            let so = if ch == 0 { s } else { n - 1 - s };
                            let dv = &dk[s * ell..(s + 1) * ell];
                            for (t, rp) in rho_p.iter().enumerate() {
                                let x = rp[r] as u128;
                                let dst = &mut acc[(t * n + so) * ell..(t * n + so) * ell + ell];
                                for l in 0..ell {
                                    dst[l] = dst[l].wrapping_add(x.wrapping_mul(dv[l] as u128));
                                }
                            }
                        }
                    }
                }
            }
            let mut out = vec![0u64; probes * ell * n];
            for t in 0..probes {
                for s in 0..n {
                    let src = &acc[(t * n + s) * ell..(t * n + s) * ell + ell];
                    for l in 0..ell {
                        out[(t * ell + l) * n + s] = reduce_u128_q(src[l]);
                    }
                }
            }
            out
        });
        for part in &parts {
            for (t, ct) in c_hat.iter_mut().enumerate() {
                for (o, &x) in ct.iter_mut().zip(&part[t * ell * n..(t + 1) * ell * n]) {
                    *o = addq(*o, x);
                }
            }
        }
    }

    /// `c[t][l] = (H'_W^T rho_t)_l` over the blocks of a layer with `n_cols` outputs; `rho_of(jb)` gives every
    /// probe's block `jb` coefficients (`0` past `n_cols`).
    fn packing_adjoint(&self, n_cols: usize, probes: usize, rho_of: impl Fn(usize) -> Vec<Vec<u64>>) -> Vec<Vec<Vec<u64>>> {
        let (n, ell) = (self.p.n, self.p.ell);
        let mut c_hat = vec![vec![0u64; ell * n]; probes];
        debug_assert_eq!(self.p.blocks(n_cols), self.p.blocks(self.w.n));
        self.for_blocks(true, |jb, bc| self.adjoint_hat(&bc, &rho_of(jb), &mut c_hat));
        c_hat
            .into_iter()
            .map(|ct| {
                ct.chunks_exact(n)
                    .map(|cl| {
                        let mut v = cl.to_vec();
                        self.ntt.fwd_transpose(&mut v);
                        v
                    })
                    .collect()
            })
            .collect()
    }
}

/// Runs `f(layer, jb, chains)` for every block of every layer (all layers share `StreamParams`), in order, and
/// collects the results. Blocks are taken in batches whose `2 * batch` public chains run side by side on the
/// pool, `batch` bounded by the thread count and by [`ENGINE_RESIDENT_BYTES`] of kept chain state, so many small
/// layers fill the machine as well as one wide one.
fn for_layer_blocks<T>(engines: &[Engine], keep: bool, f: impl FnMut(usize, usize, BlockChains) -> T) -> Vec<T> {
    let units: Vec<(usize, usize)> =
        engines.iter().enumerate().flat_map(|(li, e)| (0..e.p.blocks(e.w.n)).map(move |jb| (li, jb))).collect();
    for_units(engines, &units, keep, f)
}

#[repr(align(64))]
struct SpinBarrier {
    parties: usize,
    arrived: AtomicUsize,
    gen: AtomicUsize,
}

impl SpinBarrier {
    fn new(parties: usize) -> Self {
        Self { parties, arrived: AtomicUsize::new(0), gen: AtomicUsize::new(0) }
    }

    #[inline(always)]
    fn wait(&self) {
        let g = self.gen.load(Ordering::Relaxed);
        if self.arrived.fetch_add(1, Ordering::AcqRel) + 1 == self.parties {
            self.arrived.store(0, Ordering::Relaxed);
            self.gen.store(g.wrapping_add(1), Ordering::Release);
        } else {
            let mut spins = 0u32;
            while self.gen.load(Ordering::Acquire) == g {
                if spins < 2048 {
                    std::hint::spin_loop();
                    spins += 1;
                } else {
                    std::thread::yield_now();
                }
            }
        }
    }
}

/// Largest power-of-two team size `<= available_per_chain` that divides `ell` and `n` with `team^2 <= n`.
fn chain_team_size(n: usize, ell: usize, num_chains: usize) -> usize {
    if n < 512 {
        return 1;
    }
    let threads = crate::par::num_threads().max(1);
    // Avoid spinning SMT siblings against each other: only use a multi-thread team when few chains
    // are running in parallel (e.g. 1-2 blocks); wide batches already saturate all cores at team=1.
    let budget = (threads / 2).max(1);
    if num_chains >= budget {
        return 1;
    }
    let per_chain = (budget / num_chains.max(1)).clamp(1, ell);
    let mut team = 1usize;
    while (team << 1) <= per_chain
        && ell % (team << 1) == 0
        && n % (team << 1) == 0
        && (team << 1) * (team << 1) <= n
    {
        team <<= 1;
    }
    team
}

/// [`for_layer_blocks`] over an explicit list of `(layer, block)` units using CPU block production.
fn for_units<T>(engines: &[Engine], units: &[(usize, usize)], keep: bool, mut f: impl FnMut(usize, usize, BlockChains) -> T) -> Vec<T> {
    let Some(first) = engines.first() else { return Vec::new() };
    let p = first.p;
    debug_assert!(engines.iter().all(|e| e.p == p));
    let n = p.n;
    let per_block = if keep { (p.ell + 2) * n * n * 8 } else { 2 * n * n * 8 };
    let batch = (ENGINE_RESIDENT_BYTES / per_block).clamp(1, crate::par::num_threads().div_ceil(2).max(1));
    let mut out = Vec::with_capacity(units.len());
    for us in units.chunks(batch) {
        let inputs: Vec<[Vec<u64>; 2]> = us.iter().map(|&(li, jb)| engines[li].chain_inputs_hat(&engines[li].mask_spectra(jb))).collect();
        let team = chain_team_size(n, p.ell, 2 * us.len());
        let mut chains = par_map(2 * us.len(), |u| engines[us[u / 2].0].chain_with_team(u % 2, &inputs[u / 2][u % 2], keep, team)).into_iter();
        drop(inputs);
        for &(li, jb) in us {
            let (a1, d1) = chains.next().expect("plus chain");
            let (a2, d2) = chains.next().expect("minus chain");
            out.push(f(li, jb, BlockChains { a: [a1, a2], d: [d1, d2] }));
        }
    }
    out
}

/// Double-buffered producer-consumer pipeline for external block-input producers (e.g. Vulkan GPU):
/// runs `produce(batch k + 1)` on the caller thread (so `!Send` Vulkan handles stay thread-affine)
/// concurrently with CPU Horner chains and `consume` on `batch k` in a scoped worker thread.
pub(crate) fn for_units_pipelined<T, E, P, C>(
    engines: &[Engine],
    units: &[(usize, usize)],
    keep: bool,
    max_batch: usize,
    mut produce: P,
    consume: C,
) -> Result<Vec<(usize, usize, T)>, E>
where
    T: Send,
    P: FnMut(&[(usize, usize)]) -> Result<Vec<[Vec<u64>; 2]>, E>,
    C: Fn(usize, usize, BlockChains) -> T + Sync,
{
    let Some(first) = engines.first() else { return Ok(Vec::new()) };
    let p = first.p;
    debug_assert!(engines.iter().all(|e| e.p == p));
    let n = p.n;
    let per_block = if keep { (p.ell + 2) * n * n * 8 } else { 2 * n * n * 8 };
    let batch = (ENGINE_RESIDENT_BYTES / per_block)
        .clamp(1, crate::par::num_threads().div_ceil(2).max(1))
        .min(max_batch.max(1));
    let chunks: Vec<&[(usize, usize)]> = units.chunks(batch).collect();
    if chunks.is_empty() {
        return Ok(Vec::new());
    }
    let mut cur_inputs = produce(chunks[0])?;
    let mut out = Vec::with_capacity(units.len());
    for idx in 0..chunks.len() {
        let us = chunks[idx];
        let next_chunk = chunks.get(idx + 1).copied();
        let consume_ref = &consume;
        let (batch_out, next_inputs) = std::thread::scope(|s| {
            let cpu_handle = s.spawn(move || {
                let team = chain_team_size(n, p.ell, 2 * us.len());
                let chains_vec = par_map(2 * us.len(), |u| {
                    engines[us[u / 2].0].chain_with_team(u % 2, &cur_inputs[u / 2][u % 2], keep, team)
                });
                drop(cur_inputs);
                let mut chains = chains_vec.into_iter();
                let mut res = Vec::with_capacity(us.len());
                for &(li, jb) in us {
                    let (a1, d1) = chains.next().expect("plus chain");
                    let (a2, d2) = chains.next().expect("minus chain");
                    res.push((li, jb, consume_ref(li, jb, BlockChains { a: [a1, a2], d: [d1, d2] })));
                }
                res
            });
            let next_inputs = next_chunk.map(|nc| produce(nc));
            (cpu_handle.join().expect("cpu pipeline worker panicked"), next_inputs)
        });
        out.extend(batch_out);
        if let Some(res) = next_inputs {
            cur_inputs = res?;
        } else {
            break;
        }
    }
    Ok(out)
}

fn mask_public_digest(p: &StreamParams, seed: &Digest, layer: u64, w_digest: &Digest, a1: &[Vec<u64>], a2: &[Vec<u64>]) -> Digest {
    let mut h = Ts::new(ds::FREIVALDS);
    h.absorb(STREAM_TAG_MASK).absorb(seed).absorb_u64(layer).absorb(w_digest);
    p.absorb(&mut h);
    for (x, y) in a1.iter().zip(a2) {
        for &v in x.iter().chain(y) {
            h.absorb_u64(v);
        }
    }
    h.digest()
}

/// The public `A_1, A_2` of every block of a layer.
#[derive(Clone, PartialEq, Eq)]
pub struct StreamMaskPublic {
    pub a1: Vec<Vec<u64>>,
    pub a2: Vec<Vec<u64>>,
}

impl StreamMaskPublic {
    pub fn digest(&self, p: &StreamParams, seed: &Digest, layer: u64, w_digest: &Digest) -> Digest {
        mask_public_digest(p, seed, layer, w_digest, &self.a1, &self.a2)
    }

    /// The digest a packed layer record commits to in `plp.base.mask_digest`.
    pub fn packed_digest(&self, plp: &PackedStreamLayerParams) -> Digest {
        packed_mask_public_digest(
            &plp.base.params,
            &plp.base.seed,
            plp.base.layer,
            plp.packed_rows,
            plp.block_cols,
            &plp.base.w_digest,
            &self.a1,
            &self.a2,
        )
    }

    /// Exactly `blocks` ring elements on each side, each of exactly `n` canonical residues (`< Q_STREAM`).
    /// The mask digests hash the residues as one flat stream, so the block boundaries and the residue range
    /// are fixed only by this check.
    pub fn is_canonical(&self, n: usize, blocks: usize) -> bool {
        self.a1.len() == blocks
            && self.a2.len() == blocks
            && self.a1.iter().chain(&self.a2).all(|a| a.len() == n && a.iter().all(|&v| v < Q_STREAM))
    }

    /// Every residue of `A_1` and `A_2` is zero: decryption under such a mask returns `round(b* / Delta)`.
    pub fn is_zero(&self) -> bool {
        self.a1.iter().chain(&self.a2).all(|a| a.iter().all(|&v| v == 0))
    }
}

// ---------------------------------------------------------------------------------------------------------
// Client
// ---------------------------------------------------------------------------------------------------------

/// The uploaded Galois key of one row: `ell` ring elements `b_l = -a_l s + e_l + z^l tau_5(s)`.
#[derive(Clone, PartialEq, Eq)]
pub struct KskUpload {
    pub b: Vec<Vec<u64>>,
}

impl KskUpload {
    /// Flatten this row's `ell` key-switch polynomials gadget-major (`ell * n` residues `< Q_STREAM`),
    /// matching [`extract_h_prime_block_ntt`] and [`Self::to_bytes`].
    pub fn flatten_gadget_major(&self) -> Vec<u64> {
        let total: usize = self.b.iter().map(Vec::len).sum();
        let mut flat = Vec::with_capacity(total);
        for poly in &self.b {
            flat.extend_from_slice(poly);
        }
        flat
    }

    pub fn wire_bytes(&self, p: &StreamParams) -> usize {
        p.upload_bytes_per_row()
    }

    /// Canonical little-endian 58-bit packed encoding (`ell * n` residues mod `Q_STREAM`).
    pub fn to_bytes(&self, p: &StreamParams) -> Vec<u8> {
        let mut flat = Vec::with_capacity(p.ell * p.n);
        for poly in &self.b {
            flat.extend_from_slice(poly);
        }
        pack_bits(&flat, STREAM_Q_BITS)
    }

    /// Inverse of [`Self::to_bytes`]: enforces exact byte length, zero padding bits, and residues `< Q_STREAM`.
    pub fn from_bytes(bytes: &[u8], p: &StreamParams) -> Option<Self> {
        p.validate().ok()?;
        let count = p.ell.checked_mul(p.n)?;
        let flat = unpack_bits(bytes, STREAM_Q_BITS, count)?;
        if flat.iter().any(|&v| v >= Q_STREAM) {
            return None;
        }
        let b = flat.chunks_exact(p.n).map(|c| c.to_vec()).collect();
        Some(Self { b })
    }
}

/// One centered binomial `CBD(eta)` noise sample drawn from `st`.
pub fn cbd_with_eta(st: &mut FieldStream, eta: u32) -> i64 {
    let mut acc = 0i64;
    let mut rem = eta;
    while rem >= 64 {
        let a = st.next_u64();
        let b = st.next_u64();
        acc += a.count_ones() as i64 - b.count_ones() as i64;
        rem -= 64;
    }
    if rem > 0 {
        let m = (1u64 << rem) - 1;
        let x = st.next_u64();
        if rem <= 32 {
            acc += (x & m).count_ones() as i64 - ((x >> rem) & m).count_ones() as i64;
        } else {
            let y = st.next_u64();
            acc += (x & m).count_ones() as i64 - (y & m).count_ones() as i64;
        }
    }
    acc
}

/// One centered binomial `CBD(STREAM_CBD_ETA)` noise sample drawn from `st` (`Everyday80` default).
pub fn cbd(st: &mut FieldStream) -> i64 {
    cbd_with_eta(st, STREAM_CBD_ETA)
}

fn stream_for(seed: &Digest, label: &[u8], row: usize, extra: u64) -> FieldStream {
    let mut h = Ts::new(ds::NOISE);
    h.absorb(STREAM_TAG_CLIENT).absorb(seed).absorb(label).absorb_u64(row as u64).absorb_u64(extra);
    h.reader()
}

fn stream_for_packed_row(
    seed: &Digest,
    layer: u64,
    packed_rows: usize,
    block_cols: usize,
    row_slot: usize,
) -> FieldStream {
    let mut h = Ts::new(ds::NOISE);
    h.absorb(STREAM_TAG_CLIENT)
        .absorb(seed)
        .absorb(b"packed-query-noise-row")
        .absorb_u64(layer)
        .absorb_u64(packed_rows as u64)
        .absorb_u64(block_cols as u64)
        .absorb_u64(row_slot as u64);
    h.reader()
}

/// Reference `O(n^2 wt(a))` Galois + signed-monomial shift relation check, kept as fallback for
/// non-power-of-two `n` and for exhaustive parity testing against [`secrets_related`].
fn secrets_related_bruteforce(a: &[i8], b: &[i8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let n = a.len();
    if n == 0 {
        return true;
    }
    let two_n = 2 * n;
    let support: Vec<(usize, i8)> = a.iter().enumerate().filter(|(_, &v)| v != 0).map(|(i, &v)| (i, v)).collect();
    if support.is_empty() {
        return b.iter().all(|&v| v == 0);
    }
    if support.len() != b.iter().filter(|&&v| v != 0).count() {
        return false;
    }
    for g in (1..two_n).step_by(2) {
        for c in 0..two_n {
            let mut sign = 0i16;
            let ok = support.iter().all(|&(i, v)| {
                let e = (i * g + c) % two_n;
                let (idx, image) = if e < n { (e, v as i16) } else { (e - n, -(v as i16)) };
                let w = b[idx] as i16;
                if w.abs() != image.abs() || (sign != 0 && w != sign * image) {
                    return false;
                }
                sign = w / image;
                true
            });
            if ok {
                return true;
            }
        }
    }
    false
}

/// Standalone radix-2 negacyclic NTT over `Z_{Q_STREAM}[X] / (X^n + 1)` in natural odd-exponent
/// slot order (`hat[k] = f(psi^{2k + 1})`), used when `n > STREAM_RING_N_MAX` (`2^28 | Q_STREAM - 1`).
fn negacyclic_ntt_q_fallback_pow2(a: &mut [u64], inverse: bool) {
    let n = a.len();
    debug_assert!(n.is_power_of_two() && n >= 4 && n <= (1usize << 27));
    let two_n = 2 * n;
    let exp = (Q_STREAM - 1) / (two_n as u64);
    let psi = (2u64..)
        .map(|g| powq(g, exp))
        .find(|&p| powq(p, n as u64) == Q_STREAM - 1)
        .expect("primitive 2n-th root mod Q_STREAM");
    let mut psi_pow = vec![1u64; two_n];
    for i in 1..two_n {
        psi_pow[i] = mulq(psi_pow[i - 1], psi);
    }
    let cyc = |buf: &mut [u64], inv: bool| {
        let bits = n.trailing_zeros();
        for i in 0..n {
            let j = i.reverse_bits() >> (usize::BITS - bits);
            if i < j {
                buf.swap(i, j);
            }
        }
        let mut len = 2usize;
        while len <= n {
            let (stride, half) = (two_n / len, len / 2);
            for start in (0..n).step_by(len) {
                for j in 0..half {
                    let idx = j * stride;
                    let w = if inv { psi_pow[(two_n - idx) % two_n] } else { psi_pow[idx] };
                    let (u, v) = (buf[start + j], mulq(buf[start + j + half], w));
                    buf[start + j] = addq(u, v);
                    buf[start + j + half] = subq(u, v);
                }
            }
            len <<= 1;
        }
    };
    if !inverse {
        for (x, &t) in a.iter_mut().zip(&psi_pow[..n]) {
            *x = mulq(*x, t);
        }
        cyc(a, false);
    } else {
        cyc(a, true);
        let n_inv = powq(n as u64, Q_STREAM - 2);
        for (i, x) in a.iter_mut().enumerate() {
            *x = mulq(mulq(*x, n_inv), psi_pow[(two_n - i) % two_n]);
        }
    }
}

/// Linear-time KMP search for cyclic shift matches `r0 in 0..m` of `pat` inside `text_half ++ text_half[..m-1]`.
fn kmp_cyclic_matches_3(
    pat: &[(u64, u64, u64)],
    text_half: &[(u64, u64, u64)],
    cap: usize,
) -> Vec<usize> {
    let m = pat.len();
    debug_assert_eq!(m, text_half.len());
    if m == 0 || cap == 0 {
        return Vec::new();
    }
    let mut pi = vec![0usize; m];
    let mut j = 0usize;
    for i in 1..m {
        while j > 0 && pat[i] != pat[j] {
            j = pi[j - 1];
        }
        if pat[i] == pat[j] {
            j += 1;
        }
        pi[i] = j;
    }
    let mut matches = Vec::new();
    let mut q = 0usize;
    for idx in 0..(2 * m - 1) {
        let ch = text_half[if idx < m { idx } else { idx - m }];
        while q > 0 && ch != pat[q] {
            q = pi[q - 1];
        }
        if ch == pat[q] {
            q += 1;
        }
        if q == m {
            matches.push(idx + 1 - m);
            if matches.len() >= cap {
                break;
            }
            q = pi[q - 1];
        }
    }
    matches
}

#[inline]
fn verify_galois_shift_i8(a: &[i8], b: &[i8], g: usize, c: usize, sign: i16) -> bool {
    let n = a.len();
    let mask_2n = 2 * n - 1;
    for (i, &va) in a.iter().enumerate() {
        let e = i.wrapping_mul(g).wrapping_add(c) & mask_2n;
        let (idx, img) = if e < n {
            (e, (va as i16) * sign)
        } else {
            (e - n, -(va as i16) * sign)
        };
        if (b[idx] as i16) != img {
            return false;
        }
    }
    true
}

/// Whether `b = +- X^c tau_g(a)` for some odd `g` and shift `c`: such rows must not share a public `A`.
///
/// Runs in `O(n log n)` via negacyclic NTT mod [`Q_STREAM`], shift-and-sign-invariant autocorrelation +
/// 5th-order bispectrum tuples along `(Z_{2n})^* = {+- 5^r}`, linear-time KMP cyclic matching,
/// Cauchy-Schwarz negacyclic cross-correlation shift recovery, and exact `i8` polynomial verification.
pub fn secrets_related(a: &[i8], b: &[i8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let n = a.len();
    if n == 0 {
        return true;
    }
    let mut hist_a = [0usize; 129];
    let mut hist_b = [0usize; 129];
    let mut l2_sq: u64 = 0;
    for (&va, &vb) in a.iter().zip(b.iter()) {
        let ua = va.unsigned_abs() as usize;
        let ub = vb.unsigned_abs() as usize;
        hist_a[ua] += 1;
        hist_b[ub] += 1;
        l2_sq += (ua as u64) * (ua as u64);
    }
    if hist_a != hist_b {
        return false;
    }
    let nnz = n - hist_a[0];
    if nnz <= 1 {
        return true;
    }
    if !n.is_power_of_two() || n == 2 || n > (1usize << 20) {
        return secrets_related_bruteforce(a, b);
    }

    let to_res = |v: i8| -> u64 {
        if v >= 0 {
            v as u64
        } else {
            Q_STREAM - (v.unsigned_abs() as u64)
        }
    };
    let mut a_hat: Vec<u64> = a.iter().map(|&v| to_res(v)).collect();
    let mut b_hat: Vec<u64> = b.iter().map(|&v| to_res(v)).collect();
    let cached_ntt = (n <= STREAM_RING_N_MAX).then(|| NttQ::for_degree(n));
    if let Some(ref ntt) = cached_ntt {
        ntt.fwd(&mut a_hat);
        ntt.fwd(&mut b_hat);
    } else {
        negacyclic_ntt_q_fallback_pow2(&mut a_hat, false);
        negacyclic_ntt_q_fallback_pow2(&mut b_hat, false);
    }

    let two_n = 2 * n;
    let mask_2n = two_n - 1;
    let pi_g = |k: usize, g: usize| -> usize { ((2 * k + 1).wrapping_mul(g) & mask_2n) >> 1 };
    let pow5_q = |x: u64| -> u64 {
        let x2 = mulq(x, x);
        let x4 = mulq(x2, x2);
        mulq(x4, x)
    };

    let mut c_a = vec![0u64; n];
    let mut t_a = vec![0u64; n];
    let mut c_b = vec![0u64; n];
    let mut t_b = vec![0u64; n];
    for k in 0..n {
        let nk = n - 1 - k;
        let k5 = pi_g(k, 5);
        c_a[k] = mulq(a_hat[k], a_hat[nk]);
        t_a[k] = mulq(a_hat[k5], pow5_q(a_hat[nk]));
        c_b[k] = mulq(b_hat[k], b_hat[nk]);
        t_b[k] = mulq(b_hat[k5], pow5_q(b_hat[nk]));
    }

    let m = n / 2;
    let mut pow5_tab = Vec::with_capacity(m);
    let mut v_seq = Vec::with_capacity(m);
    let mut u_pos = Vec::with_capacity(m);
    let mut u_neg = Vec::with_capacity(m);
    let mut e = 1usize;
    for _ in 0..m {
        pow5_tab.push(e);
        let kr = e >> 1;
        let nkr = n - 1 - kr;
        v_seq.push((c_a[kr], t_a[kr], t_a[nkr]));
        u_pos.push((c_b[kr], t_b[kr], t_b[nkr]));
        u_neg.push((c_b[nkr], t_b[nkr], t_b[kr]));
        e = (e * 5) & mask_2n;
    }

    let mut corr_hat = vec![0u64; n];
    let mut check_g = |g: usize| -> bool {
        for k in 0..n {
            let pk = pi_g(k, g);
            corr_hat[k] = mulq(b_hat[k], a_hat[n - 1 - pk]);
        }
        if let Some(ref ntt) = cached_ntt {
            ntt.inv(&mut corr_hat);
        } else {
            negacyclic_ntt_q_fallback_pow2(&mut corr_hat, true);
        }
        for (c, &w) in corr_hat.iter().enumerate() {
            let centered = center_q(w);
            if centered.unsigned_abs() == l2_sq {
                let sign: i16 = if centered >= 0 { 1 } else { -1 };
                if verify_galois_shift_i8(a, b, g, c, sign) {
                    return true;
                }
            }
        }
        false
    };

    for r0 in kmp_cyclic_matches_3(&u_pos, &v_seq, 8) {
        if check_g(pow5_tab[r0]) {
            return true;
        }
    }
    for r0 in kmp_cyclic_matches_3(&u_neg, &v_seq, 8) {
        if check_g(two_n - pow5_tab[r0]) {
            return true;
        }
    }
    false
}

/// One client session: `rows` independent ephemeral secrets and their Galois keys.
/// Secrets and noise seed are volatile-zeroized on [`Drop`].
pub struct StreamSession {
    params: StreamParams,
    noise_seed: Digest,
    secrets: Vec<Vec<i8>>,
    ksks: Vec<KskUpload>,
    first_ksk_root: OnceLock<Option<Digest>>,
    used: Mutex<HashSet<(usize, u64)>>,
    used_packed: Mutex<HashMap<(u64, usize, usize), Vec<bool>>>,
    sk_reads: AtomicU64,
}

impl Drop for StreamSession {
    fn drop(&mut self) {
        crate::c127_ctct_lora::zeroize_slice(&mut self.noise_seed, 0u8);
        for s in &mut self.secrets {
            crate::c127_ctct_lora::zeroize_slice(s, 0i8);
        }
    }
}

/// Inputs from a previously authenticated R1 order. The caller supplies
/// the exact quantized activation by replaying its private prefix. The
/// response and the two roots have to be bound to the same signed receipt.
pub struct PackedR1Opening<'a> {
    pub activation: &'a [i16],
    pub query_root: Digest,
    pub ksk_root: Digest,
    pub response: &'a PackedStreamResponse,
    pub layer: &'a PackedStreamLayerParams,
    pub mask: &'a StreamMaskPublic,
    pub sketch: &'a PackedDirectStreamSketch,
}

impl PackedR1Opening<'_> {
    /// Reconstruct the single pending request locally. The callback sees
    /// only a pair matching both roots. Check the owner's complete request
    /// commitment before decryption. No writable session is returned.
    pub fn reopen(
        self,
        seed: &Digest,
        accepts: impl FnOnce(&PackedStreamBatchQuery, &KskUpload) -> bool,
    ) -> Result<Vec<i64>, StreamReject> {
        let lp = self.layer;
        if lp.packed_rows != 1 || self.activation.len() != lp.base.k {
            return Err(StreamReject::Shape);
        }
        let params = &lp.base.params;
        params.validate().map_err(|_| StreamReject::Shape)?;
        let session = StreamSession::derive(params, &lp.base.seed, 1, *seed)
            .map_err(|_| StreamReject::Shape)?;
        if session.packed_ksk_root() != Some(self.ksk_root) {
            return Err(StreamReject::Direct);
        }
        let (query, pending) = session.query_packed_slice_i16(lp, self.activation, 0, 1)
            .map_err(|_| StreamReject::Shape)?;
        if query.dispute58_query_root() != Some(self.query_root)
            || !accepts(&query, &session.upload()[0])
        {
            return Err(StreamReject::Direct);
        }
        session.verify_and_decrypt_packed(pending, lp, self.response, self.mask, self.sketch)
    }
}

/// Client state of one query: the centered query the direct check reads, and its context.
pub struct StreamPending {
    rows: usize,
    layer: u64,
    b_c: Vec<i64>,
    context: Digest,
}

impl StreamPending {
    pub fn from_centered(lp: &StreamLayerParams, rows: usize, b_c: Vec<i64>) -> Self {
        Self { rows, layer: lp.layer, b_c, context: lp.query_context(rows) }
    }

    pub fn centered(&self) -> &[i64] {
        &self.b_c
    }

    pub fn context(&self) -> &Digest {
        &self.context
    }
}

/// One query: `B_in = -S A + E + Delta X mod q`, `rows x K`, centered.
#[derive(Clone)]
pub struct StreamQuery {
    pub layer: u64,
    pub rows: usize,
    pub k: usize,
    pub b: Vec<i64>,
}

impl StreamQuery {
    /// Build canonical `Dispute58` query chunk Merkle tree (`DPW/Q58/CHUNK/v1` / `DPW/Q58/NODE/v1`).
    pub fn dispute58_query_tree(
        &self,
    ) -> Option<(
        hfhss_wire::col_dispute::dispute58::host::MerkleTree58,
        Vec<[u8; hfhss_wire::col_dispute::dispute58::PACKED58_SUB16_BYTES]>,
    )> {
        hfhss_wire::col_dispute::dispute58::host::build_q58_tree(&self.b, self.rows, self.k)
    }

    /// Canonical `Dispute58` `query_root` (`DPW/Q58/CHUNK/v1`).
    pub fn dispute58_query_root(&self) -> Option<[u8; 32]> {
        self.dispute58_query_tree().map(|(t, _)| t.root())
    }

    /// `q_bits` bits per entry.
    pub fn wire_bytes(&self) -> usize {
        8 + (self.b.len() * STREAM_Q_BITS as usize).div_ceil(8)
    }

    /// Canonical 58-bit packed non-negative residues `B_in mod Q_STREAM` (length `rows * k`).
    pub fn to_packed_residues(&self) -> Vec<u8> {
        let mod_q: Vec<u64> = self.b.iter().map(|&v| res_q(v as i128)).collect();
        pack_bits(&mod_q, STREAM_Q_BITS)
    }

    /// Canonical framed wire encoding: `layer: u64 LE | rows: u32 LE | k: u32 LE | pack_bits(b_mod_q, STREAM_Q_BITS)`.
    pub fn to_bytes(&self) -> Vec<u8> {
        let packed = self.to_packed_residues();
        let mut out = Vec::with_capacity(16 + packed.len());
        out.extend_from_slice(&self.layer.to_le_bytes());
        out.extend_from_slice(&(self.rows as u32).to_le_bytes());
        out.extend_from_slice(&(self.k as u32).to_le_bytes());
        out.extend_from_slice(&packed);
        out
    }

    /// Inverse of [`Self::to_bytes`]: enforces exact byte length, zero padding bits, and residues `< Q_STREAM`.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() < 16 {
            return None;
        }
        let layer = u64::from_le_bytes(bytes[0..8].try_into().ok()?);
        let rows = u32::from_le_bytes(bytes[8..12].try_into().ok()?) as usize;
        let k = u32::from_le_bytes(bytes[12..16].try_into().ok()?) as usize;
        if rows == 0 || k == 0 {
            return None;
        }
        let mod_q = unpack_bits(&bytes[16..], STREAM_Q_BITS, rows.checked_mul(k)?)?;
        if mod_q.iter().any(|&v| v >= Q_STREAM) {
            return None;
        }
        let b = mod_q.into_iter().map(center_q).collect();
        Some(Self { layer, rows, k, b })
    }
}

impl StreamSession {
    /// `rows` independent secrets, one per token row, from `entropy`. `crs` is the public seed of the keys' `a`.
    pub fn new(params: &StreamParams, crs: &Digest, rows: usize, entropy: &SeedSource) -> Result<Self, StreamError> {
        params.validate()?;
        let noise_seed = entropy.draw(b"dark-pouw/stream-reinspire/session");
        Self::derive(params, crs, rows, noise_seed)
    }

    // Never expose a constructor that turns a saved seed into a writable
    // session. In particular it would reset the used-layer ledger.
    fn derive(params: &StreamParams, crs: &Digest, rows: usize, noise_seed: Digest) -> Result<Self, StreamError> {
        let secrets: Vec<Vec<i8>> = (0..rows)
            .map(|t| {
                let mut st = stream_for(&noise_seed, STREAM_TAG_CLIENT_SECRET, t, 0);
                (0..params.n).map(|_| cbd_with_eta(&mut st, STREAM_SECRET_CBD_ETA) as i8).collect()
            })
            .collect();
        Self::from_secrets(params, crs, noise_seed, secrets)
    }

    /// A session over given secrets; refuses secrets outside `[-STREAM_SECRET_CBD_ETA, STREAM_SECRET_CBD_ETA]` and
    /// secrets that are equal up to sign, shift or automorphism.
    pub fn from_secrets(params: &StreamParams, crs: &Digest, noise_seed: Digest, secrets: Vec<Vec<i8>>) -> Result<Self, StreamError> {
        params.validate()?;
        if secrets.iter().any(|s| {
            s.len() != params.n || s.iter().all(|&v| v == 0) || s.iter().any(|&v| v.unsigned_abs() as u32 > STREAM_SECRET_CBD_ETA)
        }) {
            return Err(StreamError::Shape);
        }
        for i in 0..secrets.len() {
            for j in 0..i {
                if secrets_related(&secrets[i], &secrets[j]) {
                    return Err(StreamError::SecretReuse);
                }
            }
        }
        let ntt = NttQ::for_degree(params.n);
        let ksk_a_hat: Vec<ntt_q_simd::ShoupPoly> = expand_ksk_a(crs, params)
            .into_iter()
            .map(|mut a| {
                ntt.fwd(&mut a);
                ntt_q_simd::ShoupPoly::from_canonical(&a)
            })
            .collect();
        let ksks = secrets
            .iter()
            .enumerate()
            .map(|(t, s)| {
                let s_q: Vec<u64> = s.iter().map(|&v| res_small(v as i64)).collect();
                let mut s_t5 = tau(5, &s_q);
                let mut s_hat = s_q;
                ntt.fwd(&mut s_hat);
                let mut st = stream_for(&noise_seed, STREAM_TAG_CLIENT_KSK_NOISE, t, 0);
                let eta = params.cbd_eta();
                let step = 1u64 << params.z_bits;
                let mut g = 1u64;
                let b = (0..params.ell)
                    .map(|l| {
                        let mut prod = s_hat.clone();
                        ntt_q_simd::pointwise_mul_shoup_lazy_inplace(&mut prod, &ksk_a_hat[l].w, &ksk_a_hat[l].ws62);
                        ntt.inv(&mut prod);
                        for (c, o) in prod.iter_mut().enumerate() {
                            let neg = negq(*o);
                            let with_e = addq(neg, res_small(cbd_with_eta(&mut st, eta)));
                            *o = addq(with_e, mulq(g, s_t5[c]));
                        }
                        g = mulq(g, step);
                        prod
                    })
                    .collect();
                crate::c127_ctct_lora::zeroize_slice(&mut s_hat, 0u64);
                crate::c127_ctct_lora::zeroize_slice(&mut s_t5, 0u64);
                KskUpload { b }
            })
            .collect();
        Ok(Self {
            params: *params,
            noise_seed,
            secrets,
            ksks,
            first_ksk_root: OnceLock::new(),
            used: Mutex::new(HashSet::new()),
            used_packed: Mutex::new(HashMap::new()),
            sk_reads: AtomicU64::new(0),
        })
    }

    /// Single-secret session (`1` RLWE secret and `1` Galois key) for multi-row ring-slot packed batches.
    pub fn new_single(params: &StreamParams, crs: &Digest, entropy: &SeedSource) -> Result<Self, StreamError> {
        Self::new(params, crs, 1, entropy)
    }

    /// Create a fresh single-secret session with a private recovery copy.
    /// The copy covers *all* matrices in this session. Keep it under the
    /// owner's encryption, separate from the worker and its receipts.
    pub fn new_recoverable_single(
        params: &StreamParams,
        crs: &Digest,
    ) -> Result<(Self, Zeroizing<Digest>), StreamError> {
        let session = Self::new_single(params, crs, &SeedSource::OsEntropy)?;
        let private = Zeroizing::new(session.noise_seed);
        Ok((session, private))
    }

    pub fn params(&self) -> &StreamParams {
        &self.params
    }

    pub fn rows(&self) -> usize {
        self.secrets.len()
    }

    /// The whole session upload: one Galois key per row.
    pub fn upload(&self) -> &[KskUpload] {
        &self.ksks
    }

    /// Dispute58 commitment to the single Galois key sent by packed DPW1.
    /// This intentionally commits to row zero only, even for a multi-key
    /// session. The upload is immutable and the cache dies with the session.
    pub fn packed_ksk_root(&self) -> Option<Digest> {
        *self.first_ksk_root.get_or_init(|| {
            ksk_upload_dispute58_root(std::slice::from_ref(self.ksks.first()?))
        })
    }

    pub fn upload_bytes(&self) -> usize {
        self.rows() * self.params.upload_bytes_per_row()
    }

    /// Secret-key reads (decryptions) so far.
    pub fn sk_reads(&self) -> u64 {
        self.sk_reads.load(Ordering::SeqCst)
    }

    /// `B_in = -s A + e + Delta x mod q` for every row of `x` (`rows x K`).
    pub fn encrypt(&self, lp: &StreamLayerParams, x: &[i8]) -> Result<(StreamQuery, StreamPending), StreamError> {
        let rows = self.rows();
        lp.check_ranges()?;
        if lp.params != self.params || rows > lp.max_rows || x.len() != rows * lp.k {
            return Err(StreamError::Shape);
        }
        lp.check_window(x)?;
        {
            let mut used = self.used.lock().expect("session ledger");
            if (0..rows).any(|t| used.contains(&(t, lp.layer))) {
                return Err(StreamError::SecretReuse);
            }
            for t in 0..rows {
                used.insert((t, lp.layer));
            }
        }
        let p = &self.params;
        let ntt = NttQ::for_degree(p.n);
        let blocks = lp.k.div_ceil(p.n);
        let a_hat: Vec<ntt_q_simd::ShoupPoly> = (0..blocks)
            .map(|b| {
                let mut a = expand_a_block(&lp.seed, p, lp.layer, b);
                ntt.fwd(&mut a);
                ntt_q_simd::ShoupPoly::from_canonical(&a)
            })
            .collect();
        let mut b_c = vec![0i64; rows * lp.k];
        let mut s_hat = Zeroizing::new(vec![0u64; p.n]);
        let mut mask = Zeroizing::new(vec![0u64; p.n]);
        let mut noise_buf = Zeroizing::new(vec![0i64; p.n]);
        for t in 0..rows {
            for (o, &sv) in s_hat.iter_mut().zip(&self.secrets[t]) {
                *o = res_small(sv as i64);
            }
            ntt.fwd(&mut s_hat);
            let mut st = stream_for(&self.noise_seed, STREAM_TAG_CLIENT_QUERY_NOISE, t, lp.layer);
            let eta = p.cbd_eta();
            for (b, ah) in a_hat.iter().enumerate() {
                mask.copy_from_slice(&s_hat);
                ntt_q_simd::pointwise_mul_shoup_lazy_inplace(&mut mask, &ah.w, &ah.ws62);
                ntt.inv(&mut mask);
                let k0 = b * p.n;
                let rem = p.n.min(lp.k - k0);
                for nv in &mut noise_buf[..rem] {
                    *nv = cbd_with_eta(&mut st, eta);
                }
                ntt_q_simd::encrypt_slot_center_i8(
                    &mask[..rem],
                    &noise_buf[..rem],
                    &x[t * lp.k + k0..t * lp.k + k0 + rem],
                    lp.delta_bits,
                    &mut b_c[t * lp.k + k0..t * lp.k + k0 + rem],
                );
            }
        }
        let query = StreamQuery { layer: lp.layer, rows, k: lp.k, b: b_c.clone() };
        let pending = StreamPending { rows, layer: lp.layer, b_c, context: lp.query_context(rows) };
        Ok((query, pending))
    }

    /// Verify the response against the public relations and only then decrypt. The pending query is consumed, so a
    /// query cannot be decrypted twice: the mask digest, then
    /// `b* = B_in W + H' ksk_b` through `sketch`. No byte of the response reaches the secret before both pass.
    pub fn verify_and_decrypt(
        &self, pending: StreamPending, lp: &StreamLayerParams, resp: &StreamResponse, mask: &StreamMaskPublic, sketch: &DirectStreamSketch,
    ) -> Result<Vec<i64>, StreamReject> {
        let (p, rows, blocks) = (&self.params, pending.rows, lp.blocks());
        if lp.check_ranges().is_err() || lp.params != *p
            || rows > lp.max_rows
            || rows != self.rows() || pending.layer != lp.layer || resp.rows != rows || resp.n_cols != lp.n_cols || resp.b_star.len() != rows * lp.n_cols
            || resp.b_star.iter().any(|&v| v >= Q_STREAM) || pending.context != lp.query_context(rows)
        {
            return Err(StreamReject::Shape);
        }
        if !mask.is_canonical(p.n, blocks)
            || mask_public_digest(p, &lp.seed, lp.layer, &lp.w_digest, &mask.a1, &mask.a2) != lp.mask_digest
        {
            return Err(StreamReject::MaskPublic);
        }
        for t in 0..rows {
            if !sketch.verify_row(lp, &pending.b_c[t * lp.k..(t + 1) * lp.k], &resp.b_star[t * lp.n_cols..(t + 1) * lp.n_cols], &self.ksks[t]) {
                return Err(StreamReject::Direct);
            }
        }
        Ok(self.decrypt_verified(lp, &resp.b_star, mask))
    }

    /// Decrypt a response that a zero-secret-state Maverick RAA pass has already certified against
    /// `(lp, pending, upload)`. The same shape and mask checks as [`Self::verify_and_decrypt`] run first, and the
    /// sealed [`crate::request_ceremony::RaaVerifiedVerdict`] must bind this exact `(lp, pending, resp)` before any
    /// secret is read.
    pub(crate) fn decrypt_with_raa_verdict(
        &self,
        pending: StreamPending,
        lp: &StreamLayerParams,
        resp: &StreamResponse,
        mask: &StreamMaskPublic,
        verdict: crate::request_ceremony::RaaVerifiedVerdict,
    ) -> Result<Vec<i64>, StreamReject> {
        let (p, rows, blocks) = (&self.params, pending.rows, lp.blocks());
        if lp.check_ranges().is_err() || lp.params != *p
            || rows > lp.max_rows
            || rows != self.rows() || pending.layer != lp.layer || resp.rows != rows || resp.n_cols != lp.n_cols || resp.b_star.len() != rows * lp.n_cols
            || resp.b_star.iter().any(|&v| v >= Q_STREAM) || pending.context != lp.query_context(rows)
        {
            return Err(StreamReject::Shape);
        }
        if !mask.is_canonical(p.n, blocks)
            || mask_public_digest(p, &lp.seed, lp.layer, &lp.w_digest, &mask.a1, &mask.a2) != lp.mask_digest
        {
            return Err(StreamReject::MaskPublic);
        }
        if !verdict.matches(lp, &pending, resp) {
            return Err(StreamReject::Direct);
        }
        Ok(self.decrypt_verified(lp, &resp.b_star, mask))
    }

    /// The Merkle root a miner must have committed for this query: `Y = B_in W mod q` recomputed from `W` (an
    /// auditor holding the weights, answering a challenge).
    pub fn audit_y_root(lp: &StreamLayerParams, w: &IntWeight, pending: &StreamPending) -> Digest {
        ScanRecord::new(lp.query_context(pending.rows), pending.rows, lp.n_cols, scan_mod_q(&pending.b_c, w, pending.rows)).root()
    }

    /// Benchmark-only measurement over a caller-supplied, potentially unverified response. This reads
    /// secret-key-dependent phases and must never be used as a decryption or verification entry point.
    #[doc(hidden)]
    pub fn unsafe_unverified_bench_noise_max(&self, lp: &StreamLayerParams, resp: &StreamResponse, mask: &StreamMaskPublic, truth: &[i64]) -> u64 {
        let b_star = &resp.b_star;
        let (p, blocks, n) = (&self.params, lp.blocks(), self.params.n);
        let ntt = NttQ::for_degree(n);
        let a_hats: Vec<(ntt_q_simd::ShoupPoly, ntt_q_simd::ShoupPoly)> = (0..blocks)
            .map(|jb| {
                let (mut a1, mut a2) = (mask.a1[jb].clone(), mask.a2[jb].clone());
                ntt.fwd(&mut a1);
                ntt.fwd(&mut a2);
                (
                    ntt_q_simd::ShoupPoly::from_canonical(&a1),
                    ntt_q_simd::ShoupPoly::from_canonical(&a2),
                )
            })
            .collect();
        let delta = lp.delta() as i128;
        let mut worst = 0u128;
        let mut s_hat = Zeroizing::new(vec![0u64; n]);
        let mut s_rev = Zeroizing::new(vec![0u64; n]);
        let mut phase = Zeroizing::new(vec![0u64; n]);
        for (t, s) in self.secrets.iter().enumerate() {
            for (o, &sv) in s_hat.iter_mut().zip(s) {
                *o = res_small(sv as i64);
            }
            ntt.fwd(&mut s_hat);
            for (dst, &src) in s_rev.iter_mut().zip(s_hat.iter().rev()) {
                *dst = src;
            }
            for (jb, (a1h, a2h)) in a_hats.iter().enumerate() {
                ntt_q_simd::pointwise_dot2_shoup_lazy(
                    &s_hat,
                    &a1h.w,
                    &a1h.ws62,
                    &s_rev,
                    &a2h.w,
                    &a2h.ws62,
                    &mut phase,
                );
                ntt.inv(&mut phase);
                let live = n.min(lp.n_cols.saturating_sub(jb * n));
                let row_off = t * lp.n_cols + jb * n;
                for c in 0..live {
                    let v = addq(phase[c], b_star[row_off + c]);
                    let e = center_q(v) as i128 - delta * truth[row_off + c] as i128;
                    worst = worst.max(e.unsigned_abs());
                }
            }
        }
        let _ = p;
        worst as u64
    }

    /// Decrypt after the checks. Private: every caller has just verified.
    fn decrypt_verified(&self, lp: &StreamLayerParams, b_star: &[u64], mask: &StreamMaskPublic) -> Vec<i64> {
        self.sk_reads.fetch_add(self.rows() as u64, Ordering::SeqCst);
        let (p, blocks, n) = (&self.params, lp.blocks(), self.params.n);
        let ntt = NttQ::for_degree(n);
        let a_hats: Vec<(ntt_q_simd::ShoupPoly, ntt_q_simd::ShoupPoly)> = (0..blocks)
            .map(|jb| {
                let (mut a1, mut a2) = (mask.a1[jb].clone(), mask.a2[jb].clone());
                ntt.fwd(&mut a1);
                ntt.fwd(&mut a2);
                (
                    ntt_q_simd::ShoupPoly::from_canonical(&a1),
                    ntt_q_simd::ShoupPoly::from_canonical(&a2),
                )
            })
            .collect();
        let mut out = vec![0i64; self.rows() * lp.n_cols];
        let mut s_hat = Zeroizing::new(vec![0u64; n]);
        let mut s_rev = Zeroizing::new(vec![0u64; n]);
        let mut phase = Zeroizing::new(vec![0u64; n]);
        for (t, s) in self.secrets.iter().enumerate() {
            for (o, &sv) in s_hat.iter_mut().zip(s) {
                *o = res_small(sv as i64);
            }
            ntt.fwd(&mut s_hat);
            for (dst, &src) in s_rev.iter_mut().zip(s_hat.iter().rev()) {
                *dst = src;
            }
            for (jb, (a1h, a2h)) in a_hats.iter().enumerate() {
                ntt_q_simd::pointwise_dot2_shoup_lazy(
                    &s_hat,
                    &a1h.w,
                    &a1h.ws62,
                    &s_rev,
                    &a2h.w,
                    &a2h.ws62,
                    &mut phase,
                );
                ntt.inv(&mut phase);
                let live = n.min(lp.n_cols.saturating_sub(jb * n));
                let row_off = t * lp.n_cols + jb * n;
                ntt_q_simd::decrypt_round_shift(
                    &phase[..live],
                    &b_star[row_off..row_off + live],
                    lp.delta_bits,
                    &mut out[row_off..row_off + live],
                );
            }
        }
        let _ = p;
        out
    }
}

/// `Y = B W mod q`, exact: each query entry is split into two limbs below `2^47` so `exact_int_gemm` applies.
pub(crate) fn scan_mod_q(b: &[i64], w: &IntWeight, rows: usize) -> Vec<u64> {
    const LIMB: u32 = LIMB_BITS;
    let (mut lo, mut hi) = (Vec::with_capacity(b.len()), Vec::with_capacity(b.len()));
    for &v in b {
        let l = v & ((1i64 << LIMB) - 1);
        lo.push(l);
        hi.push((v - l) >> LIMB);
    }
    let (pl, ph) = (exact_int_gemm(&lo, &w.w, rows, w.k, w.n), exact_int_gemm(&hi, &w.w, rows, w.k, w.n));
    pl.iter().zip(&ph).map(|(&l, &h)| res_q(l + (h << LIMB))).collect()
}

/// Little-endian bit packing of residues below `2^bits` (`1 <= bits <= 64`).
pub fn pack_bits(vals: &[u64], bits: u32) -> Vec<u8> {
    assert!((1..=64).contains(&bits), "pack_bits expects 1 <= bits <= 64");
    let nbytes = (vals.len() * bits as usize).div_ceil(8);
    let mut out = Vec::with_capacity(nbytes);
    let mut acc = 0u128;
    let mut have = 0u32;
    for &v in vals {
        debug_assert!(bits == 64 || v >> bits == 0);
        acc |= (v as u128) << have;
        have += bits;
        while have >= 64 {
            out.extend_from_slice(&(acc as u64).to_le_bytes());
            acc >>= 64;
            have -= 64;
        }
        while have >= 8 {
            out.push(acc as u8);
            acc >>= 8;
            have -= 8;
        }
    }
    if have > 0 {
        out.push(acc as u8);
    }
    debug_assert_eq!(out.len(), nbytes);
    out
}

/// Inverse of [`pack_bits`]: `None` unless `bytes` is exactly the canonical packing of `count` values (no
/// trailing bytes, no set padding bits).
pub fn unpack_bits(bytes: &[u8], bits: u32, count: usize) -> Option<Vec<u64>> {
    if !(1..=64).contains(&bits) {
        return None;
    }
    let total = count.checked_mul(bits as usize)?;
    if bytes.len() != total.div_ceil(8) {
        return None;
    }
    if total % 8 != 0 && bytes.last().is_some_and(|&b| b >> (total % 8) != 0) {
        return None;
    }
    let mask = if bits == 64 { u64::MAX } else { (1u64 << bits) - 1 };
    let mut out = Vec::with_capacity(count);
    let mut acc = 0u128;
    let mut have = 0u32;
    let mut bi = 0usize;
    let len = bytes.len();
    for _ in 0..count {
        while have < bits {
            if bi + 8 <= len && have <= 64 {
                let w = u64::from_le_bytes(bytes[bi..bi + 8].try_into().expect("8"));
                acc |= (w as u128) << have;
                bi += 8;
                have += 64;
            } else {
                acc |= (bytes[bi] as u128) << have;
                bi += 1;
                have += 8;
            }
        }
        out.push((acc as u64) & mask);
        acc >>= bits;
        have -= bits;
    }
    Some(out)
}

// ---------------------------------------------------------------------------------------------------------
// Server
// ---------------------------------------------------------------------------------------------------------

/// The miner's answer on the happy path: `b*` for the `n_cols` live coefficients of each row (`rows x n_cols`,
/// mod `q`) and a Merkle root over `Y = B_in W mod q`. `Y` itself stays with the miner ([`ScanRecord`]).
#[derive(Clone, PartialEq, Eq)]
pub struct StreamResponse {
    pub rows: usize,
    pub n_cols: usize,
    pub b_star: Vec<u64>,
    pub y_root: Digest,
}

impl StreamResponse {
    /// Build canonical `Dispute58` `b*` cell Merkle tree (`DPW/B58/CELL/v1` / `DPW/B58/NODE/v1`).
    pub fn dispute58_b_star_tree(
        &self,
    ) -> Option<hfhss_wire::col_dispute::dispute58::host::MerkleTree58> {
        hfhss_wire::col_dispute::dispute58::host::build_b58_tree(&self.b_star)
    }

    /// Canonical `Dispute58` `b_star_root` (`DPW/B58/CELL/v1`).
    pub fn dispute58_b_star_root(&self) -> Option<[u8; 32]> {
        self.dispute58_b_star_tree().map(|t| t.root())
    }

    /// `b*` at `STREAM_Q_BITS` (58) bits per coefficient, the `32` byte root and an `8` byte shape.
    pub fn wire_bytes(&self) -> usize {
        8 + (self.b_star.len() * STREAM_Q_BITS as usize).div_ceil(8) + 32
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.wire_bytes());
        out.extend_from_slice(&(self.rows as u32).to_le_bytes());
        out.extend_from_slice(&(self.n_cols as u32).to_le_bytes());
        out.extend_from_slice(&pack_bits(&self.b_star, STREAM_Q_BITS));
        out.extend_from_slice(&self.y_root);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() < 40 {
            return None;
        }
        let rows = u32::from_le_bytes(bytes[0..4].try_into().ok()?) as usize;
        let n_cols = u32::from_le_bytes(bytes[4..8].try_into().ok()?) as usize;
        let body = &bytes[8..bytes.len() - 32];
        let b_star = unpack_bits(body, STREAM_Q_BITS, rows.checked_mul(n_cols)?)?;
        if b_star.iter().any(|&v| v >= Q_STREAM) {
            return None;
        }
        Some(Self { rows, n_cols, b_star, y_root: bytes[bytes.len() - 32..].try_into().ok()? })
    }
}

/// Rows of `Y` per Merkle leaf.
pub const Y_CHUNK: usize = 64;

fn y_leaf(context: &Digest, index: usize, chunk: &[u64]) -> Digest {
    let mut h = Ts::new(ds::LEAF);
    h.absorb(STREAM_TAG_Y_LEAF).absorb(context).absorb_u64(index as u64).absorb_u64(chunk.len() as u64);
    for &v in chunk {
        h.absorb_u64(v);
    }
    h.digest()
}

/// What a miner keeps after a happy-path answer so it can open `Y` on a challenge.
pub struct ScanRecord {
    context: Digest,
    rows: usize,
    n_cols: usize,
    y: Vec<u64>,
    tree: Merkle,
}

/// One opened chunk of `Y` (`rows * n_cols` values in row-major order, [`Y_CHUNK`] per leaf).
#[derive(Clone, PartialEq, Eq)]
pub struct YOpening {
    pub index: usize,
    pub values: Vec<u64>,
    pub path: Vec<Digest>,
}

impl ScanRecord {
    pub(crate) fn new(context: Digest, rows: usize, n_cols: usize, y: Vec<u64>) -> Self {
        let leaves: Vec<Digest> = y.chunks(Y_CHUNK).enumerate().map(|(i, c)| y_leaf(&context, i, c)).collect();
        Self { context, rows, n_cols, y, tree: Merkle::build(leaves) }
    }

    pub fn root(&self) -> Digest {
        self.tree.root()
    }

    pub fn leaves(&self) -> usize {
        (self.rows * self.n_cols).div_ceil(Y_CHUNK)
    }

    pub fn context(&self) -> &Digest {
        &self.context
    }

    pub fn y(&self) -> &[u64] {
        &self.y
    }

    /// Build canonical `Dispute58` `Y` cell Merkle tree (`DPW/Y58/CELL/v1` / `DPW/Y58/NODE/v1`).
    pub fn dispute58_y_tree(
        &self,
    ) -> Option<hfhss_wire::col_dispute::dispute58::host::MerkleTree58> {
        hfhss_wire::col_dispute::dispute58::host::build_y58_tree(&self.y)
    }

    /// Canonical `Dispute58` `y_root` (`DPW/Y58/CELL/v1`).
    pub fn dispute58_y_root(&self) -> Option<[u8; 32]> {
        self.dispute58_y_tree().map(|t| t.root())
    }

    /// Open cell `(row_t, col_j)` under `DPW/Y58/CELL/v1` for `OP_WORKER_OPEN_Y`.
    pub fn open_dispute58_y_cell(&self, row_t: usize, col_j: usize) -> Option<(u64, Vec<u8>)> {
        if row_t >= self.rows || col_j >= self.n_cols {
            return None;
        }
        let cell_idx = row_t * self.n_cols + col_j;
        let tree = self.dispute58_y_tree()?;
        Some((self.y[cell_idx], tree.prove_bytes(cell_idx)))
    }

    pub fn open(&self, index: usize) -> Option<YOpening> {
        if index >= self.leaves() {
            return None;
        }
        let lo = index * Y_CHUNK;
        Some(YOpening { index, values: self.y[lo..(lo + Y_CHUNK).min(self.y.len())].to_vec(), path: self.tree.path(index) })
    }

    /// Whether `opening` is chunk `opening.index` of the `Y` that `root` commits, for this query context.
    pub fn verify_opening(root: &Digest, context: &Digest, rows: usize, n_cols: usize, opening: &YOpening) -> bool {
        let total = rows * n_cols;
        let leaves = total.div_ceil(Y_CHUNK);
        let want = Y_CHUNK.min(total.saturating_sub(opening.index * Y_CHUNK));
        opening.values.len() == want
            && opening.values.iter().all(|&v| v < Q_STREAM)
            && merkle_verify(root, y_leaf(context, opening.index, &opening.values), opening.index, &opening.path, leaves)
    }
}

// ---------------------------------------------------------------------------------------------------------
// Signed WorkerReceipt & Column-Oriented SHA-256 Y Merkle Tree (byte-exact with C++ dpw-receipt)
// ---------------------------------------------------------------------------------------------------------

pub const WORKER_RECEIPT_DOMAIN: &[u8] = b"DPW/RECEIPT/v1";
pub const WORKER_YCOL_LEAF_DOMAIN: &[u8] = b"DPW/YCOL/LEAF/v1";
pub const WORKER_YCOL_NODE_DOMAIN: &[u8] = b"DPW/YCOL/NODE/v1";
pub const WORKER_MANIFEST_DOMAIN: &[u8] = b"DPW/MANIFEST/v1";
pub const WORKER_RECEIPT_SIGNING_BYTES: usize = 14 + 32 + 8 + 32 + 32 + 32 + 8;
pub const WORKER_RECEIPT_WIRE_BYTES: usize = 32 + 8 + 32 + 32 + 32 + 8 + ed448::PUBLIC_KEY_LEN + ed448::SIGNATURE_LEN;

/// Canonical signed worker execution receipt matching `dark-pouw/dpw-receipt.{h,cpp}` byte-for-byte.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WorkerReceipt {
    pub manifest_root: [u8; 32],
    pub layer_idx: u64,
    pub query_sha256: [u8; 32],
    pub b_star_sha256: [u8; 32],
    pub y_col_merkle_root: [u8; 32],
    pub seq: u64,
    pub worker_pubkey: [u8; ed448::PUBLIC_KEY_LEN],
    pub signature: [u8; ed448::SIGNATURE_LEN],
}

impl WorkerReceipt {
    /// 158-byte canonical signing payload (`"DPW/RECEIPT/v1" || fields LE`).
    pub fn signing_bytes(&self) -> [u8; WORKER_RECEIPT_SIGNING_BYTES] {
        let mut out = [0u8; WORKER_RECEIPT_SIGNING_BYTES];
        let mut off = 0usize;
        out[off..off + 14].copy_from_slice(WORKER_RECEIPT_DOMAIN); off += 14;
        out[off..off + 32].copy_from_slice(&self.manifest_root); off += 32;
        out[off..off + 8].copy_from_slice(&self.layer_idx.to_le_bytes()); off += 8;
        out[off..off + 32].copy_from_slice(&self.query_sha256); off += 32;
        out[off..off + 32].copy_from_slice(&self.b_star_sha256); off += 32;
        out[off..off + 32].copy_from_slice(&self.y_col_merkle_root); off += 32;
        out[off..off + 8].copy_from_slice(&self.seq.to_le_bytes());
        out
    }

    /// 315-byte canonical wire encoding (`fields LE || worker_pubkey || signature`).
    pub fn to_bytes(&self) -> [u8; WORKER_RECEIPT_WIRE_BYTES] {
        let mut out = [0u8; WORKER_RECEIPT_WIRE_BYTES];
        let mut off = 0usize;
        out[off..off + 32].copy_from_slice(&self.manifest_root); off += 32;
        out[off..off + 8].copy_from_slice(&self.layer_idx.to_le_bytes()); off += 8;
        out[off..off + 32].copy_from_slice(&self.query_sha256); off += 32;
        out[off..off + 32].copy_from_slice(&self.b_star_sha256); off += 32;
        out[off..off + 32].copy_from_slice(&self.y_col_merkle_root); off += 32;
        out[off..off + 8].copy_from_slice(&self.seq.to_le_bytes()); off += 8;
        out[off..off + ed448::PUBLIC_KEY_LEN].copy_from_slice(&self.worker_pubkey); off += ed448::PUBLIC_KEY_LEN;
        out[off..].copy_from_slice(&self.signature);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != WORKER_RECEIPT_WIRE_BYTES {
            return None;
        }
        let mut off = 0usize;
        let manifest_root: [u8; 32] = bytes[off..off + 32].try_into().ok()?; off += 32;
        let layer_idx = u64::from_le_bytes(bytes[off..off + 8].try_into().ok()?); off += 8;
        let query_sha256: [u8; 32] = bytes[off..off + 32].try_into().ok()?; off += 32;
        let b_star_sha256: [u8; 32] = bytes[off..off + 32].try_into().ok()?; off += 32;
        let y_col_merkle_root: [u8; 32] = bytes[off..off + 32].try_into().ok()?; off += 32;
        let seq = u64::from_le_bytes(bytes[off..off + 8].try_into().ok()?); off += 8;
        let worker_pubkey: [u8; ed448::PUBLIC_KEY_LEN] = bytes[off..off + ed448::PUBLIC_KEY_LEN].try_into().ok()?;
        off += ed448::PUBLIC_KEY_LEN;
        let signature: [u8; ed448::SIGNATURE_LEN] = bytes[off..].try_into().ok()?;
        Some(Self {
            manifest_root,
            layer_idx,
            query_sha256,
            b_star_sha256,
            y_col_merkle_root,
            seq,
            worker_pubkey,
            signature,
        })
    }

    /// Sign the canonical receipt fields with an RFC 8032 Ed448 57-byte seed (empty context).
    pub fn sign_with_seed(&mut self, seed: &[u8; ed448::SECRET_KEY_LEN]) {
        let sk = ed448::Ed448SigningKey::from_seed(*seed);
        self.worker_pubkey = sk.verifying_key().0;
        self.signature = sk.sign(&self.signing_bytes()).0;
    }

    /// Strict RFC 8032 Ed448 verification (empty context; canonical `S < L`, canonical points,
    /// small-order `A` and `R` rejected).
    pub fn verify_strict(&self) -> bool {
        let Ok(vk) = ed448::Ed448VerifyingKey::from_bytes(self.worker_pubkey) else {
            return false;
        };
        vk.verify_strict(&self.signing_bytes(), &ed448::Ed448Signature(self.signature)).is_ok()
    }
}

/// Column opening proof against [`WorkerReceipt::y_col_merkle_root`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct YColOpening {
    pub seq: u64,
    pub col: u32,
    pub rows: u32,
    pub total_cols: u32,
    pub values: Vec<u64>,
    pub siblings: Vec<[u8; 32]>,
}

pub fn y_col_leaf_digest(col: u32, rows: u32, col_vals: &[u64]) -> [u8; 32] {
    use sha2::{Digest as _, Sha256};
    let mut h = Sha256::new();
    h.update(WORKER_YCOL_LEAF_DOMAIN);
    h.update(col.to_le_bytes());
    h.update(rows.to_le_bytes());
    for &v in col_vals {
        h.update(v.to_le_bytes());
    }
    h.finalize().into()
}

pub fn y_col_node_digest(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    use sha2::{Digest as _, Sha256};
    let mut h = Sha256::new();
    h.update(WORKER_YCOL_NODE_DOMAIN);
    h.update(left);
    h.update(right);
    h.finalize().into()
}

/// Column-oriented SHA-256 Merkle root over row-major canonical `Y` (`rows * total_cols`, entries `< Q_STREAM`).
pub fn y_col_merkle_root(rows: usize, total_cols: usize, y_row_major: &[u64]) -> [u8; 32] {
    use sha2::{Digest as _, Sha256};
    if total_cols == 0 {
        return Sha256::digest(WORKER_YCOL_NODE_DOMAIN).into();
    }
    assert_eq!(y_row_major.len(), rows * total_cols);
    let sz = total_cols.next_power_of_two();
    let mut nodes = vec![[0u8; 32]; 2 * sz];
    let mut col_buf = vec![0u64; rows];
    for c in 0..total_cols {
        for r in 0..rows {
            col_buf[r] = y_row_major[r * total_cols + c];
        }
        nodes[sz + c] = y_col_leaf_digest(c as u32, rows as u32, &col_buf);
    }
    for i in (1..sz).rev() {
        nodes[i] = y_col_node_digest(&nodes[2 * i], &nodes[2 * i + 1]);
    }
    nodes[1]
}

pub fn open_y_col(seq: u64, rows: usize, total_cols: usize, y_row_major: &[u64], col: u32) -> Option<YColOpening> {
    if total_cols == 0 || (col as usize) >= total_cols || y_row_major.len() != rows * total_cols {
        return None;
    }
    let sz = total_cols.next_power_of_two();
    let mut nodes = vec![[0u8; 32]; 2 * sz];
    let mut col_buf = vec![0u64; rows];
    for c in 0..total_cols {
        for r in 0..rows {
            col_buf[r] = y_row_major[r * total_cols + c];
        }
        nodes[sz + c] = y_col_leaf_digest(c as u32, rows as u32, &col_buf);
    }
    for i in (1..sz).rev() {
        nodes[i] = y_col_node_digest(&nodes[2 * i], &nodes[2 * i + 1]);
    }
    let values: Vec<u64> = (0..rows).map(|r| y_row_major[r * total_cols + col as usize]).collect();
    let mut siblings = Vec::new();
    let mut idx = sz + col as usize;
    while idx > 1 {
        siblings.push(nodes[idx ^ 1]);
        idx >>= 1;
    }
    Some(YColOpening { seq, col, rows: rows as u32, total_cols: total_cols as u32, values, siblings })
}

pub fn verify_y_col_opening(root: &[u8; 32], op: &YColOpening) -> bool {
    if op.total_cols == 0 || op.col >= op.total_cols || op.rows == 0 || op.values.len() != op.rows as usize {
        return false;
    }
    if op.values.iter().any(|&v| v >= Q_STREAM) {
        return false;
    }
    let sz = (op.total_cols as usize).next_power_of_two();
    let depth = sz.trailing_zeros() as usize;
    if op.siblings.len() != depth {
        return false;
    }
    let mut cur = y_col_leaf_digest(op.col, op.rows, &op.values);
    let mut idx = op.col;
    for sib in &op.siblings {
        cur = if (idx & 1) == 0 { y_col_node_digest(&cur, sib) } else { y_col_node_digest(sib, &cur) };
        idx >>= 1;
    }
    &cur == root
}

// ---------------------------------------------------------------------------------------------------------
// Simply-transitive NTT-domain H'_W extractor over Z_{Q_STREAM} & 2-level SHA-256 Merkle commitment
// ---------------------------------------------------------------------------------------------------------

/// Residues per `H'_W` row chunk (`S = 16`, `16 * 58 / 8 = 116 B` exact with zero padding bits).
pub const H_COL_CHUNK_ELEMS: usize = 16;
/// Byte width of one canonical packed 58-bit `H'_W` row chunk (`116 B`).
pub const H_COL_CHUNK_BYTES: usize = (H_COL_CHUNK_ELEMS * STREAM_Q_BITS as usize) / 8;
pub const H_COL_LEAF_DOMAIN: &[u8] = b"DPW/HCOL/CHUNK/v1";
pub const H_COL_NODE_DOMAIN: &[u8] = b"DPW/HCOL/NODE/v1";
pub const H_MAT_LEAF_DOMAIN: &[u8] = b"DPW/HMAT/COL/v1";
pub const H_MAT_NODE_DOMAIN: &[u8] = b"DPW/HMAT/NODE/v1";

/// Extracts the first `live_cols <= eng.p.n` rows of the linear packing operator `H'_W` for a
/// single output block from its slot-domain [`BlockChains`].
fn extract_h_prime_block_from_chains(eng: &Engine<'_>, bc: &BlockChains, live_cols: usize) -> Vec<Vec<u64>> {
    let p = &eng.p;
    let (n, m, ell) = (p.n, p.chain_len(), p.ell);
    let mask = 2 * n - 1;
    let inv5 = inv5_powers(n, 2)[1];
    let mut rows: Vec<Vec<u64>> = vec![vec![0u64; ell * n]; live_cols];
    for l in 0..ell {
        // column `sc` of `A_l`, then `INTT` of it: `cols[sc * n + r] = (INTT A_l)[r][sc]`
        let mut cols = vec![0u64; n * n];
        crate::par::par_chunks_mut(&mut cols, n, |sc, col| {
            for (ch, s) in [(0usize, sc), (1, n - 1 - sc)] {
                let mut e = 2 * s + 1;
                for k in 0..m {
                    col[e >> 1] = bc.d[ch][(k * n + s) * ell + l];
                    e = (e * inv5) & mask;
                }
            }
            eng.ntt.inv(col);
        });
        let h_rows: Vec<Vec<u64>> = par_map(live_cols, |j| {
            let mut row: Vec<u64> = (0..n).map(|sc| cols[sc * n + j]).collect();
            eng.ntt.fwd_transpose(&mut row);
            row
        });
        for (dst, h) in rows.iter_mut().zip(h_rows) {
            dst[l * n..(l + 1) * n].copy_from_slice(&h);
        }
    }
    rows
}

/// Extracts all `n` rows of the linear packing operator `H'_W` for column block `jb` (columns
/// `jb * n .. jb * n + n`) in `O(ell * n^2 log n)` via the simply-transitive action `<5> U -<5> = Z_{2n}^*`
/// in the native `Z_{Q_STREAM}` negacyclic NTT domain: `H'_{W,l} = INTT * A_l * NTT` with
/// `A_l[r_k(s)][s] = D^+_{k,l}[s]` and `A_l[r_k(s)][n - 1 - s] = D^-_{k,l}[s]` (`2 r_k(s) + 1 = (2s + 1) 5^-k`).
///
/// Row `j_local` of the returned `Vec<Vec<u64>>` has length `p.ell * p.n` (gadget-major, matching
/// [`KskUpload::to_bytes`]) and satisfies `b*_{t, jb * n + j_local} - Y_{t, jb * n + j_local} == <row, ksk_b[t]> mod Q_STREAM`.
pub fn extract_h_prime_block_ntt(
    p: &StreamParams,
    seed: &Digest,
    layer: u64,
    w: &IntWeight,
    jb: usize,
) -> Result<Vec<Vec<u64>>, StreamError> {
    p.validate()?;
    if w.k == 0 || w.n == 0 || jb >= p.blocks(w.n) {
        return Err(StreamError::Shape);
    }
    let eng = Engine::new(p, seed, layer, w);
    let bc = eng.block_chains(jb, true);
    Ok(extract_h_prime_block_from_chains(&eng, &bc, p.n))
}

/// Computes all `w.n` column roots `h_col_root[0..w.n]` and the Level-2 matrix root `h_matrix_root`
/// for `w` using the native `Z_{Q_STREAM}` slot-domain block engine ([`Engine`]), sharing key/mask
/// setup across all column blocks and parallelizing Horner chains, NTTs, and SHA-256 column Merkle
/// trees across CPU cores under the bounded resident memory budget.
pub fn h_matrix_root_ntt(
    p: &StreamParams,
    seed: &Digest,
    layer: u64,
    w: &IntWeight,
) -> Result<([u8; 32], Vec<[u8; 32]>), StreamError> {
    p.validate()?;
    if w.k == 0 || w.n == 0 {
        return Err(StreamError::Shape);
    }
    let n = p.n;
    let eng = Engine::new(p, seed, layer, w);
    let mut col_roots = Vec::with_capacity(w.n);
    let mut first_err: Option<StreamError> = None;
    eng.for_blocks(true, |jb, bc| {
        if first_err.is_some() {
            return;
        }
        let live_cols = (w.n - jb * n).min(n);
        let rows = extract_h_prime_block_from_chains(&eng, &bc, live_cols);
        let blk_roots: Vec<Result<[u8; 32], StreamError>> =
            par_map(live_cols, |j| h_col_root(&rows[j]));
        for r in blk_roots {
            match r {
                Ok(root) => col_roots.push(root),
                Err(e) => {
                    first_err = Some(e);
                    break;
                }
            }
        }
    });
    if let Some(e) = first_err {
        return Err(e);
    }
    let mat_root = h_matrix_root(&col_roots);
    Ok((mat_root, col_roots))
}

/// Extracts a single column `col < w.n`'s row `h_{col}` (`p.ell * p.n` canonical residues mod `Q_STREAM`,
/// gadget-major) without materializing `A_l`: row `j = col % n` of `INTT * A_l` is
/// `n^{-1} sum_k psi^(-(2 r_k(s) + 1) j) D_{k,l}[s]` per column `s`, followed by `ell` length-`n` `NTT^T` transforms.
pub fn extract_h_prime_row_ntt(
    p: &StreamParams,
    seed: &Digest,
    layer: u64,
    w: &IntWeight,
    col: usize,
) -> Result<Vec<u64>, StreamError> {
    p.validate()?;
    if w.k == 0 || col >= w.n {
        return Err(StreamError::Shape);
    }
    let (n, m, ell) = (p.n, p.chain_len(), p.ell);
    let (jb, j) = (col / n, col % n);
    let eng = Engine::new(p, seed, layer, w);
    let bc = eng.block_chains(jb, true);
    let mask = 2 * n - 1;
    let inv5 = inv5_powers(n, 2)[1];
    let ntt = &eng.ntt;
    let (ni, nis) = ntt.n_inv;
    // `m_row[sc * ell + l] = (INTT A_l)[j][sc]`
    let m_row: Vec<Vec<u64>> = par_map(n, |sc| {
        let mut out = vec![0u64; ell];
        for (ch, s) in [(0usize, sc), (1, n - 1 - sc)] {
            let mut e = 2 * s + 1;
            for k in 0..m {
                let (tw, tws) = ntt.psi_pow[(2 * n - (e * j) % (2 * n)) % (2 * n)];
                for (o, &d) in out.iter_mut().zip(&bc.d[ch][(k * n + s) * ell..(k * n + s + 1) * ell]) {
                    *o = addq(*o, ntt_q_simd::mul_shoup62_q(d, tw, tws));
                }
                e = (e * inv5) & mask;
            }
        }
        ntt_q_simd::mul_scalar_shoup_q_inplace(&mut out, ni, nis);
        out
    });
    let mut out = Vec::with_capacity(ell * n);
    for l in 0..ell {
        let mut row: Vec<u64> = m_row.iter().map(|v| v[l]).collect();
        ntt.fwd_transpose(&mut row);
        out.extend_from_slice(&row);
    }
    Ok(out)
}

/// Non-panicking 58-bit chunk packer (`S = 16` canonical residues `< Q_STREAM` into `116 B` LSB-first),
/// zero-padding any tail shorter than 16 and returning `None` on oversized slice or non-canonical residue.
pub fn try_pack_h_col_chunk(chunk: &[u64]) -> Option<[u8; H_COL_CHUNK_BYTES]> {
    if chunk.len() > H_COL_CHUNK_ELEMS {
        return None;
    }
    let mut vals = [0u64; H_COL_CHUNK_ELEMS];
    for (i, &v) in chunk.iter().enumerate() {
        if v >= Q_STREAM {
            return None;
        }
        vals[i] = v;
    }
    hfhss_wire::col_dispute::dispute58::pack58_sub16(&vals)
}

/// Packs up to `H_COL_CHUNK_ELEMS` (`16`) canonical 58-bit residues LSB-first into `H_COL_CHUNK_BYTES`
/// (`116 B`), zero-padding any tail shorter than 16. Byte-identical to [`pack_bits`] at 58 bits.
///
/// Returns `Err(StreamError::Shape)` if `chunk.len() > H_COL_CHUNK_ELEMS` and
/// `Err(StreamError::MessageRange)` if any entry is non-canonical (`>= Q_STREAM`) — never panics.
pub fn pack_h_col_chunk(chunk: &[u64]) -> Result<[u8; H_COL_CHUNK_BYTES], StreamError> {
    if chunk.len() > H_COL_CHUNK_ELEMS {
        return Err(StreamError::Shape);
    }
    let mut out = [0u8; H_COL_CHUNK_BYTES];
    let mut acc: u128 = 0;
    let mut have: u32 = 0;
    let mut pos: usize = 0;
    for i in 0..H_COL_CHUNK_ELEMS {
        let v = if i < chunk.len() {
            if chunk[i] >= Q_STREAM {
                return Err(StreamError::MessageRange);
            }
            chunk[i]
        } else {
            0
        };
        acc |= (v as u128) << have;
        have += STREAM_Q_BITS;
        while have >= 8 {
            out[pos] = acc as u8;
            pos += 1;
            acc >>= 8;
            have -= 8;
        }
    }
    debug_assert_eq!(have, 0);
    debug_assert_eq!(pos, H_COL_CHUNK_BYTES);
    Ok(out)
}

pub fn h_col_leaf_digest(chunk_idx: u32, packed_116: &[u8; H_COL_CHUNK_BYTES]) -> [u8; 32] {
    use sha2::{Digest as _, Sha256};
    let mut h = Sha256::new();
    h.update(H_COL_LEAF_DOMAIN);
    h.update(chunk_idx.to_le_bytes());
    h.update(packed_116);
    h.finalize().into()
}

pub fn h_col_node_digest(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    use sha2::{Digest as _, Sha256};
    let mut h = Sha256::new();
    h.update(H_COL_NODE_DOMAIN);
    h.update(left);
    h.update(right);
    h.finalize().into()
}

/// Level-1 SHA-256 Merkle commitment over one row `h_row` of `H'_W` split into `S = 16` (`116 B` packed
/// 58-bit) chunks, zero-padded to the next power of two. Returns `Err(StreamError::MessageRange)` on
/// any non-canonical residue (`>= Q_STREAM`) instead of panicking.
pub fn h_col_root(h_row: &[u64]) -> Result<[u8; 32], StreamError> {
    use sha2::{Digest as _, Sha256};
    if h_row.is_empty() {
        return Ok(Sha256::digest(H_COL_NODE_DOMAIN).into());
    }
    let n_chunks = h_row.len().div_ceil(H_COL_CHUNK_ELEMS);
    let sz = n_chunks.next_power_of_two();
    let mut nodes = vec![[0u8; 32]; 2 * sz];
    for ci in 0..n_chunks {
        let lo = ci * H_COL_CHUNK_ELEMS;
        let hi = (lo + H_COL_CHUNK_ELEMS).min(h_row.len());
        let packed = pack_h_col_chunk(&h_row[lo..hi])?;
        nodes[sz + ci] = h_col_leaf_digest(ci as u32, &packed);
    }
    for i in (1..sz).rev() {
        nodes[i] = h_col_node_digest(&nodes[2 * i], &nodes[2 * i + 1]);
    }
    Ok(nodes[1])
}

/// Opens chunk `chunk_idx` of `h_row`, returning `(packed_116B, merkle_siblings)` against [`h_col_root`].
/// Returns `None` if `chunk_idx` is out of range or any residue in `h_row` is `>= Q_STREAM`.
pub fn h_col_open_chunk(h_row: &[u64], chunk_idx: u32) -> Option<([u8; H_COL_CHUNK_BYTES], Vec<[u8; 32]>)> {
    if h_row.is_empty() {
        return None;
    }
    let n_chunks = h_row.len().div_ceil(H_COL_CHUNK_ELEMS);
    let ci = chunk_idx as usize;
    if ci >= n_chunks {
        return None;
    }
    let sz = n_chunks.next_power_of_two();
    let mut nodes = vec![[0u8; 32]; 2 * sz];
    let mut target_packed = [0u8; H_COL_CHUNK_BYTES];
    for c in 0..n_chunks {
        let lo = c * H_COL_CHUNK_ELEMS;
        let hi = (lo + H_COL_CHUNK_ELEMS).min(h_row.len());
        let packed = pack_h_col_chunk(&h_row[lo..hi]).ok()?;
        if c == ci {
            target_packed = packed;
        }
        nodes[sz + c] = h_col_leaf_digest(c as u32, &packed);
    }
    for i in (1..sz).rev() {
        nodes[i] = h_col_node_digest(&nodes[2 * i], &nodes[2 * i + 1]);
    }
    let mut siblings = Vec::new();
    let mut idx = sz + ci;
    while idx > 1 {
        siblings.push(nodes[idx ^ 1]);
        idx >>= 1;
    }
    Some((target_packed, siblings))
}

/// Verifies a chunk opening `(packed_116, siblings)` against `root = h_col_root(h_row)`.
pub fn h_col_verify_chunk(
    root: &[u8; 32],
    total_chunks: u32,
    chunk_idx: u32,
    packed_116: &[u8; H_COL_CHUNK_BYTES],
    siblings: &[[u8; 32]],
) -> bool {
    if total_chunks == 0 || chunk_idx >= total_chunks {
        return false;
    }
    let depth = (total_chunks as usize).next_power_of_two().trailing_zeros() as usize;
    if siblings.len() != depth {
        return false;
    }
    let mut cur = h_col_leaf_digest(chunk_idx, packed_116);
    let mut idx = chunk_idx;
    for sib in siblings {
        cur = if (idx & 1) == 0 { h_col_node_digest(&cur, sib) } else { h_col_node_digest(sib, &cur) };
        idx >>= 1;
    }
    &cur == root
}

pub fn h_matrix_leaf_digest(col: u32, col_root: &[u8; 32]) -> [u8; 32] {
    use sha2::{Digest as _, Sha256};
    let mut h = Sha256::new();
    h.update(H_MAT_LEAF_DOMAIN);
    h.update(col.to_le_bytes());
    h.update(col_root);
    h.finalize().into()
}

pub fn h_matrix_node_digest(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    use sha2::{Digest as _, Sha256};
    let mut h = Sha256::new();
    h.update(H_MAT_NODE_DOMAIN);
    h.update(left);
    h.update(right);
    h.finalize().into()
}

/// Level-2 SHA-256 Merkle commitment over all live column roots `col_roots[0..N]` of `H'_W`, zero-padded
/// to the next power of two.
pub fn h_matrix_root(col_roots: &[[u8; 32]]) -> [u8; 32] {
    use sha2::{Digest as _, Sha256};
    if col_roots.is_empty() {
        return Sha256::digest(H_MAT_NODE_DOMAIN).into();
    }
    let sz = col_roots.len().next_power_of_two();
    let mut nodes = vec![[0u8; 32]; 2 * sz];
    for (col, root) in col_roots.iter().enumerate() {
        nodes[sz + col] = h_matrix_leaf_digest(col as u32, root);
    }
    for i in (1..sz).rev() {
        nodes[i] = h_matrix_node_digest(&nodes[2 * i], &nodes[2 * i + 1]);
    }
    nodes[1]
}

/// Opens column `col` against [`h_matrix_root`], returning `(h_col_root[col], merkle_siblings)`.
pub fn h_matrix_open_col(col_roots: &[[u8; 32]], col: u32) -> Option<([u8; 32], Vec<[u8; 32]>)> {
    let ci = col as usize;
    if col_roots.is_empty() || ci >= col_roots.len() {
        return None;
    }
    let sz = col_roots.len().next_power_of_two();
    let mut nodes = vec![[0u8; 32]; 2 * sz];
    for (c, root) in col_roots.iter().enumerate() {
        nodes[sz + c] = h_matrix_leaf_digest(c as u32, root);
    }
    for i in (1..sz).rev() {
        nodes[i] = h_matrix_node_digest(&nodes[2 * i], &nodes[2 * i + 1]);
    }
    let mut siblings = Vec::new();
    let mut idx = sz + ci;
    while idx > 1 {
        siblings.push(nodes[idx ^ 1]);
        idx >>= 1;
    }
    Some((col_roots[ci], siblings))
}

/// Verifies a column root opening `(col_root, siblings)` against `matrix_root = h_matrix_root(col_roots)`.
pub fn h_matrix_verify_col(
    matrix_root: &[u8; 32],
    total_cols: u32,
    col: u32,
    col_root: &[u8; 32],
    siblings: &[[u8; 32]],
) -> bool {
    if total_cols == 0 || col >= total_cols {
        return false;
    }
    let depth = (total_cols as usize).next_power_of_two().trailing_zeros() as usize;
    if siblings.len() != depth {
        return false;
    }
    let mut cur = h_matrix_leaf_digest(col, col_root);
    let mut idx = col;
    for sib in siblings {
        cur = if (idx & 1) == 0 { h_matrix_node_digest(&cur, sib) } else { h_matrix_node_digest(sib, &cur) };
        idx >>= 1;
    }
    &cur == matrix_root
}

/// Build canonical 2-level per-row `Dispute58` KSK Merkle tree (`DPW/KROW/ROW/v1` over `DPW/KSK58/CHUNK/v1`)
/// directly from a batch `StreamSession::upload()` (`m_rows` rows of `ell * n` residues).
pub fn ksk_upload_dispute58_tree(
    upload: &[KskUpload],
) -> Option<(
    hfhss_wire::col_dispute::dispute58::host::MerkleTree58,
    Vec<hfhss_wire::col_dispute::dispute58::host::MerkleTree58>,
    Vec<Vec<[u8; hfhss_wire::col_dispute::dispute58::PACKED58_SUB16_BYTES]>>,
)> {
    let rows: Vec<Vec<u64>> = upload.iter().map(KskUpload::flatten_gadget_major).collect();
    hfhss_wire::col_dispute::dispute58::host::build_ksk58_tree(&rows)
}

/// Canonical 2-level per-row `Dispute58` `ksk_root` over `upload[0..m_rows]`.
pub fn ksk_upload_dispute58_root(upload: &[KskUpload]) -> Option<[u8; 32]> {
    ksk_upload_dispute58_tree(upload).map(|(t, _, _)| t.root())
}

/// The input-independent half of a response: `M_sess = H' vec(ksk_b) mod q` for every row (live coefficients
/// are read by [`StreamServerLayer::apply_prestaged_scan`]) and the public `A_1, A_2`.
pub struct PrestagedMask {
    rows: usize,
    blocks: usize,
    /// `rows x blocks x n`.
    m: Vec<u64>,
    pub public: StreamMaskPublic,
}

impl PrestagedMask {
    pub fn rows(&self) -> usize {
        self.rows
    }

    /// Live `rows x n_cols` prestaged mask slice `M_sess[t][j]` for `j < n_cols`.
    pub fn live_mask(&self, n_cols: usize, n: usize) -> Vec<u64> {
        let mut out = Vec::with_capacity(self.rows * n_cols);
        for t in 0..self.rows {
            for j in 0..n_cols {
                out.push(self.m[t * self.blocks * n + j]);
            }
        }
        out
    }
}

/// Evaluates the exact public packing adjoint `c[t][l] = (H'_W^T * rhos[t])[l]` over `Z_{Q_STREAM}`
/// for any list of public column-space vectors `rhos` (each of length `lp.n_cols`, zero secret state!).
pub fn public_packing_adjoint(lp: &StreamLayerParams, w: &IntWeight, rhos: &[Vec<u64>]) -> Result<Vec<Vec<Vec<u64>>>, StreamError> {
    let p = &lp.params;
    p.validate()?;
    if weight_digest_i8(&w.w, w.k, w.n) != lp.w_digest
        || w.k != lp.k
        || w.n != lp.n_cols
        || rhos.is_empty()
        || rhos.iter().any(|r| r.len() != lp.n_cols || r.iter().any(|&v| v >= Q_STREAM))
    {
        return Err(StreamError::Shape);
    }
    let n = p.n;
    let eng = Engine::new(p, &lp.seed, lp.layer, w);
    Ok(eng.packing_adjoint(lp.n_cols, rhos.len(), |jb| {
        let (lo, hi) = (jb * n, ((jb + 1) * n).min(lp.n_cols));
        rhos.iter()
            .map(|r| {
                let mut v = vec![0u64; n];
                v[..hi - lo].copy_from_slice(&r[lo..hi]);
                v
            })
            .collect()
    }))
}

/// Miner state for one registered weight: the public record. No hint, no secret.
pub struct StreamServerLayer {
    pub public: StreamLayerParams,
}

impl StreamServerLayer {
    /// Register a weight: one streaming pass over the blocks to fix `A_1, A_2` and their digest. Nothing is kept.
    pub fn setup(params: &StreamParams, seed: &Digest, layer: u64, w: &IntWeight, max_rows: usize) -> Result<(Self, StreamMaskPublic), StreamError> {
        Ok(Self::setup_layers(params, seed, &[(layer, w)], max_rows)?.pop().expect("one layer"))
    }

    /// [`Self::setup`] for many `(layer, weight)` registrations at once: the public chains of all their blocks
    /// share the machine.
    pub fn setup_layers(params: &StreamParams, seed: &Digest, layers: &[(u64, &IntWeight)], max_rows: usize) -> Result<Vec<(Self, StreamMaskPublic)>, StreamError> {
        params.validate()?;
        let engines: Vec<Engine> = layers.iter().map(|&(layer, w)| Engine::new(params, seed, layer, w)).collect();
        let mut masks: Vec<StreamMaskPublic> = layers
            .iter()
            .map(|&(_, w)| StreamMaskPublic { a1: Vec::with_capacity(params.blocks(w.n)), a2: Vec::with_capacity(params.blocks(w.n)) })
            .collect();
        for_layer_blocks(&engines, false, |li, _, bc| {
            let [x1, x2] = bc.a;
            masks[li].a1.push(x1);
            masks[li].a2.push(x2);
        });
        layers
            .iter()
            .zip(masks)
            .map(|(&(layer, w), mask)| {
                let digest = mask_public_digest(params, seed, layer, &weight_digest_i8(&w.w, w.k, w.n), &mask.a1, &mask.a2);
                let public = StreamLayerParams::derive(params, seed, layer, w, max_rows, digest)?;
                Ok((Self { public }, mask))
            })
            .collect()
    }

    /// [`Self::setup_layers`] driven by an external pipelined block-input producer (e.g. Vulkan GPU).
    pub(crate) fn setup_layers_pipelined<E, P>(
        params: &StreamParams,
        seed: &Digest,
        layers: &[(u64, &IntWeight)],
        max_rows: usize,
        max_batch: usize,
        produce: P,
    ) -> Result<Vec<(Self, StreamMaskPublic)>, E>
    where
        E: From<StreamError>,
        P: FnMut(&[(usize, usize)]) -> Result<Vec<[Vec<u64>; 2]>, E>,
    {
        params.validate().map_err(E::from)?;
        let engines: Vec<Engine> = layers.iter().map(|&(_, w)| Engine::new_for_chains(params, seed, w)).collect();
        let units: Vec<(usize, usize)> =
            engines.iter().enumerate().flat_map(|(li, e)| (0..e.p.blocks(e.w.n)).map(move |jb| (li, jb))).collect();
        let mut masks: Vec<StreamMaskPublic> = layers
            .iter()
            .map(|&(_, w)| StreamMaskPublic { a1: Vec::with_capacity(params.blocks(w.n)), a2: Vec::with_capacity(params.blocks(w.n)) })
            .collect();
        let results = for_units_pipelined(&engines, &units, false, max_batch, produce, |_, _, bc| bc.a)?;
        for (li, _, [x1, x2]) in results {
            masks[li].a1.push(x1);
            masks[li].a2.push(x2);
        }
        layers
            .iter()
            .zip(masks)
            .map(|(&(layer, w), mask)| {
                let digest = mask_public_digest(params, seed, layer, &weight_digest_i8(&w.w, w.k, w.n), &mask.a1, &mask.a2);
                let public = StreamLayerParams::derive(params, seed, layer, w, max_rows, digest).map_err(E::from)?;
                Ok((Self { public }, mask))
            })
            .collect()
    }

    fn check_upload(&self, upload: &[KskUpload]) -> bool {
        let p = &self.public.params;
        upload.iter().all(|u| u.b.len() == p.ell && u.b.iter().all(|b| b.len() == p.n && b.iter().all(|&v| v < Q_STREAM)))
    }

    /// **Input-independent wavefront stage.** `M_sess = H'_W vec(ksk_b) mod q` for every row and block, plus the
    /// public `A_1, A_2`. It reads only `(seed, W, upload)`: it can run as soon as the session key is uploaded,
    /// before any activation or query exists.
    pub fn prestage_mask(&self, w: &IntWeight, upload: &[KskUpload]) -> Result<PrestagedMask, StreamError> {
        Ok(Self::prestage_masks(&[(self, w)], upload)?.pop().expect("one layer"))
    }

    /// [`Self::prestage_mask`] for every layer a session will meet (one forward pass), in one pass: the public
    /// chains of all their blocks share the machine and the session key is transformed
    /// once. All layers must share `StreamParams`.
    pub fn prestage_masks(layers: &[(&Self, &IntWeight)], upload: &[KskUpload]) -> Result<Vec<PrestagedMask>, StreamError> {
        let Some(&(first, _)) = layers.first() else { return Ok(Vec::new()) };
        let p = first.public.params;
        for &(l, w) in layers {
            if l.public.params != p || !l.check_upload(upload) || w.k != l.public.k || w.n != l.public.n_cols {
                return Err(StreamError::Shape);
            }
        }
        let engines: Vec<Engine> = layers.iter().map(|&(l, w)| Engine::new(&p, &l.public.seed, l.public.layer, w)).collect();
        let keys = engines[0].key_slots(upload);
        let mut out: Vec<PrestagedMask> = layers
            .iter()
            .map(|&(l, _)| {
                let blocks = l.public.blocks();
                PrestagedMask {
                    rows: upload.len(),
                    blocks,
                    m: vec![0u64; upload.len() * blocks * p.n],
                    public: StreamMaskPublic { a1: Vec::with_capacity(blocks), a2: Vec::with_capacity(blocks) },
                }
            })
            .collect();
        for_layer_blocks(&engines, true, |li, jb, bc| {
            let pre = &mut out[li];
            for (t, b) in engines[li].pack_rows(&bc, &keys).iter().enumerate() {
                pre.m[(t * pre.blocks + jb) * p.n..(t * pre.blocks + jb + 1) * p.n].copy_from_slice(b);
            }
            let [x1, x2] = bc.a;
            pre.public.a1.push(x1);
            pre.public.a2.push(x2);
        });
        Ok(out)
    }

    /// [`Self::prestage_masks`] driven by an external pipelined block-input producer (e.g. Vulkan GPU).
    pub(crate) fn prestage_masks_pipelined<E, P>(
        layers: &[(&Self, &IntWeight)],
        upload: &[KskUpload],
        max_batch: usize,
        produce: P,
    ) -> Result<Vec<PrestagedMask>, E>
    where
        E: From<StreamError>,
        P: FnMut(&[(usize, usize)]) -> Result<Vec<[Vec<u64>; 2]>, E>,
    {
        let Some(&(first, _)) = layers.first() else { return Ok(Vec::new()) };
        let p = first.public.params;
        for &(l, w) in layers {
            if l.public.params != p || !l.check_upload(upload) || w.k != l.public.k || w.n != l.public.n_cols {
                return Err(E::from(StreamError::Shape));
            }
        }
        let engines: Vec<Engine> = layers.iter().map(|&(l, w)| Engine::new_for_chains(&p, &l.public.seed, w)).collect();
        let units: Vec<(usize, usize)> =
            engines.iter().enumerate().flat_map(|(li, e)| (0..e.p.blocks(e.w.n)).map(move |jb| (li, jb))).collect();
        let keys = engines[0].key_slots(upload);
        let mut out: Vec<PrestagedMask> = layers
            .iter()
            .map(|&(l, _)| {
                let blocks = l.public.blocks();
                PrestagedMask {
                    rows: upload.len(),
                    blocks,
                    m: vec![0u64; upload.len() * blocks * p.n],
                    public: StreamMaskPublic { a1: Vec::with_capacity(blocks), a2: Vec::with_capacity(blocks) },
                }
            })
            .collect();
        let results = for_units_pipelined(&engines, &units, true, max_batch, produce, |li, _, bc| {
            let rows_packed = engines[li].pack_rows(&bc, &keys);
            (bc.a, rows_packed)
        })?;
        for (li, jb, ([x1, x2], rows_packed)) in results {
            let pre = &mut out[li];
            for (t, b) in rows_packed.iter().enumerate() {
                pre.m[(t * pre.blocks + jb) * p.n..(t * pre.blocks + jb + 1) * p.n].copy_from_slice(b);
            }
            pre.public.a1.push(x1);
            pre.public.a2.push(x2);
        }
        Ok(out)
    }

    /// The scan of a query, `Y = B_in W mod q`; `None` for a query of another layer or shape or with an entry
    /// outside `[-q/2, q/2]`.
    pub fn scan(&self, w: &IntWeight, query: &StreamQuery) -> Option<Vec<u64>> {
        if query.k != w.k || query.layer != self.public.layer || query.b.len() != query.rows * w.k
            || query.b.iter().any(|&v| v.unsigned_abs() > Q_STREAM / 2)
        {
            return None;
        }
        Some(scan_mod_q(&query.b, w, query.rows))
    }

    /// **Critical-path stage.** Scan `Y = B_in W` and add the prestaged mask: `b* = Y + M_sess mod q` on the live
    /// coefficients. No NTT and no key material on this path. `Y` stays in the returned [`ScanRecord`]; the
    /// response carries only `b*` and the Merkle root of `Y`.
    pub fn apply_prestaged_scan(&self, w: &IntWeight, query: &StreamQuery, pre: &PrestagedMask) -> Option<(StreamResponse, ScanRecord)> {
        let p = &self.public.params;
        if pre.rows != query.rows || pre.blocks != self.public.blocks() {
            return None;
        }
        let y = self.scan(w, query)?;
        let mut b_star = Vec::with_capacity(query.rows * w.n);
        for t in 0..query.rows {
            for j in 0..w.n {
                b_star.push(addq(y[t * w.n + j], pre.m[t * pre.blocks * p.n + j]));
            }
        }
        let record = ScanRecord::new(self.public.query_context(query.rows), query.rows, w.n, y);
        let resp = StreamResponse { rows: query.rows, n_cols: w.n, b_star, y_root: record.root() };
        Some((resp, record))
    }

    /// Prestage and scan in one call.
    pub fn respond(&self, w: &IntWeight, query: &StreamQuery, upload: &[KskUpload]) -> Option<(StreamResponse, ScanRecord, StreamMaskPublic)> {
        if upload.len() != query.rows {
            return None;
        }
        let pre = self.prestage_mask(w, upload).ok()?;
        let (resp, record) = self.apply_prestaged_scan(w, query, &pre)?;
        Some((resp, record, pre.public))
    }
}

/// Wall-clock split of one block of one layer, in milliseconds.
#[derive(Clone, Copy, Debug, Default)]
pub struct BlockPhaseMs {
    /// The `n` mask spectra `f'_i^ = n^{-1} A W` of the block: the hint of `n` output columns, in slots.
    pub mask_polys: f64,
    /// `W_k^+, W_k^-` for every Horner step, in slots.
    pub chain_inputs: f64,
    /// Both public Horner chains (in parallel), digit spectra kept.
    pub chains: f64,
    /// The unrolled session sum `H' vec(ksk_b)` of every uploaded row.
    pub rows: f64,
}

impl StreamServerLayer {
    /// Time the phases of block `jb` for `upload` (benchmarks).
    #[doc(hidden)]
    pub fn block_phase_ms(&self, w: &IntWeight, jb: usize, upload: &[KskUpload]) -> BlockPhaseMs {
        use std::time::Instant;
        let p = &self.public.params;
        let eng = Engine::new(p, &self.public.seed, self.public.layer, w);
        let keys = eng.key_slots(upload);
        let t = Instant::now();
        let f = eng.mask_spectra(jb);
        let mask_polys = t.elapsed().as_secs_f64() * 1e3;
        let t = Instant::now();
        let inputs = eng.chain_inputs_hat(&f);
        drop(f);
        let chain_inputs = t.elapsed().as_secs_f64() * 1e3;
        let t = Instant::now();
        let team = chain_team_size(p.n, p.ell, 2);
        let mut ch = par_map(2, |c| eng.chain_with_team(c, &inputs[c], true, team)).into_iter();
        let ((a1, d1), (a2, d2)) = (ch.next().expect("plus"), ch.next().expect("minus"));
        let bc = BlockChains { a: [a1, a2], d: [d1, d2] };
        let chains = t.elapsed().as_secs_f64() * 1e3;
        let t = Instant::now();
        let _ = eng.pack_rows(&bc, &keys);
        BlockPhaseMs { mask_polys, chain_inputs, chains, rows: t.elapsed().as_secs_f64() * 1e3 }
    }
}

// ---------------------------------------------------------------------------------------------------------
// Direct pre-decrypt sketch
// ---------------------------------------------------------------------------------------------------------

/// White-box sketch of the whole response map `(B_in, ksk_b) -> b*`, which is linear over `Z_q` with public
/// coefficients: `b* = B_in W + H' vec(ksk_b)`. For `tau` field probes `rho_t` over the `n_cols` live output
/// coefficients it stores `u_t = W rho_t` (`K` residues) and `c_t = H'^T rho_t` (`ell` ring elements), so
///
/// `<rho_t, b*> = <u_t, B_in> + <c_t, ksk_b>`
///
/// is checked from the client's own query and upload and the response alone: no weight, no `H'`, no `Y`. A wrong
/// `b*` passes one probe with probability `1 / q`. The probes are drawn independently of every secret and the
/// check reads none.
pub(crate) struct DirectStreamProbes {
    pub(crate) rho_seed: Digest,
    /// `rho[t][j]` for the `n_cols` live columns (derived from `rho_seed`).
    pub(crate) rho: Vec<Vec<u64>>,
    /// `u[t][k]`: `sum_j W[k][j] rho_t[j] mod q`.
    pub(crate) u: Vec<Vec<u64>>,
    /// `c[t][l]`: the adjoint image of probe `t` on key polynomial `l`.
    pub(crate) c: Vec<Vec<Vec<u64>>>,
}

impl Zeroize for DirectStreamProbes {
    fn zeroize(&mut self) {
        crate::c127_ctct_lora::zeroize_slice(&mut self.rho_seed, 0u8);
        for r in &mut self.rho {
            crate::c127_ctct_lora::zeroize_slice(r, 0u64);
        }
        for u in &mut self.u {
            crate::c127_ctct_lora::zeroize_slice(u, 0u64);
        }
        for ct in &mut self.c {
            for cl in ct {
                crate::c127_ctct_lora::zeroize_slice(cl, 0u64);
            }
        }
    }
}

impl Drop for DirectStreamProbes {
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl ZeroizeOnDrop for DirectStreamProbes {}

pub struct DirectStreamSketch {
    params: StreamParams,
    layer: u64,
    k: usize,
    n_cols: usize,
    tau_count: usize,
    pub(crate) probes_inner: RwLock<DirectStreamProbes>,
    /// Set by the first relation failure. Every later [`Self::verify_row`] refuses and all probe
    /// secrets in `probes_inner` are immediately zeroized in heap RAM.
    retired: AtomicBool,
}

impl Zeroize for DirectStreamSketch {
    fn zeroize(&mut self) {
        self.retired.store(true, Ordering::SeqCst);
        match self.probes_inner.get_mut() {
            Ok(g) => g.zeroize(),
            Err(e) => e.into_inner().zeroize(),
        }
    }
}

impl Drop for DirectStreamSketch {
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl ZeroizeOnDrop for DirectStreamSketch {}

/// Probe `t`, block `jb`, as residues mod `q`; `0` on the padding columns `>= n_cols`.
fn rho_block(seed: &Digest, p: &StreamParams, layer: u64, t: usize, jb: usize, n_cols: usize) -> Vec<u64> {
    let mut h = Ts::new(ds::FREIVALDS);
    h.absorb(seed).absorb(STREAM_TAG_PROBE).absorb_u64(layer).absorb_u64(t as u64).absorb_u64(jb as u64);
    let mut st = h.reader();
    (0..p.n).map(|c| { let v = st.next_below(Q_STREAM); if jb * p.n + c < n_cols { v } else { 0 } }).collect()
}

fn rho_live(seed: &Digest, p: &StreamParams, layer: u64, t: usize, n_cols: usize) -> Vec<u64> {
    let mut out = Vec::with_capacity(n_cols);
    for jb in 0..n_cols.div_ceil(p.n) {
        out.extend_from_slice(&rho_block(seed, p, layer, t, jb, n_cols)[..p.n.min(n_cols - jb * p.n)]);
    }
    out
}

/// `sum a_i b_i mod q` for canonical residues (runtime-dispatched AVX-512F / AVX2 / ASIMD 29-bit limb MAC).
fn dot_q(a: &[u64], b: &[u64]) -> u64 {
    ntt_q_simd::dot_q(a, b)
}

/// `sum u_i b_i mod q` for residues `u` and signed `b` (runtime-dispatched SIMD with branchless range fallback).
fn dot_q_signed(u: &[u64], b: &[i64]) -> u64 {
    ntt_q_simd::dot_q_signed(u, b)
}

/// `u = W rho mod q` for one live probe (`W` is `k x n_cols`, row-major; runtime-dispatched SIMD `i8 * u64`).
fn scan_image(w: &IntWeight, rho: &[u64]) -> Vec<u64> {
    par_map(w.k, |k| ntt_q_simd::dot_q_i8(&w.w[k * w.n..(k + 1) * w.n], rho))
}

impl DirectStreamSketch {
    /// Build from `W` by running the adjoint of the packing map once per block. `entropy` picks the probes.
    pub fn build(lp: &StreamLayerParams, w: &IntWeight, entropy: &SeedSource) -> Result<Self, StreamError> {
        Self::build_tau(lp, w, entropy, STREAM_SKETCH_TAU)
    }

    pub fn build_tau(lp: &StreamLayerParams, w: &IntWeight, entropy: &SeedSource, tau_probes: usize) -> Result<Self, StreamError> {
        let p = &lp.params;
        lp.check_ranges()?;
        if weight_digest_i8(&w.w, w.k, w.n) != lp.w_digest || w.k != lp.k || w.n != lp.n_cols
            || !(STREAM_MIN_SKETCH_TAU..=64).contains(&tau_probes)
        {
            return Err(StreamError::Weight);
        }
        let rho_seed = Zeroizing::new(entropy.draw(b"dark-pouw/stream-reinspire/sketch"));
        let eng = Engine::new(p, &lp.seed, lp.layer, w);
        let c = eng.packing_adjoint(lp.n_cols, tau_probes, |jb| {
            (0..tau_probes).map(|t| rho_block(&rho_seed, p, lp.layer, t, jb, lp.n_cols)).collect()
        });
        Ok(Self::with_probes(p, *rho_seed, lp, w, c))
    }

    pub(crate) fn new_internal(
        params: StreamParams,
        rho_seed: Digest,
        layer: u64,
        k: usize,
        n_cols: usize,
        rho: Vec<Vec<u64>>,
        u: Vec<Vec<u64>>,
        c: Vec<Vec<Vec<u64>>>,
        retired: bool,
    ) -> Self {
        let tau_count = c.len();
        let mut inner = DirectStreamProbes { rho_seed, rho, u, c };
        if retired {
            inner.zeroize();
        }
        Self {
            params,
            layer,
            k,
            n_cols,
            tau_count,
            probes_inner: RwLock::new(inner),
            retired: AtomicBool::new(retired),
        }
    }

    fn retire_and_zeroize(&self) {
        self.retired.store(true, Ordering::SeqCst);
        let mut g = self.probes_inner.write().unwrap_or_else(|e| e.into_inner());
        g.zeroize();
    }

    /// Assemble from `c`: derive the live probes from `rho_seed` and `u_t = W rho_t`.
    fn with_probes(p: &StreamParams, rho_seed: Digest, lp: &StreamLayerParams, w: &IntWeight, c: Vec<Vec<Vec<u64>>>) -> Self {
        let rho: Vec<Vec<u64>> = (0..c.len()).map(|t| rho_live(&rho_seed, p, lp.layer, t, lp.n_cols)).collect();
        let u: Vec<Vec<u64>> = rho.iter().map(|r| scan_image(w, r)).collect();
        Self::new_internal(*p, rho_seed, lp.layer, lp.k, lp.n_cols, rho, u, c, false)
    }

    /// The images `(u_t, c_t)` of explicit live probes `probes[t]` (`n_cols` residues each), with no seed. Both
    /// maps are `F_q`-linear in the probe, so a holder of a Shamir share of the probes returns a share of the
    /// images: a threshold of shard enclaves can build a sketch none of them can read.
    pub fn probe_images(
        lp: &StreamLayerParams,
        w: &IntWeight,
        probes: &[Vec<u64>],
    ) -> Result<(Vec<Vec<u64>>, Vec<Vec<Vec<u64>>>), StreamError> {
        let p = &lp.params;
        lp.check_ranges()?;
        if weight_digest_i8(&w.w, w.k, w.n) != lp.w_digest || w.k != lp.k || w.n != lp.n_cols {
            return Err(StreamError::Weight);
        }
        if probes.len() < STREAM_MIN_SKETCH_TAU
            || probes.len() > 64
            || probes.iter().any(|r| r.len() != lp.n_cols || r.iter().any(|&v| v >= Q_STREAM))
        {
            return Err(StreamError::Shape);
        }
        let eng = Engine::new(p, &lp.seed, lp.layer, w);
        let c = eng.packing_adjoint(lp.n_cols, probes.len(), |jb| {
            let (lo, hi) = (jb * p.n, ((jb + 1) * p.n).min(lp.n_cols));
            probes
                .iter()
                .map(|r| {
                    let mut block = vec![0u64; p.n];
                    block[..hi - lo].copy_from_slice(&r[lo..hi]);
                    block
                })
                .collect()
        });
        Ok((probes.iter().map(|r| scan_image(w, r)).collect(), c))
    }

    /// Wire size of the serialized sketch (excluding the layer record): every probe, its packing image
    /// and its scan image at `STREAM_Q_BITS` (58) bits per residue, plus the 32-byte probe seed.
    pub fn state_bytes(&self) -> usize {
        32 + (self.tau_count * (self.params.ell * self.params.n + self.k + self.n_cols) * STREAM_Q_BITS as usize).div_ceil(8)
    }

    pub fn probes(&self) -> usize {
        self.tau_count
    }

    /// Whether a relation failure has permanently disabled this sketch.
    pub fn is_retired(&self) -> bool {
        self.retired.load(Ordering::SeqCst)
    }

    /// `<rho, b*> = <u, B_in> + <c, ksk_b>` for every probe, for one row. Reads no secret. The first failure of
    /// the relation retires the sketch for good and zeroizes all probe material in RAM; a shape mismatch does not.
    pub fn verify_row(&self, lp: &StreamLayerParams, b_in: &[i64], b_star: &[u64], ksk: &KskUpload) -> bool {
        let (p, n) = (&self.params, self.params.n);
        if self.tau_count < STREAM_MIN_SKETCH_TAU
            || lp.layer != self.layer || lp.params != *p || lp.k != self.k || lp.n_cols != self.n_cols
            || b_in.len() != self.k || b_star.len() != self.n_cols
            || ksk.b.len() != p.ell || ksk.b.iter().any(|b| b.len() != n || b.iter().any(|&v| v >= Q_STREAM))
            || b_star.iter().any(|&v| v >= Q_STREAM)
        {
            return false;
        }
        if self.is_retired() {
            return false;
        }
        let ok = {
            let g = self.probes_inner.read().unwrap_or_else(|e| e.into_inner());
            if self.is_retired() {
                return false;
            }
            if g.c.len() == 2 {
                let (lhs0, lhs1) = ntt_q_simd::dot_q_pair(&g.rho[0], &g.rho[1], b_star);
                let (mut rhs0, mut rhs1) = ntt_q_simd::dot_q_signed_pair(&g.u[0], &g.u[1], b_in);
                for l in 0..p.ell {
                    let (c0, c1) = ntt_q_simd::dot_q_pair(&g.c[0][l], &g.c[1][l], &ksk.b[l]);
                    rhs0 = addq(rhs0, c0);
                    rhs1 = addq(rhs1, c1);
                }
                std::hint::black_box((lhs0 ^ rhs0) | (lhs1 ^ rhs1)) == 0
            } else if g.c.len() == 3 {
                let (lhs0, lhs1) = ntt_q_simd::dot_q_pair(&g.rho[0], &g.rho[1], b_star);
                let lhs2 = dot_q(&g.rho[2], b_star);
                let (mut rhs0, mut rhs1) = ntt_q_simd::dot_q_signed_pair(&g.u[0], &g.u[1], b_in);
                let mut rhs2 = dot_q_signed(&g.u[2], b_in);
                for l in 0..p.ell {
                    let (c0, c1) = ntt_q_simd::dot_q_pair(&g.c[0][l], &g.c[1][l], &ksk.b[l]);
                    let c2 = dot_q(&g.c[2][l], &ksk.b[l]);
                    rhs0 = addq(rhs0, c0);
                    rhs1 = addq(rhs1, c1);
                    rhs2 = addq(rhs2, c2);
                }
                ct_eq_3(lhs0, rhs0, lhs1, rhs1, lhs2, rhs2)
            } else {
                let mut diff = 0u64;
                for t in 0..g.c.len() {
                    let lhs = dot_q(&g.rho[t], b_star);
                    let mut rhs = dot_q_signed(&g.u[t], b_in);
                    for l in 0..p.ell {
                        rhs = addq(rhs, dot_q(&g.c[t][l], &ksk.b[l]));
                    }
                    diff |= lhs ^ rhs;
                }
                std::hint::black_box(diff) == 0
            }
        };
        if !ok {
            self.retire_and_zeroize();
        }
        ok
    }
}

// ---------------------------------------------------------------------------------------------------------
// Portable sketch bundle
// ---------------------------------------------------------------------------------------------------------

/// Why a serialized bundle was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BundleError {
    Truncated,
    Magic,
    TrailingBytes,
    /// A field is out of its range (residue `>= q`, `delta_bits`, shape, profile, parameters).
    Invalid,
    /// The domain-separated full-body integrity digest does not match the decoded bytes.
    Integrity,
    /// The sketch has retired: persisting it would let a reload forget the failure.
    Retired,
}

/// A layer record with its direct sketch: all a thin client needs to verify a layer's responses, without the
/// weights. **Private to its client or exporter**: the sketch carries probes `(u, c)` whose secrecy is the
/// soundness of the check; each client generates its own `rho_seed` and never hands the bundle to the miner. Canonical little-endian encoding; [`Self::decode`] accepts exactly the output of [`Self::encode`].
/// The header carries the sketch's retired flag, so a round trip cannot re-arm a sketch that failed a relation.
pub struct SketchBundle {
    pub layer: StreamLayerParams,
    pub sketch: DirectStreamSketch,
}

/// Six magic bytes, then one flags byte (bit 0: the sketch has retired) and one zero byte.
const BUNDLE_MAGIC: &[u8; 6] = b"HFSKB\x03";
const BUNDLE_INTEGRITY_DOMAIN: &[u8] = b"dark-pouw/stream-reinspire/bundle-integrity/v1";
const SKETCH_INTEGRITY_BYTES: usize = 32;

fn sketch_body_digest(domain: &[u8], body: &[u8]) -> Digest {
    let mut h = Ts::new(ds::FREIVALDS);
    h.absorb_u64(domain.len() as u64).absorb(domain).absorb_u64(body.len() as u64).absorb(body);
    h.digest()
}

fn verify_sketch_body(domain: &[u8], bytes: &[u8]) -> Result<(), BundleError> {
    let body_len = bytes.len().checked_sub(SKETCH_INTEGRITY_BYTES).ok_or(BundleError::Truncated)?;
    let (body, tag) = bytes.split_at(body_len);
    if sketch_body_digest(domain, body).as_slice() != tag {
        return Err(BundleError::Integrity);
    }
    Ok(())
}

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], BundleError> {
        if self.0.len() < n {
            return Err(BundleError::Truncated);
        }
        let (a, b) = self.0.split_at(n);
        self.0 = b;
        Ok(a)
    }

    fn u64(&mut self) -> Result<u64, BundleError> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().map_err(|_| BundleError::Truncated)?))
    }

    fn u32(&mut self) -> Result<u32, BundleError> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().map_err(|_| BundleError::Truncated)?))
    }

    fn digest(&mut self) -> Result<Digest, BundleError> {
        self.take(32)?.try_into().map_err(|_| BundleError::Truncated)
    }
}

fn profile_tag(p: &StreamParams) -> u8 {
    match p.profile() {
        None => 0,
        Some(StreamReinsPireProfile::Everyday80) => 1,
        Some(StreamReinsPireProfile::Standard128) => 2,
        Some(StreamReinsPireProfile::Std128L127) => 3,
    }
}

/// Canonical little-endian layer record: ring parameters and profile, `seed`, shape, window, digests.
fn encode_layer_record(lp: &StreamLayerParams, o: &mut Vec<u8>) {
    for v in [lp.params.n as u32, lp.params.q_bits, lp.params.z_bits, lp.params.ell as u32] {
        o.extend_from_slice(&v.to_le_bytes());
    }
    o.push(profile_tag(&lp.params));
    o.extend_from_slice(&lp.seed);
    for v in [lp.layer, lp.k as u64, lp.n_cols as u64] {
        o.extend_from_slice(&v.to_le_bytes());
    }
    o.extend_from_slice(&lp.delta_bits.to_le_bytes());
    for v in [lp.msg_abs_max as u64, lp.col_l1_max, lp.col_l2sq_max, lp.max_rows as u64, lp.noise_bound] {
        o.extend_from_slice(&v.to_le_bytes());
    }
    o.extend_from_slice(&lp.w_digest);
    o.extend_from_slice(&lp.mask_digest);
}

/// Strict inverse of [`encode_layer_record`]: re-validates the parameters, profile, shape and window.
fn decode_layer_record(r: &mut Reader<'_>) -> Result<StreamLayerParams, BundleError> {
    let (n, q_bits, z_bits, ell) = (r.u32()? as usize, r.u32()?, r.u32()?, r.u32()? as usize);
    let profile = match r.take(1)?[0] {
        0 => None,
        1 => Some(StreamReinsPireProfile::Everyday80),
        2 => Some(StreamReinsPireProfile::Standard128),
        3 => Some(StreamReinsPireProfile::Std128L127),
        _ => return Err(BundleError::Invalid),
    };
    if !(n.is_power_of_two() && (4..=STREAM_RING_N_MAX).contains(&n)) {
        return Err(BundleError::Invalid);
    }
    let params = StreamParams { n, q_bits, z_bits, ell, profile };
    if profile.is_some_and(|pr| pr.params() != params) || params.validate().is_err() {
        return Err(BundleError::Invalid);
    }
    let seed = r.digest()?;
    let (layer, k, n_cols) = (r.u64()?, r.u64()? as usize, r.u64()? as usize);
    let delta_bits = r.u32()?;
    let (msg, l1, l2, max_rows, noise_bound) = (r.u64()?, r.u64()?, r.u64()?, r.u64()? as usize, r.u64()?);
    let (w_digest, mask_digest) = (r.digest()?, r.digest()?);
    if msg > i64::MAX as u64 {
        return Err(BundleError::Invalid);
    }
    let lp = StreamLayerParams {
        params, seed, layer, k, n_cols, delta_bits, msg_abs_max: msg as i64, col_l1_max: l1, col_l2sq_max: l2, max_rows,
        w_digest, mask_digest, noise_bound,
    };
    lp.check_ranges().map_err(|_| BundleError::Invalid)?;
    Ok(lp)
}

impl SketchBundle {
    pub fn new(layer: StreamLayerParams, sketch: DirectStreamSketch) -> Self {
        Self { layer, sketch }
    }

    pub fn encode(&self) -> Vec<u8> {
        let (lp, sk) = (&self.layer, &self.sketch);
        let g = sk.probes_inner.read().unwrap_or_else(|e| e.into_inner());
        let mut o = Vec::new();
        o.extend_from_slice(BUNDLE_MAGIC);
        o.extend_from_slice(&[sk.is_retired() as u8, 0]);
        encode_layer_record(lp, &mut o);
        o.extend_from_slice(&lp.digest());
        o.extend_from_slice(&g.rho_seed);
        o.extend_from_slice(&(sk.tau_count as u32).to_le_bytes());
        let flat_c: Vec<u64> = g.c.iter().flatten().flatten().copied().collect();
        o.extend_from_slice(&pack_bits(&flat_c, STREAM_Q_BITS));
        let flat_rho: Vec<u64> = g.rho.iter().flatten().copied().collect();
        o.extend_from_slice(&pack_bits(&flat_rho, STREAM_Q_BITS));
        let flat_u: Vec<u64> = g.u.iter().flatten().copied().collect();
        o.extend_from_slice(&pack_bits(&flat_u, STREAM_Q_BITS));
        let tag = sketch_body_digest(BUNDLE_INTEGRITY_DOMAIN, &o);
        o.extend_from_slice(&tag);
        o
    }

    /// Strict decode with a full-body integrity check. The layer record is re-validated (`params`, window
    /// and noise fields); pin [`StreamLayerParams::digest`] out of band to bind it to a registered layer.
    /// All probe-derived allocations come after the encoded body length has bounded `tau * n_cols`.
    pub fn decode(bytes: &[u8]) -> Result<Self, BundleError> {
        let mut r = Reader(bytes);
        let head = r.take(8)?;
        if head[..6] != BUNDLE_MAGIC[..] || head[7] != 0 {
            return Err(BundleError::Magic);
        }
        let retired = match head[6] {
            0 => false,
            1 => true,
            _ => return Err(BundleError::Invalid),
        };
        let lp = decode_layer_record(&mut r)?;
        let (params, layer, k, n_cols, ell, n) = (lp.params, lp.layer, lp.k, lp.n_cols, lp.params.ell, lp.params.n);
        let encoded_layer_digest = r.digest()?;
        let rho_seed = r.digest()?;
        let tau_probes = r.u32()? as usize;
        if !(STREAM_MIN_SKETCH_TAU..=64).contains(&tau_probes) {
            return Err(BundleError::Invalid);
        }
        let packed_bytes = |count: usize| {
            count.checked_mul(STREAM_Q_BITS as usize).map(|bits| bits.div_ceil(8)).ok_or(BundleError::Invalid)
        };
        let c_len = tau_probes.checked_mul(ell).and_then(|v| v.checked_mul(n)).ok_or(BundleError::Invalid)?;
        let rho_len = tau_probes.checked_mul(n_cols).ok_or(BundleError::Invalid)?;
        let u_len = tau_probes.checked_mul(k).ok_or(BundleError::Invalid)?;
        let expected_min_bytes = packed_bytes(c_len)?
            .checked_add(packed_bytes(rho_len)?)
            .and_then(|v| v.checked_add(packed_bytes(u_len).ok()?))
            .and_then(|v| v.checked_add(SKETCH_INTEGRITY_BYTES))
            .ok_or(BundleError::Invalid)?;
        if r.0.len() < expected_min_bytes {
            return Err(BundleError::Truncated);
        }
        if r.0.len() > expected_min_bytes {
            return Err(BundleError::TrailingBytes);
        }
        verify_sketch_body(BUNDLE_INTEGRITY_DOMAIN, bytes)?;
        if encoded_layer_digest != lp.digest() {
            return Err(BundleError::Invalid);
        }
        let flat_c = unpack_bits(r.take(packed_bytes(c_len)?)?, STREAM_Q_BITS, c_len).ok_or(BundleError::Invalid)?;
        let flat_rho = unpack_bits(r.take(packed_bytes(rho_len)?)?, STREAM_Q_BITS, rho_len).ok_or(BundleError::Invalid)?;
        let flat_u = unpack_bits(r.take(packed_bytes(u_len)?)?, STREAM_Q_BITS, u_len).ok_or(BundleError::Invalid)?;
        r.take(SKETCH_INTEGRITY_BYTES)?;
        if !r.0.is_empty() {
            return Err(BundleError::TrailingBytes);
        }
        if flat_c.iter().chain(&flat_rho).chain(&flat_u).any(|&v| v >= Q_STREAM) {
            return Err(BundleError::Invalid);
        }
        let c: Vec<Vec<Vec<u64>>> = flat_c.chunks(ell * n).map(|t| t.chunks(n).map(|p| p.to_vec()).collect()).collect();
        let rho: Vec<Vec<u64>> = flat_rho.chunks(n_cols).map(|t| t.to_vec()).collect();
        let u: Vec<Vec<u64>> = flat_u.chunks(k).map(|t| t.to_vec()).collect();
        let sketch = DirectStreamSketch::new_internal(params, rho_seed, layer, k, n_cols, rho, u, c, retired);
        Ok(Self { layer: lp, sketch })
    }

    pub fn encoded_len(&self) -> usize {
        self.encode().len()
    }
}

// ---------------------------------------------------------------------------------------------------------
// Multi-row ring-slot algebraic query packing (`PackedStreamBatchQuery`)
// ---------------------------------------------------------------------------------------------------------
//
// Packs `R` activation rows (`1 <= R <= n / block_cols`) into disjoint negacyclic polynomial coefficient
// slots `[r * block_cols .. (r + 1) * block_cols)` of shared RLWE ring polynomials encrypted under ONE
// ephemeral secret `s(X)` and ONE Galois key `ksk`:
//
//   B_{tb}(X) = -s(X) * a_{tb}(X) + e_{tb}(X) + Delta * sum_{r=0}^{R-1} sum_{c=0}^{rem-1} x_r[tb*B_c + c] X^{r*B_c + c}
//
// Because `coeff_{r*B_c + c}(-s * a_{tb}) = coeff_0(-s * X^{-r*B_c} * a_{tb} * X^{-c})`, the exact mask
// polynomial for output `(r, j)` factors cleanly as
//
//   f_{r, j}(X) = X^{-r * B_c} * F_j(X),    F_j(X) = sum_{tb=0}^{k_tiles - 1} a_{tb}(X) * w~_{tb, j}(X),
//
// so `F_j` is computed ONCE per output column `j` and shifted in the native `NttQ` slot domain by the
// precomputed Shoup twiddles `psi^{-(2u + 1) * r * B_c}`. All `R * n_cols` outputs pack contiguously into
// `out_blocks = ceil(R * n_cols / n)` output ring blocks contracted against the SINGLE Galois key `ksk`,
// verified strictly before decryption (`sk_reads == 0` on tamper) by [`PackedDirectStreamSketch`].

/// Default packed slot width `block_cols = min(ring_n / packed_rows, k)` satisfying
/// `1 <= block_cols` and `packed_rows * block_cols <= ring_n`.
pub fn default_packed_block_cols(ring_n: usize, k: usize, packed_rows: usize) -> Option<usize> {
    if packed_rows == 0 || k == 0 || packed_rows > ring_n {
        return None;
    }
    Some((ring_n / packed_rows).min(k))
}

/// Public ring polynomial `a_{layer, tb}(X)` for packed multi-row queries (`domain`-separated from
/// [`expand_a_block`] so packed and unpacked queries never share a public `A` matrix).
pub fn expand_packed_a_block(
    seed: &Digest,
    p: &StreamParams,
    layer: u64,
    packed_rows: usize,
    block_cols: usize,
    tb: usize,
) -> Vec<u64> {
    let mut h = Ts::new(ds::KEYGEN);
    h.absorb(seed).absorb(STREAM_TAG_PACKED_A_BLOCK);
    p.absorb(&mut h);
    h.absorb_u64(layer)
        .absorb_u64(packed_rows as u64)
        .absorb_u64(block_cols as u64)
        .absorb_u64(tb as u64);
    let mut st = h.reader();
    (0..p.n).map(|_| st.next_below(Q_STREAM)).collect()
}

fn packed_mask_public_digest(
    p: &StreamParams,
    seed: &Digest,
    layer: u64,
    packed_rows: usize,
    block_cols: usize,
    w_digest: &Digest,
    a1: &[Vec<u64>],
    a2: &[Vec<u64>],
) -> Digest {
    let mut h = Ts::new(ds::FREIVALDS);
    h.absorb(STREAM_TAG_PACKED_MASK)
        .absorb(seed)
        .absorb_u64(layer)
        .absorb_u64(packed_rows as u64)
        .absorb_u64(block_cols as u64)
        .absorb(w_digest);
    p.absorb(&mut h);
    for (x, y) in a1.iter().zip(a2) {
        for &v in x.iter().chain(y) {
            h.absorb_u64(v);
        }
    }
    h.digest()
}

/// Column-norm bounds a layer's window is derived from: `max |w|`, `max_n sum_k w^2`, `max_n sum_k |w|`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct WeightEnvelope {
    pub wmax: u32,
    pub col_l2sq_max: u64,
    pub col_l1_max: u64,
}

impl WeightEnvelope {
    /// The smallest envelope covering every weight in `ws`.
    pub fn of<'a>(ws: impl IntoIterator<Item = &'a IntWeight>) -> Self {
        ws.into_iter().fold(Self::default(), |e, w| Self {
            wmax: e.wmax.max(w.wmax),
            col_l2sq_max: e.col_l2sq_max.max(w.col_l2sq_max),
            col_l1_max: e.col_l1_max.max(w.col_l1_max),
        })
    }

    pub fn covers(&self, w: &IntWeight) -> bool {
        w.wmax <= self.wmax && w.col_l2sq_max <= self.col_l2sq_max && w.col_l1_max <= self.col_l1_max
    }
}

/// Public per-layer descriptor for multi-row ring-slot packed `StreamReinsPIRe`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PackedStreamLayerParams {
    pub base: StreamLayerParams,
    /// Number of activation rows `R` packed into disjoint negacyclic coefficient slots (`1 <= R <= n / block_cols`).
    pub packed_rows: usize,
    /// Coefficient slot width per row inside each ring polynomial (`1 <= block_cols <= n / packed_rows`).
    pub block_cols: usize,
    /// Number of ring-query tiles `ceil(k / block_cols)` covering the `k` input coordinates.
    pub k_tiles: usize,
    /// Number of packed output ring blocks `ceil(packed_rows * n_cols / n)`.
    pub out_blocks: usize,
}

impl PackedStreamLayerParams {
    pub fn derive(
        params: &StreamParams,
        seed: &Digest,
        layer: u64,
        w: &IntWeight,
        packed_rows: usize,
        block_cols: usize,
        mask_digest: Digest,
    ) -> Result<Self, StreamError> {
        Self::derive_in_envelope(params, seed, layer, w, packed_rows, block_cols, mask_digest, &WeightEnvelope::of([w]))
    }

    /// [`Self::derive`] with the window (`Delta`, `msg_abs_max`, column norms) taken from `env`, which must
    /// cover `w`. Layers derived in one envelope share `Delta` and the activation window, so one
    /// [`PackedStreamBatchQuery`] is valid for all of them (the column shards of
    /// [`colshard::ColShardedLayer`]).
    #[allow(clippy::too_many_arguments)]
    pub fn derive_in_envelope(
        params: &StreamParams,
        seed: &Digest,
        layer: u64,
        w: &IntWeight,
        packed_rows: usize,
        block_cols: usize,
        mask_digest: Digest,
        env: &WeightEnvelope,
    ) -> Result<Self, StreamError> {
        let mut layer = Self::checked_geometry(params, seed, layer, w, packed_rows, block_cols, mask_digest, env)?;
        layer.base.w_digest = weight_digest_i8(&w.w, w.k, w.n);
        Ok(layer)
    }

    // Internal only: callers must bind the weight before returning the layer.
    #[allow(clippy::too_many_arguments)]
    fn checked_geometry(
        params: &StreamParams,
        seed: &Digest,
        layer: u64,
        w: &IntWeight,
        packed_rows: usize,
        block_cols: usize,
        mask_digest: Digest,
        env: &WeightEnvelope,
    ) -> Result<Self, StreamError> {
        params.validate()?;
        if packed_rows == 0
            || block_cols == 0
            || w.k == 0
            || w.n == 0
            || packed_rows.checked_mul(block_cols).is_none_or(|v| v > params.n)
            || w.w.iter().any(|&v| v == i8::MIN)
        {
            return Err(StreamError::Shape);
        }
        if !env.covers(w) {
            return Err(StreamError::Weight);
        }
        let entries = packed_rows.checked_mul(w.n).ok_or(StreamError::Weight)?;
        let (delta_bits, msg_abs_max, noise_bound) =
            params.window(env.wmax as u64, env.col_l2sq_max, entries).ok_or(StreamError::Weight)?;
        let base = StreamLayerParams {
            params: *params,
            seed: *seed,
            layer,
            k: w.k,
            n_cols: w.n,
            delta_bits,
            msg_abs_max,
            col_l1_max: env.col_l1_max,
            col_l2sq_max: env.col_l2sq_max,
            max_rows: packed_rows,
            w_digest: [0; 32],
            mask_digest,
            noise_bound,
        };
        let k_tiles = w.k.div_ceil(block_cols);
        let out_blocks = entries.div_ceil(params.n);
        let plp = Self { base, packed_rows, block_cols, k_tiles, out_blocks };
        plp.check_ranges()?;
        Ok(plp)
    }

    /// Re-derive every packed dimension from the range-checked base record. `max_rows` is the
    /// decryption-noise budget for exactly this packed batch, not an unrelated advisory field.
    pub fn check_ranges(&self) -> Result<(), StreamError> {
        self.base.check_ranges()?;
        let entries = self.packed_rows.checked_mul(self.base.n_cols).ok_or(StreamError::Shape)?;
        if self.packed_rows == 0
            || self.block_cols == 0
            || self.packed_rows.checked_mul(self.block_cols).is_none_or(|v| v > self.base.params.n)
            || self.base.max_rows != self.packed_rows
            || self.k_tiles != self.base.k.div_ceil(self.block_cols)
            || self.out_blocks != entries.div_ceil(self.base.params.n)
        {
            return Err(StreamError::Shape);
        }
        Ok(())
    }

    pub fn delta(&self) -> u64 {
        self.base.delta()
    }

    pub fn check_window_i8(&self, x: &[i8]) -> Result<(), StreamError> {
        if x.len() % self.base.k != 0 {
            return Err(StreamError::Shape);
        }
        self.base.check_window(x)
    }

    pub fn check_window_i16(&self, x: &[i16]) -> Result<(), StreamError> {
        self.base.check_window_i16(x)
    }

    pub fn digest(&self) -> Digest {
        let mut h = Ts::new(ds::FREIVALDS);
        h.absorb(STREAM_TAG_PACKED_LAYER)
            .absorb(&self.base.digest())
            .absorb_u64(self.packed_rows as u64)
            .absorb_u64(self.block_cols as u64)
            .absorb_u64(self.k_tiles as u64)
            .absorb_u64(self.out_blocks as u64);
        h.digest()
    }

    pub fn query_context(&self) -> Digest {
        let mut h = Ts::new(ds::FREIVALDS);
        h.absorb(STREAM_TAG_PACKED_QUERY).absorb(&self.digest());
        h.digest()
    }
}

/// One packed multi-row query carrying `packed_rows` activation rows in disjoint negacyclic
/// polynomial coefficient slots under a single RLWE secret and single Galois key.
///
/// Unused/padding rows (`active_rows..packed_rows`) are RLWE-blinded (`-s*a + e + 0`) identically to
/// active rows and `active_rows` is NOT carried on the wire, leaking zero information about the live
/// draft count.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackedStreamBatchQuery {
    pub layer: u64,
    pub packed_rows: usize,
    pub k: usize,
    pub block_cols: usize,
    pub ring_n: usize,
    pub k_tiles: usize,
    /// Centered live slot residues (`packed_rows * k`, row-major `(r, tb * block_cols + c)`),
    /// extracted from `B_{tb}[r * block_cols + c]` in `[-Q_STREAM/2, Q_STREAM/2]`.
    pub b_packed: Vec<i64>,
}

impl PackedStreamBatchQuery {
    /// Build canonical `Dispute58` query chunk Merkle tree (`DPW/Q58/CHUNK/v1` / `DPW/Q58/NODE/v1`)
    /// across all `packed_rows` packed rows (`packed_rows * (k / 16)` leaves).
    pub fn dispute58_query_tree(
        &self,
    ) -> Option<(
        hfhss_wire::col_dispute::dispute58::host::MerkleTree58,
        Vec<[u8; hfhss_wire::col_dispute::dispute58::PACKED58_SUB16_BYTES]>,
    )> {
        hfhss_wire::col_dispute::dispute58::host::build_q58_tree(
            &self.b_packed,
            self.packed_rows,
            self.k,
        )
    }

    /// Canonical `Dispute58` `query_root` across all `packed_rows` packed rows.
    pub fn dispute58_query_root(&self) -> Option<[u8; 32]> {
        self.dispute58_query_tree().map(|(t, _)| t.root())
    }

    /// Build canonical single-row `Dispute58` query chunk Merkle tree for packed row slot `row_slot < packed_rows`
    /// (`m_rows = 1`, `k / 16` leaves).
    pub fn dispute58_row_query_tree(
        &self,
        row_slot: usize,
    ) -> Option<(
        hfhss_wire::col_dispute::dispute58::host::MerkleTree58,
        Vec<[u8; hfhss_wire::col_dispute::dispute58::PACKED58_SUB16_BYTES]>,
    )> {
        if row_slot >= self.packed_rows {
            return None;
        }
        let start = row_slot.checked_mul(self.k)?;
        let row = self.b_packed.get(start..start + self.k)?;
        hfhss_wire::col_dispute::dispute58::host::build_q58_tree(row, 1, self.k)
    }

    /// Canonical single-row `Dispute58` `query_root` for packed row slot `row_slot < packed_rows`.
    pub fn dispute58_row_query_root(&self, row_slot: usize) -> Option<[u8; 32]> {
        self.dispute58_row_query_tree(row_slot).map(|(t, _)| t.root())
    }

    /// Canonical framed wire byte length (`24 B` header + 58-bit packed `b_packed`).
    pub fn wire_bytes(&self) -> usize {
        24 + (self.b_packed.len() * STREAM_Q_BITS as usize).div_ceil(8)
    }

    /// Naive unpacked full-ring query wire bytes for `packed_rows * limbs_unpacked` separate ring queries
    /// (each row occupying `ceil(k / ring_n)` full ring elements of degree `ring_n`).
    pub fn naive_unpacked_full_ring_wire_bytes(&self, limbs_unpacked: usize) -> usize {
        let blocks_per_row = self.k.div_ceil(self.ring_n);
        let one_row_bytes = 16 + (blocks_per_row * self.ring_n * STREAM_Q_BITS as usize).div_ceil(8);
        self.packed_rows.saturating_mul(limbs_unpacked).saturating_mul(one_row_bytes)
    }

    /// Total uplink bytes (1 shared `KskUpload` + this packed query).
    pub fn packed_uplink_with_ksk_bytes(&self, p: &StreamParams) -> usize {
        self.wire_bytes() + p.upload_bytes_per_row()
    }

    /// Total naive unpacked uplink bytes (`packed_rows * limbs_unpacked` separate KSKs + full-ring queries).
    pub fn naive_unpacked_uplink_with_ksk_bytes(&self, p: &StreamParams, limbs_unpacked: usize) -> usize {
        self.naive_unpacked_full_ring_wire_bytes(limbs_unpacked)
            + self.packed_rows.saturating_mul(limbs_unpacked).saturating_mul(p.upload_bytes_per_row())
    }

    /// Canonical 58-bit framed binary encoding.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mod_q: Vec<u64> = self.b_packed.iter().map(|&v| res_q(v as i128)).collect();
        let packed = pack_bits(&mod_q, STREAM_Q_BITS);
        let mut out = Vec::with_capacity(24 + packed.len());
        out.extend_from_slice(&self.layer.to_le_bytes());
        out.extend_from_slice(&(self.packed_rows as u32).to_le_bytes());
        out.extend_from_slice(&(self.k as u32).to_le_bytes());
        out.extend_from_slice(&(self.block_cols as u32).to_le_bytes());
        out.extend_from_slice(&(self.ring_n as u32).to_le_bytes());
        out.extend_from_slice(&packed);
        out
    }

    /// Strict inverse of [`Self::to_bytes`]: enforces exact byte length, zero padding bits, valid slot
    /// geometry (`packed_rows * block_cols <= ring_n`), and canonical residues `< Q_STREAM`.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() < 24 {
            return None;
        }
        let layer = u64::from_le_bytes(bytes[0..8].try_into().ok()?);
        let packed_rows = u32::from_le_bytes(bytes[8..12].try_into().ok()?) as usize;
        let k = u32::from_le_bytes(bytes[12..16].try_into().ok()?) as usize;
        let block_cols = u32::from_le_bytes(bytes[16..20].try_into().ok()?) as usize;
        let ring_n = u32::from_le_bytes(bytes[20..24].try_into().ok()?) as usize;
        if packed_rows == 0
            || k == 0
            || block_cols == 0
            || !ring_n.is_power_of_two()
            || !(4..=STREAM_RING_N_MAX).contains(&ring_n)
            || packed_rows.checked_mul(block_cols).is_none_or(|v| v > ring_n)
        {
            return None;
        }
        let count = packed_rows.checked_mul(k)?;
        let mod_q = unpack_bits(&bytes[24..], STREAM_Q_BITS, count)?;
        if mod_q.iter().any(|&v| v >= Q_STREAM) {
            return None;
        }
        let b_packed = mod_q.into_iter().map(center_q).collect();
        Some(Self {
            layer,
            packed_rows,
            k,
            block_cols,
            ring_n,
            k_tiles: k.div_ceil(block_cols),
            b_packed,
        })
    }
}

/// Client-private pending state for one [`PackedStreamBatchQuery`] (consumed by
/// [`StreamSession::verify_and_decrypt_packed`] so a query is never decrypted twice).
pub struct PackedStreamPending {
    packed_rows: usize,
    row_offset: usize,
    send_rows: usize,
    active_rows: usize,
    layer: u64,
    k: usize,
    block_cols: usize,
    b_packed: Vec<i64>,
    context: Digest,
}

impl PackedStreamPending {
    pub fn centered(&self) -> &[i64] {
        &self.b_packed
    }

    pub fn context(&self) -> &Digest {
        &self.context
    }

    pub fn packed_rows(&self) -> usize {
        self.packed_rows
    }

    pub fn row_offset(&self) -> usize {
        self.row_offset
    }

    pub fn send_rows(&self) -> usize {
        self.send_rows
    }

    pub fn active_rows(&self) -> usize {
        self.active_rows
    }

    /// Digest of this one query: the layer context, the slice geometry and every centered residue sent.
    /// [`Self::context`] is constant per layer; this separates two queries of the same layer.
    pub(crate) fn query_binding(&self) -> Digest {
        let mut h = Ts::new(ds::FREIVALDS);
        h.absorb(b"dark-pouw/stream-reinspire/packed-query-binding/v1")
            .absorb(&self.context)
            .absorb_u64(self.layer)
            .absorb_u64(self.packed_rows as u64)
            .absorb_u64(self.row_offset as u64)
            .absorb_u64(self.send_rows as u64)
            .absorb_u64(self.active_rows as u64)
            .absorb_u64(self.k as u64)
            .absorb_u64(self.block_cols as u64)
            .absorb_u64(self.b_packed.len() as u64);
        for &v in &self.b_packed {
            h.absorb_u64(v as u64);
        }
        h.digest()
    }
}

/// Compact `b*`-only worker reply for a [`PackedStreamBatchQuery`] plus the `32 B` Merkle root `y_root`
/// over the packed scan `Y = B_packed * W mod q`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackedStreamResponse {
    pub packed_rows: usize,
    pub n_cols: usize,
    /// `packed_rows * n_cols` canonical residues `< Q_STREAM` (row-major).
    pub b_star: Vec<u64>,
    pub y_root: Digest,
}

impl PackedStreamResponse {
    /// Build canonical `Dispute58` `b*` cell Merkle tree (`DPW/B58/CELL/v1` / `DPW/B58/NODE/v1`)
    /// across all `packed_rows * n_cols` packed outputs.
    pub fn dispute58_b_star_tree(
        &self,
    ) -> Option<hfhss_wire::col_dispute::dispute58::host::MerkleTree58> {
        hfhss_wire::col_dispute::dispute58::host::build_b58_tree(&self.b_star)
    }

    /// Canonical `Dispute58` `b_star_root` across all `packed_rows * n_cols` packed outputs.
    pub fn dispute58_b_star_root(&self) -> Option<[u8; 32]> {
        self.dispute58_b_star_tree().map(|t| t.root())
    }

    /// Build canonical single-row `Dispute58` `b*` cell Merkle tree for packed row slot `row_slot < packed_rows`
    /// (`m_rows = 1`, `n_cols` leaves).
    pub fn dispute58_row_b_star_tree(
        &self,
        row_slot: usize,
    ) -> Option<hfhss_wire::col_dispute::dispute58::host::MerkleTree58> {
        if row_slot >= self.packed_rows {
            return None;
        }
        let start = row_slot.checked_mul(self.n_cols)?;
        let row = self.b_star.get(start..start + self.n_cols)?;
        hfhss_wire::col_dispute::dispute58::host::build_b58_tree(row)
    }

    /// Canonical single-row `Dispute58` `b_star_root` for packed row slot `row_slot < packed_rows`.
    pub fn dispute58_row_b_star_root(&self, row_slot: usize) -> Option<[u8; 32]> {
        self.dispute58_row_b_star_tree(row_slot).map(|t| t.root())
    }

    /// Compact wire bytes: `8 B` shape + 58-bit packed `b*` + `32 B` `y_root`.
    pub fn wire_bytes(&self) -> usize {
        8 + (self.b_star.len() * STREAM_Q_BITS as usize).div_ceil(8) + 32
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.wire_bytes());
        out.extend_from_slice(&(self.packed_rows as u32).to_le_bytes());
        out.extend_from_slice(&(self.n_cols as u32).to_le_bytes());
        out.extend_from_slice(&pack_bits(&self.b_star, STREAM_Q_BITS));
        out.extend_from_slice(&self.y_root);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() < 40 {
            return None;
        }
        let packed_rows = u32::from_le_bytes(bytes[0..4].try_into().ok()?) as usize;
        let n_cols = u32::from_le_bytes(bytes[4..8].try_into().ok()?) as usize;
        let body = &bytes[8..bytes.len() - 32];
        let b_star = unpack_bits(body, STREAM_Q_BITS, packed_rows.checked_mul(n_cols)?)?;
        if b_star.iter().any(|&v| v >= Q_STREAM) {
            return None;
        }
        Some(Self {
            packed_rows,
            n_cols,
            b_star,
            y_root: bytes[bytes.len() - 32..].try_into().ok()?,
        })
    }
}

/// Input-independent prestaged mask `M_sess = H'_{W, packed} vec(ksk_b)` for a single Galois key
/// covering all `packed_rows` rows packed across `out_blocks` output ring blocks.
pub struct PackedPrestagedMask {
    packed_rows: usize,
    out_blocks: usize,
    /// `out_blocks * n` packed mask coefficients for the single session key.
    m: Vec<u64>,
    pub public: StreamMaskPublic,
}

impl PackedPrestagedMask {
    pub fn packed_rows(&self) -> usize {
        self.packed_rows
    }

    pub fn out_blocks(&self) -> usize {
        self.out_blocks
    }
}

/// Native `Z_{Q_STREAM}` slot-domain engine for multi-row ring-slot packed `StreamReinsPIRe`.
struct PackedEngine<'a> {
    chain_eng: Engine<'a>,
    packed_rows: usize,
    block_cols: usize,
    out_blocks: usize,
    a_hat: Vec<ntt_q_simd::ShoupPoly>,
}

/// Default transient `w_plus + w_minus` chunk buffer cap for streaming packed block chains.
const STREAM_W_CHUNK_BYTES: usize = 8 << 20;
/// Default column-spectrum tile cap (`4 MiB` = `256` columns at `n = 2048`).
const STREAM_COL_TILE_BYTES: usize = 4 << 20;
/// Columns per worker task in bounded-RAM `col_mask_spectra_into` (`4 * 16 KiB = 64 KiB` L2-resident scratch).
const STREAM_MASK_GROUP: usize = 4;

impl<'a> PackedEngine<'a> {
    fn new(
        p: &StreamParams,
        seed: &Digest,
        layer: u64,
        w: &'a IntWeight,
        packed_rows: usize,
        block_cols: usize,
    ) -> Self {
        let chain_eng = Engine::new_for_chains(p, seed, w);
        let k_tiles = w.k.div_ceil(block_cols);
        let out_blocks = (packed_rows * w.n).div_ceil(p.n);
        let a_hat = par_map(k_tiles, |tb| {
            let mut a = expand_packed_a_block(seed, p, layer, packed_rows, block_cols, tb);
            chain_eng.ntt.fwd(&mut a);
            ntt_q_simd::ShoupPoly::from_canonical(&a)
        });
        Self { chain_eng, packed_rows, block_cols, out_blocks, a_hat }
    }

    /// Compute base column mask spectra `F_hat[col] = n^{-1} sum_{tb=0}^{k_tiles-1} a_{tb}^ . NTT(w~_{tb, col})`
    /// for `c_start .. c_start + count` directly into a caller-reused flat buffer `out_flat` (`count * n` u64s),
    /// eliminating `Vec<Vec<u64>>` heap churn across parallel pool workers.
    fn col_mask_spectra_into(&self, c_start: usize, count: usize, out_flat: &mut [u64]) {
        if count == 0 {
            return;
        }
        let (n, w, bc) = (self.chain_eng.p.n, self.chain_eng.w, self.block_cols);
        let (ni, nis) = self.chain_eng.ntt.simd.n_inv;
        debug_assert_eq!(out_flat.len(), count * n);
        crate::par::par_chunks_mut(out_flat, STREAM_MASK_GROUP * n, |g, out_chunk| {
            let c0 = c_start + g * STREAM_MASK_GROUP;
            let cols = out_chunk.len() / n;
            out_chunk.fill(0);
            let mut wp = vec![0u64; cols * n];
            for (tb, a) in self.a_hat.iter().enumerate() {
                let k0 = tb * bc;
                let rows_b = bc.min(w.k.saturating_sub(k0));
                if rows_b == 0 {
                    continue;
                }
                wp.fill(0);
                let at0 = k0 * w.n + c0;
                for (ci, &x) in w.w[at0..at0 + cols].iter().enumerate() {
                    wp[ci * n] = res_small(x as i64);
                }
                for c in 1..rows_b {
                    let at = (k0 + c) * w.n + c0;
                    let dst = n - c;
                    for (ci, &x) in w.w[at..at + cols].iter().enumerate() {
                        wp[ci * n + dst] = res_small(-(x as i64));
                    }
                }
                for ci in 0..cols {
                    let v = &mut wp[ci * n..(ci + 1) * n];
                    self.chain_eng.ntt.fwd(v);
                    ntt_q_simd::pointwise_mul_shoup_acc_lazy(
                        &mut out_chunk[ci * n..(ci + 1) * n],
                        v,
                        &a.w,
                        &a.ws62,
                    );
                }
            }
            for o in out_chunk.chunks_exact_mut(n) {
                ntt_q_simd::mul_scalar_shoup_q_inplace(o, ni, nis);
            }
        });
    }

    /// Base column mask spectra `F_hat[col] = n^{-1} sum_{tb=0}^{k_tiles-1} a_{tb}^ . NTT(w~_{tb, col})`
    /// computed once for all `w.n` output columns, independent of `packed_rows`.
    fn col_mask_spectra(&self) -> Vec<Vec<u64>> {
        let (n, w) = (self.chain_eng.p.n, self.chain_eng.w);
        let mut flat = vec![0u64; w.n * n];
        self.col_mask_spectra_into(0, w.n, &mut flat);
        flat.chunks_exact(n).map(|s| s.to_vec()).collect()
    }

    /// Fill `w_plus` and `w_minus` for Horner steps `k in k_lo..k_hi` of output block `jb` by streaming
    /// `col_mask_spectra_into` in bounded column tiles,
    /// running strictly on the persistent `par` worker pool with zero per-tile OS thread spawns.
    #[allow(clippy::too_many_arguments)]
    fn fill_block_chain_inputs_chunk(
        &self,
        jb: usize,
        k_lo: usize,
        k_hi: usize,
        hk: &[usize],
        i_tile: usize,
        tile_buf: &mut [u64],
        w_plus: &mut [u64],
        w_minus: &mut [u64],
    ) {
        let n = self.chain_eng.p.n;
        let two_n = 2 * n;
        let mask2n = two_n - 1;
        let n_cols = self.chain_eng.w.n;
        let total_live = self.packed_rows * n_cols;
        let bc = self.block_cols;
        let ntt = &*self.chain_eng.ntt;
        let k_len = k_hi - k_lo;
        w_plus[..k_len * n].fill(0);
        w_minus[..k_len * n].fill(0);

        #[derive(Copy, Clone)]
        struct SyncPtr(*mut u64);
        impl SyncPtr {
            #[inline(always)]
            fn ptr(self) -> *mut u64 { self.0 }
        }
        unsafe impl Send for SyncPtr {}
        unsafe impl Sync for SyncPtr {}

        let wp_sync = SyncPtr(w_plus.as_mut_ptr());
        let wm_sync = SyncPtr(w_minus.as_mut_ptr());
        let u_tile = 8usize.min(n);
        let n_u_groups = n.div_ceil(u_tile);
        let mut tiles_since_fold = 0usize;

        for i0 in (0..n).step_by(i_tile) {
            let i1 = (i0 + i_tile).min(n);
            let flat_lo = jb * n + i0;
            let flat_hi = (jb * n + i1).min(total_live);
            if flat_lo >= flat_hi {
                break;
            }
            let live_in_tile = flat_hi - flat_lo;
            let (used_cols, indexed_by_mod) = if n_cols < live_in_tile {
                self.col_mask_spectra_into(0, n_cols, &mut tile_buf[..n_cols * n]);
                (n_cols, true)
            } else {
                let c_start = flat_lo % n_cols;
                let first_len = live_in_tile.min(n_cols - c_start);
                self.col_mask_spectra_into(c_start, first_len, &mut tile_buf[..first_len * n]);
                if first_len < live_in_tile {
                    let rem = live_in_tile - first_len;
                    self.col_mask_spectra_into(0, rem, &mut tile_buf[first_len * n..live_in_tile * n]);
                }
                (live_in_tile, false)
            };
            let tile_slice = &tile_buf[..used_cols * n];

            let _ = par_map(n_u_groups, |ug| {
                let u0 = ug * u_tile;
                let u1 = (u0 + u_tile).min(n);
                let u_cnt = u1 - u0;
                let wp = wp_sync.ptr();
                let wm = wm_sync.ptr();
                let mut rows = vec![0u64; u_cnt * n];
                let mut cached_r = usize::MAX;
                let mut cached_tw = [(0u64, 0u64); 8];

                let mut off = 0usize;
                while off < live_in_tile {
                    let flat = flat_lo + off;
                    let r = flat / n_cols;
                    let shift = r * bc;
                    if r != cached_r {
                        cached_r = r;
                        if shift != 0 {
                            for du in 0..u_cnt {
                                let u = u0 + du;
                                let e = (two_n - (((2 * u + 1).wrapping_mul(shift)) & mask2n)) & mask2n;
                                cached_tw[du] = ntt.psi_pow[e];
                            }
                        }
                    }
                    // Fast 8-column tiled transpose + vectorized scalar Shoup multiply when a run stays in row `r`.
                    let row_rem = n_cols - (flat % n_cols);
                    let run_len = (live_in_tile - off).min(row_rem);
                    let mut c_off = 0usize;
                    while c_off + 8 <= run_len {
                        let mut blk = [[0u64; 8]; 8];
                        for c in 0..8 {
                            let cur_off = off + c_off + c;
                            let col_base = if indexed_by_mod {
                                ((flat_lo + cur_off) % n_cols) * n
                            } else {
                                cur_off * n
                            };
                            let src_u = &tile_slice[col_base + u0..col_base + u1];
                            for du in 0..u_cnt {
                                blk[du][c] = src_u[du];
                            }
                        }
                        let dst_col = i0 + off + c_off;
                        if shift == 0 {
                            for du in 0..u_cnt {
                                rows[du * n + dst_col..du * n + dst_col + 8].copy_from_slice(&blk[du]);
                            }
                        } else {
                            for du in 0..u_cnt {
                                let (tw, tws) = cached_tw[du];
                                ntt_q_simd::mul_scalar_shoup_q_inplace(&mut blk[du], tw, tws);
                                rows[du * n + dst_col..du * n + dst_col + 8].copy_from_slice(&blk[du]);
                            }
                        }
                        c_off += 8;
                    }
                    while c_off < run_len {
                        let cur_off = off + c_off;
                        let i = i0 + cur_off;
                        let col_base = if indexed_by_mod {
                            ((flat_lo + cur_off) % n_cols) * n
                        } else {
                            cur_off * n
                        };
                        let src_u = &tile_slice[col_base + u0..col_base + u1];
                        if shift == 0 {
                            for du in 0..u_cnt {
                                rows[du * n + i] = src_u[du];
                            }
                        } else {
                            for du in 0..u_cnt {
                                let (tw, tws) = cached_tw[du];
                                rows[du * n + i] = ntt_q_simd::mul_shoup62_q(src_u[du], tw, tws);
                            }
                        }
                        c_off += 1;
                    }
                    off += run_len;
                }
                for du in 0..u_cnt {
                    let u = u0 + du;
                    let row = &mut rows[du * n..(du + 1) * n];
                    ntt.fwd(row);
                    let two_u1 = 2 * u + 1;
                    let nu = n - 1 - u;
                    // Lazy u64 accumulation (64 * Q_STREAM < 2^64); folded every <= 63 tiles via zero-mul fold64_q.
                    for k in k_lo..k_hi {
                        let k_off = (k - k_lo) * n;
                        let idx = ((two_u1.wrapping_mul(hk[k])) & mask2n) >> 1;
                        // SAFETY: `u in u0..u1` and `nu = n - 1 - u` are strictly disjoint across `ug`.
                        unsafe {
                            let p_cell = wp.add(k_off + u);
                            *p_cell = (*p_cell).wrapping_add(row[idx]);
                            let m_cell = wm.add(k_off + nu);
                            *m_cell = (*m_cell).wrapping_add(row[n - 1 - idx]);
                        }
                    }
                }
            });
            tiles_since_fold += 1;
            if tiles_since_fold == 63 {
                ntt_q_simd::fold64_q_inplace(&mut w_plus[..k_len * n]);
                ntt_q_simd::fold64_q_inplace(&mut w_minus[..k_len * n]);
                tiles_since_fold = 0;
            }
        }
        if tiles_since_fold > 0 {
            ntt_q_simd::fold64_q_inplace(&mut w_plus[..k_len * n]);
            ntt_q_simd::fold64_q_inplace(&mut w_minus[..k_len * n]);
        }
    }

    /// Bounded-RAM streaming pass over all `out_blocks` computing public `(A_1, A_2)` and,
    /// when `rho` is `Some`, fusing the slot-domain packing adjoint directly into each Horner step with
    /// zero `bc.d` allocation and in-place `fwd_transpose` finalization.
    fn stream_packed_blocks_and_adjoint(
        &self,
        rho: Option<&[Vec<u64>]>,
    ) -> (StreamMaskPublic, Vec<Vec<Vec<Vec<u64>>>>) {
        let p = self.chain_eng.p;
        let (n, m, ell) = (p.n, p.chain_len(), p.ell);
        let n_cols = self.chain_eng.w.n;
        let total_outputs = self.packed_rows * n_cols;
        let hk = inv5_powers(n, m);
        let mut tau5_src = vec![0u32; n];
        for i in 0..n {
            let e = (5 * i) & (2 * n - 1);
            tau5_src[e & (n - 1)] = (i as u32) | (((e >= n) as u32) << 31);
        }
        // The single-threaded browser buyer can reuse the GGUF input buffer's
        // released space. One complete 2048-point block takes 32 MiB for the
        // two chains and 32 MiB for spectra. This avoids recomputing spectra
        // four times and the row transforms for each of eight column tiles.
        let (k_chunk, i_tile) = if cfg!(target_arch = "wasm32") && n == 2048 {
            (m, n)
        } else {
            ((STREAM_W_CHUNK_BYTES / (2 * n * 8)).clamp(1, m),
             (STREAM_COL_TILE_BYTES / (n * 8)).clamp(16, 256).min(n))
        };
        let mut tile_buf = vec![0u64; i_tile * n];
        let mut w_plus_chunk = vec![0u64; k_chunk * n];
        let mut w_minus_chunk = vec![0u64; k_chunk * n];
        let mut c1_plus = vec![0u64; n];
        let mut c1_minus = vec![0u64; n];
        let mut dig_plus = vec![0u64; ell * n];
        let mut dig_minus = vec![0u64; ell * n];
        let mut acc_lo_plus: Vec<u64> = Vec::new();
        let mut acc_mid_plus: Vec<u64> = Vec::new();
        let mut acc_hi_plus: Vec<u64> = Vec::new();
        let mut acc_lo_minus: Vec<u64> = Vec::new();
        let mut acc_mid_minus: Vec<u64> = Vec::new();
        let mut acc_hi_minus: Vec<u64> = Vec::new();
        let mut chat_plus: Vec<u64> = Vec::new();
        let mut chat_minus: Vec<u64> = Vec::new();

        let mut mask = StreamMaskPublic {
            a1: Vec::with_capacity(self.out_blocks),
            a2: Vec::with_capacity(self.out_blocks),
        };
        let tau_probes = rho.map_or(0, <[Vec<u64>]>::len);
        let mut c_rows = if tau_probes > 0 {
            vec![vec![vec![vec![0u64; n]; ell]; tau_probes]; self.packed_rows]
        } else {
            Vec::new()
        };
        let (ni, nis) = self.chain_eng.ntt.n_inv;
        let team = chain_team_size(n, ell, 2);

        for jb in 0..self.out_blocks {
            let lo = jb * n;
            let hi = ((jb + 1) * n).min(total_outputs);
            let (r_lo, r_hi, rho_p) = match rho {
                Some(rhos) if lo < hi => {
                    let r_lo = lo / n_cols;
                    let r_hi = (hi - 1) / n_cols;
                    let mut rp = Vec::with_capacity((r_hi - r_lo + 1) * tau_probes);
                    for r in r_lo..=r_hi {
                        let row_lo = (r * n_cols).max(lo);
                        let row_hi = ((r + 1) * n_cols).min(hi);
                        for rv in rhos {
                            let mut v = vec![0u64; n];
                            v[row_lo - lo..row_hi - lo].copy_from_slice(&rv[row_lo..row_hi]);
                            self.chain_eng.ntt.fwd(&mut v);
                            v.reverse();
                            ntt_q_simd::mul_scalar_shoup_q_inplace(&mut v, ni, nis);
                            rp.push(v);
                        }
                    }
                    (r_lo, r_hi, rp)
                }
                _ => (0, 0, Vec::new()),
            };

            let probes_blk = rho_p.len();
            let acc_len = probes_blk * n * ell;
            acc_lo_plus.resize(acc_len, 0);
            acc_lo_plus.fill(0);
            acc_mid_plus.resize(acc_len, 0);
            acc_mid_plus.fill(0);
            acc_hi_plus.resize(acc_len, 0);
            acc_hi_plus.fill(0);
            acc_lo_minus.resize(acc_len, 0);
            acc_lo_minus.fill(0);
            acc_mid_minus.resize(acc_len, 0);
            acc_mid_minus.fill(0);
            acc_hi_minus.resize(acc_len, 0);
            acc_hi_minus.fill(0);
            chat_plus.resize(acc_len, 0);
            chat_plus.fill(0);
            chat_minus.resize(acc_len, 0);
            chat_minus.fill(0);
            let mut fold_plus = 0usize;
            let mut fold_minus = 0usize;

            let mut k_hi = m;
            while k_hi > 0 {
                let k_lo = k_hi.saturating_sub(k_chunk);
                let k_len = k_hi - k_lo;
                self.fill_block_chain_inputs_chunk(
                    jb,
                    k_lo,
                    k_hi,
                    &hk,
                    i_tile,
                    &mut tile_buf,
                    &mut w_plus_chunk[..k_len * n],
                    &mut w_minus_chunk[..k_len * n],
                );
                let wp_slice = &w_plus_chunk[..k_len * n];
                let wm_slice = &w_minus_chunk[..k_len * n];
                let hk_ref = &hk;
                let tau5_ref = &tau5_src;
                let rp_ref = &rho_p;
                let chain_eng = &self.chain_eng;

                std::thread::scope(|scope| {
                    let mut minus = || {
                        chain_eng.chain_adjoint_streaming(
                            1,
                            wm_slice,
                            k_lo,
                            k_hi,
                            hk_ref,
                            tau5_ref,
                            rp_ref,
                            &mut c1_minus,
                            &mut dig_minus,
                            &mut acc_lo_minus,
                            &mut acc_mid_minus,
                            &mut acc_hi_minus,
                            &mut chat_minus,
                            &mut fold_minus,
                            team,
                        );
                    };
                    // Honour the caller's one-thread budget, including WASI
                    // hosts without native threads. Both chains use disjoint
                    // state, and the same arithmetic runs in either order.
                    if crate::par::num_threads() <= 1 {
                        minus();
                    } else {
                        scope.spawn(minus);
                    }
                    chain_eng.chain_adjoint_streaming(
                        0,
                        wp_slice,
                        k_lo,
                        k_hi,
                        hk_ref,
                        tau5_ref,
                        rp_ref,
                        &mut c1_plus,
                        &mut dig_plus,
                        &mut acc_lo_plus,
                        &mut acc_mid_plus,
                        &mut acc_hi_plus,
                        &mut chat_plus,
                        &mut fold_plus,
                        team,
                    );
                });

                k_hi = k_lo;
            }

            if probes_blk > 0 {
                if fold_plus > 0 {
                    ntt_q_simd::fold_limb29_acc_add_q_zero(
                        &mut chat_plus,
                        &mut acc_lo_plus,
                        &mut acc_mid_plus,
                        &mut acc_hi_plus,
                    );
                }
                if fold_minus > 0 {
                    ntt_q_simd::fold_limb29_acc_add_q_zero(
                        &mut chat_minus,
                        &mut acc_lo_minus,
                        &mut acc_mid_minus,
                        &mut acc_hi_minus,
                    );
                }
                for (row_off, r) in (r_lo..=r_hi).enumerate() {
                    for t in 0..tau_probes {
                        let p_idx = row_off * tau_probes + t;
                        let dst_ct = &mut c_rows[r][t];
                        for s in 0..n {
                            let src_base = (p_idx * n + s) * ell;
                            for l in 0..ell {
                                let sum = addq(chat_plus[src_base + l], chat_minus[src_base + l]);
                                dst_ct[l][s] = addq(dst_ct[l][s], sum);
                            }
                        }
                    }
                }
            }

            mask.a1.push(c1_plus.clone());
            mask.a2.push(c1_minus.clone());
        }

        for row_probes in &mut c_rows {
            for ct in row_probes {
                for cl in ct {
                    self.chain_eng.ntt.fwd_transpose(cl);
                }
            }
        }

        (mask, c_rows)
    }

    /// Assemble the `n` slot-shifted mask spectra `f_{r, j}^[u] = psi^{-(2u + 1) * r * block_cols} * F_hat[j][u]`
    /// for packed output block `jb < out_blocks`.
    fn packed_block_spectra(&self, col_spectra: &[Vec<u64>], jb: usize) -> Vec<Vec<u64>> {
        let n = self.chain_eng.p.n;
        let two_n = 2 * n;
        let mask2n = two_n - 1;
        let n_cols = self.chain_eng.w.n;
        let total_live = self.packed_rows * n_cols;
        let bc = self.block_cols;
        let ntt = &self.chain_eng.ntt;
        par_map(n, |i| {
            let flat = jb * n + i;
            if flat >= total_live {
                return vec![0u64; n];
            }
            let r = flat / n_cols;
            let col = flat % n_cols;
            let shift = r * bc;
            let src = &col_spectra[col];
            if shift == 0 {
                return src.clone();
            }
            let mut out = vec![0u64; n];
            for u in 0..n {
                let e = (two_n - (((2 * u + 1).wrapping_mul(shift)) & mask2n)) & mask2n;
                let (tw, tws) = ntt.psi_pow[e];
                out[u] = ntt_q_simd::mul_shoup62_q(src[u], tw, tws);
            }
            out
        })
    }

    fn for_packed_blocks(&self, keep: bool, mut f: impl FnMut(usize, BlockChains)) {
        let p = self.chain_eng.p;
        let n = p.n;
        let per_block = if keep { (p.ell + 2) * n * n * 8 } else { 2 * n * n * 8 };
        let batch = (ENGINE_RESIDENT_BYTES / per_block).clamp(1, crate::par::num_threads().div_ceil(2).max(1));
        let col_spectra = self.col_mask_spectra();
        let blocks: Vec<usize> = (0..self.out_blocks).collect();
        for chunk in blocks.chunks(batch) {
            let inputs: Vec<[Vec<u64>; 2]> = chunk
                .iter()
                .map(|&jb| {
                    let f_blk = self.packed_block_spectra(&col_spectra, jb);
                    self.chain_eng.chain_inputs_hat(&f_blk)
                })
                .collect();
            let team = chain_team_size(n, p.ell, 2 * chunk.len());
            let mut chains = par_map(2 * chunk.len(), |u| {
                self.chain_eng.chain_with_team(u % 2, &inputs[u / 2][u % 2], keep, team)
            })
            .into_iter();
            drop(inputs);
            for &jb in chunk {
                let (a1, d1) = chains.next().expect("plus chain");
                let (a2, d2) = chains.next().expect("minus chain");
                f(jb, BlockChains { a: [a1, a2], d: [d1, d2] });
            }
        }
    }
}

/// Miner/worker state for one packed multi-row `StreamReinsPIRe` layer (no hint, no secret).
pub struct PackedStreamServerLayer {
    pub public: PackedStreamLayerParams,
}

/// A trusted buyer-side accelerator. Both input probes and outputs are
/// private verifier state. Never send them to an inference provider.
/// The two probe spectra are interleaved by block and slot. Return the
/// public masks [sign][block][slot], then the transposed contractions
/// [block][sign][limb][slot][probe] modulo Q_STREAM.
pub trait LocalR1Adjoint {
    fn contract(
        &mut self,
        params: &StreamParams,
        seed: &Digest,
        layer: u64,
        w: &IntWeight,
        probes: &[u64],
        out: &mut [u64],
    ) -> Result<(), StreamError>;
}

impl PackedStreamServerLayer {
    fn check_single_upload(&self, upload: &KskUpload) -> bool {
        let p = &self.public.base.params;
        upload.b.len() == p.ell && upload.b.iter().all(|b| b.len() == p.n && b.iter().all(|&v| v < Q_STREAM))
    }

    /// Register one weight matrix for `packed_rows`-way negacyclic ring-slot packing.
    pub fn setup(
        params: &StreamParams,
        seed: &Digest,
        layer: u64,
        w: &IntWeight,
        packed_rows: usize,
        block_cols: usize,
    ) -> Result<(Self, StreamMaskPublic), StreamError> {
        Self::setup_in_envelope(params, seed, layer, w, packed_rows, block_cols, &WeightEnvelope::of([w]))
    }

    /// [`Self::setup`] with the layer window derived from `env` ([`PackedStreamLayerParams::derive_in_envelope`]).
    pub fn setup_in_envelope(
        params: &StreamParams,
        seed: &Digest,
        layer: u64,
        w: &IntWeight,
        packed_rows: usize,
        block_cols: usize,
        env: &WeightEnvelope,
    ) -> Result<(Self, StreamMaskPublic), StreamError> {
        params.validate()?;
        if packed_rows == 0
            || block_cols == 0
            || w.k == 0
            || w.n == 0
            || packed_rows.checked_mul(block_cols).is_none_or(|v| v > params.n)
        {
            return Err(StreamError::Shape);
        }
        let eng = PackedEngine::new(params, seed, layer, w, packed_rows, block_cols);
        let (mask, _) = eng.stream_packed_blocks_and_adjoint(None);
        let w_digest = weight_digest_i8(&w.w, w.k, w.n);
        let digest = packed_mask_public_digest(
            params,
            seed,
            layer,
            packed_rows,
            block_cols,
            &w_digest,
            &mask.a1,
            &mask.a2,
        );
        let public =
            PackedStreamLayerParams::derive_in_envelope(params, seed, layer, w, packed_rows, block_cols, digest, env)?;
        Ok((Self { public }, mask))
    }

    /// Single-pass `< 32 MiB` streaming setup + Freivalds sketch build: computes `(layer, mask, sketch)`
    /// in ONE fused streaming pass over the Horner chains with zero `bc.d` allocation and block-tiled
    /// column spectra, producing bit-identical `(mask, sketch)` to calling [`Self::setup`] followed by
    /// [`PackedDirectStreamSketch::build`].
    pub fn setup_and_build_sketch_streaming(
        params: &StreamParams,
        seed: &Digest,
        layer: u64,
        w: &IntWeight,
        packed_rows: usize,
        block_cols: usize,
        entropy: &SeedSource,
    ) -> Result<(Self, StreamMaskPublic, PackedDirectStreamSketch), StreamError> {
        Self::setup_and_build_sketch_streaming_tau(
            params,
            seed,
            layer,
            w,
            packed_rows,
            block_cols,
            entropy,
            STREAM_SKETCH_TAU,
        )
    }

    /// [`Self::setup_and_build_sketch_streaming`] with an explicit probe count `tau_probes`.
    #[allow(clippy::too_many_arguments)]
    pub fn setup_and_build_sketch_streaming_tau(
        params: &StreamParams,
        seed: &Digest,
        layer: u64,
        w: &IntWeight,
        packed_rows: usize,
        block_cols: usize,
        entropy: &SeedSource,
        tau_probes: usize,
    ) -> Result<(Self, StreamMaskPublic, PackedDirectStreamSketch), StreamError> {
        Self::setup_with_local_adjoint(
            params,
            seed,
            layer,
            w,
            packed_rows,
            block_cols,
            entropy,
            tau_probes,
            None,
            false,
        )
    }

    /// Use a local device for the R1 recurrence only. With audit enabled
    /// require exact agreement with an independent CPU recurrence on the
    /// same private probes before publishing any sketch.
    #[allow(clippy::too_many_arguments)]
    pub fn setup_with_local_adjoint(
        params: &StreamParams,
        seed: &Digest,
        layer: u64,
        w: &IntWeight,
        packed_rows: usize,
        block_cols: usize,
        entropy: &SeedSource,
        tau_probes: usize,
        device: Option<&mut dyn LocalR1Adjoint>,
        audit: bool,
    ) -> Result<(Self, StreamMaskPublic, PackedDirectStreamSketch), StreamError> {
        params.validate()?;
        if packed_rows == 0
            || block_cols == 0
            || w.k == 0
            || w.n == 0
            || tau_probes == 0
            || packed_rows.checked_mul(block_cols).is_none_or(|v| v > params.n)
        {
            return Err(StreamError::Shape);
        }
        let env = WeightEnvelope::of([w]);
        // Validate weight window before running the streaming pass.
        let mut public = PackedStreamLayerParams::checked_geometry(
            params,
            seed,
            layer,
            w,
            packed_rows,
            block_cols,
            [0u8; 32],
            &env,
        )?;
        let rho_seed = Zeroizing::new(entropy.draw(b"dark-pouw/stream-reinspire/packed-sketch"));
        let total_outputs = packed_rows.checked_mul(w.n).ok_or(StreamError::Shape)?;
        let rho: Vec<Vec<u64>> = (0..tau_probes)
            .map(|t| packed_rho_live(&rho_seed, params, layer, packed_rows, block_cols, t, total_outputs))
            .collect();
        let cpu = || {
            PackedEngine::new(params, seed, layer, w, packed_rows, block_cols)
                .stream_packed_blocks_and_adjoint(Some(&rho))
        };
        let bind = || {
            let digest = weight_digest_i8(&w.w, w.k, w.n);
            let u: Vec<Vec<u64>> = rho
                .iter()
                .map(|r| {
                    let mut u_flat = Vec::with_capacity(packed_rows * w.k);
                    for row in 0..packed_rows {
                        let rho_row = &r[row * w.n..(row + 1) * w.n];
                        u_flat.extend_from_slice(&scan_image(w, rho_row));
                    }
                    u_flat
                })
                .collect();
            (digest, u)
        };
        let (mask, c_rows, (w_digest, u)) = if let Some(accel) = device {
            if *params != StreamReinsPireProfile::Everyday80.params()
                || packed_rows != 1
                || block_cols != params.n
                || tau_probes != 2
            {
                return Err(StreamError::Params);
            }
            let (n, ell) = (params.n, params.ell);
            let blocks = w.n.div_ceil(n);
            let ntt = NttQ::for_degree(n);
            let (ni, nis) = ntt.n_inv;
            let mut probes = Zeroizing::new(vec![0u64; blocks * n * 2]);
            let mut scratch = Zeroizing::new(vec![0u64; n]);
            for (t, row) in rho.iter().enumerate() {
                for (j, chunk) in row.chunks(n).enumerate() {
                    scratch.fill(0);
                    scratch[..chunk.len()].copy_from_slice(chunk);
                    ntt.fwd(&mut scratch);
                    scratch.reverse();
                    ntt_q_simd::mul_scalar_shoup_q_inplace(&mut scratch, ni, nis);
                    for (i, &v) in scratch.iter().enumerate() {
                        probes[(j * n + i) * 2 + t] = v;
                    }
                }
            }
            let mut output = Zeroizing::new(vec![0u64; 2 * blocks * n * (1 + 2 * ell)]);
            // Hash the immutable weight and scan the probes while the
            // trusted device computes the contraction. Join before publication.
            let binding = if crate::par::num_threads() <= 1 {
                adjoint_tiles::contract(accel, params, seed, layer, w, &probes, &mut output)?;
                bind()
            } else {
                std::thread::scope(|scope| {
                    let cpu_work = scope.spawn(bind);
                    adjoint_tiles::contract(accel, params, seed, layer, w, &probes, &mut output)?;
                    cpu_work.join().map_err(|_| StreamError::Weight)
                })?
            };
            if output.iter().any(|&v| v >= Q_STREAM) {
                return Err(StreamError::Shape);
            }
            let (masks, adj) = output.split_at(2 * blocks * n);
            let mask = StreamMaskPublic {
                a1: masks[..blocks * n].chunks_exact(n).map(<[u64]>::to_vec).collect(),
                a2: masks[blocks * n..].chunks_exact(n).map(<[u64]>::to_vec).collect(),
            };
            let mut rows = vec![vec![vec![0u64; n]; ell]; 2];
            for sign in adj.chunks_exact(ell * n * 2) {
                for (l, limb) in sign.chunks_exact(n * 2).enumerate() {
                    for (i, pair) in limb.chunks_exact(2).enumerate() {
                        for t in 0..2 {
                            rows[t][l][i] = addq(rows[t][l][i], pair[t]);
                        }
                    }
                }
            }
            for limb in rows.iter_mut().flatten() {
                ntt.fwd_transpose(limb);
            }
            let c_rows = vec![rows];
            if audit {
                let (reference, expected) = cpu();
                if mask.a1 != reference.a1 || mask.a2 != reference.a2 || c_rows != expected {
                    return Err(StreamError::Weight);
                }
            }
            (mask, c_rows, binding)
        } else {
            let (mask, c_rows) = cpu();
            (mask, c_rows, bind())
        };
        public.base.w_digest = w_digest;
        public.base.mask_digest = packed_mask_public_digest(
            params,
            seed,
            layer,
            packed_rows,
            block_cols,
            &public.base.w_digest,
            &mask.a1,
            &mask.a2,
        );

        let sketch = PackedDirectStreamSketch::new_internal(
            *params,
            layer,
            packed_rows,
            w.k,
            w.n,
            block_cols,
            rho,
            u,
            c_rows,
            false,
        );
        Ok((Self { public }, mask, sketch))
    }

    /// Batch-register many `(layer, weight)` pairs for `packed_rows`-way ring-slot packing.
    pub fn setup_layers(
        params: &StreamParams,
        seed: &Digest,
        layers: &[(u64, &IntWeight)],
        packed_rows: usize,
        explicit_block_cols: Option<usize>,
    ) -> Result<Vec<(Self, StreamMaskPublic)>, StreamError> {
        layers
            .iter()
            .map(|&(layer, w)| {
                let bc = match explicit_block_cols {
                    Some(v) => v,
                    None => default_packed_block_cols(params.n, w.k, packed_rows).ok_or(StreamError::Shape)?,
                };
                Self::setup(params, seed, layer, w, packed_rows, bc)
            })
            .collect()
    }

    /// Input-independent prestage of `M_sess = H'_{W, packed} vec(ksk_b)` for ONE Galois key across
    /// all `packed_rows` packed rows.
    pub fn prestage_mask(&self, w: &IntWeight, upload_ksk: &KskUpload) -> Result<PackedPrestagedMask, StreamError> {
        let p = self.public.base.params;
        if !self.check_single_upload(upload_ksk) || w.k != self.public.base.k || w.n != self.public.base.n_cols {
            return Err(StreamError::Shape);
        }
        let eng = PackedEngine::new(
            &p,
            &self.public.base.seed,
            self.public.base.layer,
            w,
            self.public.packed_rows,
            self.public.block_cols,
        );
        let keys = eng.chain_eng.key_slots(std::slice::from_ref(upload_ksk));
        let mut out = PackedPrestagedMask {
            packed_rows: self.public.packed_rows,
            out_blocks: self.public.out_blocks,
            m: vec![0u64; self.public.out_blocks * p.n],
            public: StreamMaskPublic {
                a1: Vec::with_capacity(self.public.out_blocks),
                a2: Vec::with_capacity(self.public.out_blocks),
            },
        };
        eng.for_packed_blocks(true, |jb, bc| {
            let packed = eng.chain_eng.pack_rows(&bc, &keys);
            out.m[jb * p.n..(jb + 1) * p.n].copy_from_slice(&packed[0]);
            let [x1, x2] = bc.a;
            out.public.a1.push(x1);
            out.public.a2.push(x2);
        });
        Ok(out)
    }

    /// Prestage one shared single-KSK mask across many packed layers.
    pub fn prestage_masks(
        layers: &[(&Self, &IntWeight)],
        upload_ksk: &KskUpload,
    ) -> Result<Vec<PackedPrestagedMask>, StreamError> {
        layers.iter().map(|&(s, w)| s.prestage_mask(w, upload_ksk)).collect()
    }

    /// Exact packed scan `Y = B_packed * W mod q` (`active_rows x n_cols`, row-major) for sub-row
    /// slice `[row_offset .. row_offset + query.packed_rows)` of this `packed_rows` session geometry.
    pub fn scan_packed_slice(
        &self,
        w: &IntWeight,
        query: &PackedStreamBatchQuery,
        row_offset: usize,
    ) -> Option<Vec<u64>> {
        if query.layer != self.public.base.layer
            || query.packed_rows == 0
            || row_offset >= self.public.packed_rows
            || query.packed_rows > self.public.packed_rows - row_offset
            || query.k != w.k
            || query.block_cols != self.public.block_cols
            || query.ring_n != self.public.base.params.n
            || query.k_tiles != self.public.k_tiles
            || query.b_packed.len() != query.packed_rows * w.k
            || query.b_packed.iter().any(|&v| v.unsigned_abs() > Q_STREAM / 2)
        {
            return None;
        }
        Some(scan_mod_q(&query.b_packed, w, query.packed_rows))
    }

    /// Exact packed scan `Y = B_packed * W mod q` (`packed_rows x n_cols`, row-major).
    pub fn scan_packed(&self, w: &IntWeight, query: &PackedStreamBatchQuery) -> Option<Vec<u64>> {
        if query.packed_rows != self.public.packed_rows {
            return None;
        }
        self.scan_packed_slice(w, query, 0)
    }

    /// Critical-path sub-row stage: scan ONLY `query.packed_rows` rows (`Y = B_slice * W`) and add
    /// the corresponding prestaged mask slice `M_sess[row_offset * n_cols .. (row_offset + active_rows) * n_cols]`.
    pub fn apply_prestaged_scan_slice(
        &self,
        w: &IntWeight,
        query: &PackedStreamBatchQuery,
        pre: &PackedPrestagedMask,
        row_offset: usize,
    ) -> Option<(PackedStreamResponse, ScanRecord)> {
        if pre.packed_rows != self.public.packed_rows || pre.out_blocks != self.public.out_blocks {
            return None;
        }
        let y = self.scan_packed_slice(w, query, row_offset)?;
        let active_rows = query.packed_rows;
        let slice_off = row_offset.checked_mul(w.n)?;
        let total = active_rows.checked_mul(w.n)?;
        let mask_slice = pre.m.get(slice_off..slice_off + total)?;
        let mut b_star = Vec::with_capacity(total);
        for idx in 0..total {
            b_star.push(addq(y[idx], mask_slice[idx]));
        }
        let record = ScanRecord::new(self.public.query_context(), active_rows, w.n, y);
        let resp = PackedStreamResponse {
            packed_rows: active_rows,
            n_cols: w.n,
            b_star,
            y_root: record.root(),
        };
        Some((resp, record))
    }

    /// Critical-path stage: scan `Y = B_packed * W` and add the single-KSK prestaged mask `M_sess`
    /// across all `packed_rows * n_cols` live coefficients. Returns compact `b*`-only [`PackedStreamResponse`]
    /// plus the worker-retained [`ScanRecord`] (carrying `Y` for dispute openings).
    pub fn apply_prestaged_scan(
        &self,
        w: &IntWeight,
        query: &PackedStreamBatchQuery,
        pre: &PackedPrestagedMask,
    ) -> Option<(PackedStreamResponse, ScanRecord)> {
        if query.packed_rows != self.public.packed_rows {
            return None;
        }
        self.apply_prestaged_scan_slice(w, query, pre, 0)
    }

    /// Prestage and scan a [`PackedStreamBatchQuery`] in one call using the single uploaded Galois key.
    pub fn respond_packed_rows(
        &self,
        w: &IntWeight,
        query: &PackedStreamBatchQuery,
        upload_ksk: &KskUpload,
    ) -> Option<(PackedStreamResponse, ScanRecord, StreamMaskPublic)> {
        let pre = self.prestage_mask(w, upload_ksk).ok()?;
        let (resp, record) = self.apply_prestaged_scan(w, query, &pre)?;
        Some((resp, record, pre.public))
    }
}

/// Extracts all `packed_rows * w.n` rows of the linear packing operator `H'_{W, packed}`
/// (row-major by `(row_slot, col)`, each row of length `p.ell * p.n` canonical residues mod
/// `Q_STREAM`, gadget-major matching [`KskUpload::flatten_gadget_major`]).
///
/// Row `r * w.n + col` satisfies:
/// `b*_{packed}[r, col] - Y_{packed}[r, col] == <row, ksk_b> mod Q_STREAM`
/// for the single shared session Galois key `ksk_b`.
pub fn extract_packed_h_prime_rows_ntt(
    p: &StreamParams,
    seed: &Digest,
    layer: u64,
    w: &IntWeight,
    packed_rows: usize,
    block_cols: usize,
) -> Result<Vec<Vec<u64>>, StreamError> {
    p.validate()?;
    if packed_rows == 0
        || block_cols == 0
        || w.k == 0
        || w.n == 0
        || packed_rows.checked_mul(block_cols).is_none_or(|v| v > p.n)
    {
        return Err(StreamError::Shape);
    }
    let total_live = packed_rows.checked_mul(w.n).ok_or(StreamError::Shape)?;
    let n = p.n;
    let eng = PackedEngine::new(p, seed, layer, w, packed_rows, block_cols);
    let mut rows = Vec::with_capacity(total_live);
    eng.for_packed_blocks(true, |jb, bc| {
        let live = (total_live - jb * n).min(n);
        let blk_rows = extract_h_prime_block_from_chains(&eng.chain_eng, &bc, live);
        rows.extend(blk_rows);
    });
    if rows.len() != total_live {
        return Err(StreamError::Shape);
    }
    Ok(rows)
}

/// Computes all `packed_rows` per-row-slot Level-2 `Dispute58` `h_matrix_root`s (`[h_mat_root_r; packed_rows]`)
/// directly from `H'_{W, packed}` without materializing all rows at once beyond the bounded block batch.
pub fn packed_h_matrix_roots_ntt(
    p: &StreamParams,
    seed: &Digest,
    layer: u64,
    w: &IntWeight,
    packed_rows: usize,
    block_cols: usize,
) -> Result<Vec<[u8; 32]>, StreamError> {
    p.validate()?;
    if packed_rows == 0
        || block_cols == 0
        || w.k == 0
        || w.n == 0
        || packed_rows.checked_mul(block_cols).is_none_or(|v| v > p.n)
    {
        return Err(StreamError::Shape);
    }
    let total_live = packed_rows.checked_mul(w.n).ok_or(StreamError::Shape)?;
    let n = p.n;
    let eng = PackedEngine::new(p, seed, layer, w, packed_rows, block_cols);
    let mut col_roots = Vec::with_capacity(total_live);
    let mut first_err: Option<StreamError> = None;
    eng.for_packed_blocks(true, |jb, bc| {
        if first_err.is_some() {
            return;
        }
        let live = (total_live - jb * n).min(n);
        let blk_rows = extract_h_prime_block_from_chains(&eng.chain_eng, &bc, live);
        let blk_roots: Vec<Result<[u8; 32], StreamError>> =
            par_map(live, |j| h_col_root(&blk_rows[j]));
        for r in blk_roots {
            match r {
                Ok(root) => col_roots.push(root),
                Err(e) => {
                    first_err = Some(e);
                    break;
                }
            }
        }
    });
    if let Some(e) = first_err {
        return Err(e);
    }
    if col_roots.len() != total_live {
        return Err(StreamError::Shape);
    }
    Ok(col_roots
        .chunks_exact(w.n)
        .map(h_matrix_root)
        .collect())
}

/// Pre-decrypt Freivalds sketch for [`PackedStreamBatchQuery`] (`sk_reads == 0` on any worker tamper!).
///
/// Checks the exact `Z_{Q_STREAM}` linear relation over either all `packed_rows * n_cols` outputs OR any
/// sub-row slice `[row_offset .. row_offset + active_rows)` independently:
/// `<rho_{S, t}, b*_S> == <u_{S, t}, B_S> + <sum_{r in S} c_{r, t}, ksk_b> mod Q_STREAM` (`tau = 2`
/// independent probes => `2^-116` miss). Reads zero secret material and permanently retires on the
/// first relation failure.
pub(crate) struct PackedDirectStreamProbes {
    pub(crate) rho: Vec<Vec<u64>>,
    pub(crate) u: Vec<Vec<u64>>,
    /// Per-row-slot adjoint probes `c_rows[row_slot][probe][digit_l]` (each length `ring_n`).
    pub(crate) c_rows: Vec<Vec<Vec<Vec<u64>>>>,
}

impl Zeroize for PackedDirectStreamProbes {
    fn zeroize(&mut self) {
        for r in &mut self.rho {
            crate::c127_ctct_lora::zeroize_slice(r, 0u64);
        }
        for u in &mut self.u {
            crate::c127_ctct_lora::zeroize_slice(u, 0u64);
        }
        for row in &mut self.c_rows {
            for ct in row {
                for cl in ct {
                    crate::c127_ctct_lora::zeroize_slice(cl, 0u64);
                }
            }
        }
    }
}

impl Drop for PackedDirectStreamProbes {
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl ZeroizeOnDrop for PackedDirectStreamProbes {}

pub struct PackedDirectStreamSketch {
    params: StreamParams,
    layer: u64,
    packed_rows: usize,
    k: usize,
    n_cols: usize,
    block_cols: usize,
    tau_count: usize,
    pub(crate) probes_inner: RwLock<PackedDirectStreamProbes>,
    retired: AtomicBool,
}

impl Zeroize for PackedDirectStreamSketch {
    fn zeroize(&mut self) {
        self.retired.store(true, Ordering::SeqCst);
        match self.probes_inner.get_mut() {
            Ok(g) => g.zeroize(),
            Err(e) => e.into_inner().zeroize(),
        }
    }
}

impl Drop for PackedDirectStreamSketch {
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl ZeroizeOnDrop for PackedDirectStreamSketch {}

fn packed_rho_live(
    seed: &Digest,
    p: &StreamParams,
    layer: u64,
    packed_rows: usize,
    block_cols: usize,
    t: usize,
    total_outputs: usize,
) -> Vec<u64> {
    let mut h = Ts::new(ds::FREIVALDS);
    h.absorb(seed)
        .absorb(STREAM_TAG_PACKED_PROBE)
        .absorb_u64(layer)
        .absorb_u64(packed_rows as u64)
        .absorb_u64(block_cols as u64)
        .absorb_u64(t as u64);
    p.absorb(&mut h);
    let mut st = h.reader();
    (0..total_outputs).map(|_| st.next_below(Q_STREAM)).collect()
}

impl PackedDirectStreamSketch {
    pub fn build(
        plp: &PackedStreamLayerParams,
        w: &IntWeight,
        entropy: &SeedSource,
    ) -> Result<Self, StreamError> {
        Self::build_tau(plp, w, entropy, STREAM_SKETCH_TAU)
    }

    pub fn build_tau(
        plp: &PackedStreamLayerParams,
        w: &IntWeight,
        entropy: &SeedSource,
        tau_probes: usize,
    ) -> Result<Self, StreamError> {
        let p = &plp.base.params;
        plp.check_ranges()?;
        if weight_digest_i8(&w.w, w.k, w.n) != plp.base.w_digest
            || w.k != plp.base.k
            || w.n != plp.base.n_cols
            || !(STREAM_MIN_SKETCH_TAU..=64).contains(&tau_probes)
        {
            return Err(StreamError::Weight);
        }
        let rho_seed = Zeroizing::new(entropy.draw(b"dark-pouw/stream-reinspire/packed-sketch"));
        let total_outputs = plp.packed_rows * plp.base.n_cols;
        let rho: Vec<Vec<u64>> = (0..tau_probes)
            .map(|t| packed_rho_live(&rho_seed, p, plp.base.layer, plp.packed_rows, plp.block_cols, t, total_outputs))
            .collect();
        Self::build_with_probes(plp, w, rho)
    }

    pub(crate) fn new_internal(
        params: StreamParams,
        layer: u64,
        packed_rows: usize,
        k: usize,
        n_cols: usize,
        block_cols: usize,
        rho: Vec<Vec<u64>>,
        u: Vec<Vec<u64>>,
        c_rows: Vec<Vec<Vec<Vec<u64>>>>,
        retired: bool,
    ) -> Self {
        let tau_count = rho.len();
        let mut inner = PackedDirectStreamProbes { rho, u, c_rows };
        if retired {
            inner.zeroize();
        }
        Self {
            params,
            layer,
            packed_rows,
            k,
            n_cols,
            block_cols,
            tau_count,
            probes_inner: RwLock::new(inner),
            retired: AtomicBool::new(retired),
        }
    }

    fn retire_and_zeroize(&self) {
        self.retired.store(true, Ordering::SeqCst);
        let mut g = self.probes_inner.write().unwrap_or_else(|e| e.into_inner());
        g.zeroize();
    }

    /// Build from explicit probes `rho[t]` (`packed_rows * n_cols` residues each, row-major by
    /// `(row_slot, col)`) using the `< 32 MiB` streaming-step Horner adjoint ([`Self::build_with_probes_streaming`]).
    /// `u` and `c_rows` are `F_q`-linear in `rho`, which both 1-server Merkle-authenticated RAA PIR and
    /// legacy [`Self::from_linear_shares`] rely on.
    pub fn build_with_probes(
        plp: &PackedStreamLayerParams,
        w: &IntWeight,
        rho: Vec<Vec<u64>>,
    ) -> Result<Self, StreamError> {
        Self::build_with_probes_streaming(plp, w, rho)
    }

    /// Bounded-RAM (`< 32 MiB` transient working set) streaming-step Horner adjoint sketch builder:
    /// fuses `adjoint_hat` directly into each Horner step (zero `bc.d` allocation) and tiles
    /// `col_mask_spectra` in bounded column tiles, producing 100% bit-identical `(u, c_rows)` to the
    /// full-block-buffer reference.
    pub fn build_with_probes_streaming(
        plp: &PackedStreamLayerParams,
        w: &IntWeight,
        rho: Vec<Vec<u64>>,
    ) -> Result<Self, StreamError> {
        let p = &plp.base.params;
        plp.check_ranges()?;
        if weight_digest_i8(&w.w, w.k, w.n) != plp.base.w_digest || w.k != plp.base.k || w.n != plp.base.n_cols {
            return Err(StreamError::Weight);
        }
        let n_cols = plp.base.n_cols;
        let total_outputs = plp.packed_rows * n_cols;
        let tau_probes = rho.len();
        if tau_probes < sketch_build_probe_floor()
            || tau_probes > 64
            || rho.iter().any(|r| r.len() != total_outputs || r.iter().any(|&v| v >= Q_STREAM))
        {
            return Err(StreamError::Shape);
        }
        let eng = PackedEngine::new(p, &plp.base.seed, plp.base.layer, w, plp.packed_rows, plp.block_cols);
        let (_mask, c_rows) = eng.stream_packed_blocks_and_adjoint(Some(&rho));
        let u: Vec<Vec<u64>> = rho
            .iter()
            .map(|r| {
                let mut u_flat = Vec::with_capacity(plp.packed_rows * w.k);
                for row in 0..plp.packed_rows {
                    let rho_row = &r[row * w.n..(row + 1) * w.n];
                    u_flat.extend_from_slice(&scan_image(w, rho_row));
                }
                u_flat
            })
            .collect();
        Ok(Self::new_internal(
            *p,
            plp.base.layer,
            plp.packed_rows,
            plp.base.k,
            n_cols,
            plp.block_cols,
            rho,
            u,
            c_rows,
            false,
        ))
    }

    /// Reference implementation retaining `bc.d` via `for_packed_blocks(true)` + `adjoint_hat`,
    /// kept under `#[cfg(test)]` to verify bit-exact parity of [`Self::build_with_probes_streaming`].
    #[cfg(test)]
    pub(crate) fn build_with_probes_reference(
        plp: &PackedStreamLayerParams,
        w: &IntWeight,
        rho: Vec<Vec<u64>>,
    ) -> Result<Self, StreamError> {
        let p = &plp.base.params;
        plp.check_ranges()?;
        if weight_digest_i8(&w.w, w.k, w.n) != plp.base.w_digest || w.k != plp.base.k || w.n != plp.base.n_cols {
            return Err(StreamError::Weight);
        }
        let n_cols = plp.base.n_cols;
        let total_outputs = plp.packed_rows * n_cols;
        let tau_probes = rho.len();
        if tau_probes < sketch_build_probe_floor()
            || tau_probes > 64
            || rho.iter().any(|r| r.len() != total_outputs || r.iter().any(|&v| v >= Q_STREAM))
        {
            return Err(StreamError::Shape);
        }
        let eng = PackedEngine::new(p, &plp.base.seed, plp.base.layer, w, plp.packed_rows, plp.block_cols);
        let n = p.n;
        let ell = p.ell;
        let mut c_hat_rows = vec![vec![vec![0u64; ell * n]; tau_probes]; plp.packed_rows];
        eng.for_packed_blocks(true, |jb, bc| {
            let lo = jb * n;
            let hi = ((jb + 1) * n).min(total_outputs);
            if lo >= hi {
                return;
            }
            let r_lo = lo / n_cols;
            let r_hi = (hi - 1) / n_cols;
            for r in r_lo..=r_hi {
                let row_lo = (r * n_cols).max(lo);
                let row_hi = ((r + 1) * n_cols).min(hi);
                let rhos_blk: Vec<Vec<u64>> = rho
                    .iter()
                    .map(|rv| {
                        let mut v = vec![0u64; n];
                        v[row_lo - lo..row_hi - lo].copy_from_slice(&rv[row_lo..row_hi]);
                        v
                    })
                    .collect();
                eng.chain_eng.adjoint_hat(&bc, &rhos_blk, &mut c_hat_rows[r]);
            }
        });
        let c_rows: Vec<Vec<Vec<Vec<u64>>>> = c_hat_rows
            .into_iter()
            .map(|row_probes| {
                row_probes
                    .into_iter()
                    .map(|ct| {
                        ct.chunks_exact(n)
                            .map(|cl| {
                                let mut v = cl.to_vec();
                                eng.chain_eng.ntt.fwd_transpose(&mut v);
                                v
                            })
                            .collect()
                    })
                    .collect()
            })
            .collect();
        let u: Vec<Vec<u64>> = rho
            .iter()
            .map(|r| {
                let mut u_flat = Vec::with_capacity(plp.packed_rows * w.k);
                for row in 0..plp.packed_rows {
                    let rho_row = &r[row * w.n..(row + 1) * w.n];
                    u_flat.extend_from_slice(&scan_image(w, rho_row));
                }
                u_flat
            })
            .collect();
        Ok(Self::new_internal(
            *p,
            plp.base.layer,
            plp.packed_rows,
            plp.base.k,
            n_cols,
            plp.block_cols,
            rho,
            u,
            c_rows,
            false,
        ))
    }

    pub fn probes_rho(&self) -> Vec<Vec<u64>> {
        self.probes_inner.read().unwrap_or_else(|e| e.into_inner()).rho.clone()
    }

    pub fn is_retired(&self) -> bool {
        self.retired.load(Ordering::SeqCst)
    }

    pub fn probes(&self) -> usize {
        self.tau_count
    }

    /// Serialized residues: probes, scan images and packing images, with no phantom seed field.
    pub fn state_bytes(&self) -> usize {
        let tau = self.tau_count;
        (tau * self.packed_rows * (self.params.ell * self.params.n + self.k + self.n_cols) * STREAM_Q_BITS as usize)
            .div_ceil(8)
    }

    /// Pre-decrypt check for sub-row slice `[row_offset .. row_offset + active_rows)` of a packed session.
    /// Reads no secret; permanently retires and zeroizes probe material in RAM on the first algebraic mismatch.
    pub fn verify_packed_slice(
        &self,
        plp: &PackedStreamLayerParams,
        row_offset: usize,
        active_rows: usize,
        b_packed: &[i64],
        b_star: &[u64],
        ksk: &KskUpload,
    ) -> bool {
        let (p, n) = (&self.params, self.params.n);
        if self.tau_count < sketch_build_probe_floor()
            || plp.check_ranges().is_err()
            || plp.base.layer != self.layer
            || plp.base.params != *p
            || plp.packed_rows != self.packed_rows
            || plp.base.k != self.k
            || plp.base.n_cols != self.n_cols
            || plp.block_cols != self.block_cols
            || active_rows == 0
            || row_offset >= self.packed_rows
            || active_rows > self.packed_rows - row_offset
            || b_packed.len() != active_rows * self.k
            || b_star.len() != active_rows * self.n_cols
            || ksk.b.len() != p.ell
            || ksk.b.iter().any(|b| b.len() != n || b.iter().any(|&v| v >= Q_STREAM))
            || b_star.iter().any(|&v| v >= Q_STREAM)
        {
            return false;
        }
        if self.is_retired() {
            return false;
        }
        let diff = {
            let g = self.probes_inner.read().unwrap_or_else(|e| e.into_inner());
            if self.is_retired() {
                return false;
            }
            let mut diff = 0u64;
            if g.rho.len() == 2 {
                for dr in 0..active_rows {
                    let r = row_offset + dr;
                    let b_star_row = &b_star[dr * self.n_cols..(dr + 1) * self.n_cols];
                    let b_in_row = &b_packed[dr * self.k..(dr + 1) * self.k];
                    let y_lo = r * self.n_cols;
                    let y_hi = y_lo + self.n_cols;
                    let x_lo = r * self.k;
                    let x_hi = x_lo + self.k;
                    let (lhs0, lhs1) =
                        ntt_q_simd::dot_q_pair(&g.rho[0][y_lo..y_hi], &g.rho[1][y_lo..y_hi], b_star_row);
                    let (mut rhs0, mut rhs1) =
                        ntt_q_simd::dot_q_signed_pair(&g.u[0][x_lo..x_hi], &g.u[1][x_lo..x_hi], b_in_row);
                    for l in 0..p.ell {
                        let (c0, c1) =
                            ntt_q_simd::dot_q_pair(&g.c_rows[r][0][l], &g.c_rows[r][1][l], &ksk.b[l]);
                        rhs0 = addq(rhs0, c0);
                        rhs1 = addq(rhs1, c1);
                    }
                    diff |= (lhs0 ^ rhs0) | (lhs1 ^ rhs1);
                }
            } else if g.rho.len() == 3 {
                for dr in 0..active_rows {
                    let r = row_offset + dr;
                    let b_star_row = &b_star[dr * self.n_cols..(dr + 1) * self.n_cols];
                    let b_in_row = &b_packed[dr * self.k..(dr + 1) * self.k];
                    let y_lo = r * self.n_cols;
                    let y_hi = y_lo + self.n_cols;
                    let x_lo = r * self.k;
                    let x_hi = x_lo + self.k;
                    let (lhs0, lhs1) =
                        ntt_q_simd::dot_q_pair(&g.rho[0][y_lo..y_hi], &g.rho[1][y_lo..y_hi], b_star_row);
                    let lhs2 = dot_q(&g.rho[2][y_lo..y_hi], b_star_row);
                    let (mut rhs0, mut rhs1) =
                        ntt_q_simd::dot_q_signed_pair(&g.u[0][x_lo..x_hi], &g.u[1][x_lo..x_hi], b_in_row);
                    let mut rhs2 = dot_q_signed(&g.u[2][x_lo..x_hi], b_in_row);
                    for l in 0..p.ell {
                        let (c0, c1) =
                            ntt_q_simd::dot_q_pair(&g.c_rows[r][0][l], &g.c_rows[r][1][l], &ksk.b[l]);
                        let c2 = dot_q(&g.c_rows[r][2][l], &ksk.b[l]);
                        rhs0 = addq(rhs0, c0);
                        rhs1 = addq(rhs1, c1);
                        rhs2 = addq(rhs2, c2);
                    }
                    diff |= (lhs0 ^ rhs0) | (lhs1 ^ rhs1) | (lhs2 ^ rhs2);
                }
            } else {
                for dr in 0..active_rows {
                    let r = row_offset + dr;
                    let b_star_row = &b_star[dr * self.n_cols..(dr + 1) * self.n_cols];
                    let b_in_row = &b_packed[dr * self.k..(dr + 1) * self.k];
                    let y_lo = r * self.n_cols;
                    let y_hi = y_lo + self.n_cols;
                    let x_lo = r * self.k;
                    let x_hi = x_lo + self.k;
                    for t in 0..g.rho.len() {
                        let lhs = dot_q(&g.rho[t][y_lo..y_hi], b_star_row);
                        let mut rhs = dot_q_signed(&g.u[t][x_lo..x_hi], b_in_row);
                        for l in 0..p.ell {
                            rhs = addq(rhs, dot_q(&g.c_rows[r][t][l], &ksk.b[l]));
                        }
                        diff |= lhs ^ rhs;
                    }
                }
            }
            diff
        };
        let ok = std::hint::black_box(diff) == 0;
        if !ok {
            self.retire_and_zeroize();
        }
        ok
    }

    /// Pre-decrypt check across all `packed_rows` packed rows with ONE key dot-product.
    /// Reads no secret; permanently retires on the first algebraic mismatch.
    pub fn verify_packed(
        &self,
        plp: &PackedStreamLayerParams,
        b_packed: &[i64],
        b_star: &[u64],
        ksk: &KskUpload,
    ) -> bool {
        self.verify_packed_slice(plp, 0, self.packed_rows, b_packed, b_star, ksk)
    }
}

trait QueryActScalar: Copy {
    fn encrypt_slot_center(mask: &[u64], noise: &[i64], x: &[Self], delta_bits: u32, out: &mut [i64]);
}

impl QueryActScalar for i8 {
    #[inline]
    fn encrypt_slot_center(mask: &[u64], noise: &[i64], x: &[Self], delta_bits: u32, out: &mut [i64]) {
        ntt_q_simd::encrypt_slot_center_i8(mask, noise, x, delta_bits, out);
    }
}

impl QueryActScalar for i16 {
    #[inline]
    fn encrypt_slot_center(mask: &[u64], noise: &[i64], x: &[Self], delta_bits: u32, out: &mut [i64]) {
        ntt_q_simd::encrypt_slot_center_i16(mask, noise, x, delta_bits, out);
    }
}

impl StreamSession {
    fn query_packed_slice_inner<T: QueryActScalar>(
        &self,
        plp: &PackedStreamLayerParams,
        x: &[T],
        row_offset: usize,
        active_rows: usize,
        pad_to_full: bool,
    ) -> Result<(PackedStreamBatchQuery, PackedStreamPending), StreamError> {
        plp.check_ranges()?;
        let send_rows = if pad_to_full { plp.packed_rows } else { active_rows };
        if self.rows() == 0
            || plp.base.params != self.params
            || active_rows == 0
            || row_offset >= plp.packed_rows
            || send_rows == 0
            || send_rows > plp.packed_rows - row_offset
            || active_rows > send_rows
            || x.len() != active_rows * plp.base.k
        {
            return Err(StreamError::Shape);
        }
        {
            let mut used = self.used_packed.lock().expect("packed session ledger");
            let key = (plp.base.layer, plp.packed_rows, plp.block_cols);
            let slots = used.entry(key).or_insert_with(|| vec![false; plp.packed_rows]);
            if slots.len() != plp.packed_rows {
                return Err(StreamError::Shape);
            }
            for r in row_offset..row_offset + send_rows {
                if slots[r] {
                    return Err(StreamError::SecretReuse);
                }
            }
            for r in row_offset..row_offset + send_rows {
                slots[r] = true;
            }
        }
        let p = &self.params;
        let ntt = NttQ::for_degree(p.n);
        let eta = p.cbd_eta();

        let mut s_hat = Zeroizing::new(self.secrets[0].iter().map(|&sv| res_small(sv as i64)).collect::<Vec<u64>>());
        ntt.fwd(&mut s_hat);
        let mut s_shoup = ntt_q_simd::ShoupPoly::from_canonical(&s_hat);
        let mut b_packed = vec![0i64; send_rows * plp.base.k];
        let mut noise_buf = Zeroizing::new(vec![0i64; plp.block_cols]);

        // Each packed row slot draws its own independent domain-separated CBD(eta) noise stream
        // so sequential sub-row consumption across tokens never reuses any noise coordinate.
        let mut row_streams: Vec<FieldStream> = (row_offset..row_offset + send_rows)
            .map(|r| stream_for_packed_row(&self.noise_seed, plp.base.layer, plp.packed_rows, plp.block_cols, r))
            .collect();

        for tb in 0..plp.k_tiles {
            let mut a = Zeroizing::new(expand_packed_a_block(
                &plp.base.seed,
                p,
                plp.base.layer,
                plp.packed_rows,
                plp.block_cols,
                tb,
            ));
            ntt.fwd(&mut a);
            ntt_q_simd::pointwise_mul_shoup_lazy_inplace(&mut a, &s_shoup.w, &s_shoup.ws62);
            ntt.inv(&mut a);

            let k0 = tb * plp.block_cols;
            let rem = plp.block_cols.min(plp.base.k - k0);
            for dr in 0..send_rows {
                let r = row_offset + dr;
                let st = &mut row_streams[dr];
                for nv in &mut noise_buf[..rem] {
                    *nv = cbd_with_eta(st, eta);
                }
                let slot_base = r * plp.block_cols;
                let mask_sl = &a[slot_base..slot_base + rem];
                let out_sl = &mut b_packed[dr * plp.base.k + k0..dr * plp.base.k + k0 + rem];
                if dr < active_rows {
                    T::encrypt_slot_center(
                        mask_sl,
                        &noise_buf[..rem],
                        &x[dr * plp.base.k + k0..dr * plp.base.k + k0 + rem],
                        plp.base.delta_bits,
                        out_sl,
                    );
                } else {
                    ntt_q_simd::encrypt_slot_center_zero(mask_sl, &noise_buf[..rem], out_sl);
                }
            }
        }
        s_shoup.zeroize();

        let query = PackedStreamBatchQuery {
            layer: plp.base.layer,
            packed_rows: send_rows,
            k: plp.base.k,
            block_cols: plp.block_cols,
            ring_n: p.n,
            k_tiles: plp.k_tiles,
            b_packed: b_packed.clone(),
        };
        let pending = PackedStreamPending {
            packed_rows: plp.packed_rows,
            row_offset,
            send_rows,
            active_rows,
            layer: plp.base.layer,
            k: plp.base.k,
            block_cols: plp.block_cols,
            b_packed,
            context: plp.query_context(),
        };
        Ok((query, pending))
    }

    /// Encrypt `active_rows <= plp.packed_rows` activation rows (`i8`) into disjoint negacyclic
    /// coefficient slots of a full-batch single-KSK [`PackedStreamBatchQuery`]. Any padding rows
    /// `active_rows..plp.packed_rows` receive full RLWE `-s*a + e` slot blinding.
    pub fn query_packed_rows(
        &self,
        plp: &PackedStreamLayerParams,
        x: &[i8],
        active_rows: usize,
    ) -> Result<(PackedStreamBatchQuery, PackedStreamPending), StreamError> {
        if active_rows == 0 || active_rows > plp.packed_rows || x.len() != active_rows * plp.base.k {
            return Err(StreamError::Shape);
        }
        plp.check_window_i8(x)?;
        self.query_packed_slice_inner(plp, x, 0, active_rows, true)
    }

    /// Direct `i16` limb-fused variant of [`Self::query_packed_rows`]: encodes wider activations
    /// (e.g., `B_act = 10` `[-511, 511]`) directly in a single residue whenever `|x . W_col|` fits
    /// `plp.base.msg_abs_max` (cutting balanced-radix limbs `2 -> 1` on real Bonsai layers).
    pub fn query_packed_rows_i16(
        &self,
        plp: &PackedStreamLayerParams,
        x: &[i16],
        active_rows: usize,
    ) -> Result<(PackedStreamBatchQuery, PackedStreamPending), StreamError> {
        if active_rows == 0 || active_rows > plp.packed_rows || x.len() != active_rows * plp.base.k {
            return Err(StreamError::Shape);
        }
        plp.check_window_i16(x)?;
        self.query_packed_slice_inner(plp, x, 0, active_rows, true)
    }

    /// Encrypt ONLY `active_rows` activation rows (`i8`) into sub-row slice
    /// `[row_offset .. row_offset + active_rows)` of this `R = plp.packed_rows` single-KSK session.
    /// Each `(layer, row_slot)` can be consumed at most once (`StreamError::SecretReuse` otherwise).
    pub fn query_packed_slice(
        &self,
        plp: &PackedStreamLayerParams,
        x: &[i8],
        row_offset: usize,
        active_rows: usize,
    ) -> Result<(PackedStreamBatchQuery, PackedStreamPending), StreamError> {
        if active_rows == 0
            || row_offset >= plp.packed_rows
            || active_rows > plp.packed_rows - row_offset
            || x.len() != active_rows * plp.base.k
        {
            return Err(StreamError::Shape);
        }
        plp.check_window_i8(x)?;
        self.query_packed_slice_inner(plp, x, row_offset, active_rows, false)
    }

    /// Direct `i16` limb-fused sub-row slice variant of [`Self::query_packed_slice`]: encrypts and
    /// transmits ONLY `active_rows * k` residues for slice `[row_offset .. row_offset + active_rows)`.
    pub fn query_packed_slice_i16(
        &self,
        plp: &PackedStreamLayerParams,
        x: &[i16],
        row_offset: usize,
        active_rows: usize,
    ) -> Result<(PackedStreamBatchQuery, PackedStreamPending), StreamError> {
        if active_rows == 0
            || row_offset >= plp.packed_rows
            || active_rows > plp.packed_rows - row_offset
            || x.len() != active_rows * plp.base.k
        {
            return Err(StreamError::Shape);
        }
        plp.check_window_i16(x)?;
        self.query_packed_slice_inner(plp, x, row_offset, active_rows, false)
    }

    /// Verify `resp` strictly BEFORE reading any secret key (`sk_reads == 0` on shape, mask, or
    /// [`PackedDirectStreamSketch`] failure), then decrypt and return the `active_rows * n_cols`
    /// exact integer outputs. Works for both full-batch and sub-row slice queries.
    pub fn verify_and_decrypt_packed(
        &self,
        pending: PackedStreamPending,
        plp: &PackedStreamLayerParams,
        resp: &PackedStreamResponse,
        mask: &StreamMaskPublic,
        sketch: &PackedDirectStreamSketch,
    ) -> Result<Vec<i64>, StreamReject> {
        let p = &self.params;
        if plp.check_ranges().is_err()
            || self.rows() == 0
            || plp.base.params != *p
            || pending.layer != plp.base.layer
            || pending.packed_rows != plp.packed_rows
            || pending.k != plp.base.k
            || pending.block_cols != plp.block_cols
            || pending.row_offset >= plp.packed_rows
            || pending.send_rows == 0
            || pending.send_rows > plp.packed_rows - pending.row_offset
            || pending.active_rows == 0
            || pending.active_rows > pending.send_rows
            || pending.context != plp.query_context()
            || resp.packed_rows != pending.send_rows
            || resp.n_cols != plp.base.n_cols
            || resp.b_star.len() != pending.send_rows * plp.base.n_cols
            || resp.b_star.iter().any(|&v| v >= Q_STREAM)
        {
            return Err(StreamReject::Shape);
        }
        if !mask.is_canonical(p.n, plp.out_blocks)
            || packed_mask_public_digest(
                p,
                &plp.base.seed,
                plp.base.layer,
                plp.packed_rows,
                plp.block_cols,
                &plp.base.w_digest,
                &mask.a1,
                &mask.a2,
            ) != plp.base.mask_digest
        {
            return Err(StreamReject::MaskPublic);
        }
        if !sketch.verify_packed_slice(
            plp,
            pending.row_offset,
            pending.send_rows,
            &pending.b_packed,
            &resp.b_star,
            &self.ksks[0],
        ) {
            return Err(StreamReject::Direct);
        }
        Ok(self.decrypt_packed_verified(plp, &resp.b_star, mask, pending.row_offset, pending.active_rows))
    }

    /// Private decryption after all public and Freivalds sketch checks pass.
    /// Only evaluates the output ring blocks overlapping `[row_offset .. row_offset + active_rows)`.
    fn decrypt_packed_verified(
        &self,
        plp: &PackedStreamLayerParams,
        b_star: &[u64],
        mask: &StreamMaskPublic,
        row_offset: usize,
        active_rows: usize,
    ) -> Vec<i64> {
        self.sk_reads.fetch_add(1, Ordering::SeqCst);
        let n = self.params.n;
        let ntt = NttQ::for_degree(n);
        let mut s_hat = Zeroizing::new(self.secrets[0].iter().map(|&sv| res_small(sv as i64)).collect::<Vec<u64>>());
        ntt.fwd(&mut s_hat);
        let mut s_shoup = ntt_q_simd::ShoupPoly::from_canonical(&s_hat);
        let mut s_rev_shoup = s_shoup.reversed();

        let flat_start = row_offset * plp.base.n_cols;
        let active_outputs = active_rows * plp.base.n_cols;
        let flat_end = flat_start + active_outputs;
        let jb_start = flat_start / n;
        let jb_end = flat_end.div_ceil(n);

        let mut out = vec![0i64; active_outputs];
        let mut a1_hat = Zeroizing::new(vec![0u64; n]);
        let mut a2_hat = Zeroizing::new(vec![0u64; n]);
        let mut phase = Zeroizing::new(vec![0u64; n]);

        for jb in jb_start..jb_end {
            let blk_lo = jb * n;
            a1_hat.copy_from_slice(&mask.a1[jb]);
            a2_hat.copy_from_slice(&mask.a2[jb]);
            ntt.fwd(&mut a1_hat);
            ntt.fwd(&mut a2_hat);
            ntt_q_simd::pointwise_dot2_shoup_lazy(
                &a1_hat,
                &s_shoup.w,
                &s_shoup.ws62,
                &a2_hat,
                &s_rev_shoup.w,
                &s_rev_shoup.ws62,
                &mut phase,
            );
            ntt.inv(&mut phase);
            let lo = flat_start.max(blk_lo);
            let hi = flat_end.min(blk_lo + n);
            ntt_q_simd::decrypt_round_shift(
                &phase[lo - blk_lo..hi - blk_lo],
                &b_star[lo - flat_start..hi - flat_start],
                plp.base.delta_bits,
                &mut out[lo - flat_start..hi - flat_start],
            );
        }
        s_shoup.zeroize();
        s_rev_shoup.zeroize();
        out
    }

    /// Single-use ephemeral decryption strictly for 1-server Merkle-authenticated RAA PIR record
    /// fetches ([`sketch_io::fetch_raa_sketch_via_single_server_pir`]).
    ///
    /// Consumes `self` by value so the ephemeral PIR secret is destroyed immediately and can never
    /// be reused for inference or adaptive retries. Caller MUST authenticate every decrypted record
    /// against the pinned 32-byte `raa_sketch_root` before accepting any data.
    pub(crate) fn decrypt_ephemeral_merkle_pir_packed(
        self,
        pending: PackedStreamPending,
        plp: &PackedStreamLayerParams,
        resp: &PackedStreamResponse,
        mask: &StreamMaskPublic,
    ) -> Result<Vec<i64>, StreamError> {
        let p = &self.params;
        if plp.check_ranges().is_err()
            || self.rows() == 0
            || plp.base.params != *p
            || pending.layer != plp.base.layer
            || pending.packed_rows != plp.packed_rows
            || pending.k != plp.base.k
            || pending.block_cols != plp.block_cols
            || pending.row_offset >= plp.packed_rows
            || pending.send_rows == 0
            || pending.send_rows > plp.packed_rows - pending.row_offset
            || pending.active_rows == 0
            || pending.active_rows > pending.send_rows
            || pending.context != plp.query_context()
            || resp.packed_rows != pending.send_rows
            || resp.n_cols != plp.base.n_cols
            || resp.b_star.len() != pending.send_rows * plp.base.n_cols
            || resp.b_star.iter().any(|&v| v >= Q_STREAM)
        {
            return Err(StreamError::Shape);
        }
        if !mask.is_canonical(p.n, plp.out_blocks)
            || packed_mask_public_digest(
                p,
                &plp.base.seed,
                plp.base.layer,
                plp.packed_rows,
                plp.block_cols,
                &plp.base.w_digest,
                &mask.a1,
                &mask.a2,
            ) != plp.base.mask_digest
        {
            return Err(StreamError::MerkleMismatch);
        }
        Ok(self.decrypt_packed_verified(plp, &resp.b_star, mask, pending.row_offset, pending.active_rows))
    }
}

// ---------------------------------------------------------------------------------------------------------
// BSGS-Epoch-StreamReinsPIRe (8x4 Acyclic Subring Time-Slot Packing + Shift-Equivariant 3-Probe Sketch)
// ---------------------------------------------------------------------------------------------------------
//
// Factors the cyclotomic ring degree `n = T * d_feat` (`2048 = 64 * 32` in `Everyday80`,
// `4096 = 128 * 32` in `Standard128`), setting `U = X^{d_feat}` and `L = F_q[U] / (U^T + 1) ⊂ R_n`.
//
// - The Galois subgroup fixing `L` is `G_T = { tau_h : h == 1 (mod 2T) }`, cyclic of order `d_feat = 32`
//   with generator `sigma = tau_g`, `g = 5^{T/2} mod 2n`.
// - Factoring `d_feat = B1 * B2 = 8 * 4` yields an acyclic 2-stage BSGS key-switching graph
//   `s -> u -> v` (`12` gadget keys, `z = 128`, `ell = 9`, `108` polynomials) with ZERO circular/KDRLWE
//   assumption and `50.5x` (`Everyday80`) to `101.1x` (`Standard128`) fewer key-switch digit NTTs/token
//   than full-ring Horner packing.
// - CRITICAL GUARDRAIL: all three secrets `s, u, v` MUST be sampled over the full degree-`n` ring `R_n`
//   (`CBD(8)^n`), NEVER inside the degree-`T` subring `L` (which drops lattice security to 0 bits).
// - Because `G_T` fixes `U = X^{d_feat}`, packing is `L`-linear (`H'_t(ksk) = H'_0(U^{-t} ksk)`), so
//   the client stores ONLY row-0 adjoint `c_0 = (H'_0)^T rho` (`T`-fold smaller client adjoint!) and
//   verifies every active row `t` individually using constant-time bitwise-OR accumulation over
//   `tau = 3` probes (`< 2^-134` lifetime forgery at `Q_tot = 2^40`, `sk_reads == 0` on tamper).

/// Canonical subring feature width (`d_feat = 32 = 2 * 16`, aligned to `Dispute58` `SUB_CHUNK = 16`).
pub const BSGS_SUBRING_D_FEAT: usize = 32;
/// Baby-step factor `B1 = 8` (`B1 * B2 = 32`).
pub const BSGS_SUBRING_B1: usize = 8;
/// Giant-step factor `B2 = 4` (`B1 * B2 = 32`).
pub const BSGS_SUBRING_B2: usize = 4;
/// Balanced gadget digit width `z_bits = 7` (`z = 128`, balanced digits in `[-64, 64]`).
pub const BSGS_SUBRING_Z_BITS: u32 = 7;
/// Gadget length `ell = 9` (`7 * 9 = 63 >= 58 + 1` bits, covering `Q_STREAM`).
pub const BSGS_SUBRING_ELL: usize = 9;
/// Total acyclic BSGS keys (`B1 + B2 = 12`, `s -> u -> v`).
pub const BSGS_SUBRING_NUM_KEYS: usize = BSGS_SUBRING_B1 + BSGS_SUBRING_B2;
/// Total KSK polynomials in one acyclic `8x4` BSGS upload (`12 * 9 = 108`).
pub const BSGS_SUBRING_NUM_KSK_POLYS: usize = BSGS_SUBRING_NUM_KEYS * BSGS_SUBRING_ELL;
/// Persistent pre-decrypt probe count (`tau = 3`: `< 2^-134` forgery over `2^40` queries in `F_{Q_STREAM}`).
pub const BSGS_SKETCH_TAU: usize = 3;
/// Minimum probe count for a persistent shift-equivariant `BsgsSubringSketch`.
pub const BSGS_MIN_SKETCH_TAU: usize = 3;
/// Default lifetime cell count certified by [`BsgsNoiseCertificate`] (`2^30` cells).
pub const BSGS_CERTIFIED_LIFETIME_CELLS: u64 = 1u64 << 30;

const STREAM_TAG_BSGS_A_BLOCK: &[u8] = b"dark-pouw/stream-reinspire/bsgs-a-block/v1";
const STREAM_TAG_BSGS_KSK1_A: &[u8] = b"dark-pouw/stream-reinspire/bsgs-ksk1-a/v1";
const STREAM_TAG_BSGS_KSK2_A: &[u8] = b"dark-pouw/stream-reinspire/bsgs-ksk2-a/v1";
const STREAM_TAG_BSGS_LAYER: &[u8] = b"dark-pouw/stream-reinspire/bsgs-layer/v1";
const STREAM_TAG_BSGS_QUERY: &[u8] = b"dark-pouw/stream-reinspire/bsgs-query/v1";
const STREAM_TAG_BSGS_MASK: &[u8] = b"dark-pouw/stream-reinspire/bsgs-mask/v1";
const STREAM_TAG_BSGS_PROBE: &[u8] = b"dark-pouw/stream-reinspire/bsgs-probe/v1";

/// Magic of an encoded [`BsgsSketchRecord`].
pub const BSGS_SKETCH_RECORD_MAGIC: &[u8; 8] = b"HFBSG\x01\0\0";
// V2 replaces the explicit probes with a private 32-byte generator seed.
const BSGS_SEEDED_MAGIC: &[u8; 8] = b"HFBSG\x02\0\0";
const BSGS_RECORD_INTEGRITY_DOMAIN: &[u8] = b"dark-pouw/stream-reinspire/bsgs-record-integrity/v1";

/// Constant-time bitwise-OR check across three `(lhs, rhs)` probe pairs:
/// `((lhs0 ^ rhs0) | (lhs1 ^ rhs1) | (lhs2 ^ rhs2)) == 0`.
#[inline]
pub(crate) fn ct_eq_3(lhs0: u64, rhs0: u64, lhs1: u64, rhs1: u64, lhs2: u64, rhs2: u64) -> bool {
    std::hint::black_box((lhs0 ^ rhs0) | (lhs1 ^ rhs1) | (lhs2 ^ rhs2)) == 0
}

#[inline]
fn pow_mod_usize(mut base: usize, mut exp: usize, modulus: usize) -> usize {
    let mut r = 1usize % modulus;
    base %= modulus;
    while exp > 0 {
        if exp & 1 == 1 {
            r = ((r as u128 * base as u128) % modulus as u128) as usize;
        }
        base = ((base as u128 * base as u128) % modulus as u128) as usize;
        exp >>= 1;
    }
    r
}

/// Cyclic generator `g = 5^{T/2} mod 2n` of the order-`d_feat` Galois subgroup `G_T` fixing
/// `L = F_q[U] / (U^T + 1)` (`U = X^{d_feat}`, `T = n / d_feat >= 2`).
pub fn bsgs_subring_generator(n: usize, d_feat: usize) -> usize {
    debug_assert!(n.is_power_of_two() && d_feat.is_power_of_two() && d_feat >= 2 && n >= 2 * d_feat);
    let t_slots = n / d_feat;
    pow_mod_usize(5, t_slots / 2, 2 * n)
}

/// NTT slot permutation for automorphism `tau_h` (`h` odd) in `NttQ`:
/// `NTT(tau_h(p))[r] = NTT(p)[ntt_perm_slot(n, h, r)]`.
#[inline]
fn ntt_perm_slot(n: usize, h: usize, r: usize) -> usize {
    let two_n = 2 * n;
    (((2 * r + 1) * h) % two_n) >> 1
}

/// Exact inverse subring time-shift `U^{-t} * poly` in `R_n = F_{Q_STREAM}[X] / (X^n + 1)`
/// where `U = X^{d_feat}`, `U^T = -1`, and `0 <= t < n / d_feat`.
///
/// Matches Lean `Hfhss.StreamReinsPire.subringShiftInv`:
/// - for `c < n - t * d_feat`: `out[c] = poly[c + t * d_feat]` (`+1`);
/// - for `c >= n - t * d_feat`: `out[c] = -poly[c + t * d_feat - n] mod Q_STREAM` (`-1`).
pub fn bsgs_subring_shift_inv(poly: &[u64], d_feat: usize, t: usize) -> Vec<u64> {
    let n = poly.len();
    assert!(d_feat > 0 && n % d_feat == 0 && t < n / d_feat, "invalid subring shift geometry");
    let shift = t * d_feat;
    if shift == 0 {
        return poly.to_vec();
    }
    let split = n - shift;
    let mut out = vec![0u64; n];
    out[..split].copy_from_slice(&poly[shift..]);
    for c in 0..shift {
        out[split + c] = negq(poly[c]);
    }
    out
}

/// Zero-allocation branchless shift-equivariant inner product `<c0, U^{-t} ksk> mod Q_STREAM`:
/// `<c0[..n - shift], ksk[shift..]> - <c0[n - shift..], ksk[..shift]> mod Q_STREAM`.
#[inline]
fn dot_q_subring_shift_inv(c0: &[u64], ksk: &[u64], d_feat: usize, t: usize) -> u64 {
    let n = c0.len();
    let shift = t * d_feat;
    let split = n - shift;
    let pos = dot_q(&c0[..split], &ksk[shift..]);
    let neg = dot_q(&c0[split..], &ksk[..shift]);
    subq(pos, neg)
}

/// Zero-allocation branchless pair inner product `(<c0_a, U^{-t} ksk>, <c0_b, U^{-t} ksk>) mod Q_STREAM`.
#[inline]
fn dot_q_pair_subring_shift_inv(
    c0_a: &[u64],
    c0_b: &[u64],
    ksk: &[u64],
    d_feat: usize,
    t: usize,
) -> (u64, u64) {
    let n = c0_a.len();
    let shift = t * d_feat;
    let split = n - shift;
    let (pos_a, pos_b) = ntt_q_simd::dot_q_pair(&c0_a[..split], &c0_b[..split], &ksk[shift..]);
    let (neg_a, neg_b) = ntt_q_simd::dot_q_pair(&c0_a[split..], &c0_b[split..], &ksk[..shift]);
    (subq(pos_a, neg_a), subq(pos_b, neg_b))
}

/// Configuration of an acyclic `B1 x B2` BSGS subring time-slot packer (`n = T * d_feat`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BsgsSubringConfig {
    pub n: usize,
    pub d_feat: usize,
    pub b1: usize,
    pub b2: usize,
    pub z_bits: u32,
    pub ell: usize,
    profile: Option<StreamReinsPireProfile>,
}

/// Exact coherent MGF noise certificate for `BSGS-Epoch-StreamReinsPIRe`.
///
/// Uses the exact centered-binomial MGF bound `E[exp(u * e)] = cosh(u/2)^{2 eta} <= exp(eta * u^2 / 4)`,
/// yielding `Pr[|eta_tot| >= Delta / 2] <= 2 * exp(-(Delta/2)^2 / (eta * L^2))` where
/// `L_j^2 = ||W_{:,j}||_2^2 + ||H'_{0,j}||_2^2 <= col_l2sq_max + n * ell * d_max^2 * (b1 * b2^2 + b2)`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct BsgsNoiseCertificate {
    /// Deterministic worst-case coherent squared Euclidean norm `L_max^2`.
    pub l2_sq_bound: u128,
    /// Exact compiled-layer coherent norm `max_j (||W_{:,j}||_2^2 + ||center_q(H'_{0,j})||_2^2)`
    /// (identical for every `t in 0..T` because `U^{-t}` is a signed permutation).
    pub exact_l2_sq_max: Option<u128>,
    pub cbd_eta: u32,
    pub delta_bits: u32,
    pub msg_abs_max: i64,
    /// `log2` per-cell decryption failure bound under `l2_sq_bound`.
    pub log2_fail_per_cell: f64,
    /// Number of cells included in `log2_fail_union`.
    pub certified_cells: u64,
    /// Union-bounded `log2` decryption failure bound over `certified_cells`.
    pub log2_fail_union: f64,
}

impl BsgsSubringConfig {
    /// Shipping `Everyday80` configuration: `n = 2048, d_feat = 32, T = 64, 8x4 BSGS, z = 128, ell = 9`.
    pub const fn everyday80() -> Self {
        Self {
            n: STREAM_EVERYDAY80_N,
            d_feat: BSGS_SUBRING_D_FEAT,
            b1: BSGS_SUBRING_B1,
            b2: BSGS_SUBRING_B2,
            z_bits: BSGS_SUBRING_Z_BITS,
            ell: BSGS_SUBRING_ELL,
            profile: Some(StreamReinsPireProfile::Everyday80),
        }
    }

    /// Shipping `Standard128` configuration: `n = 4096, d_feat = 32, T = 128, 8x4 BSGS, z = 128, ell = 9`.
    pub const fn standard128() -> Self {
        Self {
            n: STREAM_STANDARD128_N,
            d_feat: BSGS_SUBRING_D_FEAT,
            b1: BSGS_SUBRING_B1,
            b2: BSGS_SUBRING_B2,
            z_bits: BSGS_SUBRING_Z_BITS,
            ell: BSGS_SUBRING_ELL,
            profile: Some(StreamReinsPireProfile::Standard128),
        }
    }

    /// Construct from an executable shipping profile.
    pub fn from_profile(profile: StreamReinsPireProfile) -> Result<Self, StreamError> {
        match profile {
            StreamReinsPireProfile::Everyday80 => Ok(Self::everyday80()),
            StreamReinsPireProfile::Standard128 => Ok(Self::standard128()),
            StreamReinsPireProfile::Std128L127 => Err(StreamError::Params),
        }
    }

    /// Small-ring untagged test configuration (`is_production() == false`).
    pub fn insecure_test(n: usize, d_feat: usize, b1: usize, b2: usize) -> Result<Self, StreamError> {
        let cfg = Self {
            n,
            d_feat,
            b1,
            b2,
            z_bits: BSGS_SUBRING_Z_BITS,
            ell: BSGS_SUBRING_ELL,
            profile: None,
        };
        cfg.validate()?;
        Ok(cfg)
    }

    #[inline]
    pub const fn t_slots(&self) -> usize {
        self.n / self.d_feat
    }

    #[inline]
    pub const fn num_keys(&self) -> usize {
        self.b1 + self.b2
    }

    #[inline]
    pub const fn num_ksk_polys(&self) -> usize {
        (self.b1 + self.b2) * self.ell
    }

    #[inline]
    pub const fn switches_per_block(&self) -> usize {
        self.b1 * self.b2 + self.b2
    }

    #[inline]
    pub const fn digit_ntts_per_block(&self) -> usize {
        self.switches_per_block() * self.ell
    }

    #[inline]
    pub const fn cbd_eta(&self) -> u32 {
        if self.n >= 4096 { STREAM_CBD_ETA_STD128 } else { STREAM_CBD_ETA }
    }

    pub const fn profile(&self) -> Option<StreamReinsPireProfile> {
        self.profile
    }

    pub fn is_production(&self) -> bool {
        match self.profile {
            Some(StreamReinsPireProfile::Everyday80) => *self == Self::everyday80(),
            Some(StreamReinsPireProfile::Standard128) => *self == Self::standard128(),
            _ => false,
        }
    }

    pub fn generator(&self) -> usize {
        bsgs_subring_generator(self.n, self.d_feat)
    }

    pub fn validate(&self) -> Result<(), StreamError> {
        if let Some(p) = self.profile {
            match p {
                StreamReinsPireProfile::Everyday80 if *self == Self::everyday80() => {}
                StreamReinsPireProfile::Standard128 if *self == Self::standard128() => {}
                _ => return Err(StreamError::Params),
            }
        }
        let dims_ok = self.n.is_power_of_two()
            && (8..=STREAM_RING_N_MAX).contains(&self.n)
            && self.d_feat.is_power_of_two()
            && self.d_feat >= 2
            && self.d_feat < self.n
            && self.b1 >= 1
            && self.b2 >= 1
            && self.b1.checked_mul(self.b2) == Some(self.d_feat);
        let gad_ok = (6..=8).contains(&self.z_bits)
            && (1..=16).contains(&self.ell)
            && (self.z_bits as usize) * self.ell >= (STREAM_Q_BITS as usize) + 1;
        if !dims_ok || !gad_ok {
            return Err(StreamError::Params);
        }
        Ok(())
    }

    fn absorb(&self, h: &mut Ts) {
        h.absorb_u64(self.n as u64)
            .absorb_u64(self.d_feat as u64)
            .absorb_u64(self.b1 as u64)
            .absorb_u64(self.b2 as u64)
            .absorb_u64(self.z_bits as u64)
            .absorb_u64(self.ell as u64)
            .absorb(&[self.is_production() as u8]);
    }

    /// Deterministic worst-case coherent squared Euclidean norm:
    /// `L^2 = col_l2sq_max + n * ell * d_max^2 * (b1 * b2^2 + b2)`.
    pub const fn coherent_l2_sq_bound(&self, col_l2sq_max: u64) -> u128 {
        let d_max = 1u128 << (self.z_bits - 1);
        let stage_factor = (self.b1 as u128) * (self.b2 as u128) * (self.b2 as u128) + (self.b2 as u128);
        (col_l2sq_max as u128)
            + (self.n as u128) * (self.ell as u128) * d_max * d_max * stage_factor
    }

    /// Build the exact coherent MGF [`BsgsNoiseCertificate`] at `delta_bits` over `certified_cells`.
    pub fn noise_certificate(
        &self,
        col_l2sq_max: u64,
        delta_bits: u32,
        certified_cells: u64,
    ) -> Option<BsgsNoiseCertificate> {
        if !(4..=STREAM_PROTH_MAX_DELTA_BITS).contains(&delta_bits) || certified_cells == 0 {
            return None;
        }
        let l2_sq_bound = self.coherent_l2_sq_bound(col_l2sq_max);
        let cbd_eta = self.cbd_eta();
        let delta = 1u64 << delta_bits;
        let half = (delta / 2) as f64;
        let log2_fail_per_cell =
            1.0 - (half * half) / ((cbd_eta as f64) * (l2_sq_bound as f64) * std::f64::consts::LN_2);
        let log2_fail_union = log2_fail_per_cell + (certified_cells as f64).log2();
        let msg_abs_max = (((Q_STREAM / 2) - delta / 2) / delta) as i64 - 1;
        if msg_abs_max < 1 {
            return None;
        }
        Some(BsgsNoiseCertificate {
            l2_sq_bound,
            exact_l2_sq_max: None,
            cbd_eta,
            delta_bits,
            msg_abs_max,
            log2_fail_per_cell,
            certified_cells,
            log2_fail_union,
        })
    }

    /// Derive the smallest Proth-aligned `Delta = 2^{delta_bits}` (`4 <= delta_bits <= 28`)
    /// whose coherent CBD MGF union tail over `max(entries, 2^30)` lifetime cells stays below `2^STREAM_FAIL_LOG2_MAX`.
    pub fn derive_window(
        &self,
        col_l2sq_max: u64,
        entries: usize,
    ) -> Option<(u32, i64, u64, BsgsNoiseCertificate)> {
        let cells = (entries.max(1) as u64).max(BSGS_CERTIFIED_LIFETIME_CELLS);
        let l2_sq = self.coherent_l2_sq_bound(col_l2sq_max);
        let eta = self.cbd_eta() as f64;
        // Exact CBD MGF tail radius for `2 * cells * 2^{-STREAM_FAIL_LOG2_MAX}`:
        let target_ln = ((2.0 * (cells as f64)).ln() - STREAM_FAIL_LOG2_MAX * std::f64::consts::LN_2).max(1.0);
        let noise_tail = (eta * (l2_sq as f64) * target_ln).sqrt() + 2.0;
        let delta_bits = (4..=STREAM_PROTH_MAX_DELTA_BITS).find(|&d| {
            let half = (1u64 << (d - 1)) as f64;
            noise_tail < half
                && self
                    .noise_certificate(col_l2sq_max, d, cells)
                    .is_some_and(|c| c.log2_fail_union <= STREAM_FAIL_LOG2_MAX)
        })?;
        let cert = self.noise_certificate(col_l2sq_max, delta_bits, cells)?;
        let delta = 1u64 << delta_bits;
        let noise_bound = (noise_tail.ceil() as u64).min(delta / 2 - 1);
        let msg_abs_max = (((Q_STREAM / 2) - delta / 2 - noise_bound) / delta) as i64 - 1;
        if msg_abs_max < 1 {
            return None;
        }
        Some((delta_bits, msg_abs_max, noise_bound, cert))
    }

    /// Exact key-switch digit-NTT speedup per token over shipped S4 `R = 8` full-ring Horner packing.
    pub fn digit_ntt_speedup_vs_s4_r8(&self, n_cols: usize) -> f64 {
        let s4_blocks = (8 * n_cols).div_ceil(self.n);
        let s4_ntts_per_tok = (s4_blocks * (self.n - 2) * STREAM_DEFAULT_ELL) as f64 / 8.0;
        let bsgs_blocks = n_cols.div_ceil(self.d_feat);
        let bsgs_ntts_per_tok = (bsgs_blocks * self.digit_ntts_per_block()) as f64 / (self.t_slots() as f64);
        s4_ntts_per_tok / bsgs_ntts_per_tok
    }
}

/// Public input tile polynomial `a_b(X)` for `BSGS-Epoch-StreamReinsPIRe` (domain-separated).
pub fn expand_bsgs_a_block(seed: &Digest, cfg: &BsgsSubringConfig, layer: u64, b: usize) -> Vec<u64> {
    let mut h = Ts::new(ds::KEYGEN);
    h.absorb(seed).absorb(STREAM_TAG_BSGS_A_BLOCK);
    cfg.absorb(&mut h);
    h.absorb_u64(layer).absorb_u64(b as u64);
    let mut st = h.reader();
    (0..cfg.n).map(|_| st.next_below(Q_STREAM)).collect()
}

/// Public stage-1 baby-step KSK masks `a^{(1)}_{r, l}(X)` (`r in 0..b1`, `l in 0..ell`).
pub fn expand_bsgs_ksk1_a(seed: &Digest, cfg: &BsgsSubringConfig) -> Vec<Vec<Vec<u64>>> {
    (0..cfg.b1)
        .map(|r| {
            (0..cfg.ell)
                .map(|l| {
                    let mut h = Ts::new(ds::KEYGEN);
                    h.absorb(seed).absorb(STREAM_TAG_BSGS_KSK1_A);
                    cfg.absorb(&mut h);
                    h.absorb_u64(r as u64).absorb_u64(l as u64);
                    let mut st = h.reader();
                    (0..cfg.n).map(|_| st.next_below(Q_STREAM)).collect()
                })
                .collect()
        })
        .collect()
}

/// Public stage-2 giant-step KSK masks `a^{(2)}_{p, l}(X)` (`p in 0..b2`, `l in 0..ell`).
pub fn expand_bsgs_ksk2_a(seed: &Digest, cfg: &BsgsSubringConfig) -> Vec<Vec<Vec<u64>>> {
    (0..cfg.b2)
        .map(|p| {
            (0..cfg.ell)
                .map(|l| {
                    let mut h = Ts::new(ds::KEYGEN);
                    h.absorb(seed).absorb(STREAM_TAG_BSGS_KSK2_A);
                    cfg.absorb(&mut h);
                    h.absorb_u64(p as u64).absorb_u64(l as u64);
                    let mut st = h.reader();
                    (0..cfg.n).map(|_| st.next_below(Q_STREAM)).collect()
                })
                .collect()
        })
        .collect()
}

/// Single public decryption mask `A_pub` per output block (`out_blocks` polynomials of length `n`),
/// halving public mask storage relative to two-mask Horner `(A_1, A_2)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BsgsPublicMask {
    pub a_pub: Vec<Vec<u64>>,
}

impl BsgsPublicMask {
    pub fn is_canonical(&self, n: usize, out_blocks: usize) -> bool {
        self.a_pub.len() == out_blocks
            && self.a_pub.iter().all(|a| a.len() == n && a.iter().all(|&v| v < Q_STREAM))
    }

    pub fn is_zero(&self) -> bool {
        self.a_pub.iter().all(|a| a.iter().all(|&v| v == 0))
    }

    pub fn digest(&self, cfg: &BsgsSubringConfig, seed: &Digest, layer: u64, w_digest: &Digest) -> Digest {
        let mut h = Ts::new(ds::FREIVALDS);
        h.absorb(STREAM_TAG_BSGS_MASK)
            .absorb(seed)
            .absorb_u64(layer)
            .absorb(w_digest);
        cfg.absorb(&mut h);
        for a in &self.a_pub {
            for &v in a {
                h.absorb_u64(v);
            }
        }
        h.digest()
    }
}

/// Public per-layer descriptor for `BSGS-Epoch-StreamReinsPIRe`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BsgsSubringLayerParams {
    pub config: BsgsSubringConfig,
    pub seed: Digest,
    pub layer: u64,
    pub k: usize,
    pub n_cols: usize,
    pub k_tiles: usize,
    pub out_blocks: usize,
    pub delta_bits: u32,
    pub msg_abs_max: i64,
    pub col_l1_max: u64,
    pub col_l2sq_max: u64,
    pub noise_bound: u64,
    pub w_digest: Digest,
    pub mask_digest: Digest,
}

impl BsgsSubringLayerParams {
    fn expand_probe(&self, seed: &Digest, pt: usize) -> Vec<u64> {
        let mut h = Ts::new(ds::FREIVALDS);
        h.absorb(seed)
            .absorb(STREAM_TAG_BSGS_PROBE)
            .absorb_u64(self.layer)
            .absorb_u64(pt as u64);
        self.config.absorb(&mut h);
        let mut st = h.reader();
        (0..self.n_cols).map(|_| st.next_below(Q_STREAM)).collect()
    }

    fn expand_probes(&self, seed: &Digest, tau: usize) -> Vec<Vec<u64>> {
        (0..tau).map(|pt| self.expand_probe(seed, pt)).collect()
    }

    pub fn derive(
        config: &BsgsSubringConfig,
        seed: &Digest,
        layer: u64,
        w: &IntWeight,
        mask_digest: Digest,
    ) -> Result<Self, StreamError> {
        config.validate()?;
        if w.k == 0 || w.n == 0 || w.k.checked_mul(w.n) != Some(w.w.len()) {
            return Err(StreamError::Shape);
        }
        if w.w.iter().any(|&v| v == i8::MIN) {
            return Err(StreamError::Weight);
        }
        let entries = config.t_slots().checked_mul(w.n).ok_or(StreamError::Weight)?;
        let (delta_bits, msg_abs_max, noise_bound, _) =
            config.derive_window(w.col_l2sq_max, entries).ok_or(StreamError::Weight)?;
        let lp = Self {
            config: *config,
            seed: *seed,
            layer,
            k: w.k,
            n_cols: w.n,
            k_tiles: w.k.div_ceil(config.d_feat),
            out_blocks: w.n.div_ceil(config.d_feat),
            delta_bits,
            msg_abs_max,
            col_l1_max: w.col_l1_max,
            col_l2sq_max: w.col_l2sq_max,
            noise_bound,
            w_digest: weight_digest_i8(&w.w, w.k, w.n),
            mask_digest,
        };
        lp.check_ranges()?;
        Ok(lp)
    }

    pub fn check_ranges(&self) -> Result<(), StreamError> {
        self.config.validate()?;
        if self.k == 0
            || self.n_cols == 0
            || self.k > 1 << 24
            || self.n_cols > 1 << 24
            || self.k_tiles != self.k.div_ceil(self.config.d_feat)
            || self.out_blocks != self.n_cols.div_ceil(self.config.d_feat)
            || !(4..=STREAM_PROTH_MAX_DELTA_BITS).contains(&self.delta_bits)
            || self.msg_abs_max < 1
            || self.noise_bound > (1u64 << self.delta_bits) / 2
        {
            return Err(StreamError::Params);
        }
        let scaled = (self.msg_abs_max as u128) * (self.delta() as u128) + self.noise_bound as u128;
        if scaled >= (Q_STREAM / 2) as u128 {
            return Err(StreamError::Params);
        }
        Ok(())
    }

    pub const fn t_slots(&self) -> usize {
        self.config.t_slots()
    }

    pub const fn delta(&self) -> u64 {
        1u64 << self.delta_bits
    }

    pub fn delta_is_proth_aligned(&self) -> bool {
        self.delta_bits <= STREAM_PROTH_MAX_DELTA_BITS && Q_STREAM % self.delta() == 1
    }

    pub fn noise_certificate(&self, certified_cells: u64) -> Option<BsgsNoiseCertificate> {
        self.config.noise_certificate(self.col_l2sq_max, self.delta_bits, certified_cells)
    }

    pub fn check_window_i8(&self, x: &[i8]) -> Result<(), StreamError> {
        if self.k == 0 || x.len() % self.k != 0 {
            return Err(StreamError::Shape);
        }
        let window = self.msg_abs_max as u128;
        for row in x.chunks_exact(self.k) {
            let sup = row.iter().map(|&v| v.unsigned_abs() as u128).max().unwrap_or(0);
            let l2sq: u128 = row.iter().map(|&v| (v as i64 * v as i64) as u128).sum();
            if sup * self.col_l1_max as u128 > window && l2sq * self.col_l2sq_max as u128 > window * window {
                return Err(StreamError::MessageRange);
            }
        }
        Ok(())
    }

    pub fn check_window_i16(&self, x: &[i16]) -> Result<(), StreamError> {
        if self.k == 0 || x.len() % self.k != 0 {
            return Err(StreamError::Shape);
        }
        let window = self.msg_abs_max as u128;
        for row in x.chunks_exact(self.k) {
            let sup = row.iter().map(|&v| v.unsigned_abs() as u128).max().unwrap_or(0);
            let l2sq: u128 = row.iter().map(|&v| (v as i64 * v as i64) as u128).sum();
            if sup * self.col_l1_max as u128 > window && l2sq * self.col_l2sq_max as u128 > window * window {
                return Err(StreamError::MessageRange);
            }
        }
        Ok(())
    }

    pub fn digest(&self) -> Digest {
        let mut h = Ts::new(ds::FREIVALDS);
        h.absorb(STREAM_TAG_BSGS_LAYER).absorb(&self.seed).absorb_u64(self.layer);
        self.config.absorb(&mut h);
        h.absorb_u64(self.k as u64)
            .absorb_u64(self.n_cols as u64)
            .absorb_u32(self.delta_bits)
            .absorb_u64(self.msg_abs_max as u64)
            .absorb_u64(self.col_l1_max)
            .absorb_u64(self.col_l2sq_max)
            .absorb_u64(self.noise_bound)
            .absorb(&self.w_digest)
            .absorb(&self.mask_digest);
        h.digest()
    }

    pub fn query_context(&self) -> Digest {
        let mut h = Ts::new(ds::FREIVALDS);
        h.absorb(STREAM_TAG_BSGS_QUERY).absorb(&self.digest());
        h.digest()
    }
}

/// Acyclic `B1 x B2` BSGS key upload (`s -> u -> v`, `B1 + B2 = 12` keys, `108` ring polynomials).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BsgsSubringKskUpload {
    /// Stage 1 baby-step keys `b1[r][l] = -a1_{r,l} u + e1_{r,l} + z^l sigma^r(s)`.
    pub b1: Vec<Vec<Vec<u64>>>,
    /// Stage 2 giant-step keys `b2[p][l] = -a2_{p,l} v + e2_{p,l} + z^l sigma^{B1*p}(u)`.
    pub b2: Vec<Vec<Vec<u64>>>,
}

impl BsgsSubringKskUpload {
    pub fn is_canonical(&self, cfg: &BsgsSubringConfig) -> bool {
        self.b1.len() == cfg.b1
            && self.b2.len() == cfg.b2
            && self
                .b1
                .iter()
                .chain(&self.b2)
                .all(|key| key.len() == cfg.ell && key.iter().all(|p| p.len() == cfg.n && p.iter().all(|&v| v < Q_STREAM)))
    }

    /// Canonical flat order of all `(b1 + b2) * ell` polynomials: `b1[0..b1][0..ell]`, then `b2[0..b2][0..ell]`.
    pub fn polys(&self) -> impl Iterator<Item = &[u64]> {
        self.b1
            .iter()
            .chain(&self.b2)
            .flat_map(|key| key.iter().map(Vec::as_slice))
    }

    /// Flatten all `(b1 + b2) * ell * n` canonical residues for court/sketch indexing.
    pub fn flatten_polys(&self) -> Vec<u64> {
        let total: usize = self.polys().map(|p| p.len()).sum();
        let mut out = Vec::with_capacity(total);
        for p in self.polys() {
            out.extend_from_slice(p);
        }
        out
    }

    pub fn wire_bytes(&self, cfg: &BsgsSubringConfig) -> usize {
        (cfg.num_ksk_polys() * cfg.n * STREAM_Q_BITS as usize).div_ceil(8)
    }

    pub fn to_bytes(&self, cfg: &BsgsSubringConfig) -> Vec<u8> {
        debug_assert!(self.is_canonical(cfg));
        pack_bits(&self.flatten_polys(), STREAM_Q_BITS)
    }

    pub fn from_bytes(bytes: &[u8], cfg: &BsgsSubringConfig) -> Option<Self> {
        cfg.validate().ok()?;
        let count = cfg.num_ksk_polys().checked_mul(cfg.n)?;
        let flat = unpack_bits(bytes, STREAM_Q_BITS, count)?;
        if flat.iter().any(|&v| v >= Q_STREAM) {
            return None;
        }
        let mut chunks = flat.chunks_exact(cfg.n);
        let mut b1 = Vec::with_capacity(cfg.b1);
        for _ in 0..cfg.b1 {
            let mut key = Vec::with_capacity(cfg.ell);
            for _ in 0..cfg.ell {
                key.push(chunks.next()?.to_vec());
            }
            b1.push(key);
        }
        let mut b2 = Vec::with_capacity(cfg.b2);
        for _ in 0..cfg.b2 {
            let mut key = Vec::with_capacity(cfg.ell);
            for _ in 0..cfg.ell {
                key.push(chunks.next()?.to_vec());
            }
            b2.push(key);
        }
        Some(Self { b1, b2 })
    }

    /// Build canonical single-row `Dispute58` KSK Merkle tree (`DPW/KROW/ROW/v1` over `DPW/KSK58/CHUNK/v1`)
    /// covering all `(b1 + b2) * ell * n` residues in flat polynomial order (shared across all `T`
    /// time-slots via `apply_resolve_case_a_step_shifted` with `0` extra Merkle path bytes).
    pub fn dispute58_ksk_tree(
        &self,
    ) -> Option<(
        hfhss_wire::col_dispute::dispute58::host::MerkleTree58,
        hfhss_wire::col_dispute::dispute58::host::MerkleTree58,
        Vec<[u8; hfhss_wire::col_dispute::dispute58::PACKED58_SUB16_BYTES]>,
    )> {
        let rows = vec![self.flatten_polys()];
        let (top, mut row_trees, mut chunks) =
            hfhss_wire::col_dispute::dispute58::host::build_ksk58_tree(&rows)?;
        Some((top, row_trees.pop()?, chunks.pop()?))
    }

    /// Canonical single-row `Dispute58` `ksk_root` over all `(b1 + b2) * ell * n` KSK residues.
    pub fn dispute58_ksk_root(&self) -> Option<[u8; 32]> {
        self.dispute58_ksk_tree().map(|(t, _, _)| t.root())
    }
}

/// Active slice `[row_offset .. row_offset + active_rows)` of a `T`-slot BSGS epoch query.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BsgsSubringBatchQuery {
    pub layer: u64,
    pub row_offset: usize,
    pub active_rows: usize,
    pub k: usize,
    pub b_packed: Vec<i64>,
}

impl BsgsSubringBatchQuery {
    /// Canonical `Dispute58` query chunk Merkle tree across all `active_rows` rows in this slice.
    pub fn dispute58_query_tree(
        &self,
    ) -> Option<(
        hfhss_wire::col_dispute::dispute58::host::MerkleTree58,
        Vec<[u8; hfhss_wire::col_dispute::dispute58::PACKED58_SUB16_BYTES]>,
    )> {
        hfhss_wire::col_dispute::dispute58::host::build_q58_tree(
            &self.b_packed,
            self.active_rows,
            self.k,
        )
    }

    /// Canonical `Dispute58` `query_root` across all `active_rows` rows in this slice.
    pub fn dispute58_query_root(&self) -> Option<[u8; 32]> {
        self.dispute58_query_tree().map(|(t, _)| t.root())
    }

    /// Canonical single-row `Dispute58` query chunk Merkle tree for relative slice row `dr < active_rows`.
    pub fn dispute58_row_query_tree(
        &self,
        dr: usize,
    ) -> Option<(
        hfhss_wire::col_dispute::dispute58::host::MerkleTree58,
        Vec<[u8; hfhss_wire::col_dispute::dispute58::PACKED58_SUB16_BYTES]>,
    )> {
        if dr >= self.active_rows {
            return None;
        }
        let start = dr.checked_mul(self.k)?;
        let row = self.b_packed.get(start..start + self.k)?;
        hfhss_wire::col_dispute::dispute58::host::build_q58_tree(row, 1, self.k)
    }

    /// Canonical single-row `Dispute58` `query_root` for relative slice row `dr < active_rows`.
    pub fn dispute58_row_query_root(&self, dr: usize) -> Option<[u8; 32]> {
        self.dispute58_row_query_tree(dr).map(|(t, _)| t.root())
    }

    /// Compact framed wire bytes (`32 B` header + 58-bit packed `b_packed`).
    pub fn wire_bytes(&self) -> usize {
        32 + (self.b_packed.len() * STREAM_Q_BITS as usize).div_ceil(8)
    }
}

/// Client-private pending state for one [`BsgsSubringBatchQuery`] (consumed once by
/// [`BsgsSubringSession::verify_and_decrypt_slice`]).
pub struct BsgsSubringPending {
    // A response under a different KSK may satisfy its own public equation
    // while decrypting the original query incorrectly.
    session_id: Arc<()>,
    layer: u64,
    row_offset: usize,
    active_rows: usize,
    k: usize,
    b_packed: Vec<i64>,
    context: Digest,
}

impl BsgsSubringPending {
    pub fn row_offset(&self) -> usize {
        self.row_offset
    }

    pub fn active_rows(&self) -> usize {
        self.active_rows
    }

    pub fn centered(&self) -> &[i64] {
        &self.b_packed
    }
}

/// Worker response `b*` for slice `[row_offset .. row_offset + active_rows)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BsgsSubringResponse {
    pub row_offset: usize,
    pub active_rows: usize,
    pub n_cols: usize,
    pub b_star: Vec<u64>,
}

impl BsgsSubringResponse {
    /// Canonical `Dispute58` `b*` cell Merkle tree across all `active_rows * n_cols` slice outputs.
    pub fn dispute58_b_star_tree(
        &self,
    ) -> Option<hfhss_wire::col_dispute::dispute58::host::MerkleTree58> {
        hfhss_wire::col_dispute::dispute58::host::build_b58_tree(&self.b_star)
    }

    /// Canonical `Dispute58` `b_star_root` across all `active_rows * n_cols` slice outputs.
    pub fn dispute58_b_star_root(&self) -> Option<[u8; 32]> {
        self.dispute58_b_star_tree().map(|t| t.root())
    }

    /// Canonical single-row `Dispute58` `b*` cell Merkle tree for relative slice row `dr < active_rows`.
    pub fn dispute58_row_b_star_tree(
        &self,
        dr: usize,
    ) -> Option<hfhss_wire::col_dispute::dispute58::host::MerkleTree58> {
        if dr >= self.active_rows {
            return None;
        }
        let start = dr.checked_mul(self.n_cols)?;
        let row = self.b_star.get(start..start + self.n_cols)?;
        hfhss_wire::col_dispute::dispute58::host::build_b58_tree(row)
    }

    /// Canonical single-row `Dispute58` `b_star_root` for relative slice row `dr < active_rows`.
    pub fn dispute58_row_b_star_root(&self, dr: usize) -> Option<[u8; 32]> {
        self.dispute58_row_b_star_tree(dr).map(|t| t.root())
    }

    /// Compact wire bytes (`12 B` slice shape + 58-bit packed `b*`).
    pub fn wire_bytes(&self) -> usize {
        12 + (self.b_star.len() * STREAM_Q_BITS as usize).div_ceil(8)
    }
}

/// Rejects any secret supported strictly inside the degree-`T` subring `L = F_q[U]/(U^T + 1)`
/// (`U = X^{d_feat}`), which would drop lattice security from `n` to `T` (`0` bits).
fn secret_lies_in_subring(sec: &[i8], d_feat: usize) -> bool {
    sec.iter().enumerate().all(|(idx, &v)| idx % d_feat == 0 || v == 0)
}

/// Full-ring secret guardrail for `BSGS-Epoch-StreamReinsPIRe`: rejects any secret supported
/// strictly inside the degree-`T` subring `L = F_q[U]/(U^T + 1)` (`U = X^{d_feat}`) or with
/// invalid shape/zero support, preventing catastrophic lattice dimension collapse from `n` to `T`.
pub fn reject_subring_secret(sec: &[i8], d_feat: usize) -> Result<(), StreamError> {
    if sec.is_empty() || d_feat == 0 || sec.len() % d_feat != 0 || sec.iter().all(|&c| c == 0) {
        return Err(StreamError::Shape);
    }
    if secret_lies_in_subring(sec, d_feat) {
        return Err(StreamError::SecretReuse);
    }
    Ok(())
}

fn secret_pair_trivially_related(a: &[i8], b: &[i8], g_gen: usize, d_feat: usize) -> bool {
    let n = a.len();
    let two_n = 2 * n;
    let a_q: Vec<u64> = a.iter().map(|&v| res_small(v as i64)).collect();
    let b_q: Vec<u64> = b.iter().map(|&v| res_small(v as i64)).collect();
    let b_neg: Vec<u64> = b_q.iter().map(|&v| negq(v)).collect();
    let mut gk = 1usize;
    for _ in 0..d_feat {
        let img = tau(gk, &a_q);
        if img == b_q || img == b_neg {
            return true;
        }
        gk = (gk * g_gen) % two_n;
    }
    false
}

/// Client session for `BSGS-Epoch-StreamReinsPIRe` with three independent full-ring secrets
/// `s, u, v <- CBD(8)^n` (`s -> u -> v`, zero circular/KDRLWE assumption).
pub struct BsgsSubringSession {
    session_id: Arc<()>,
    crs: Digest,
    config: BsgsSubringConfig,
    noise_seed: Digest,
    s: Vec<i8>,
    u: Vec<i8>,
    v: Vec<i8>,
    ksk: BsgsSubringKskUpload,
    used_slots: Mutex<HashMap<u64, Vec<bool>>>,
    sk_reads: AtomicU64,
}

impl Drop for BsgsSubringSession {
    fn drop(&mut self) {
        crate::c127_ctct_lora::zeroize_slice(&mut self.noise_seed, 0u8);
        crate::c127_ctct_lora::zeroize_slice(&mut self.s, 0i8);
        crate::c127_ctct_lora::zeroize_slice(&mut self.u, 0i8);
        crate::c127_ctct_lora::zeroize_slice(&mut self.v, 0i8);
    }
}

fn bsgs_noise_stream(seed: &Digest, label: &[u8], idx0: u64, idx1: u64) -> FieldStream {
    let mut h = Ts::new(ds::NOISE);
    h.absorb(STREAM_TAG_CLIENT)
        .absorb(seed)
        .absorb(label)
        .absorb_u64(idx0)
        .absorb_u64(idx1);
    h.reader()
}

impl BsgsSubringSession {
    /// Sample three independent full-ring secrets `s, u, v <- CBD(8)^n` and generate the acyclic
    /// `B1 x B2` BSGS key upload (`12` keys, `108` polynomials for `8x4`).
    pub fn new(config: &BsgsSubringConfig, crs: &Digest, entropy: &SeedSource) -> Result<Self, StreamError> {
        config.validate()?;
        let noise_seed = entropy.draw(b"dark-pouw/stream-reinspire/bsgs-session");
        let sample_full_ring = |label: &[u8]| -> Vec<i8> {
            let mut st = bsgs_noise_stream(&noise_seed, label, config.n as u64, config.d_feat as u64);
            (0..config.n)
                .map(|_| cbd_with_eta(&mut st, STREAM_SECRET_CBD_ETA) as i8)
                .collect()
        };
        let s = sample_full_ring(b"bsgs-secret-s");
        let u = sample_full_ring(b"bsgs-secret-u");
        let v = sample_full_ring(b"bsgs-secret-v");
        Self::from_secrets(config, crs, noise_seed, s, u, v)
    }

    /// Construct from explicit secrets `s, u, v`. Restoring identical secrets and noise
    /// starts a fresh in-memory slot ledger. Never do that after use without a separate
    /// durable allocation mechanism preventing repeat queries. Enforces full-ring support (rejecting any
    /// subring secret in `L = F_q[U]/(U^T + 1)` with `StreamError::SecretReuse`) and acyclicity.
    pub fn from_secrets(
        config: &BsgsSubringConfig,
        crs: &Digest,
        noise_seed: Digest,
        s: Vec<i8>,
        u: Vec<i8>,
        v: Vec<i8>,
    ) -> Result<Self, StreamError> {
        config.validate()?;
        for sec in [&s, &u, &v] {
            if sec.len() != config.n
                || sec.iter().all(|&c| c == 0)
                || sec.iter().any(|&c| c.unsigned_abs() as u32 > STREAM_SECRET_CBD_ETA)
            {
                return Err(StreamError::Shape);
            }
            reject_subring_secret(sec, config.d_feat)?;
        }
        let g_gen = config.generator();
        if secret_pair_trivially_related(&s, &u, g_gen, config.d_feat)
            || secret_pair_trivially_related(&u, &v, g_gen, config.d_feat)
            || secret_pair_trivially_related(&s, &v, g_gen, config.d_feat)
        {
            return Err(StreamError::SecretReuse);
        }

        let ntt = NttQ::for_degree(config.n);
        let eta = config.cbd_eta();
        let step = 1u64 << config.z_bits;
        let two_n = 2 * config.n;

        let s_q = Zeroizing::new(s.iter().map(|&c| res_small(c as i64)).collect::<Vec<u64>>());
        let mut u_q = Zeroizing::new(u.iter().map(|&c| res_small(c as i64)).collect::<Vec<u64>>());
        let mut v_hat = Zeroizing::new(v.iter().map(|&c| res_small(c as i64)).collect::<Vec<u64>>());
        let mut u_hat = Zeroizing::new(u_q.as_slice().to_vec());
        ntt.fwd(&mut u_hat);
        ntt.fwd(&mut v_hat);

        let a1 = expand_bsgs_ksk1_a(crs, config);
        let mut b1 = Vec::with_capacity(config.b1);
        for r in 0..config.b1 {
            let gr = pow_mod_usize(g_gen, r, two_n);
            let sr = Zeroizing::new(tau(gr, &s_q));
            let mut st = bsgs_noise_stream(&noise_seed, b"bsgs-ksk1-noise", r as u64, 0);
            let mut key = Vec::with_capacity(config.ell);
            let mut scale = 1u64;
            for l in 0..config.ell {
                let mut prod = a1[r][l].clone();
                ntt.fwd(&mut prod);
                let u_sh = ntt_q_simd::ShoupPoly::from_canonical(&u_hat);
                ntt_q_simd::pointwise_mul_shoup_lazy_inplace(&mut prod, &u_sh.w, &u_sh.ws62);
                ntt.inv(&mut prod);
                for (c, o) in prod.iter_mut().enumerate() {
                    let e = res_small(cbd_with_eta(&mut st, eta));
                    *o = addq(addq(negq(*o), e), mulq(scale, sr[c]));
                }
                scale = mulq(scale, step);
                key.push(prod);
            }
            b1.push(key);
        }

        let a2 = expand_bsgs_ksk2_a(crs, config);
        let mut b2 = Vec::with_capacity(config.b2);
        for p in 0..config.b2 {
            let gp = pow_mod_usize(g_gen, config.b1 * p, two_n);
            let up = Zeroizing::new(tau(gp, &u_q));
            let mut st = bsgs_noise_stream(&noise_seed, b"bsgs-ksk2-noise", p as u64, 0);
            let mut key = Vec::with_capacity(config.ell);
            let mut scale = 1u64;
            for l in 0..config.ell {
                let mut prod = a2[p][l].clone();
                ntt.fwd(&mut prod);
                let v_sh = ntt_q_simd::ShoupPoly::from_canonical(&v_hat);
                ntt_q_simd::pointwise_mul_shoup_lazy_inplace(&mut prod, &v_sh.w, &v_sh.ws62);
                ntt.inv(&mut prod);
                for (c, o) in prod.iter_mut().enumerate() {
                    let e = res_small(cbd_with_eta(&mut st, eta));
                    *o = addq(addq(negq(*o), e), mulq(scale, up[c]));
                }
                scale = mulq(scale, step);
                key.push(prod);
            }
            b2.push(key);
        }
        crate::c127_ctct_lora::zeroize_slice(&mut u_q, 0u64);

        Ok(Self {
            session_id: Arc::new(()),
            crs: *crs,
            config: *config,
            noise_seed,
            s,
            u,
            v,
            ksk: BsgsSubringKskUpload { b1, b2 },
            used_slots: Mutex::new(HashMap::new()),
            sk_reads: AtomicU64::new(0),
        })
    }

    pub const fn config(&self) -> &BsgsSubringConfig {
        &self.config
    }

    pub fn ksk(&self) -> &BsgsSubringKskUpload {
        &self.ksk
    }

    pub fn sk_reads(&self) -> u64 {
        self.sk_reads.load(Ordering::SeqCst)
    }

    fn query_noise(&self, layer: u64, slot: usize) -> FieldStream {
        bsgs_noise_stream(&self.noise_seed, b"bsgs-query-noise", layer, slot as u64)
    }

    // Every encryption path burns slots in this one session ledger.
    fn reserve_slots(&self, layer: u64, first: usize, rows: usize) -> Result<(), StreamError> {
        let slots = self.config.t_slots();
        if first >= slots || rows == 0 || rows > slots - first {
            return Err(StreamError::Shape);
        }
        let mut used = self.used_slots.lock().expect("bsgs slot ledger");
        let ledger = used.entry(layer).or_insert_with(|| vec![false; slots]);
        let range = &mut ledger[first..first + rows];
        if range.iter().any(|&taken| taken) {
            return Err(StreamError::SecretReuse);
        }
        range.fill(true);
        Ok(())
    }

    fn query_slice_inner<T: QueryActScalar>(
        &self,
        lp: &BsgsSubringLayerParams,
        x: &[T],
        row_offset: usize,
        active_rows: usize,
        inputs: Option<(&[u64], usize)>,
    ) -> Result<(BsgsSubringBatchQuery, BsgsSubringPending), StreamError> {
        lp.check_ranges()?;
        let t_slots = self.config.t_slots();
        if lp.config != self.config
            || lp.seed != self.crs
            || active_rows == 0
            || row_offset >= t_slots
            || active_rows > t_slots - row_offset
            || x.len() != active_rows * lp.k
        {
            return Err(StreamError::Shape);
        }
        self.reserve_slots(lp.layer, row_offset, active_rows)?;

        let eta = self.config.cbd_eta();
        let d_feat = self.config.d_feat;

        let mut b_packed = vec![0i64; active_rows * lp.k];
        let mut noise_buf = Zeroizing::new(vec![0i64; d_feat]);
        let ready = inputs.map_or(0, |(_, rows)| rows);
        let mut row_streams: Vec<_> = (row_offset..row_offset + active_rows)
            .map(|t| (t >= ready).then(|| self.query_noise(lp.layer, t)))
            .collect();

        let mut encrypt = |b: usize, sa: &[u64]| {
            let k0 = b * d_feat;
            let rem = d_feat.min(lp.k - k0);
            for dr in 0..active_rows {
                let t = row_offset + dr;
                if let Some(st) = &mut row_streams[dr] {
                    for nv in &mut noise_buf[..rem] {
                        *nv = cbd_with_eta(st, eta);
                    }
                } else {
                    noise_buf[..rem].fill(0);
                }
                let slot_base = t * d_feat;
                T::encrypt_slot_center(
                    &sa[slot_base..slot_base + rem],
                    &noise_buf[..rem],
                    &x[dr * lp.k + k0..dr * lp.k + k0 + rem],
                    lp.delta_bits,
                    &mut b_packed[dr * lp.k + k0..dr * lp.k + k0 + rem],
                );
            }
        };
        if let Some((inputs, _)) = inputs {
            for (b, sa) in inputs.chunks_exact(self.config.n).enumerate() {
                encrypt(b, sa);
            }
        } else {
            epoch_client::products(&self.s, lp.k_tiles,
                |b| expand_bsgs_a_block(&lp.seed, &self.config, lp.layer, b), encrypt);
        }

        let query = BsgsSubringBatchQuery {
            layer: lp.layer,
            row_offset,
            active_rows,
            k: lp.k,
            b_packed: b_packed.clone(),
        };
        let pending = BsgsSubringPending {
            session_id: Arc::clone(&self.session_id),
            layer: lp.layer,
            row_offset,
            active_rows,
            k: lp.k,
            b_packed,
            context: lp.query_context(),
        };
        Ok((query, pending))
    }

    /// Encrypt `active_rows` (`i8`) into subring time slots `[row_offset .. row_offset + active_rows)`.
    pub fn query_slice(
        &self,
        lp: &BsgsSubringLayerParams,
        x: &[i8],
        row_offset: usize,
        active_rows: usize,
    ) -> Result<(BsgsSubringBatchQuery, BsgsSubringPending), StreamError> {
        lp.check_window_i8(x)?;
        self.query_slice_inner(lp, x, row_offset, active_rows, None)
    }

    /// Encrypt `active_rows` (`i16`) into subring time slots `[row_offset .. row_offset + active_rows)`.
    pub fn query_slice_i16(
        &self,
        lp: &BsgsSubringLayerParams,
        x: &[i16],
        row_offset: usize,
        active_rows: usize,
    ) -> Result<(BsgsSubringBatchQuery, BsgsSubringPending), StreamError> {
        lp.check_window_i16(x)?;
        self.query_slice_inner(lp, x, row_offset, active_rows, None)
    }

    /// Verify `resp` strictly BEFORE reading destination secret `v` (`sk_reads == 0` on shape,
    /// mask, or shift-equivariant 3-probe sketch failure), then decrypt under `v` ONLY.
    pub fn verify_and_decrypt_slice(
        &self,
        pending: BsgsSubringPending,
        lp: &BsgsSubringLayerParams,
        resp: &BsgsSubringResponse,
        mask: &BsgsPublicMask,
        sketch: &BsgsSubringSketch,
    ) -> Result<Vec<i64>, StreamReject> {
        lp.check_ranges().map_err(|_| StreamReject::Shape)?;
        epoch_client::check_mask(lp, mask)?;
        self.check_reply(&pending, lp, resp, sketch)?;
        let mut out = vec![0; resp.b_star.len()];
        self.phase_products(mask, |ob, phase| {
            epoch_client::round_block(lp, resp, ob, phase, &mut out);
        });
        Ok(out)
    }

    /// Decrypt a reply that no sketch has checked, for a caller who has the layer from the worker itself and
    /// authenticates the plaintext afterwards (a row that carries its Merkle opening).
    ///
    /// A worker who learns that a reply of its own making did not check has learned something of `v`. So the caller
    /// goes on after a failure exactly as after a success, and makes no further query with this session.
    pub fn decrypt_unchecked_slice(
        &self,
        pending: BsgsSubringPending,
        lp: &BsgsSubringLayerParams,
        resp: &BsgsSubringResponse,
        mask: &BsgsPublicMask,
    ) -> Result<Vec<i64>, StreamReject> {
        lp.check_ranges().map_err(|_| StreamReject::Shape)?;
        epoch_client::check_mask(lp, mask)?;
        self.check_reply_shape(&pending, lp, resp)?;
        let mut out = vec![0; resp.b_star.len()];
        self.phase_products(mask, |ob, phase| {
            epoch_client::round_block(lp, resp, ob, phase, &mut out);
        });
        Ok(out)
    }

    fn check_reply_shape(
        &self,
        pending: &BsgsSubringPending,
        lp: &BsgsSubringLayerParams,
        resp: &BsgsSubringResponse,
    ) -> Result<(), StreamReject> {
        if !Arc::ptr_eq(&self.session_id, &pending.session_id)
            || lp.config != self.config
            || lp.seed != self.crs
            || pending.layer != lp.layer
            || pending.k != lp.k
            || pending.context != lp.query_context()
            || pending.active_rows == 0
            || pending.row_offset >= self.config.t_slots()
            || pending.active_rows > self.config.t_slots() - pending.row_offset
            || resp.row_offset != pending.row_offset
            || resp.active_rows != pending.active_rows
            || resp.n_cols != lp.n_cols
            || resp.b_star.len() != pending.active_rows * lp.n_cols
            || resp.b_star.iter().any(|&v| v >= Q_STREAM)
        {
            return Err(StreamReject::Shape);
        }
        Ok(())
    }

    fn check_reply(
        &self,
        pending: &BsgsSubringPending,
        lp: &BsgsSubringLayerParams,
        resp: &BsgsSubringResponse,
        sketch: &BsgsSubringSketch,
    ) -> Result<(), StreamReject> {
        self.check_reply_shape(pending, lp, resp)?;
        if !sketch.verify_slice(
            lp,
            pending.row_offset,
            pending.active_rows,
            &pending.b_packed,
            &resp.b_star,
            &self.ksk,
        ) {
            return Err(StreamReject::Direct);
        }
        Ok(())
    }

    fn phase_products(&self, mask: &BsgsPublicMask, visit: impl FnMut(usize, &[u64])) {
        self.sk_reads.fetch_add(1, Ordering::SeqCst);
        epoch_client::products(&self.v, mask.a_pub.len(), |i| mask.a_pub[i].clone(), visit);
    }
}

/// Precompiled balanced signed-byte digits and public mask for one `d_feat`-column output block.
#[derive(Clone, Debug)]
pub struct BsgsCompiledBlock {
    /// Stage-1 balanced digits `d1[((p * b1 + r) * ell + l) * n + c]` in `[-64, 64]`.
    pub d1: Vec<i8>,
    /// Stage-2 balanced digits `d2[(p * ell + l) * n + c]` in `[-64, 64]`.
    pub d2: Vec<i8>,
    /// Single public decryption mask `A_pub[ob]` (`n` canonical residues `< Q_STREAM`).
    pub a_pub: Vec<u64>,
}

/// Prestaged packed masks `M = H'(ksk)` for all `T` time slots of one epoch.
#[derive(Clone, Debug)]
pub struct BsgsPrestagedMasks {
    pub d_feat: usize,
    pub t_slots: usize,
    pub n_cols: usize,
    /// `out_blocks` polynomials of length `n`: `m_blocks[ob][t * d_feat + j_loc]`.
    pub m_blocks: Vec<Vec<u64>>,
}

/// Acyclic `8x4` BSGS subring time-slot engine operating natively in the `NttQ` slot domain.
pub struct BsgsSubringEngine {
    pub config: BsgsSubringConfig,
    ntt: Arc<NttQ>,
    ksk1_a_hat: Vec<Vec<ntt_q_simd::ShoupPoly>>,
    ksk2_a_hat: Vec<Vec<ntt_q_simd::ShoupPoly>>,
    g_neg_bp: Vec<usize>,
    perm_baby: Vec<Vec<usize>>,
    perm_giant: Vec<Vec<usize>>,
}

impl BsgsSubringEngine {
    /// Construct the engine for `(config, crs)`, precomputing `NTT(a^{(1)}, a^{(2)})` and the
    /// exact baby-step / giant-step NTT slot permutations for `G_T = <5^{T/2} mod 2n>`.
    pub fn new(config: &BsgsSubringConfig, crs: &Digest) -> Result<Self, StreamError> {
        config.validate()?;
        let ntt = NttQ::for_degree(config.n);
        let two_n = 2 * config.n;
        let g_gen = config.generator();

        let ksk1_a_hat: Vec<Vec<ntt_q_simd::ShoupPoly>> = expand_bsgs_ksk1_a(crs, config)
            .into_iter()
            .map(|key| {
                key.into_iter()
                    .map(|mut a| {
                        ntt.fwd(&mut a);
                        ntt_q_simd::ShoupPoly::from_canonical(&a)
                    })
                    .collect()
            })
            .collect();
        let ksk2_a_hat: Vec<Vec<ntt_q_simd::ShoupPoly>> = expand_bsgs_ksk2_a(crs, config)
            .into_iter()
            .map(|key| {
                key.into_iter()
                    .map(|mut a| {
                        ntt.fwd(&mut a);
                        ntt_q_simd::ShoupPoly::from_canonical(&a)
                    })
                    .collect()
            })
            .collect();

        let perm_baby: Vec<Vec<usize>> = (0..config.b1)
            .map(|r| {
                let gr = pow_mod_usize(g_gen, r, two_n);
                (0..config.n).map(|s| ntt_perm_slot(config.n, gr, s)).collect()
            })
            .collect();
        let perm_giant: Vec<Vec<usize>> = (0..config.b2)
            .map(|p| {
                let gp = pow_mod_usize(g_gen, config.b1 * p, two_n);
                (0..config.n).map(|s| ntt_perm_slot(config.n, gp, s)).collect()
            })
            .collect();
        let g_neg_bp: Vec<usize> = (0..config.b2)
            .map(|p| {
                let exp = (config.d_feat - (config.b1 * p) % config.d_feat) % config.d_feat;
                pow_mod_usize(g_gen, exp, two_n)
            })
            .collect();

        Ok(Self {
            config: *config,
            ntt,
            ksk1_a_hat,
            ksk2_a_hat,
            g_neg_bp,
            perm_baby,
            perm_giant,
        })
    }

    /// Compile all `out_blocks = ceil(n_cols / d_feat)` output blocks of `w` into compact
    /// balanced 7-bit registration digits `(d1, d2)` and the single public decryption mask `A_pub`.
    pub fn compile_layer(
        &self,
        seed: &Digest,
        layer: u64,
        w: &IntWeight,
    ) -> Result<(Vec<BsgsCompiledBlock>, BsgsPublicMask), StreamError> {
        if w.k == 0 || w.n == 0 || w.k.checked_mul(w.n) != Some(w.w.len()) {
            return Err(StreamError::Shape);
        }
        let inputs = compile_fast::Inputs::new(&self.ntt, &self.config, seed, layer, w);
        self.compile_blocks(w.n, inputs.correlated(), |c0| {
            std::borrow::Cow::Owned(inputs.columns(&self.ntt, w, c0, self.config.d_feat))
        })
    }

    /// Finish public compilation after a local coprocessor computes the
    /// negacyclic correlations. Each column is a natural-order polynomial.
    /// This checks dimensions and residues, not the origin of the columns.
    /// The caller must validate the result against an independent registration
    /// before using it as verifier material.
    pub fn compile_coefficients(
        &self,
        columns: &[Vec<u64>],
    ) -> Result<(Vec<BsgsCompiledBlock>, BsgsPublicMask), StreamError> {
        if self.config.d_feat != 32 || columns.is_empty() || columns.iter().any(|col|
            col.len() != self.config.n || col.iter().any(|&x| x >= Q_STREAM)
        ) {
            return Err(StreamError::Shape);
        }
        self.compile_blocks(columns.len(), true, |c0| {
            std::borrow::Cow::Borrowed(&columns[c0..(c0 + 32).min(columns.len())])
        })
    }

    fn compile_blocks<'a>(
        &self,
        n_cols: usize,
        coefficients: bool,
        make_columns: impl Fn(usize) -> std::borrow::Cow<'a, [Vec<u64>]> + Sync,
    ) -> Result<(Vec<BsgsCompiledBlock>, BsgsPublicMask), StreamError> {
        let cfg = &self.config;
        let n = cfg.n;
        let two_n = 2 * n;
        let d_feat = cfg.d_feat;
        let out_blocks = n_cols.div_ceil(d_feat);
        let d_inv = powq(d_feat as u64, Q_STREAM - 2);

        let blocks: Vec<BsgsCompiledBlock> = par_map(out_blocks, |ob| {
            let c0 = ob * d_feat;
            let rem_cols = d_feat.min(n_cols - c0);
            let columns = make_columns(c0);

            // 2. Acyclic `B1 x B2` BSGS decomposition:
            //    `T_{p, r} = sigma^r(V_{B1*p + r}) = d_feat^{-1} sum_j sigma^{-B1*p}(X^j) * sigma^r(F_j)`.
            let mut d1 = vec![0i8; cfg.b2 * cfg.b1 * cfg.ell * n];
            let mut d2 = vec![0i8; cfg.b2 * cfg.ell * n];
            let mut a_pub_hat = vec![0u64; n];
            let mut t_buf = vec![0u64; n];
            let mut dig_hat = vec![0u64; n];
            let mut a_p_hat = vec![0u64; n];
            let mut rot_ap = vec![0u64; n];

            for p in 0..cfg.b2 {
                a_p_hat.fill(0);
                let g_neg = self.g_neg_bp[p];
                for r in 0..cfg.b1 {
                    let perm_r = &self.perm_baby[r];
                    if coefficients {
                        coeff_fold::fold_32(&columns, g_neg, perm_r, &mut rot_ap, &mut t_buf);
                    } else {
                        for s in 0..n {
                            let u_odd = 2 * s + 1;
                            let step_e = (u_odd * g_neg) % two_n;
                            let s_r = perm_r[s];
                            let mut sum = 0u64;
                            let mut e = 0usize;
                            for j_loc in 0..rem_cols {
                                let tw = self.ntt.psi_pow[e].0;
                                sum = addq(sum, mulq(tw, columns[j_loc][s_r]));
                                e += step_e;
                                if e >= two_n {
                                    e -= two_n;
                                }
                            }
                            t_buf[s] = mulq(sum, d_inv);
                        }
                        self.ntt.inv(&mut t_buf);
                    }

                    let pr_base = (p * cfg.b1 + r) * cfg.ell * n;
                    coeff_fold::digits(&t_buf, &mut d1[pr_base..pr_base + cfg.ell * n], cfg.z_bits);
                    for l in 0..cfg.ell {
                        let d_sl = &d1[pr_base + l * n..pr_base + (l + 1) * n];
                        for c in 0..n {
                            dig_hat[c] = res_small(d_sl[c] as i64);
                        }
                        self.ntt.fwd(&mut dig_hat);
                        let ka = &self.ksk1_a_hat[r][l];
                        ntt_q_simd::pointwise_mul_shoup_acc_lazy(&mut a_p_hat, &dig_hat, &ka.w, &ka.ws62);
                    }
                }
                for v in &mut a_p_hat {
                    *v = red_q(*v);
                }

                // Giant step `sigma^{B1 * p}(A_p)` via zero-arithmetic NTT slot permutation!
                let perm_p = &self.perm_giant[p];
                for s in 0..n {
                    rot_ap[s] = a_p_hat[perm_p[s]];
                }
                self.ntt.inv(&mut rot_ap);

                let p_base = p * cfg.ell * n;
                coeff_fold::digits(&rot_ap, &mut d2[p_base..p_base + cfg.ell * n], cfg.z_bits);
                for l in 0..cfg.ell {
                    let d_sl = &d2[p_base + l * n..p_base + (l + 1) * n];
                    for c in 0..n {
                        dig_hat[c] = res_small(d_sl[c] as i64);
                    }
                    self.ntt.fwd(&mut dig_hat);
                    let ka = &self.ksk2_a_hat[p][l];
                    ntt_q_simd::pointwise_mul_shoup_acc_lazy(&mut a_pub_hat, &dig_hat, &ka.w, &ka.ws62);
                }
            }
            for v in &mut a_pub_hat {
                *v = red_q(*v);
            }
            self.ntt.inv(&mut a_pub_hat);

            BsgsCompiledBlock { d1, d2, a_pub: a_pub_hat }
        });

        let a_pub = blocks.iter().map(|b| b.a_pub.clone()).collect();
        Ok((blocks, BsgsPublicMask { a_pub }))
    }

    /// Prestage all `T` epoch mask rows `M = H'(ksk)` from precompiled 7-bit registration digits
    /// using only `1` inverse NTT per `d_feat`-column output block.
    pub fn prestage_ksk(
        &self,
        blocks: &[BsgsCompiledBlock],
        n_cols: usize,
        ksk: &BsgsSubringKskUpload,
    ) -> Result<BsgsPrestagedMasks, StreamError> {
        epoch_batch::prestage_single(self, blocks, n_cols, ksk)
    }

    /// Exact slot-domain transpose computing **ONLY row-0 adjoint** `c0 = (H'_0)^T rho`
    /// (`probes.len()` probes x `(b1 + b2) * ell` polynomials x `n` coefficients).
    ///
    /// Because packing is `L`-linear (`H'_t(ksk) = H'_0(U^{-t} ksk)`), this single row-0 adjoint
    /// verifies every time/MTP slot `t in 0..T` (`T`-fold smaller client storage!).
    pub fn build_row0_adjoint(
        &self,
        blocks: &[BsgsCompiledBlock],
        n_cols: usize,
        probes: &[Vec<u64>],
    ) -> Result<Vec<Vec<Vec<u64>>>, StreamError> {
        let cfg = &self.config;
        let tau_probes = probes.len();
        if tau_probes == 0
            || blocks.len() != n_cols.div_ceil(cfg.d_feat)
            || probes.iter().any(|r| r.len() != n_cols || r.iter().any(|&v| v >= Q_STREAM))
        {
            return Err(StreamError::Shape);
        }
        let n = cfg.n;
        let d_feat = cfg.d_feat;
        let num_polys = cfg.num_ksk_polys();
        let (ni, nis) = self.ntt.simd.n_inv;

        // Bound partial sums by the worker count. A 34,816-column gate/up
        // projection has 1,088 blocks and each accumulator takes 5.06 MiB at Everyday80.
        // Keep one zero range for the empty projection.
        let ranges = crate::par::num_threads().min(blocks.len()).max(1);
        let partials = par_map(ranges, |range| {
            let mut c_hat = vec![vec![vec![0u64; n]; num_polys]; tau_probes];
            let mut dig_hat = vec![0u64; n];
            let mut rho_blk = Zeroizing::new(vec![0u64; n]);
            let mut w_hat = Zeroizing::new(vec![ntt_q_simd::ShoupPoly {
                w: vec![0u64; n], ws62: vec![0u64; n],
            }; tau_probes]);
            let mut w_inv = Zeroizing::new(w_hat.to_vec());
            let (base, extra) = (blocks.len() / ranges, blocks.len() % ranges);
            let lo = range * base + range.min(extra);
            let hi = lo + base + usize::from(range < extra);
            for ob in lo..hi {
                let blk = &blocks[ob];
                let c0 = ob * d_feat;
                let rem = d_feat.min(n_cols - c0);

                // (NTT^{-1})^T rho = n^{-1} * reverse(NTT(rho)). Precompute the
                // Shoup factors for the probes once each, rather than for every digit.
                for pt in 0..tau_probes {
                    rho_blk.fill(0);
                    rho_blk[..rem].copy_from_slice(&probes[pt][c0..c0 + rem]);
                    self.ntt.fwd(&mut rho_blk);
                    let wh = &mut w_hat[pt];
                    for s in 0..n {
                        let v = ntt_q_simd::mul_shoup62_q(rho_blk[n - 1 - s], ni, nis);
                        (wh.w[s], wh.ws62[s]) = ntt_q_simd::shoup62_q(v);
                    }
                }

                // Each MAC reduces modulo 2q, so range length does not affect the
                // bound. Canonicalize once before merging independent partials.
                let mut accumulate = |digits: &[i8], first: usize, factors: &[ntt_q_simd::ShoupPoly]| {
                    for (l, digit) in digits.chunks_exact(n).enumerate() {
                        for c in 0..n {
                            dig_hat[c] = res_small(digit[c] as i64);
                        }
                        self.ntt.fwd(&mut dig_hat);
                        for (dst, f) in c_hat.iter_mut().zip(factors) {
                            ntt_q_simd::pointwise_mul_shoup_acc_lazy(&mut dst[first + l], &dig_hat, &f.w, &f.ws62);
                        }
                    }
                };
                let span = cfg.ell * n;
                for p in 0..cfg.b2 {
                    // Stage 1: scatter each probe by the giant permutation once,
                    // shared by all baby steps and all digits in this giant step.
                    for (src, dst) in w_hat.iter().zip(w_inv.iter_mut()) {
                        for (s, &slot) in self.perm_giant[p].iter().enumerate() {
                            dst.w[slot] = src.w[s];
                            dst.ws62[slot] = src.ws62[s];
                        }
                    }
                    for r in 0..cfg.b1 {
                        let base = (p * cfg.b1 + r) * span;
                        accumulate(&blk.d1[base..base + span], r * cfg.ell, &w_inv);
                    }
                    // Stage 2: no permutation.
                    accumulate(&blk.d2[p * span..(p + 1) * span], (cfg.b1 + p) * cfg.ell, &w_hat);
                }
            }
            for v in c_hat.iter_mut().flatten().flatten() {
                *v = red_q(*v);
            }
            c_hat
        });

        let mut partials = partials.into_iter();
        let mut c0 = partials.next().expect("at least one adjoint range");
        for mut partial in partials {
            for (dst, src) in c0.iter_mut().flatten().zip(partial.iter().flatten()) {
                for (v, &x) in dst.iter_mut().zip(src) {
                    *v = addq(*v, x);
                }
            }
            partial.zeroize();
        }
        // Convert slot-domain adjoint weights on `NTT(ksk)` back to coefficient-domain weights on `ksk`.
        for pt in 0..tau_probes {
            for pidx in 0..num_polys {
                self.ntt.fwd_transpose(&mut c0[pt][pidx]);
            }
        }
        Ok(c0)
    }

    /// Extract the single row-0 court row `H'_0[col_j]` (`(b1 + b2) * ell * n` canonical residues)
    /// for output column `col_j < n_cols`, authenticating ALL `T` time/MTP slots via `U^{-t} ksk`.
    pub fn extract_h0_col(
        &self,
        blocks: &[BsgsCompiledBlock],
        n_cols: usize,
        col_j: usize,
    ) -> Result<Vec<u64>, StreamError> {
        if col_j >= n_cols || blocks.len() != n_cols.div_ceil(self.config.d_feat) {
            return Err(StreamError::Shape);
        }
        let mut unit = vec![0u64; n_cols];
        unit[col_j] = 1;
        let adj = self.build_row0_adjoint(blocks, n_cols, &[unit])?;
        let mut flat = Vec::with_capacity(self.config.num_ksk_polys() * self.config.n);
        for poly in &adj[0] {
            flat.extend_from_slice(poly);
        }
        Ok(flat)
    }
}

/// Server-side compiled layer for `BSGS-Epoch-StreamReinsPIRe`.
pub struct BsgsSubringServerLayer {
    pub public: BsgsSubringLayerParams,
    setup_digest: Digest,
    engine: BsgsSubringEngine,
    blocks: Vec<BsgsCompiledBlock>,
}

impl BsgsSubringServerLayer {
    /// Compile weight matrix `w` into compact 7-bit BSGS registration digits and single public mask `A_pub`.
    pub fn setup(
        config: &BsgsSubringConfig,
        seed: &Digest,
        layer: u64,
        w: &IntWeight,
    ) -> Result<(Self, BsgsPublicMask), StreamError> {
        // No public polynomial is needed to check the window or hash W.
        // Bind the mask last using the digest of this same immutable borrow.
        let mut public = BsgsSubringLayerParams::derive(config, seed, layer, w, [0; 32])?;
        let engine = BsgsSubringEngine::new(config, seed)?;
        let (blocks, mask) = engine.compile_layer(seed, layer, w)?;
        public.mask_digest = mask.digest(config, seed, layer, &public.w_digest);
        Ok((Self { setup_digest: public.digest(), public, engine, blocks }, mask))
    }

    /// Import blocks produced by a TRUSTED local compiler, e.g. an accelerator
    /// supplying the correlations for `compile_coefficients`. Match the layer
    /// descriptor and public masks against an independent pinned registration.
    /// This checks shape, weight and mask identity. The public mask alone does
    /// not authenticate the digit arrays. Never build verifier material from
    /// externally supplied blocks without independent checks of all digits.
    pub fn from_trusted_blocks(
        registered: &BsgsSubringLayerParams,
        w: &IntWeight,
        blocks: Vec<BsgsCompiledBlock>,
    ) -> Result<(Self, BsgsPublicMask), StreamError> {
        let cfg = &registered.config;
        registered.check_ranges()?;
        let n = cfg.n;
        if blocks.len() != registered.out_blocks || blocks.iter().any(|b| {
            b.d1.len() != cfg.b1 * cfg.b2 * cfg.ell * n ||
            b.d2.len() != cfg.b2 * cfg.ell * n ||
            b.a_pub.len() != n || b.a_pub.iter().any(|&v| v >= Q_STREAM)
        }) {
            return Err(StreamError::Shape);
        }
        let mask = BsgsPublicMask { a_pub: blocks.iter().map(|b| b.a_pub.clone()).collect() };
        let digest = mask.digest(cfg, &registered.seed, registered.layer, &registered.w_digest);
        let public = BsgsSubringLayerParams::derive(cfg, &registered.seed, registered.layer, w, digest)?;
        if public.digest() != registered.digest() {
            return Err(StreamError::Weight);
        }
        let engine = BsgsSubringEngine::new(cfg, &registered.seed)?;
        Ok((Self { setup_digest: public.digest(), public, engine, blocks }, mask))
    }

    /// Setup layer and immediately build its constant-time 3-probe shift-equivariant [`BsgsSubringSketch`].
    pub fn setup_and_build_sketch(
        config: &BsgsSubringConfig,
        seed: &Digest,
        layer: u64,
        w: &IntWeight,
        entropy: &SeedSource,
    ) -> Result<(Self, BsgsPublicMask, BsgsSubringSketch), StreamError> {
        let (srv, mask) = Self::setup(config, seed, layer, w)?;
        let sketch = srv.build_sketch(w, entropy, BSGS_SKETCH_TAU)?;
        Ok((srv, mask, sketch))
    }

    pub fn blocks(&self) -> &[BsgsCompiledBlock] {
        &self.blocks
    }

    /// Total bytes of precompiled balanced 7-bit registration digits `(d1, d2)` for this layer.
    pub fn digit_table_bytes(&self) -> usize {
        self.blocks.iter().map(|b| b.d1.len() + b.d2.len()).sum()
    }

    /// Total forward digit NTTs executed during one `T`-slot epoch prestage for this layer.
    pub fn digit_ntts_per_epoch(&self) -> usize {
        self.blocks.len() * self.public.config.digit_ntts_per_block()
    }

    /// Prestage all `T` epoch masks `M = H'(ksk)` once per session.
    pub fn prestage_ksk(&self, ksk: &BsgsSubringKskUpload) -> Result<BsgsPrestagedMasks, StreamError> {
        self.engine.prestage_ksk(&self.blocks, self.public.n_cols, ksk)
    }

    /// Scan `Y = B_slice * W mod Q_STREAM` and add prestaged subring masks `M[ob][t * d_feat + j_loc]`.
    pub fn respond_slice(
        &self,
        w: &IntWeight,
        query: &BsgsSubringBatchQuery,
        prestaged: &BsgsPrestagedMasks,
    ) -> Result<BsgsSubringResponse, StreamError> {
        self.respond_slice_with_scan(w, query, prestaged).map(|(resp, _)| resp)
    }

    /// Scan `Y = B_slice * W mod Q_STREAM`, add prestaged subring masks, and return both
    /// `(BsgsSubringResponse, y_mod_q)` so court receipts and `Dispute58` defenses reuse the scan.
    pub fn respond_slice_with_scan(
        &self,
        w: &IntWeight,
        query: &BsgsSubringBatchQuery,
        prestaged: &BsgsPrestagedMasks,
    ) -> Result<(BsgsSubringResponse, Vec<u64>), StreamError> {
        let cfg = &self.public.config;
        if self.public.digest() != self.setup_digest
            || w.k.checked_mul(w.n) != Some(w.w.len())
            || prestaged.m_blocks.len() != self.public.out_blocks
            || prestaged.m_blocks.iter().any(|poly| poly.len() != cfg.n)
            || query.layer != self.public.layer
            || query.k != self.public.k
            || query.active_rows == 0
            || query.row_offset >= cfg.t_slots()
            || query.active_rows > cfg.t_slots() - query.row_offset
            || query.b_packed.len() != query.active_rows * self.public.k
            || query.b_packed.iter().any(|&v| v.unsigned_abs() > Q_STREAM / 2)
            || prestaged.n_cols != self.public.n_cols
            || prestaged.d_feat != cfg.d_feat
            || prestaged.t_slots != cfg.t_slots()
            || w.k != self.public.k
            || w.n != self.public.n_cols
        {
            return Err(StreamError::Shape);
        }
        let d_feat = cfg.d_feat;
        let y_mod_q = scan_mod_q(&query.b_packed, w, query.active_rows);
        let mut b_star = vec![0u64; query.active_rows * w.n];
        for dr in 0..query.active_rows {
            let t = query.row_offset + dr;
            let row_off = dr * w.n;
            for j in 0..w.n {
                let y_q = y_mod_q[row_off + j];
                let ob = j / d_feat;
                let j_loc = j % d_feat;
                let m_val = prestaged.m_blocks[ob][t * d_feat + j_loc];
                if m_val >= Q_STREAM {
                    return Err(StreamError::Shape);
                }
                b_star[row_off + j] = addq(y_q, m_val);
            }
        }
        Ok((
            BsgsSubringResponse {
                row_offset: query.row_offset,
                active_rows: query.active_rows,
                n_cols: w.n,
                b_star,
            },
            y_mod_q,
        ))
    }

    /// Build a shift-equivariant [`BsgsSubringSketch`] storing ONLY row-0 adjoint `c0`.
    pub fn build_sketch(
        &self,
        w: &IntWeight,
        entropy: &SeedSource,
        tau_probes: usize,
    ) -> Result<BsgsSubringSketch, StreamError> {
        if self.public.digest() != self.setup_digest
            || w.k != self.public.k
            || w.n != self.public.n_cols
            || w.k.checked_mul(w.n) != Some(w.w.len())
            || !(BSGS_MIN_SKETCH_TAU..=64).contains(&tau_probes)
        {
            return Err(StreamError::Weight);
        }
        let seed = Zeroizing::new(entropy.draw(b"dark-pouw/stream-reinspire/bsgs-sketch"));
        self.build_sketch_with_probes(w, self.public.expand_probes(&seed, tau_probes))
    }

    /// Opt in to a v2 buyer record. The seed is private and belongs to
    /// this probe group for its entire lifetime. Never distribute it.
    pub fn build_seeded_sketch(
        &self,
        w: &IntWeight,
        entropy: &SeedSource,
        tau_probes: usize,
    ) -> Result<BsgsSubringSketch, StreamError> {
        if self.public.digest() != self.setup_digest
            || !(BSGS_MIN_SKETCH_TAU..=64).contains(&tau_probes)
        {
            return Err(StreamError::Weight);
        }
        let seed = Zeroizing::new(entropy.draw(b"dark-pouw/stream-reinspire/bsgs-sketch"));
        let mut sketch = self.build_sketch_with_probes(w, self.public.expand_probes(&seed, tau_probes))?;
        sketch.probes_inner.get_mut().unwrap_or_else(|e| e.into_inner()).seed = Some(seed);
        Ok(sketch)
    }

    /// Build a shift-equivariant [`BsgsSubringSketch`] from explicit probes `rho[pt]` (length `n_cols`).
    pub fn build_sketch_with_probes(
        &self,
        w: &IntWeight,
        rho: Vec<Vec<u64>>,
    ) -> Result<BsgsSubringSketch, StreamError> {
        if self.public.digest() != self.setup_digest
            || w.k != self.public.k
            || w.n != self.public.n_cols
            || w.k.checked_mul(w.n) != Some(w.w.len())
            || weight_digest_i8(&w.w, w.k, w.n) != self.public.w_digest
        {
            return Err(StreamError::Weight);
        }
        if rho.len() < BSGS_MIN_SKETCH_TAU
            || rho.len() > 64
            || rho.iter().any(|r| r.len() != self.public.n_cols || r.iter().any(|&v| v >= Q_STREAM))
        {
            return Err(StreamError::Shape);
        }
        let c0 = self.engine.build_row0_adjoint(&self.blocks, self.public.n_cols, &rho)?;
        let u: Vec<Vec<u64>> = rho.iter().map(|r| scan_image(w, r)).collect();
        let sketch = BsgsSubringSketch::new_internal(&self.public, rho, u, c0, false);
        if sketch.is_degenerate() {
            return Err(StreamError::Shape);
        }
        Ok(sketch)
    }

    /// Extract single row-0 court row `H'_0[col_j]` for `Dispute58` Case A.
    pub fn extract_h0_col(&self, col_j: usize) -> Result<Vec<u64>, StreamError> {
        self.engine.extract_h0_col(&self.blocks, self.public.n_cols, col_j)
    }

    /// Certify the exact coherent Euclidean noise norm `max_j (||W_{:,j}||_2^2 + ||center_q(H'_{0,j})||_2^2)`
    /// against the deterministic bound `L_max^2` in [`BsgsNoiseCertificate`].
    pub fn certify_exact_noise_l2(
        &self,
        w: &IntWeight,
        certified_cells: u64,
    ) -> Result<BsgsNoiseCertificate, StreamError> {
        let mut cert = self
            .public
            .noise_certificate(certified_cells)
            .ok_or(StreamError::Params)?;
        let mut exact_max = 0u128;
        for j in 0..self.public.n_cols {
            let mut w_l2 = 0u128;
            for i in 0..w.k {
                let v = w.w[i * w.n + j] as i64;
                w_l2 += (v * v) as u128;
            }
            let h0 = self.extract_h0_col(j)?;
            let mut h_l2 = 0u128;
            for &rv in &h0 {
                let cv = center_q(rv) as i128;
                h_l2 += (cv * cv) as u128;
            }
            exact_max = exact_max.max(w_l2 + h_l2);
        }
        if exact_max > cert.l2_sq_bound {
            return Err(StreamError::Weight);
        }
        cert.exact_l2_sq_max = Some(exact_max);
        Ok(cert)
    }
}

/// Shift-equivariant constant-time 3-probe pre-decrypt sketch for `BSGS-Epoch-StreamReinsPIRe`.
///
/// Stores **only row-0 adjoint `c0 = (H'_0)^T rho`** (`64x`–`128x` smaller than storing per-row
/// adjoints!) and checks every active row `t` individually using constant-time bitwise-OR
/// accumulation `((lhs0 ^ rhs0) | (lhs1 ^ rhs1) | (lhs2 ^ rhs2)) == 0`.
pub(crate) struct BsgsSubringProbes {
    seed: Option<Zeroizing<Digest>>,
    /// `rho[probe][j]` (`tau` probes of length `n_cols` — single row!).
    pub(crate) rho: Vec<Vec<u64>>,
    /// `u[probe][i]` (`W * rho[probe]`, length `k` — single row!).
    pub(crate) u: Vec<Vec<u64>>,
    /// `c0[probe][poly_idx][c]` — ONLY row-0 adjoint `(H'_0)^T rho[probe]` (`T`-fold smaller!).
    pub(crate) c0: Vec<Vec<Vec<u64>>>,
}

impl Zeroize for BsgsSubringProbes {
    fn zeroize(&mut self) {
        self.seed = None;
        for r in &mut self.rho {
            crate::c127_ctct_lora::zeroize_slice(r, 0u64);
        }
        for u in &mut self.u {
            crate::c127_ctct_lora::zeroize_slice(u, 0u64);
        }
        for cp in &mut self.c0 {
            for poly in cp {
                crate::c127_ctct_lora::zeroize_slice(poly, 0u64);
            }
        }
    }
}

impl Drop for BsgsSubringProbes {
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl ZeroizeOnDrop for BsgsSubringProbes {}

pub struct BsgsSubringSketch {
    config: BsgsSubringConfig,
    layer_digest: Digest,
    k: usize,
    n_cols: usize,
    tau_count: usize,
    pub(crate) probes_inner: RwLock<BsgsSubringProbes>,
    retired: AtomicBool,
}

impl Zeroize for BsgsSubringSketch {
    fn zeroize(&mut self) {
        self.retired.store(true, Ordering::SeqCst);
        match self.probes_inner.get_mut() {
            Ok(g) => g.zeroize(),
            Err(e) => e.into_inner().zeroize(),
        }
    }
}

impl Drop for BsgsSubringSketch {
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl ZeroizeOnDrop for BsgsSubringSketch {}

impl BsgsSubringSketch {
    pub(crate) fn new_internal(
        lp: &BsgsSubringLayerParams,
        rho: Vec<Vec<u64>>,
        u: Vec<Vec<u64>>,
        c0: Vec<Vec<Vec<u64>>>,
        retired: bool,
    ) -> Self {
        let tau_count = rho.len();
        let mut inner = BsgsSubringProbes { seed: None, rho, u, c0 };
        if retired {
            inner.zeroize();
        }
        Self {
            config: lp.config,
            layer_digest: lp.digest(),
            k: lp.k,
            n_cols: lp.n_cols,
            tau_count,
            probes_inner: RwLock::new(inner),
            retired: AtomicBool::new(retired),
        }
    }

    fn retire_and_zeroize(&self) {
        self.retired.store(true, Ordering::SeqCst);
        let mut g = self.probes_inner.write().unwrap_or_else(|e| e.into_inner());
        g.zeroize();
    }

    pub fn probes(&self) -> usize {
        self.tau_count
    }

    pub fn is_retired(&self) -> bool {
        self.retired.load(Ordering::SeqCst)
    }

    pub fn matches(&self, lp: &BsgsSubringLayerParams) -> bool {
        self.layer_digest == lp.digest()
    }

    pub fn row0_adjoint(&self) -> Vec<Vec<Vec<u64>>> {
        self.probes_inner.read().unwrap_or_else(|e| e.into_inner()).c0.clone()
    }

    pub fn state_bytes(&self) -> usize {
        let tau = self.tau_count;
        (tau * (self.config.num_ksk_polys() * self.config.n + self.k + self.n_cols) * STREAM_Q_BITS as usize)
            .div_ceil(8)
    }

    pub fn is_degenerate(&self) -> bool {
        let zero = |v: &[u64]| v.iter().all(|&x| x == 0);
        let g = self.probes_inner.read().unwrap_or_else(|e| e.into_inner());
        let tau = self.tau_count;
        let num_polys = self.config.num_ksk_polys();
        if tau < BSGS_MIN_SKETCH_TAU
            || self.k == 0
            || self.n_cols == 0
            || g.rho.len() != tau
            || g.u.len() != tau
            || g.c0.len() != tau
        {
            return true;
        }
        g.rho.iter().any(|r| r.len() != self.n_cols || zero(r))
            || g.u.iter().any(|u| u.len() != self.k || zero(u))
            || g
                .c0
                .iter()
                .any(|cp| cp.len() != num_polys || cp.iter().any(|p| p.len() != self.config.n) || cp.iter().all(|p| zero(p)))
            || (0..tau).any(|i| (0..i).any(|j| g.rho[i] == g.rho[j]))
    }

    /// Constant-time shift-equivariant pre-decrypt check for slice `[row_offset .. row_offset + active_rows)`:
    ///
    /// For EVERY row `t = row_offset + dr` individually, verifies:
    /// `<rho, b*_t> == <W rho, B_t> + <c0, U^{-t} ksk> mod Q_STREAM`
    /// across all `tau >= 3` probes using constant-time bitwise-OR accumulation
    /// `diff |= (lhs0 ^ rhs0) | (lhs1 ^ rhs1) | (lhs2 ^ rhs2)` (zero short-circuiting, zero secret reads).
    /// Immediately retires and zeroizes all probe material in RAM upon the first relation failure.
    pub fn verify_slice(
        &self,
        lp: &BsgsSubringLayerParams,
        row_offset: usize,
        active_rows: usize,
        b_packed: &[i64],
        b_star: &[u64],
        ksk: &BsgsSubringKskUpload,
    ) -> bool {
        let cfg = &self.config;
        let t_slots = cfg.t_slots();
        if self.tau_count < BSGS_MIN_SKETCH_TAU
            || lp.check_ranges().is_err()
            || !self.matches(lp)
            || active_rows == 0
            || row_offset >= t_slots
            || active_rows > t_slots - row_offset
            || b_packed.len() != active_rows * self.k
            || b_star.len() != active_rows * self.n_cols
            || !ksk.is_canonical(cfg)
            || b_star.iter().any(|&v| v >= Q_STREAM)
        {
            return false;
        }
        if self.is_retired() {
            return false;
        }

        let d_feat = cfg.d_feat;
        let diff = {
            let g = self.probes_inner.read().unwrap_or_else(|e| e.into_inner());
            if self.is_retired() {
                return false;
            }
            let mut diff = 0u64;
            if g.rho.len() == 3 {
                for dr in 0..active_rows {
                    let t = row_offset + dr;
                    let b_star_row = &b_star[dr * self.n_cols..(dr + 1) * self.n_cols];
                    let b_in_row = &b_packed[dr * self.k..(dr + 1) * self.k];

                    let (lhs0, lhs1) = ntt_q_simd::dot_q_pair(&g.rho[0], &g.rho[1], b_star_row);
                    let lhs2 = dot_q(&g.rho[2], b_star_row);
                    let (mut rhs0, mut rhs1) =
                        ntt_q_simd::dot_q_signed_pair(&g.u[0], &g.u[1], b_in_row);
                    let mut rhs2 = dot_q_signed(&g.u[2], b_in_row);

                    for (pidx, ksk_poly) in ksk.polys().enumerate() {
                        let (p0, p1) = dot_q_pair_subring_shift_inv(
                            &g.c0[0][pidx],
                            &g.c0[1][pidx],
                            ksk_poly,
                            d_feat,
                            t,
                        );
                        let p2 = dot_q_subring_shift_inv(&g.c0[2][pidx], ksk_poly, d_feat, t);
                        rhs0 = addq(rhs0, p0);
                        rhs1 = addq(rhs1, p1);
                        rhs2 = addq(rhs2, p2);
                    }
                    diff |= (lhs0 ^ rhs0) | (lhs1 ^ rhs1) | (lhs2 ^ rhs2);
                }
            } else {
                for dr in 0..active_rows {
                    let t = row_offset + dr;
                    let b_star_row = &b_star[dr * self.n_cols..(dr + 1) * self.n_cols];
                    let b_in_row = &b_packed[dr * self.k..(dr + 1) * self.k];
                    for pt in 0..g.rho.len() {
                        let lhs = dot_q(&g.rho[pt], b_star_row);
                        let mut rhs = dot_q_signed(&g.u[pt], b_in_row);
                        for (pidx, ksk_poly) in ksk.polys().enumerate() {
                            rhs = addq(rhs, dot_q_subring_shift_inv(&g.c0[pt][pidx], ksk_poly, d_feat, t));
                        }
                        diff |= lhs ^ rhs;
                    }
                }
            }
            diff
        };

        let ok = std::hint::black_box(diff) == 0;
        if !ok {
            self.retire_and_zeroize();
        }
        ok
    }
}

/// Canonical weight-free client record for `BSGS-Epoch-StreamReinsPIRe` (stored in `DRGSKT04`):
/// layer descriptor, single public decryption mask `A_pub`, and shift-equivariant 3-probe row-0 sketch.
pub struct BsgsSketchRecord {
    pub layer: BsgsSubringLayerParams,
    pub mask: BsgsPublicMask,
    pub sketch: BsgsSubringSketch,
}

impl BsgsSketchRecord {
    pub fn new(
        layer: BsgsSubringLayerParams,
        mask: BsgsPublicMask,
        sketch: BsgsSubringSketch,
    ) -> Result<Self, BundleError> {
        if layer.check_ranges().is_err()
            || !sketch.matches(&layer)
            || sketch.is_degenerate()
            || !mask.is_canonical(layer.config.n, layer.out_blocks)
            || mask.is_zero()
            || mask.digest(&layer.config, &layer.seed, layer.layer, &layer.w_digest) != layer.mask_digest
        {
            return Err(BundleError::Invalid);
        }
        Ok(Self { layer, mask, sketch })
    }

    pub fn is_degenerate(&self) -> bool {
        !self.sketch.matches(&self.layer)
            || self.sketch.is_degenerate()
            || !self.mask.is_canonical(self.layer.config.n, self.layer.out_blocks)
            || self.mask.is_zero()
    }

    fn residue_count(layer: &BsgsSubringLayerParams, tau: usize, seeded: bool) -> Option<usize> {
        let cfg = &layer.config;
        let mask = layer.out_blocks.checked_mul(cfg.n)?;
        let rho = if seeded { 0 } else { tau.checked_mul(layer.n_cols)? };
        let u = tau.checked_mul(layer.k)?;
        let c0 = tau.checked_mul(cfg.num_ksk_polys())?.checked_mul(cfg.n)?;
        mask.checked_add(rho)?.checked_add(u)?.checked_add(c0)
    }

    pub fn encode(&self) -> Result<Vec<u8>, BundleError> {
        if !self.sketch.matches(&self.layer) {
            return Err(BundleError::Invalid);
        }
        let tau = self.sketch.probes();
        let g = self.sketch.probes_inner.read().unwrap_or_else(|e| e.into_inner());
        let count = Self::residue_count(&self.layer, tau, g.seed.is_some()).ok_or(BundleError::Invalid)?;
        let mut flat = Zeroizing::new(Vec::<u64>::with_capacity(count));
        for a in &self.mask.a_pub {
            flat.extend_from_slice(a);
        }
        if g.seed.is_none() {
            flat.extend(g.rho.iter().flatten());
        }
        flat.extend(g.u.iter().flatten());
        flat.extend(g.c0.iter().flatten().flatten());
        debug_assert_eq!(flat.len(), count);

        let cfg = &self.layer.config;
        let mut o = Vec::new();
        o.extend_from_slice(if g.seed.is_some() { BSGS_SEEDED_MAGIC } else { BSGS_SKETCH_RECORD_MAGIC });
        o.push(self.sketch.is_retired() as u8);
        for v in [
            cfg.n as u32,
            cfg.d_feat as u32,
            cfg.b1 as u32,
            cfg.b2 as u32,
            cfg.z_bits,
            cfg.ell as u32,
        ] {
            o.extend_from_slice(&v.to_le_bytes());
        }
        let prof_tag = match cfg.profile {
            None => 0u8,
            Some(StreamReinsPireProfile::Everyday80) => 1u8,
            Some(StreamReinsPireProfile::Standard128) => 2u8,
            Some(StreamReinsPireProfile::Std128L127) => 3u8,
        };
        o.push(prof_tag);
        o.extend_from_slice(&self.layer.seed);
        for v in [self.layer.layer, self.layer.k as u64, self.layer.n_cols as u64] {
            o.extend_from_slice(&v.to_le_bytes());
        }
        o.extend_from_slice(&self.layer.delta_bits.to_le_bytes());
        for v in [
            self.layer.msg_abs_max as u64,
            self.layer.col_l1_max,
            self.layer.col_l2sq_max,
            self.layer.noise_bound,
        ] {
            o.extend_from_slice(&v.to_le_bytes());
        }
        o.extend_from_slice(&self.layer.w_digest);
        o.extend_from_slice(&self.layer.mask_digest);
        o.extend_from_slice(&self.layer.digest());
        o.extend_from_slice(&(tau as u32).to_le_bytes());
        if let Some(seed) = &g.seed {
            o.extend_from_slice(&**seed);
        }
        o.extend_from_slice(&Zeroizing::new(pack_bits(&flat, STREAM_Q_BITS)));
        let tag = sketch_body_digest(BSGS_RECORD_INTEGRITY_DOMAIN, &o);
        o.extend_from_slice(&tag);
        Ok(o)
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, BundleError> {
        let mut r = Reader(bytes);
        let magic = r.take(8)?;
        let seeded = magic == BSGS_SEEDED_MAGIC;
        if !seeded && magic != BSGS_SKETCH_RECORD_MAGIC {
            return Err(BundleError::Magic);
        }
        let retired = match r.take(1)?[0] {
            0 => false,
            1 => true,
            _ => return Err(BundleError::Invalid),
        };
        let n = r.u32()? as usize;
        let d_feat = r.u32()? as usize;
        let b1 = r.u32()? as usize;
        let b2 = r.u32()? as usize;
        let z_bits = r.u32()?;
        let ell = r.u32()? as usize;
        let profile = match r.take(1)?[0] {
            0 => None,
            1 => Some(StreamReinsPireProfile::Everyday80),
            2 => Some(StreamReinsPireProfile::Standard128),
            _ => return Err(BundleError::Invalid),
        };
        let config = BsgsSubringConfig { n, d_feat, b1, b2, z_bits, ell, profile };
        config.validate().map_err(|_| BundleError::Invalid)?;

        let seed = r.digest()?;
        let layer_id = r.u64()?;
        let k = r.u64()? as usize;
        let n_cols = r.u64()? as usize;
        let delta_bits = r.u32()?;
        let msg = r.u64()?;
        let col_l1_max = r.u64()?;
        let col_l2sq_max = r.u64()?;
        let noise_bound = r.u64()?;
        let w_digest = r.digest()?;
        let mask_digest = r.digest()?;
        let encoded_layer_digest = r.digest()?;
        let tau = r.u32()? as usize;
        if msg > i64::MAX as u64 || !(BSGS_MIN_SKETCH_TAU..=64).contains(&tau) {
            return Err(BundleError::Invalid);
        }
        let layer = BsgsSubringLayerParams {
            config,
            seed,
            layer: layer_id,
            k,
            n_cols,
            k_tiles: k.div_ceil(d_feat),
            out_blocks: n_cols.div_ceil(d_feat),
            delta_bits,
            msg_abs_max: msg as i64,
            col_l1_max,
            col_l2sq_max,
            noise_bound,
            w_digest,
            mask_digest,
        };
        layer.check_ranges().map_err(|_| BundleError::Invalid)?;
        let private_seed = if seeded {
            if retired {
                return Err(BundleError::Invalid);
            }
            Some(Zeroizing::new(r.digest()?))
        } else {
            None
        };
        let count = Self::residue_count(&layer, tau, seeded).ok_or(BundleError::Invalid)?;
        let body_len = count
            .checked_mul(STREAM_Q_BITS as usize)
            .ok_or(BundleError::Invalid)?
            .div_ceil(8);
        let expected_len = body_len
            .checked_add(SKETCH_INTEGRITY_BYTES)
            .ok_or(BundleError::Invalid)?;
        if r.0.len() < expected_len {
            return Err(BundleError::Truncated);
        }
        if r.0.len() > expected_len {
            return Err(BundleError::TrailingBytes);
        }
        verify_sketch_body(BSGS_RECORD_INTEGRITY_DOMAIN, bytes)?;
        if encoded_layer_digest != layer.digest() {
            return Err(BundleError::Invalid);
        }

        let flat = Zeroizing::new(unpack_bits(r.take(body_len)?, STREAM_Q_BITS, count).ok_or(BundleError::Invalid)?);
        if flat.iter().any(|&v| v >= Q_STREAM) {
            return Err(BundleError::Invalid);
        }
        let mut cursor = flat.as_slice();
        let mut take_slice = |len: usize| -> Result<Vec<u64>, BundleError> {
            let (a, b) = cursor.split_at(len);
            cursor = b;
            Ok(a.to_vec())
        };
        let mut a_pub = Vec::with_capacity(layer.out_blocks);
        for _ in 0..layer.out_blocks {
            a_pub.push(take_slice(n)?);
        }
        let mask = BsgsPublicMask { a_pub };
        if mask.is_zero() || mask.digest(&config, &seed, layer_id, &w_digest) != mask_digest {
            return Err(BundleError::Invalid);
        }
        let rho = if let Some(seed) = &private_seed {
            layer.expand_probes(seed, tau)
        } else {
            (0..tau).map(|_| take_slice(n_cols)).collect::<Result<Vec<_>, _>>()?
        };
        let mut u = Vec::with_capacity(tau);
        for _ in 0..tau {
            u.push(take_slice(k)?);
        }
        let num_polys = config.num_ksk_polys();
        let mut c0 = Vec::with_capacity(tau);
        for _ in 0..tau {
            let mut polys = Vec::with_capacity(num_polys);
            for _ in 0..num_polys {
                polys.push(take_slice(n)?);
            }
            c0.push(polys);
        }
        debug_assert!(cursor.is_empty());
        let mut sketch = BsgsSubringSketch::new_internal(&layer, rho, u, c0, retired);
        sketch.probes_inner.get_mut().unwrap_or_else(|e| e.into_inner()).seed = private_seed;
        if !retired && sketch.is_degenerate() {
            return Err(BundleError::Invalid);
        }
        Ok(Self { layer, mask, sketch })
    }
}

// ---------------------------------------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use hfhss_benches::SplitMix64;

    const CRS: Digest = [9u8; 32];

    fn small_weight(k: usize, n: usize, amp: i64, rng: &mut SplitMix64) -> IntWeight {
        let w: Vec<i8> = (0..k * n).map(|_| ((rng.next_u64() % (2 * amp as u64 + 1)) as i64 - amp) as i8).collect();
        IntWeight::from_integers(k, n, w).expect("weight shape")
    }

    fn clear_product(x: &[i8], w: &IntWeight, rows: usize) -> Vec<i64> {
        let xi: Vec<i64> = x.iter().map(|&v| v as i64).collect();
        exact_int_gemm(&xi, &w.w, rows, w.k, w.n).into_iter().map(|v| v as i64).collect()
    }

    fn activations(lp: &StreamLayerParams, rows: usize, rng: &mut SplitMix64) -> Vec<i8> {
        let amp = lp.x_abs_max().max(1);
        (0..rows * lp.k).map(|_| ((rng.next_u64() % (2 * amp as u64 + 1)) as i64 - amp) as i8).collect()
    }

    struct Setup {
        w: IntWeight,
        server: StreamServerLayer,
        #[allow(dead_code)]
        mask: StreamMaskPublic,
        session: StreamSession,
        sketch: DirectStreamSketch,
    }

    fn setup(n: usize, k: usize, n_cols: usize, rows: usize, amp: i64, rng: &mut SplitMix64) -> Setup {
        let p = StreamParams::insecure_test(n);
        let w = small_weight(k, n_cols, amp, rng);
        let (server, mask) = StreamServerLayer::setup(&p, &CRS, 3, &w, rows).expect("setup");
        let entropy = SeedSource::FixedForBenchmark(b"stream-test");
        let session = StreamSession::new(&p, &CRS, rows, &entropy).expect("session");
        let sketch = DirectStreamSketch::build(&server.public, &w, &entropy).expect("sketch");
        Setup { w, server, mask, session, sketch }
    }

    fn round_trip(s: &Setup, x: &[i8]) -> Result<Vec<i64>, StreamReject> {
        let lp = &s.server.public;
        let (query, pending) = s.session.encrypt(lp, x).expect("encrypt");
        let (resp, _record, mask) = s.server.respond(&s.w, &query, s.session.upload()).expect("respond");
        s.session.verify_and_decrypt(pending, lp, &resp, &mask, &s.sketch)
    }

    #[test]
    fn q_stream_is_prime_and_gadget_covers_it() {
        assert_eq!(Q_STREAM, (1u64 << 58) - 9 * (1u64 << 28) + 1);
        assert_eq!(STREAM_Q_BITS, 58);
        assert_eq!(STREAM_Q_FOLD, 2_415_919_103);
        let mut d = Q_STREAM - 1;
        let mut s = 0;
        while d % 2 == 0 {
            d /= 2;
            s += 1;
        }
        assert_eq!(s, 28, "Q_STREAM - 1 must be divisible by exactly 2^28");
        for shift in 1..=STREAM_PROTH_MAX_DELTA_BITS {
            assert_eq!(Q_STREAM % (1u64 << shift), 1, "Q_STREAM % 2^{shift} must equal 1");
        }
        for a in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
            let mut x = powq(a, d);
            if x == 1 || x == Q_STREAM - 1 {
                continue;
            }
            let ok = (0..s - 1).any(|_| {
                x = mulq(x, x);
                x == Q_STREAM - 1
            });
            assert!(ok, "Miller-Rabin base {a}");
        }
        for c in [0u64, 1, Q_STREAM / 2, Q_STREAM / 2 + 1, Q_STREAM - 1, 123_456_789_123_456_789] {
            let digits = decompose(c, 8, 8);
            let sum = digits.iter().enumerate().fold(0i128, |acc, (l, &dig)| acc + ((dig as i128) << (8 * l)));
            assert_eq!(res_q(sum), c);
            assert!(digits.iter().all(|&dig| dig.abs() <= 1 << 7));
        }
        // Exhaustively check 2-fold mulq and GLSL mulq29 against exact u128 % Q_STREAM across 200k inputs.
        let mut rng = SplitMix64::new(0x58B1_7701);
        let corners = [
            0u64,
            1,
            2,
            STREAM_Q_FOLD,
            STREAM_Q_FOLD + 1,
            (1u64 << 29) - 1,
            1u64 << 29,
            Q_STREAM / 2,
            Q_STREAM / 2 + 1,
            (1u64 << 57) - 1,
            1u64 << 57,
            Q_STREAM - STREAM_Q_FOLD,
            Q_STREAM - 2,
            Q_STREAM - 1,
        ];
        let mulq29 = |h: u64| -> u64 {
            const M29: u64 = (1u64 << 29) - 1;
            let t = (h >> 29) * STREAM_Q_FOLD + ((h & M29) << 29);
            let t2 = (t >> 58) * STREAM_Q_FOLD + (t & STREAM_M58);
            if t2 >= Q_STREAM { t2 - Q_STREAM } else { t2 }
        };
        for &a in &corners {
            assert_eq!(mulq29(a), (((a as u128) << 29) % Q_STREAM as u128) as u64);
            for &b in &corners {
                assert_eq!(mulq(a, b), ((a as u128 * b as u128) % Q_STREAM as u128) as u64);
            }
        }
        for _ in 0..200_000 {
            let a = rng.next_u64() % Q_STREAM;
            let b = rng.next_u64() % Q_STREAM;
            assert_eq!(mulq(a, b), ((a as u128 * b as u128) % Q_STREAM as u128) as u64);
            assert_eq!(mulq29(a), (((a as u128) << 29) % Q_STREAM as u128) as u64);
        }
    }

    #[test]
    fn aux_transform_inverts_and_multiplies_negacyclically() {
        let aux = Aux::for_degree(32);
        let mut rng = SplitMix64::new(5);
        let a: Vec<u64> = (0..32).map(|_| rng.next_u64() % Q_STREAM).collect();
        let d: Vec<i64> = (0..32).map(|_| (rng.next_u64() % 4001) as i64 - 2000).collect();
        let d_q: Vec<u64> = d.iter().map(|&v| res_q(v as i128)).collect();
        assert_eq!(ring_mul_small(&aux, &a, &d), ring_mul_naive(&a, &d_q));
        let mut t = a.iter().map(|&v| to_aux(center_q(v))).collect::<Vec<_>>();
        let orig = t.clone();
        aux.fwd(&mut t);
        aux.inv(&mut t);
        assert_eq!(t, orig);
    }

    /// `W_k = sum_i X^{i 5^{-k}} f_i` by the DFT-per-slot route against the direct monomial sum.
    #[test]
    fn chain_inputs_match_the_direct_monomial_sum() {
        let p = StreamParams::insecure_test(16);
        let aux = Aux::for_degree(16);
        let mut rng = SplitMix64::new(11);
        let f: Vec<Vec<u64>> = (0..16).map(|_| (0..16).map(|_| rng.next_u64() % Q_STREAM).collect()).collect();
        let (plus, minus) = chain_inputs(&aux, &p, &f);
        let hk = inv5_powers(16, p.chain_len());
        for (k, &h) in hk.iter().enumerate() {
            let (mut dp, mut dm) = (vec![0u64; 16], vec![0u64; 16]);
            for (i, fi) in f.iter().enumerate() {
                let mono = |poly: &[u64]| {
                    let mut out = vec![0u64; 16];
                    for (c, &v) in poly.iter().enumerate() {
                        let e = (c + i * h) % 32;
                        if e < 16 { out[e] = v } else { out[e - 16] = negq(v) }
                    }
                    out
                };
                add_poly(&mut dp, &mono(fi));
                add_poly(&mut dm, &mono(&tau(31, fi)));
            }
            assert_eq!(plus[k], dp, "plus chain input {k}");
            assert_eq!(minus[k], dm, "minus chain input {k}");
        }
    }

    #[test]
    fn exact_recovery_single_and_multi_row() {
        let mut rng = SplitMix64::new(21);
        for (n, k, cols, rows) in [(16usize, 16usize, 16usize, 1usize), (16, 40, 37, 2), (32, 70, 90, 3)] {
            let s = setup(n, k, cols, rows, 3, &mut rng);
            let x = activations(&s.server.public, rows, &mut rng);
            let got = round_trip(&s, &x).expect("honest answer accepted");
            assert_eq!(got, clear_product(&x, &s.w, rows), "n={n} k={k} cols={cols} rows={rows}");
            assert_eq!(s.session.sk_reads(), rows as u64);
        }
    }

    struct Case {
        s: Setup,
        pending: StreamPending,
        resp: StreamResponse,
        mask: StreamMaskPublic,
    }

    /// An identical honest exchange each call: a retired sketch and a consumed query are per case.
    fn case() -> Case {
        let mut rng = SplitMix64::new(31);
        let s = setup(16, 40, 37, 2, 3, &mut rng);
        let x = activations(&s.server.public, 2, &mut rng);
        let (query, pending) = s.session.encrypt(&s.server.public, &x).unwrap();
        let (resp, _record, mask) = s.server.respond(&s.w, &query, s.session.upload()).unwrap();
        Case { s, pending, resp, mask }
    }

    #[test]
    fn tamper_is_rejected_before_the_secret_is_read() {
        let half = (Q_STREAM + 1) / 2;
        let n_cols = 37;
        type Tamper = Box<dyn Fn(&mut StreamResponse)>;
        let tampers: Vec<(Tamper, StreamReject)> = vec![
            // a single wrong coefficient of b*
            (Box::new(|r| r.b_star[5] = addq(r.b_star[5], 1)), StreamReject::Direct),
            // half the modulus on two coordinates: the tamper a small-probe tolerance check cannot see, because
            // (rho_a + rho_b) (q + 1) / 2 is small whenever rho_a + rho_b is even
            (Box::new(move |r| { r.b_star[3] = addq(r.b_star[3], half); r.b_star[4] = addq(r.b_star[4], half); }), StreamReject::Direct),
            // the rows swapped
            (Box::new(move |r| { let (a, b) = r.b_star.split_at_mut(n_cols); a.swap_with_slice(b); }), StreamReject::Direct),
            // an out-of-range residue
            (Box::new(|r| r.b_star[0] = Q_STREAM), StreamReject::Shape),
        ];
        for (tamper, want) in tampers {
            let c = case();
            let mut bad = c.resp.clone();
            tamper(&mut bad);
            assert_eq!(c.s.session.verify_and_decrypt(c.pending, &c.s.server.public, &bad, &c.mask, &c.s.sketch).err(), Some(want));
            assert_eq!(c.s.session.sk_reads(), 0, "no tampered answer reached the secret");
        }
        // a wrong public mask
        let c = case();
        let mut bad_mask = c.mask.clone();
        bad_mask.a1[0][0] = addq(bad_mask.a1[0][0], 1);
        assert_eq!(c.s.session.verify_and_decrypt(c.pending, &c.s.server.public, &c.resp, &bad_mask, &c.s.sketch).err(), Some(StreamReject::MaskPublic));
        assert_eq!(c.s.session.sk_reads(), 0);
        // the honest answer decrypts
        let c = case();
        assert!(c.s.session.verify_and_decrypt(c.pending, &c.s.server.public, &c.resp, &c.mask, &c.s.sketch).is_ok());
        assert_eq!(c.s.session.sk_reads(), 2);
    }

    /// The first relation failure retires the sketch: later calls refuse, even for an honest response.
    #[test]
    fn first_failure_retires_the_sketch() {
        let c = case();
        let lp = &c.s.server.public;
        let ksk = &c.s.session.upload()[0];
        let b_in = &c.pending.centered()[..lp.k];
        let honest = &c.resp.b_star[..lp.n_cols];
        assert!(!c.s.sketch.is_retired());
        let mut bad = honest.to_vec();
        bad[2] = addq(bad[2], 1);
        // a shape mismatch is not a probe failure
        assert!(!c.s.sketch.verify_row(lp, b_in, &honest[..5], ksk));
        assert!(!c.s.sketch.is_retired());
        assert!(!c.s.sketch.verify_row(lp, b_in, &bad, ksk));
        assert!(c.s.sketch.is_retired());
        assert!(!c.s.sketch.verify_row(lp, b_in, honest, ksk), "no retries after a failure");
    }

    #[test]
    fn verdict_is_independent_of_the_secret() {
        // The check reads the query, the upload, the response and the sketch: a session with other secrets but the
        // same public inputs gets the same accept/reject.
        let mut rng = SplitMix64::new(41);
        let s = setup(16, 24, 20, 1, 2, &mut rng);
        let lp = &s.server.public;
        let x = activations(lp, 1, &mut rng);
        let (query, pending) = s.session.encrypt(lp, &x).unwrap();
        let (resp, _record, _mask) = s.server.respond(&s.w, &query, s.session.upload()).unwrap();
        let ksk = &s.session.upload()[0];
        assert!(s.sketch.verify_row(lp, pending.centered(), &resp.b_star, ksk));
        // another session's secrets, same public inputs: same verdict
        let other = StreamSession::new(&lp.params, &CRS, 1, &SeedSource::FixedForBenchmark(b"other")).unwrap();
        assert!(other.upload()[0] != *ksk);
        assert!(s.sketch.verify_row(lp, pending.centered(), &resp.b_star, ksk));
        let mut bad = resp.b_star.clone();
        bad[3] = addq(bad[3], 7);
        assert!(!s.sketch.verify_row(lp, pending.centered(), &bad, ksk));
    }

    /// The prestage reads `(seed, W, upload)` only: it is the same object whatever query follows, and the
    /// split path equals the one-call path bit for bit.
    #[test]
    fn prestage_is_input_independent_and_split_equals_whole() {
        let mut rng = SplitMix64::new(43);
        let s = setup(16, 40, 37, 2, 3, &mut rng);
        let lp = &s.server.public;
        let pre = s.server.prestage_mask(&s.w, s.session.upload()).expect("prestage before any query exists");
        assert_eq!(pre.rows(), 2);
        let x = activations(lp, 2, &mut rng);
        let (query, pending) = s.session.encrypt(lp, &x).unwrap();
        let (resp, record) = s.server.apply_prestaged_scan(&s.w, &query, &pre).expect("online stage");
        let (whole, whole_record, mask) = s.server.respond(&s.w, &query, s.session.upload()).unwrap();
        assert!(resp == whole && record.root() == whole_record.root());
        assert!(pre.public == mask);
        assert_eq!(s.session.verify_and_decrypt(pending, lp, &resp, &pre.public, &s.sketch).unwrap(), clear_product(&x, &s.w, 2));
        // a prestage for another row count is refused
        let one = s.server.prestage_mask(&s.w, &s.session.upload()[..1]).unwrap();
        assert!(s.server.apply_prestaged_scan(&s.w, &query, &one).is_none());
    }

    #[test]
    fn happy_path_wire_is_b_star_and_a_root() {
        let mut rng = SplitMix64::new(45);
        let s = setup(16, 40, 37, 2, 3, &mut rng);
        let lp = &s.server.public;
        let x = activations(lp, 2, &mut rng);
        let (query, pending) = s.session.encrypt(lp, &x).unwrap();
        let (resp, record, mask) = s.server.respond(&s.w, &query, s.session.upload()).unwrap();
        assert_eq!(StreamSession::audit_y_root(lp, &s.w, &pending), resp.y_root);
        let y_expected = scan_mod_q(pending.centered(), &s.w, 2);
        let bytes = resp.to_bytes();
        assert_eq!(bytes.len(), resp.wire_bytes());
        assert_eq!(bytes.len(), 8 + (2 * 37 * STREAM_Q_BITS as usize).div_ceil(8) + 32);
        let back = StreamResponse::from_bytes(&bytes).expect("canonical");
        assert!(back == resp);
        assert_eq!(s.session.verify_and_decrypt(pending, lp, &back, &mask, &s.sketch).unwrap(), clear_product(&x, &s.w, 2));
        // non-canonical encodings are refused
        let mut long = bytes.clone();
        long.insert(bytes.len() - 32, 0);
        assert!(StreamResponse::from_bytes(&long).is_none());
        assert!(StreamResponse::from_bytes(&bytes[..bytes.len() - 1]).is_none());
        // Y opens against the root on a challenge, and an auditor recomputes the same root from W
        for i in 0..record.leaves() {
            let op = record.open(i).unwrap();
            assert!(ScanRecord::verify_opening(&resp.y_root, record.context(), 2, 37, &op));
            let mut bad = op.clone();
            bad.values[0] = addq(bad.values[0], 1);
            assert!(!ScanRecord::verify_opening(&resp.y_root, record.context(), 2, 37, &bad));
        }
        assert!(record.open(record.leaves()).is_none());
        // the opened Y is B_in W mod q
        let op = record.open(0).unwrap();
        assert_eq!(op.values, y_expected[..op.values.len()].to_vec());
    }

    #[test]
    fn bundle_round_trips_and_verifies_without_weights() {
        let mut rng = SplitMix64::new(47);
        let s = setup(16, 40, 37, 2, 3, &mut rng);
        let lp = &s.server.public;
        let bundle = SketchBundle::new(*lp, DirectStreamSketch::build(lp, &s.w, &SeedSource::FixedForBenchmark(b"bundle")).unwrap());
        let bytes = bundle.encode();
        let back = SketchBundle::decode(&bytes).expect("decode");
        assert_eq!(back.layer.digest(), lp.digest());
        assert_eq!(back.encode(), bytes, "canonical");
        // a thin client holding only the decoded bundle decrypts an honest response and rejects a tampered one
        let x = activations(lp, 2, &mut rng);
        let (query, pending) = s.session.encrypt(lp, &x).unwrap();
        let (resp, _r, mask) = s.server.respond(&s.w, &query, s.session.upload()).unwrap();
        assert_eq!(s.session.verify_and_decrypt(pending, &back.layer, &resp, &mask, &back.sketch).unwrap(), clear_product(&x, &s.w, 2));
        // strict decode
        assert_eq!(SketchBundle::decode(&bytes[..bytes.len() - 1]).err(), Some(BundleError::Truncated));
        let mut extra = bytes.clone();
        extra.push(0);
        assert_eq!(SketchBundle::decode(&extra).err(), Some(BundleError::TrailingBytes));
        let mut magic = bytes.clone();
        magic[0] ^= 1;
        assert_eq!(SketchBundle::decode(&magic).err(), Some(BundleError::Magic));
        let mut high = bytes.clone();
        let body_len = high.len() - SKETCH_INTEGRITY_BYTES;
        high[body_len - 8..body_len].fill(0xFF);
        let tag = sketch_body_digest(BUNDLE_INTEGRITY_DOMAIN, &high[..body_len]);
        high[body_len..].copy_from_slice(&tag);
        assert_eq!(SketchBundle::decode(&high).err(), Some(BundleError::Invalid), "last residue is 2^58 - 1 >= q");
        // A one-bit probe/body mutation is rejected at load, not deferred to an oracle-consuming reply check.
        let mut flipped = bytes.clone();
        let at = body_len / 2;
        flipped[at] ^= 1;
        assert_eq!(SketchBundle::decode(&flipped).err(), Some(BundleError::Integrity));
        for at in [6, 80, 90, 188, body_len, bytes.len() - 1] {
            let mut tampered = bytes.clone();
            tampered[at] ^= 1;
            assert!(SketchBundle::decode(&tampered).is_err(), "single-bit mutation at {at} was accepted");
        }
    }

    #[test]
    fn bundle_decode_rejects_tiny_oversized_geometry_before_probe_allocation() {
        let mut rng = SplitMix64::new(0xA110_CA7E);
        let s = setup(16, 8, 5, 1, 1, &mut rng);
        let honest = s.server.public;
        assert!(DirectStreamSketch::build_tau(&honest, &s.w, &SeedSource::FixedForBenchmark(b"tau-floor"), 1).is_err());
        let mut lp = honest;
        lp.n_cols = 1 << 24;
        let mut tiny = Vec::new();
        tiny.extend_from_slice(BUNDLE_MAGIC);
        tiny.extend_from_slice(&[0, 0]);
        encode_layer_record(&lp, &mut tiny);
        tiny.extend_from_slice(&lp.digest());
        tiny.extend_from_slice(&[0x51; 32]);
        tiny.extend_from_slice(&64u32.to_le_bytes());
        assert_eq!(SketchBundle::decode(&tiny).err(), Some(BundleError::Truncated));
        let tau_at = tiny.len() - 4;
        tiny[tau_at..].copy_from_slice(&1u32.to_le_bytes());
        assert_eq!(SketchBundle::decode(&tiny).err(), Some(BundleError::Invalid));
    }

    /// R1-F4: a sketch that failed a relation stays retired through `SketchBundle::{encode, decode}`.
    #[test]
    fn bundle_round_trip_keeps_a_retired_sketch_retired() {
        let mut rng = SplitMix64::new(0xF4);
        let s = setup(16, 40, 37, 1, 3, &mut rng);
        let lp = &s.server.public;
        let bundle = SketchBundle::new(*lp, DirectStreamSketch::build(lp, &s.w, &SeedSource::FixedForBenchmark(b"retired-bundle")).unwrap());
        let live = SketchBundle::decode(&bundle.encode()).unwrap();
        assert!(!live.sketch.is_retired());

        let x = activations(lp, 1, &mut rng);
        let (query, pending) = s.session.encrypt(lp, &x).unwrap();
        let (resp, _r, _mask) = s.server.respond(&s.w, &query, s.session.upload()).unwrap();
        let ksk = &s.session.upload()[0];
        let mut bad = resp.b_star.clone();
        bad[5] = addq(bad[5], 1);
        assert!(!bundle.sketch.verify_row(lp, pending.centered(), &bad, ksk));
        assert!(bundle.sketch.is_retired());

        let bytes = bundle.encode();
        let back = SketchBundle::decode(&bytes).unwrap();
        assert!(back.sketch.is_retired(), "a reload must not forget the failed relation");
        assert!(!back.sketch.verify_row(lp, pending.centered(), &resp.b_star, ksk), "a retired sketch accepts nothing");
        assert_eq!(back.encode(), bytes, "canonical");
        let mut flags = bytes.clone();
        flags[6] = 2;
        assert_eq!(SketchBundle::decode(&flags).err(), Some(BundleError::Invalid));
        let mut pad = bytes;
        pad[7] = 1;
        assert_eq!(SketchBundle::decode(&pad).err(), Some(BundleError::Magic));
    }

    /// R1-F3: a mask regrouped into wrong ring lengths hashes to the registered digest, and a mask with a
    /// residue `>= q` can be given a matching digest by whoever supplies the layer record. Both are refused as
    /// `MaskPublic` with no secret read and no NTT length panic; an out-of-range `delta_bits` never reaches a shift.
    #[test]
    fn mask_ring_lengths_residues_and_delta_bits_are_range_checked() {
        let mut rng = SplitMix64::new(0xF3);

        // 1. Same residue stream, wrong block boundaries.
        let s = setup(16, 40, 37, 1, 3, &mut rng);
        let lp = &s.server.public;
        let x = activations(lp, 1, &mut rng);
        let (query, pending) = s.session.encrypt(lp, &x).unwrap();
        let (resp, _r, mask) = s.server.respond(&s.w, &query, s.session.upload()).unwrap();
        let regrouped = StreamMaskPublic {
            a1: mask.a1.iter().zip(&mask.a2).map(|(x, y)| x.iter().chain(y).copied().collect()).collect(),
            a2: vec![Vec::new(); mask.a2.len()],
        };
        assert_eq!(regrouped.digest(&lp.params, &lp.seed, lp.layer, &lp.w_digest), lp.mask_digest, "the digest alone cannot see the regrouping");
        assert_eq!(s.session.verify_and_decrypt(pending, lp, &resp, &regrouped, &s.sketch).err(), Some(StreamReject::MaskPublic));
        assert_eq!(s.session.sk_reads(), 0);

        // 2. A non-canonical residue under a layer record whose digest was computed over it.
        let s = setup(16, 40, 37, 1, 3, &mut rng);
        let honest = s.server.public;
        let x = activations(&honest, 1, &mut rng);
        let probe = StreamSession::new(&honest.params, &CRS, 1, &SeedSource::FixedForBenchmark(b"mask-probe")).unwrap();
        let (probe_query, _probe_pending) = probe.encrypt(&honest, &x).unwrap();
        let (_probe_resp, _probe_record, mask) = s.server.respond(&s.w, &probe_query, probe.upload()).unwrap();
        let mut wide = mask.clone();
        wide.a1[0][0] += Q_STREAM;
        let mut lp = honest;
        lp.mask_digest = wide.digest(&lp.params, &lp.seed, lp.layer, &lp.w_digest);
        let (query, pending) = s.session.encrypt(&lp, &x).unwrap();
        let (resp, _r, _m) = s.server.respond(&s.w, &query, s.session.upload()).unwrap();
        assert_eq!(s.session.verify_and_decrypt(pending, &lp, &resp, &wide, &s.sketch).err(), Some(StreamReject::MaskPublic));
        assert_eq!(s.session.sk_reads(), 0);

        // 3. `delta_bits` outside `4..=28`: refused at encryption and at verification.
        let s = setup(16, 40, 37, 1, 3, &mut rng);
        let honest = s.server.public;
        let x = activations(&honest, 1, &mut rng);
        for bits in [0u32, 3, 29, 30, 54, 55, 58, 64, 200] {
            let mut lp = honest;
            lp.delta_bits = bits;
            assert_eq!(lp.check_ranges(), Err(StreamError::Params), "delta_bits {bits}");
            assert_eq!(s.session.encrypt(&lp, &x).err(), Some(StreamError::Params), "delta_bits {bits}");
        }
        let (query, pending) = s.session.encrypt(&honest, &x).unwrap();
        let (resp, _r, mask) = s.server.respond(&s.w, &query, s.session.upload()).unwrap();
        let mut lp = honest;
        lp.delta_bits = 58;
        assert_eq!(s.session.verify_and_decrypt(pending, &lp, &resp, &mask, &s.sketch).err(), Some(StreamReject::Shape));
        assert_eq!(s.session.sk_reads(), 0);

        // The first integer that makes `Delta * |m| + noise >= q / 2` is rejected; its predecessor fits.
        let mut edge = honest;
        edge.delta_bits = STREAM_PROTH_MAX_DELTA_BITS;
        let room = (Q_STREAM / 2) as u128 - 1 - edge.noise_bound as u128;
        let max_message = (room / edge.delta() as u128) as i64;
        edge.msg_abs_max = max_message;
        assert_eq!(edge.check_ranges(), Ok(()));
        edge.msg_abs_max += 1;
        assert_eq!(edge.check_ranges(), Err(StreamError::Params));
    }

    #[test]
    fn layer_row_budget_gates_encryption_and_verification_before_secret_reads() {
        let mut rng = SplitMix64::new(0xB0D6_E7);
        let s = setup(16, 8, 5, 2, 1, &mut rng);
        let lp = s.server.public;
        assert_eq!(lp.max_rows, 1);
        let x = activations(&lp, 2, &mut rng);
        assert_eq!(s.session.encrypt(&lp, &x).err(), Some(StreamError::Shape));
        let pending = StreamPending::from_centered(&lp, 2, vec![0; 2 * lp.k]);
        let resp = StreamResponse { rows: 2, n_cols: lp.n_cols, b_star: vec![0; 2 * lp.n_cols], y_root: [0; 32] };
        let empty_mask = StreamMaskPublic { a1: Vec::new(), a2: Vec::new() };
        assert_eq!(
            s.session.verify_and_decrypt(pending, &lp, &resp, &empty_mask, &s.sketch).err(),
            Some(StreamReject::Shape)
        );
        assert_eq!(s.session.sk_reads(), 0);
    }

    #[test]
    fn epoch_rotation_changes_every_public_matrix_and_preserves_legacy_epoch_zero() {
        let p = StreamParams::insecure_test(16);
        let base = [0x41; 32];
        let genesis_a = [0xA1; 32];
        let genesis_b = [0xB2; 32];
        assert_eq!(derive_epoch_stream_crs(&base, &[0; 32], 0), base);

        let crs = |genesis: &Digest, epoch: u64| derive_epoch_stream_crs(&base, genesis, epoch);
        let a0 = crs(&genesis_a, 0);
        let a1 = crs(&genesis_a, 1);
        let a2 = crs(&genesis_a, 2);
        assert_eq!(a1, crs(&genesis_a, 1));
        for foreign in [a0, a2, crs(&genesis_b, 1), base] {
            assert_ne!(a1, foreign);
            for layer in [0, 7] {
                for block in [0, 3] {
                    assert_ne!(
                        expand_a_block(&a1, &p, layer, block),
                        expand_a_block(&foreign, &p, layer, block),
                        "public A survived a cluster/epoch change at layer={layer} block={block}"
                    );
                }
            }
            assert_ne!(expand_ksk_a(&a1, &p), expand_ksk_a(&foreign, &p));
        }
    }

    #[test]
    fn independent_secret_per_row_and_one_layer_use() {
        let mut rng = SplitMix64::new(51);
        let s = setup(16, 24, 20, 3, 2, &mut rng);
        let lp = &s.server.public;
        for i in 0..3 {
            for j in 0..i {
                assert!(!secrets_related(&s.session.secrets[i], &s.session.secrets[j]));
            }
        }
        let x = activations(lp, 3, &mut rng);
        s.session.encrypt(lp, &x).expect("first use");
        assert_eq!(s.session.encrypt(lp, &x).err(), Some(StreamError::SecretReuse), "one secret meets a layer's A once");
    }

    /// Reusing one secret across token rows as `X^t s` or `tau_g(s)` is refused, and the shift reuse really
    /// leaks: `b_1 - X b_0` cancels the mask and hands the attacker `Delta (x_1 - X x_0)` up to noise.
    #[test]
    fn galois_and_shift_secret_reuse_is_refuted() {
        let n = 16usize;
        let p = StreamParams::insecure_test(n);
        let mut rng = SplitMix64::new(61);
        let eta = STREAM_SECRET_CBD_ETA as u64;
        let s0: Vec<i8> = (0..n).map(|_| (rng.next_u64() % (2 * eta + 1)) as i8 - eta as i8).collect();
        let shifted: Vec<i8> = {
            let q: Vec<u64> = s0.iter().map(|&v| res_q(v as i128)).collect();
            let mut mono = vec![0u64; n];
            mono[1] = 1;
            ring_mul_naive(&q, &mono).iter().map(|&v| center_q(v) as i8).collect()
        };
        let conj: Vec<i8> = tau_small(5, &s0.iter().map(|&v| v as i64).collect::<Vec<_>>()).iter().map(|&v| v as i8).collect();
        for other in [shifted.clone(), conj.clone()] {
            assert!(secrets_related(&s0, &other));
            assert_eq!(StreamSession::from_secrets(&p, &CRS, [1u8; 32], vec![s0.clone(), other]).err(), Some(StreamError::SecretReuse));
        }
        // Same support and signs, one magnitude changed: not an image of `s0`, so it is admitted.
        let mut near = conj;
        let i = near.iter().position(|&v| v.abs() >= 2).expect("a coefficient of magnitude >= 2");
        near[i] -= near[i].signum();
        assert!(!secrets_related(&s0, &near));
        assert!(StreamSession::from_secrets(&p, &CRS, [1u8; 32], vec![s0.clone(), near]).is_ok());
        let mut wide = s0.clone();
        wide[0] = STREAM_SECRET_CBD_ETA as i8 + 1;
        assert_eq!(StreamSession::from_secrets(&p, &CRS, [1u8; 32], vec![wide]).err(), Some(StreamError::Shape));
        // The attack. One block, K = n, the same public `a`.
        let a = expand_a_block(&CRS, &p, 0, 0);
        let enc = |s: &[i8], x: &[i64], rng: &mut SplitMix64| -> Vec<u64> {
            let s_q: Vec<u64> = s.iter().map(|&v| res_q(v as i128)).collect();
            let mask = ring_mul_naive(&s_q, &a);
            (0..n)
                .map(|c| res_q(-(mask[c] as i128) + (rng.next_u64() % 41) as i128 - 20 + (1i128 << 32) * x[c] as i128))
                .collect()
        };
        let x0: Vec<i64> = (0..n).map(|_| (rng.next_u64() % 7) as i64 - 3).collect();
        let x1: Vec<i64> = (0..n).map(|_| (rng.next_u64() % 7) as i64 - 3).collect();
        let (b0, b1) = (enc(&s0, &x0, &mut rng), enc(&shifted, &x1, &mut rng));
        let mut mono = vec![0u64; n];
        mono[1] = 1;
        let xb0 = ring_mul_naive(&b0, &mono);
        let diff: Vec<u64> = b1.iter().zip(&xb0).map(|(&u, &v)| subq(u, v)).collect();
        let x_q = |x: &[i64]| -> Vec<u64> { x.iter().map(|&v| res_q(v as i128)).collect() };
        let shifted_x0 = ring_mul_naive(&x_q(&x0), &mono);
        for c in 0..n {
            let guess = (center_q(diff[c]) as i128 + (1 << 31)).div_euclid(1 << 32);
            let truth = center_q(subq(x_q(&x1)[c], shifted_x0[c])) as i128;
            assert_eq!(guess, truth, "attacker without any key learns x1 - X x0 at coefficient {c}");
        }
    }

    #[test]
    fn independent_secrets_do_not_cancel() {
        let n = 16usize;
        let p = StreamParams::insecure_test(n);
        let mut rng = SplitMix64::new(71);
        let eta = STREAM_SECRET_CBD_ETA as u64;
        let s0: Vec<i8> = (0..n).map(|_| (rng.next_u64() % (2 * eta + 1)) as i8 - eta as i8).collect();
        let s1: Vec<i8> = (0..n).map(|_| (rng.next_u64() % (2 * eta + 1)) as i8 - eta as i8).collect();
        assert!(!secrets_related(&s0, &s1));
        let a = expand_a_block(&CRS, &p, 0, 0);
        let mask = |s: &[i8]| ring_mul_naive(&s.iter().map(|&v| res_q(v as i128)).collect::<Vec<_>>(), &a);
        let mut mono = vec![0u64; n];
        mono[1] = 1;
        let diff: Vec<u64> = mask(&s1).iter().zip(ring_mul_naive(&mask(&s0), &mono)).map(|(&u, v)| subq(u, v)).collect();
        // the residual mask is uniform-looking: it is not small
        assert!(diff.iter().filter(|&&v| center_q(v).abs() < 1 << 20).count() < n / 2);
    }

    #[test]
    fn multi_width_layers_recover_exactly() {
        // K in {5120, 6144, 10240, 17408} scaled down by 128 keeps the block structure (K / n blocks, ragged ends).
        let mut rng = SplitMix64::new(81);
        for k in [40usize, 48, 80, 136] {
            let s = setup(16, k, 21, 1, 1, &mut rng);
            let x = activations(&s.server.public, 1, &mut rng);
            let got = round_trip(&s, &x).expect("accepted");
            assert_eq!(got, clear_product(&x, &s.w, 1), "K={k}");
        }
    }

    #[test]
    fn profile_sizes_and_defaults() {
        assert_eq!(StreamReinsPireProfile::default(), StreamReinsPireProfile::Everyday80);
        let ev = StreamReinsPireProfile::Everyday80.params();
        let st = StreamReinsPireProfile::Standard128.params();
        let l127 = StreamReinsPireProfile::Std128L127.params();
        assert_eq!((ev.n, ev.q_bits, ev.z_bits, ev.ell), (2048, 58, 8, 8));
        assert_eq!((st.n, st.q_bits, st.z_bits, st.ell), (4096, 58, 8, 8));
        assert_eq!(ev.upload_bytes_per_row(), 118_784); // 116.0 KiB
        assert_eq!(st.upload_bytes_per_row(), 237_568); // 232.0 KiB
        assert!(ev.executable() && st.executable() && !l127.executable());
        assert_eq!(ev.sketch_bytes(), 237_568); // 232.0 KiB of packing probes; the scan half adds 2 * K * 58 / 8
        assert!(ev.validate().is_ok() && st.validate().is_ok() && l127.validate().is_err());
        assert!(exact_bound_ok(4096, 8, 128), "8 * 4096 * 2^28 * 2^7 = 2^50 << P_AUX / 2");
        // the old per-row upload: 119.93 MB at D = 1536, n = 2048 over 61-bit coefficients
        let old = 1536usize * 5 * 2048 * 61 / 8;
        assert!(old / ev.upload_bytes_per_row() > 1_000);
    }

    #[test]
    fn profile_tag_requires_exact_canonical_tuple() {
        for prof in [StreamReinsPireProfile::Everyday80, StreamReinsPireProfile::Standard128] {
            let honest = prof.params();
            assert!(honest.is_production() && honest.validate().is_ok(), "{}", prof.name());
            assert_eq!(honest.tuple(), prof.canonical());

            let mut n_edit = honest;
            n_edit.n = if honest.n == 2048 { 1024 } else { 2048 };
            assert!(!n_edit.is_production() && n_edit.validate().is_err(), "{} mutated n", prof.name());

            let mut z_edit = honest;
            z_edit.z_bits = 9;
            assert!(!z_edit.is_production() && z_edit.validate().is_err(), "{} mutated z_bits", prof.name());

            let mut ell_edit = honest;
            ell_edit.ell = 9;
            assert!(!ell_edit.is_production() && ell_edit.validate().is_err(), "{} mutated ell", prof.name());

            let mut q_edit = honest;
            q_edit.q_bits = 61;
            assert!(!q_edit.is_production() && q_edit.validate().is_err(), "{} mutated q_bits", prof.name());

            // The untagged twin of the same dimensions keeps research semantics: valid, never production.
            let untagged = StreamParams { profile: None, ..honest };
            assert!(untagged.validate().is_ok() && !untagged.is_production(), "{} untagged", prof.name());
        }

        // Cross-profile: an Everyday80 tag over Standard128 dimensions (n = 4096 => eta 256 != 512), and the
        // reverse (n = 2048 => eta 512 != 256), are neither production nor valid.
        let ev_tag_std_dims =
            StreamParams { profile: Some(StreamReinsPireProfile::Everyday80), ..StreamReinsPireProfile::Standard128.params() };
        assert_ne!(ev_tag_std_dims.tuple().cbd_eta, StreamReinsPireProfile::Everyday80.canonical().cbd_eta);
        assert!(!ev_tag_std_dims.is_production() && ev_tag_std_dims.validate().is_err());
        let std_tag_ev_dims =
            StreamParams { profile: Some(StreamReinsPireProfile::Standard128), ..StreamReinsPireProfile::Everyday80.params() };
        assert!(!std_tag_ev_dims.is_production() && std_tag_ev_dims.validate().is_err());

        // eta is a function of n, not a field: a tuple differing from canonical only in eta never matches.
        let ev = StreamReinsPireProfile::Everyday80.params();
        assert_ne!(StreamProfileTuple { cbd_eta: STREAM_CBD_ETA_STD128, ..ev.tuple() }, StreamReinsPireProfile::Everyday80.canonical());
        assert_ne!(StreamProfileTuple { secret_cbd_eta: 2, ..ev.tuple() }, StreamReinsPireProfile::Everyday80.canonical());

        // Std128L127 is a sizing row: tagged with its own canonical tuple, it is still not production.
        let l127 = StreamReinsPireProfile::Std128L127.params();
        assert_eq!(l127.tuple(), StreamReinsPireProfile::Std128L127.canonical());
        assert!(!l127.is_production() && l127.validate().is_err());
    }

    #[test]
    fn production_layer_derives_a_window() {
        // A K = 256 column of ternary-like weights at lq = 12 (wmax 12): the window must hold the doc range
        // and Delta = 2^delta_bits must stay Proth-aligned (delta_bits <= 28 => Q_STREAM % Delta == 1).
        let mut rng = SplitMix64::new(91);
        for profile in [StreamReinsPireProfile::Everyday80, StreamReinsPireProfile::Standard128] {
            let p = profile.params();
            let (k, n_cols) = (256usize, 8usize);
            let w: Vec<i8> = (0..k * n_cols).map(|_| (rng.next_u64() % 3) as i8 - 1).map(|v| v * 12).collect();
            let iw = IntWeight::from_integers(k, n_cols, w).unwrap();
            let lp = StreamLayerParams::derive(&p, &CRS, 0, &iw, 8, [0; 32]).expect("derive");
            assert!(lp.delta_bits >= 20 && lp.delta_bits <= STREAM_PROTH_MAX_DELTA_BITS, "{} delta_bits {}", profile.name(), lp.delta_bits);
            assert!(lp.delta_is_proth_aligned(), "{} Delta must divide Q_STREAM - 1", profile.name());
            assert!(lp.msg_abs_max > 1 << 24, "{} window {}", profile.name(), lp.msg_abs_max);
            // Even at max production layer size (K=17408, N=248320, max_rows=256, wmax=127),
            // both Everyday80 (CBD(512)) and Standard128 (CBD(256)) stay Proth-aligned (`<= 2^28`)
            // with per-layer noise failure probability strictly `< STREAM_FAIL_LOG2_MAX` (`-64.0`).
            let max_entries = 256usize * 248_320;
            let (db_max, msg_max, noise_max) =
                p.window(127, 17_408 * 127 * 127, max_entries).expect("max production window");
            assert!(
                db_max <= STREAM_PROTH_MAX_DELTA_BITS && Q_STREAM % (1u64 << db_max) == 1,
                "{} max-layer delta_bits={db_max} exceeds Proth ceiling",
                profile.name()
            );
            assert!(
                (noise_max as u128) < (1u128 << (db_max - 1)) && msg_max > (1 << 24),
                "{} max-layer noise_max={noise_max} msg_max={msg_max}",
                profile.name()
            );
        }
        assert_eq!(StreamReinsPireProfile::Everyday80.params().cbd_eta(), 512);
        assert_eq!(StreamReinsPireProfile::Standard128.params().cbd_eta(), 256);
        assert!(StreamReinsPireProfile::Standard128.security().quantum_bits >= 128.0);
    }

    /// `Everyday80` keeps `STREAM_EV80_QUANTUM_FLOOR_BITS` of quantum Core-SVP after the ring-isometry shave, from
    /// its actual `(n, q, secret, error)`, under both quantum sieving exponents; the Lean-certified table (which
    /// also bounds the hybrids) agrees. The uniform-ternary secret it replaced misses the floor.
    #[test]
    fn everyday80_core_svp_floor_survives_isometry_shave() {
        let ev = StreamReinsPireProfile::Everyday80.params();
        let need = STREAM_EV80_QUANTUM_FLOOR_BITS + STREAM_ISOMETRY_SHAVE_BITS;
        for coeff in [CORE_SVP_QUANTUM, CORE_SVP_QUANTUM_CONSERVATIVE] {
            let est = ev.core_svp(coeff);
            assert!(est.primal_bits >= need && est.dual_bits >= need, "Everyday80 at {coeff} beta: {est:?}");
        }
        let lean = StreamReinsPireProfile::Everyday80.security();
        assert!(lean.quantum_bits >= need, "Lean hybrid floor {}", lean.quantum_bits);
        // The table is the hybrid-inclusive floor: never above what primal and dual alone give.
        assert!(lean.quantum_bits <= ev.core_svp(CORE_SVP_QUANTUM_CONSERVATIVE).bits() + 0.5);
        let ternary = core_svp_estimate(ev.n, Q_STREAM, 2.0 / 3.0, STREAM_CBD_ETA as f64 / 2.0, CORE_SVP_QUANTUM_CONSERVATIVE);
        assert!(ternary.bits() < need, "uniform ternary secret: {ternary:?}");
        // The estimator reproduces the independently computed primal block sizes (GSA, ADPS16).
        assert_eq!(core_svp_estimate(2048, Q_STREAM, 2.0 / 3.0, 256.0, CORE_SVP_QUANTUM).primal_beta, 322);
        assert_eq!(ev.core_svp(CORE_SVP_QUANTUM).primal_beta, 333);
        let std = StreamReinsPireProfile::Standard128.params().core_svp(CORE_SVP_QUANTUM_CONSERVATIVE);
        assert!(std.bits() >= 128.0 + STREAM_ISOMETRY_SHAVE_BITS, "Standard128: {std:?}");
    }

    #[test]
    fn ksk_and_query_wire_round_trip() {
        let mut rng = SplitMix64::new(101);
        let s = setup(16, 40, 37, 2, 7, &mut rng);
        let lp = &s.server.public;
        for u in s.session.upload() {
            let bytes = u.to_bytes(&lp.params);
            assert_eq!(bytes.len(), lp.params.upload_bytes_per_row());
            let back = KskUpload::from_bytes(&bytes, &lp.params).expect("ksk decode");
            assert!(back == *u);
            assert!(KskUpload::from_bytes(&bytes[..bytes.len() - 1], &lp.params).is_none());
            let mut extra = bytes.clone();
            extra.push(0);
            assert!(KskUpload::from_bytes(&extra, &lp.params).is_none());
        }
        let x = activations(lp, 2, &mut rng);
        let (query, _pending) = s.session.encrypt(lp, &x).unwrap();
        let qbytes = query.to_bytes();
        let qback = StreamQuery::from_bytes(&qbytes).expect("query decode");
        assert_eq!(qback.layer, query.layer);
        assert_eq!(qback.rows, query.rows);
        assert_eq!(qback.k, query.k);
        assert_eq!(qback.b, query.b);
        assert!(StreamQuery::from_bytes(&qbytes[..15]).is_none());
        assert!(StreamQuery::from_bytes(&qbytes[..qbytes.len() - 1]).is_none());
    }

    #[test]
    fn worker_receipt_and_y_col_merkle_verify_and_reject_tamper() {
        let seed = [0x42u8; ed448::SECRET_KEY_LEN];
        let rows = 3usize;
        let total_cols = 5usize;
        let y: Vec<u64> = (0..rows * total_cols).map(|i| (i as u64 * 1234567 + 99) % Q_STREAM).collect();
        let y_root = y_col_merkle_root(rows, total_cols, &y);
        for c in 0..total_cols as u32 {
            let op = open_y_col(7, rows, total_cols, &y, c).expect("open");
            assert!(verify_y_col_opening(&y_root, &op));
            let mut bad = op.clone();
            bad.values[0] = addq(bad.values[0], 1);
            assert!(!verify_y_col_opening(&y_root, &bad));
            let mut bad_col = op.clone();
            bad_col.col = (c + 1) % total_cols as u32;
            assert!(!verify_y_col_opening(&y_root, &bad_col));
        }
        assert!(open_y_col(7, rows, total_cols, &y, total_cols as u32).is_none());

        let mut rc = WorkerReceipt {
            manifest_root: [0x11; 32],
            layer_idx: 42,
            query_sha256: [0x22; 32],
            b_star_sha256: [0x33; 32],
            y_col_merkle_root: y_root,
            seq: 7,
            worker_pubkey: [0; ed448::PUBLIC_KEY_LEN],
            signature: [0; ed448::SIGNATURE_LEN],
        };
        rc.sign_with_seed(&seed);
        assert!(rc.verify_strict());
        let wire = rc.to_bytes();
        assert_eq!(wire.len(), WORKER_RECEIPT_WIRE_BYTES);
        let back = WorkerReceipt::from_bytes(&wire).expect("decode receipt");
        assert_eq!(back, rc);
        assert!(back.verify_strict());

        // Flip any byte in the wire encoding -> strict verification must reject.
        assert_eq!(WORKER_RECEIPT_WIRE_BYTES, 315);
        for pos in [0usize, 32, 40, 72, 104, 136, 144, 200, 201, 258, 314] {
            let mut bad_wire = wire;
            bad_wire[pos] ^= 1;
            let bad_rc = WorkerReceipt::from_bytes(&bad_wire).expect("still 315 B");
            assert!(!bad_rc.verify_strict(), "tamper at byte {pos} must fail verify_strict");
        }
    }

    /// Proves that 58-bit Delta-aligned `Q_STREAM` (`Q_STREAM % Delta == 1` for all `Delta = 2^d`, `d <= 28`)
    /// eliminates wrap-around flips in 3-holder split-key `Okada-Takagi` local rounding across hundreds of
    /// mod-`Q_STREAM` wrapped ciphertexts.
    #[test]
    fn proth_aligned_split_key_okada_takagi_zero_wrap_flips() {
        let mut rng = SplitMix64::new(0x0CAD_A580);
        let n = 32usize;
        let k = 64usize;
        let n_cols = 64usize;
        let s = setup(n, k, n_cols, 1, 12, &mut rng);
        let lp = &s.server.public;
        assert!(lp.delta_is_proth_aligned(), "derived Delta=2^{} must be Proth-aligned", lp.delta_bits);

        let x = activations(lp, 1, &mut rng);
        let truth = clear_product(&x, &s.w, 1);
        let (query, pending) = s.session.encrypt(lp, &x).expect("encrypt");
        let (resp, _rec, mask) = s.server.respond(&s.w, &query, s.session.upload()).expect("respond");
        let single_dec = s.session.verify_and_decrypt(pending, lp, &resp, &mask, &s.sketch).expect("single decrypt");
        assert_eq!(single_dec, truth);

        // Split the secret `s` into 3 additive shares mod Q_STREAM: s_0 + s_1 + s_2 == s (mod Q_STREAM).
        let s_q: Vec<u64> = s.session.secrets[0].iter().map(|&v| res_q(v as i128)).collect();
        let s0: Vec<u64> = (0..n).map(|_| rng.next_u64() % Q_STREAM).collect();
        let s1: Vec<u64> = (0..n).map(|_| rng.next_u64() % Q_STREAM).collect();
        let s2: Vec<u64> = (0..n).map(|i| subq(s_q[i], addq(s0[i], s1[i]))).collect();
        let shares = [s0, s1, s2];

        let ntt = NttQ::for_degree(n);
        let ring_mul_q = |a: &[u64], b: &[u64]| -> Vec<u64> {
            let (mut fa, mut fb) = (a.to_vec(), b.to_vec());
            ntt.fwd(&mut fa);
            ntt.fwd(&mut fb);
            for (x, &y) in fa.iter_mut().zip(&fb) {
                *x = mulq(*x, y);
            }
            ntt.inv(&mut fa);
            fa
        };

        // Precompute each holder's local unmask `d_h = A_1 * s_h + A_2 * tau_{-1}(s_h) mod Q_STREAM` for all blocks.
        let blocks = lp.blocks();
        let mut holder_unmask = [vec![0u64; n_cols], vec![0u64; n_cols], vec![0u64; n_cols]];
        for h in 0..3 {
            let s_conj = tau(2 * n - 1, &shares[h]);
            for jb in 0..blocks {
                let p1 = ring_mul_q(&mask.a1[jb], &shares[h]);
                let p2 = ring_mul_q(&mask.a2[jb], &s_conj);
                for c in 0..n {
                    let col = jb * n + c;
                    if col < n_cols {
                        holder_unmask[h][col] = addq(p1[c], p2[c]);
                    }
                }
            }
        }

        // Test multiple ceremony masks forcing > 50% mod-Q wrap-arounds across the 3-holder sum!
        let delta = lp.delta();
        assert_eq!(Q_STREAM % delta, 1);
        let m_tot = (Q_STREAM - 1) / delta; // exact because r_Q == 1
        let gamma: u64 = 32; // >= 4 * t for t = 3 holders
        assert_eq!(delta % gamma, 0);
        let div = delta / gamma;
        let mod_ring = m_tot as u128 * gamma as u128;

        let mut total_checks = 0usize;
        let mut wrapped_checks = 0usize;
        for trial in 0..16 {
            let _ = trial;
            for col in 0..n_cols {
                // Uniform additive mask r = r0 + r1 + r2 mod m_tot to exercise wrapped phase sums across [0, Q).
                let r0 = rng.next_u64() % m_tot;
                let r1 = rng.next_u64() % m_tot;
                let r2 = rng.next_u64() % m_tot;
                let r_sum = ((r0 as u128 + r1 as u128 + r2 as u128) % m_tot as u128) as u64;
                let rs = [r0, r1, r2];

                let mut raw_u_sum: u128 = 0;
                let mut u_hat_sum: u128 = 0;
                for h in 0..3 {
                    let base = if h == 0 { addq(resp.b_star[col], holder_unmask[h][col]) } else { holder_unmask[h][col] };
                    let mask_term = mulq(delta, rs[h]);
                    let u_h = addq(base, mask_term);
                    raw_u_sum += u_h as u128;
                    // Holder-local Okada-Takagi rounding: floor((u_h + D/2) / D) mod (M_tot * gamma).
                    let u_hat_h = ((u_h as u128 + (div / 2) as u128) / div as u128) % mod_ring;
                    u_hat_sum = (u_hat_sum + u_hat_h) % mod_ring;
                }
                if raw_u_sum >= Q_STREAM as u128 {
                    wrapped_checks += 1;
                }
                total_checks += 1;

                // King rounds `u_hat_sum / gamma` mod `M_tot`, then unmasks `r_sum`.
                let y_hat = ((u_hat_sum + (gamma / 2) as u128) / gamma as u128) % m_tot as u128;
                let m_mod = ((y_hat + m_tot as u128 - r_sum as u128) % m_tot as u128) as u64;
                let m_signed = if m_mod > m_tot / 2 { m_mod as i64 - m_tot as i64 } else { m_mod as i64 };
                assert_eq!(m_signed, truth[col], "split-key Okada-Takagi mismatch at col={col}");
            }
        }
        assert!(wrapped_checks > total_checks / 2, "expected >50% mod-Q wraps, got {wrapped_checks}/{total_checks}");
    }

    /// Verifies `extract_h_prime_block_ntt` and `extract_h_prime_row_ntt` match `StreamServerLayer::respond`
    /// (`b* - Y == <h_{j*}, ksk_b> mod Q_STREAM`) bit-for-bit at `n = 32, 256, 2048`.
    #[test]
    fn ntt_h_prime_extractor_matches_respond_at_n32_n256_n2048() {
        let mut rng = SplitMix64::new(0x4E54_5448);

        // 1. n = 32 (ragged 2 blocks, multi-row): verify EVERY live column via block AND row extractor + adjoint!
        {
            let p = StreamParams::insecure_test(32);
            let (k, n_cols, rows) = (70usize, 50usize, 2usize);
            let w = small_weight(k, n_cols, 7, &mut rng);
            let (server, _mask) = StreamServerLayer::setup(&p, &CRS, 13, &w, rows).unwrap();
            let lp = &server.public;
            let entropy = SeedSource::FixedForBenchmark(b"ntt-h-n32");
            let sess = StreamSession::new(&p, &CRS, rows, &entropy).unwrap();
            let x = activations(lp, rows, &mut rng);
            let (query, _pending) = sess.encrypt(lp, &x).unwrap();
            let (resp, rec, _mask2) = server.respond(&w, &query, sess.upload()).unwrap();
            let y = rec.y();
            let ksk_flats: Vec<Vec<u64>> = sess.upload().iter().map(|u| u.b.iter().flatten().copied().collect()).collect();

            let blk0 = extract_h_prime_block_ntt(&p, &CRS, 13, &w, 0).unwrap();
            let blk1 = extract_h_prime_block_ntt(&p, &CRS, 13, &w, 1).unwrap();
            assert_eq!(blk0.len(), 32);
            assert_eq!(blk1.len(), 32);
            for col in 0..n_cols {
                let from_blk = if col < 32 { &blk0[col] } else { &blk1[col - 32] };
                let from_row = extract_h_prime_row_ntt(&p, &CRS, 13, &w, col).unwrap();
                assert_eq!(&from_row, from_blk, "n=32 col={col} row vs block mismatch");
                for t in 0..rows {
                    let want = subq(resp.b_star[t * n_cols + col], y[t * n_cols + col]);
                    let got = dot_q(&from_row, &ksk_flats[t]);
                    assert_eq!(got, want, "n=32 row={t} col={col} b*-Y != <h, ksk>");
                }
            }
            // Cross-check against public_packing_adjoint: sum_j rho[j] * h_j == H'^T * rho.
            let rho: Vec<u64> = (0..n_cols).map(|_| rng.next_u64() % Q_STREAM).collect();
            let adj = public_packing_adjoint(lp, &w, &[rho.clone()]).unwrap();
            let adj_flat: Vec<u64> = adj[0].iter().flatten().copied().collect();
            let mut lin = vec![0u64; p.ell * p.n];
            for col in 0..n_cols {
                let row = if col < 32 { &blk0[col] } else { &blk1[col - 32] };
                for (dst, &hv) in lin.iter_mut().zip(row) {
                    *dst = addq(*dst, mulq(rho[col], hv));
                }
            }
            assert_eq!(lin, adj_flat, "n=32 H'_W^T * rho mismatch vs public_packing_adjoint");
        }

        // 2. n = 256 (ragged 2 blocks): verify block 0 + disputed rows across both blocks!
        {
            let p = StreamParams::insecure_test(256);
            let (k, n_cols, rows) = (300usize, 270usize, 1usize);
            let w = small_weight(k, n_cols, 7, &mut rng);
            let (server, _mask) = StreamServerLayer::setup(&p, &CRS, 17, &w, rows).unwrap();
            let lp = &server.public;
            let entropy = SeedSource::FixedForBenchmark(b"ntt-h-n256");
            let sess = StreamSession::new(&p, &CRS, rows, &entropy).unwrap();
            let x = activations(lp, rows, &mut rng);
            let (query, _pending) = sess.encrypt(lp, &x).unwrap();
            let (resp, rec, _mask2) = server.respond(&w, &query, sess.upload()).unwrap();
            let y = rec.y();
            let ksk_flat: Vec<u64> = sess.upload()[0].b.iter().flatten().copied().collect();

            let blk0 = extract_h_prime_block_ntt(&p, &CRS, 17, &w, 0).unwrap();
            for col in 0..256 {
                let want = subq(resp.b_star[col], y[col]);
                assert_eq!(dot_q(&blk0[col], &ksk_flat), want, "n=256 block0 col={col}");
            }
            for col in [0usize, 1, 127, 255, 256, 269] {
                let row = extract_h_prime_row_ntt(&p, &CRS, 17, &w, col).unwrap();
                if col < 256 {
                    assert_eq!(row, blk0[col], "n=256 row vs block0 at col={col}");
                }
                let want = subq(resp.b_star[col], y[col]);
                assert_eq!(dot_q(&row, &ksk_flat), want, "n=256 row col={col}");
            }
        }

        // 3. n = 2048 (production Everyday80: n=2048, ell=8, z_bits=8): full block + single-row checks!
        {
            let p = StreamReinsPireProfile::Everyday80.params();
            let (k, n_cols, rows) = (2048usize, 2048usize, 1usize);
            let w = small_weight(k, n_cols, 12, &mut rng);
            let (server, _mask) = StreamServerLayer::setup(&p, &CRS, 23, &w, rows).unwrap();
            let lp = &server.public;
            assert!(lp.delta_is_proth_aligned());
            let entropy = SeedSource::FixedForBenchmark(b"ntt-h-n2048");
            let sess = StreamSession::new(&p, &CRS, rows, &entropy).unwrap();
            let x = activations(lp, rows, &mut rng);
            let (query, _pending) = sess.encrypt(lp, &x).unwrap();
            let (resp, rec, _mask2) = server.respond(&w, &query, sess.upload()).unwrap();
            let y = rec.y();
            let ksk_flat: Vec<u64> = sess.upload()[0].b.iter().flatten().copied().collect();

            let blk0 = extract_h_prime_block_ntt(&p, &CRS, 23, &w, 0).unwrap();
            assert_eq!(blk0.len(), 2048);
            for col in 0..n_cols {
                let want = subq(resp.b_star[col], y[col]);
                assert_eq!(dot_q(&blk0[col], &ksk_flat), want, "Everyday80 n=2048 col={col}");
            }
            for col in [0usize, 777, 2047] {
                let row = extract_h_prime_row_ntt(&p, &CRS, 23, &w, col).unwrap();
                assert_eq!(row, blk0[col], "Everyday80 n=2048 row vs block at col={col}");
            }
        }
    }

    #[test]
    fn h_prime_merkle_roots_and_openings_verify_and_reject_tamper() {
        let mut rng = SplitMix64::new(0x484D_4552);
        // Check 116-byte chunk packing matches `pack_bits(..., 58)` byte-for-byte.
        let chunk: Vec<u64> = (0..H_COL_CHUNK_ELEMS).map(|_| rng.next_u64() % Q_STREAM).collect();
        let packed = pack_h_col_chunk(&chunk).expect("canonical chunk packs");
        assert_eq!(packed.len(), 116);
        assert_eq!(packed.as_slice(), pack_bits(&chunk, STREAM_Q_BITS).as_slice());

        // Non-canonical residues & oversized chunks must return Err/None without panicking.
        assert_eq!(pack_h_col_chunk(&[Q_STREAM]).err(), Some(StreamError::MessageRange));
        assert_eq!(pack_h_col_chunk(&[0u64; H_COL_CHUNK_ELEMS + 1]).err(), Some(StreamError::Shape));
        assert_eq!(h_col_root(&[0u64, Q_STREAM]).err(), Some(StreamError::MessageRange));
        assert!(h_col_open_chunk(&[0u64, Q_STREAM], 0).is_none());

        // Level-1 h_col_root + chunk openings (ell=8, n=32 => 256 residues => 16 chunks, depth 4).
        let n_cols = 37usize;
        let row_len = 8 * 32;
        let total_chunks = (row_len / H_COL_CHUNK_ELEMS) as u32;
        let mut col_roots = Vec::with_capacity(n_cols);
        for c in 0..n_cols {
            let h_row: Vec<u64> = (0..row_len).map(|_| rng.next_u64() % Q_STREAM).collect();
            let croot = h_col_root(&h_row).expect("canonical h_row");
            if c < 3 || c == n_cols - 1 {
                for ci in [0u32, 7, total_chunks - 1] {
                    let (p116, sibs) = h_col_open_chunk(&h_row, ci).expect("open chunk");
                    assert!(h_col_verify_chunk(&croot, total_chunks, ci, &p116, &sibs));
                    let mut bad_p = p116;
                    bad_p[0] ^= 1;
                    assert!(!h_col_verify_chunk(&croot, total_chunks, ci, &bad_p, &sibs));
                    assert!(!h_col_verify_chunk(&croot, total_chunks, (ci + 1) % total_chunks, &p116, &sibs));
                }
                assert!(h_col_open_chunk(&h_row, total_chunks).is_none());
            }
            col_roots.push(croot);
        }

        // Level-2 h_matrix_root + column openings (ragged n_cols=37 => next pow2 = 64, depth 6).
        let mroot = h_matrix_root(&col_roots);
        for col in [0u32, 1, 18, 36] {
            let (cr, sibs) = h_matrix_open_col(&col_roots, col).expect("open col");
            assert_eq!(cr, col_roots[col as usize]);
            assert_eq!(sibs.len(), 6);
            assert!(h_matrix_verify_col(&mroot, n_cols as u32, col, &cr, &sibs));
            let mut bad_cr = cr;
            bad_cr[31] ^= 1;
            assert!(!h_matrix_verify_col(&mroot, n_cols as u32, col, &bad_cr, &sibs));
            assert!(!h_matrix_verify_col(&mroot, n_cols as u32, (col + 1) % n_cols as u32, &cr, &sibs));
        }
        assert!(h_matrix_open_col(&col_roots, n_cols as u32).is_none());

        // Blockwise parallel `h_matrix_root_ntt` matches manual per-block extraction on multi-block ragged N.
        let p = StreamParams::insecure_test(32);
        let mut wrng = SplitMix64::new(0xABCD_1234);
        let w = small_weight(64, 75, 5, &mut wrng); // 3 column blocks (32 + 32 + 11)
        let (fast_root, fast_cols) = h_matrix_root_ntt(&p, &CRS, 9, &w).expect("h_matrix_root_ntt");
        assert_eq!(fast_cols.len(), 75);
        let mut ref_cols = Vec::with_capacity(75);
        for jb in 0..p.blocks(w.n) {
            let blk = extract_h_prime_block_ntt(&p, &CRS, 9, &w, jb).expect("block");
            let live = (w.n - jb * p.n).min(p.n);
            for row in blk.into_iter().take(live) {
                ref_cols.push(h_col_root(&row).expect("col root"));
            }
        }
        assert_eq!(fast_cols, ref_cols);
        assert_eq!(fast_root, h_matrix_root(&ref_cols));
    }

    fn pin_digest(words: &[u64]) -> String {
        let mut h = Ts::new(ds::FREIVALDS);
        h.absorb(b"stream-engine-pin");
        for &v in words {
            h.absorb_u64(v);
        }
        h.digest().iter().take(12).map(|b| format!("{b:02x}")).collect()
    }

    /// Digests of every server/publisher output of the block engine for fixed inputs: the setup masks, the
    /// prestaged `M_sess`, the sketch (`u`, `c`), the `H'` block and row extractors and the packing adjoint.
    fn engine_pins(n: usize, k: usize, n_cols: usize, rows: usize, seed: u64) -> Vec<(&'static str, String)> {
        let p = if n == 2048 { StreamReinsPireProfile::Everyday80.params() } else { StreamParams::insecure_test(n) };
        let mut rng = SplitMix64::new(seed);
        let w = small_weight(k, n_cols, 5, &mut rng);
        let (server, mask) = StreamServerLayer::setup(&p, &CRS, 29, &w, rows).unwrap();
        let entropy = SeedSource::FixedForBenchmark(b"engine-pin");
        let sess = StreamSession::new(&p, &CRS, rows, &entropy).unwrap();
        let pre = server.prestage_mask(&w, sess.upload()).unwrap();
        let sketch = DirectStreamSketch::build(&server.public, &w, &entropy).unwrap();
        let blk = extract_h_prime_block_ntt(&p, &CRS, 29, &w, p.blocks(n_cols) - 1).unwrap();
        let row = extract_h_prime_row_ntt(&p, &CRS, 29, &w, n_cols - 1).unwrap();
        let rho: Vec<u64> = (0..n_cols).map(|_| rng.next_u64() % Q_STREAM).collect();
        let adj = public_packing_adjoint(&server.public, &w, &[rho]).unwrap();
        let flat = |v: &[Vec<u64>]| v.iter().flatten().copied().collect::<Vec<u64>>();
        let g_sk = sketch.probes_inner.read().unwrap();
        vec![
            ("mask", pin_digest(&[flat(&mask.a1), flat(&mask.a2)].concat())),
            ("prestage", pin_digest(&pre.m)),
            ("sketch_u", pin_digest(&flat(&g_sk.u))),
            ("sketch_c", pin_digest(&g_sk.c.iter().map(|c| flat(c)).collect::<Vec<_>>().concat())),
            ("h_block", pin_digest(&flat(&blk))),
            ("h_row", pin_digest(&row)),
            ("adjoint", pin_digest(&flat(&adj[0]))),
        ]
    }

    /// `k_chunks` is the exact boundary of the derived window: the chosen chunk fits a worst-case weight
    /// (`|w| = weight_abs_max` everywhere) and one chunk fewer does not.
    #[test]
    fn k_chunks_is_the_exact_single_residue_window() {
        let p = StreamReinsPireProfile::Everyday80.params();
        let fits = |kc: usize, wmax: i8, act: u32| {
            let w = IntWeight::from_integers(kc, 64, vec![wmax; kc * 64]).unwrap();
            StreamLayerParams::derive(&p, &CRS, 0, &w, 1, [0u8; 32]).is_ok_and(|lp| lp.x_abs_max() >= act as i64)
        };
        for (k, wmax, act) in [(140_000usize, 127i8, 127u32), (300, 90, 60), (2048, 1, 127), (70_000, 127, 127)] {
            let c = p.k_chunks(k, 64, act, wmax as u32, 1).expect("a chunking fits");
            assert!(fits(k.div_ceil(c), wmax, act), "k={k} chunks={c}");
            if c > 1 {
                assert!(!fits(k.div_ceil(c - 1), wmax, act), "k={k}: {} chunks would fit", c - 1);
            }
        }
        assert!(p.k_chunks(140_000, 64, 127, 127, 1).unwrap() >= 2);
        // the query encodes `i8` activations: `|x| <= 511` is not representable at any chunking
        assert_eq!(p.k_chunks(16_384, 2048, 511, 127, 1), None);
        // 2B-class shapes are one chunk even at full `i8` range, 7-bit weights and 4096 rows per call
        assert_eq!(p.k_chunks(5632, 2048, 127, 127, 4096), Some(1));
        assert_eq!(p.k_chunks(16_384, 2048, 127, 127, 4096), Some(1));
    }

    /// Batched registration equals one `setup` per layer.
    #[test]
    fn batched_setup_equals_per_layer_setup() {
        let p = StreamParams::insecure_test(32);
        let mut rng = SplitMix64::new(0x5E7);
        let ws: Vec<IntWeight> = [(70usize, 90usize), (32, 20)].iter().map(|&(k, n)| small_weight(k, n, 4, &mut rng)).collect();
        let batch = StreamServerLayer::setup_layers(&p, &CRS, &[(7, &ws[0]), (8, &ws[1])], 3).unwrap();
        for ((server, mask), (layer, w)) in batch.iter().zip([(7u64, &ws[0]), (8, &ws[1])]) {
            let (one, one_mask) = StreamServerLayer::setup(&p, &CRS, layer, w, 3).unwrap();
            assert!(server.public == one.public && *mask == one_mask);
        }
    }

    /// One batched prestage over layers of different widths and depths equals one call per layer.
    #[test]
    fn batched_prestage_equals_per_layer_prestage() {
        let p = StreamParams::insecure_test(32);
        let mut rng = SplitMix64::new(0xBA7C);
        let ws: Vec<IntWeight> = [(70usize, 90usize), (32, 20), (40, 64)].iter().map(|&(k, n)| small_weight(k, n, 4, &mut rng)).collect();
        let servers: Vec<StreamServerLayer> = ws.iter().enumerate().map(|(i, w)| StreamServerLayer::setup(&p, &CRS, 40 + i as u64, w, 2).unwrap().0).collect();
        let sess = StreamSession::new(&p, &CRS, 2, &SeedSource::FixedForBenchmark(b"batched")).unwrap();
        let items: Vec<(&StreamServerLayer, &IntWeight)> = servers.iter().zip(&ws).collect();
        let batched = StreamServerLayer::prestage_masks(&items, sess.upload()).unwrap();
        for ((s, w), b) in items.iter().zip(&batched) {
            let one = s.prestage_mask(w, sess.upload()).unwrap();
            assert!(one.m == b.m && one.public == b.public && one.rows == b.rows && one.blocks == b.blocks);
        }
        // layers of different parameters are refused
        let q = StreamParams::insecure_test(16);
        let other = StreamServerLayer::setup(&q, &CRS, 50, &ws[1], 2).unwrap().0;
        assert_eq!(StreamServerLayer::prestage_masks(&[items[0], (&other, &ws[1])], sess.upload()).err(), Some(StreamError::Shape));
    }

    /// The NTT-domain engine reproduces, bit for bit, every output of the aux-limb block engine it replaced
    /// (digests recorded from that engine): ragged, multi-block, multi-row and the production `n = 2048` ring.
    #[test]
    fn engine_outputs_match_recorded_aux_engine() {
        let cases: [((usize, usize, usize, usize, u64), [(&str, &str); 7]); 4] = [
            ((16, 40, 37, 2, 1), [("mask", "f8e6915586d866ad85676b47"), ("prestage", "e47ab5e07312bc4c48538931"), ("sketch_u", "b5df5b45be23109d4e4101e4"), ("sketch_c", "f31fed818c176a5fd885dd64"), ("h_block", "7065a049c9497abd9ffb4f0b"), ("h_row", "19736b89185274d73949f3a7"), ("adjoint", "c3239382917199bca2c7c4b5")]),
            ((32, 70, 90, 3, 2), [("mask", "8723077475eb8eb35ebc9663"), ("prestage", "561e3b482962d6c8cbc7195d"), ("sketch_u", "ad4e3360cf45f11dd3193202"), ("sketch_c", "5b295e0e30816cfdd97f55cf"), ("h_block", "806793c96fce357b26af201b"), ("h_row", "4480c6b23fc49d7739d4caee"), ("adjoint", "8335bdc9be1c6a7126d9a158")]),
            ((256, 300, 270, 2, 3), [("mask", "6c123e54ecb5606f8836eae9"), ("prestage", "49cbb2472e3e79903e2e2962"), ("sketch_u", "01937a953ba6ce065a967989"), ("sketch_c", "e205dd0c00b909a4a5309211"), ("h_block", "f99b1a06193d7f5189d90986"), ("h_row", "cf07ca59ef38b1e800b926ea"), ("adjoint", "e50efff9f3076c8f7aa24945")]),
            ((2048, 2048, 2048, 1, 4), [("mask", "bcd9b01dae65ee0e79290a9a"), ("prestage", "d790020dd19ddf90ed2cb38f"), ("sketch_u", "363e30652e01273d7eee8876"), ("sketch_c", "193680e3ac6056982bafcab1"), ("h_block", "59117cf33b235609099c5522"), ("h_row", "1c27cc705756cc37f9c3c076"), ("adjoint", "f16b44fe0a4d0a161a38f46f")]),
        ];
        for ((n, k, cols, rows, seed), want) in cases {
            let got = engine_pins(n, k, cols, rows, seed);
            for ((name, d), (wname, wd)) in got.iter().zip(want) {
                assert_eq!((*name, d.as_str()), (wname, wd), "n={n} k={k} cols={cols} rows={rows}");
            }
        }
    }

    /// The merged-twiddle transform against its definition: `fwd`, `inv` and `fwd_transpose`.
    #[test]
    fn ntt_q_matches_its_definition() {
        let mut rng = SplitMix64::new(0x4E54_5451);
        for n in [4usize, 16, 64] {
            let ntt = NttQ::for_degree(n);
            let psi = ntt.psi_pow[1].0;
            let a: Vec<u64> = (0..n).map(|_| rng.next_u64() % Q_STREAM).collect();
            let eval = |e: usize, v: &[u64]| v.iter().enumerate().fold(0u64, |acc, (i, &x)| addq(acc, mulq(x, powq(psi, (e * i % (2 * n)) as u64))));
            let mut f = a.clone();
            ntt.fwd(&mut f);
            for (r, &x) in f.iter().enumerate() {
                assert_eq!(x, eval(2 * r + 1, &a), "fwd n={n} slot {r}");
            }
            let mut back = f.clone();
            ntt.inv(&mut back);
            assert_eq!(back, a, "inv o fwd n={n}");
            let mut t = a.clone();
            ntt.fwd_transpose(&mut t);
            for (i, &x) in t.iter().enumerate() {
                let want = a.iter().enumerate().fold(0u64, |acc, (s, &v)| addq(acc, mulq(v, powq(psi, ((2 * s + 1) * i % (2 * n)) as u64))));
                assert_eq!(x, want, "fwd_transpose n={n} index {i}");
            }
        }
    }

    /// The engine's slot-domain chain inputs are the transforms of the aux-field `mask_polys` / `chain_inputs`
    /// that the Vulkan kernels mirror, so the two implementations agree on every block.
    #[test]
    fn slot_chain_inputs_are_the_transforms_of_the_aux_reference() {
        let p = StreamParams::insecure_test(32);
        let mut rng = SplitMix64::new(0x5C1);
        let w = small_weight(70, 75, 6, &mut rng);
        let (ctx, eng) = (Ctx::new(&p, &CRS, 4, &w), Engine::new(&p, &CRS, 4, &w));
        for jb in 0..p.blocks(w.n) {
            let f = mask_polys(&ctx.aux, &p, &ctx.a_specs, &w, jb);
            let fh = eng.mask_spectra(jb);
            for (fi, hi) in f.iter().zip(&fh) {
                let mut v = fi.clone();
                eng.ntt.fwd(&mut v);
                assert_eq!(&v, hi, "mask spectrum block {jb}");
            }
            let (plus, minus) = chain_inputs(&ctx.aux, &p, &f);
            let [hp, hm] = eng.chain_inputs_hat(&fh);
            for (k, (wp, wm)) in plus.iter().zip(&minus).enumerate() {
                let (mut vp, mut vm) = (wp.clone(), wm.clone());
                eng.ntt.fwd(&mut vp);
                eng.ntt.fwd(&mut vm);
                assert_eq!(vp, hp[k * p.n..(k + 1) * p.n], "W+ block {jb} step {k}");
                assert_eq!(vm, hm[k * p.n..(k + 1) * p.n], "W- block {jb} step {k}");
            }
        }
    }

    #[test]
    fn fast_pack_unpack_bits_matches_bit_reference_for_all_widths() {
        let mut rng = SplitMix64::new(0x58B175);
        for bits in [1u32, 7, 8, 13, 31, 32, 58, 63, 64] {
            let mask = if bits == 64 { u64::MAX } else { (1u64 << bits) - 1 };
            for count in [0usize, 1, 3, 7, 8, 15, 16, 65] {
                let vals: Vec<u64> = (0..count).map(|_| rng.next_u64() & mask).collect();
                let mut ref_bytes = vec![0u8; (count * bits as usize).div_ceil(8)];
                let mut pos = 0usize;
                for &v in &vals {
                    for b in 0..bits as usize {
                        if (v >> b) & 1 == 1 {
                            ref_bytes[(pos + b) / 8] |= 1 << ((pos + b) % 8);
                        }
                    }
                    pos += bits as usize;
                }
                let got = pack_bits(&vals, bits);
                assert_eq!(got, ref_bytes, "pack_bits mismatch at bits={bits} count={count}");
                assert_eq!(unpack_bits(&got, bits, count), Some(vals), "unpack_bits mismatch at bits={bits} count={count}");
            }
        }
    }

    #[test]
    fn chain_team_matches_single_thread_bit_for_bit() {
        let p = StreamParams::insecure_test(256);
        let mut rng = SplitMix64::new(0xC4A1A);
        let w = small_weight(512, 256, 3, &mut rng);
        let eng = Engine::new(&p, &CRS, 11, &w);
        let inputs = eng.chain_inputs_hat(&eng.mask_spectra(0));
        for ch in 0..2 {
            let (a1, d1) = eng.chain_with_team(ch, &inputs[ch], true, 1);
            for team in [2usize, 4, 8] {
                let (at, dt) = eng.chain_with_team(ch, &inputs[ch], true, team);
                assert_eq!(at, a1, "a mismatch for ch={ch} team={team}");
                assert_eq!(dt, d1, "d mismatch for ch={ch} team={team}");
            }
        }
    }

    #[test]
    fn recovered_r1_reopens_original_query_after_session_drop() {
        let params = StreamReinsPireProfile::Everyday80.params();
        let mut rng = SplitMix64::new(0x5245_5355_4D45);
        let w = small_weight(64, 80, 7, &mut rng);
        let layer = 95;
        let cols = default_packed_block_cols(params.n, w.k, 1).unwrap();
        let x: Vec<i16> = (0..w.k).map(|_| ((rng.next_u64() % 1023) as i16) - 511).collect();
        let (key, q_root, k_root, answer, query_pin, upload_pin) = {
            let (server, _) = PackedStreamServerLayer::setup(&params, &CRS, layer, &w, 1, cols).unwrap();
            let (session, key) = StreamSession::new_recoverable_single(&params, &CRS).unwrap();
            let (q, _pending) = session.query_packed_slice_i16(&server.public, &x, 0, 1).unwrap();
            let pre = server.prestage_mask(&w, &session.upload()[0]).unwrap();
            let (response, _) = server.apply_prestaged_scan(&w, &q, &pre).unwrap();
            assert_eq!(session.sk_reads(), 0);
            (key, q.dispute58_query_root().unwrap(), session.packed_ksk_root().unwrap(),
             response.to_bytes(), q.to_bytes(), session.upload()[0].to_bytes(&params))
        };
        let expected = exact_int_gemm(
            &x.iter().copied().map(i64::from).collect::<Vec<_>>(), &w.w, 1, w.k, w.n,
        ).into_iter().map(|v| v as i64).collect::<Vec<_>>();
        // Two fresh readers with independently regenerated private sketches.
        for _ in 0..2 {
            let (server, mask, sketch) = PackedStreamServerLayer::setup_and_build_sketch_streaming(
                &params, &CRS, layer, &w, 1, cols, &SeedSource::OsEntropy,
            ).unwrap();
            let response = PackedStreamResponse::from_bytes(&answer).unwrap();
            let open = PackedR1Opening {
                activation: &x, query_root: q_root, ksk_root: k_root, response: &response,
                layer: &server.public, mask: &mask, sketch: &sketch,
            };
            let out = open.reopen(&key, |query, upload| {
                query.to_bytes() == query_pin && upload.to_bytes(&params) == upload_pin
            }).unwrap();
            assert_eq!(out, expected);
        }
    }

    #[test]
    fn packed_ksk_root_follows_the_first_uploaded_key_and_session() {
        let p = StreamParams::insecure_test(64);
        let a = StreamSession::new(&p, &CRS, 2, &SeedSource::FixedForBenchmark(b"ksk-a")).unwrap();
        let b = StreamSession::new_single(&p, &CRS, &SeedSource::FixedForBenchmark(b"ksk-b")).unwrap();
        let expected = ksk_upload_dispute58_root(&a.upload()[..1]).unwrap();
        assert_eq!(a.first_ksk_root.get(), None);
        assert_eq!(a.packed_ksk_root(), Some(expected));
        assert_eq!(a.first_ksk_root.get(), Some(&Some(expected)));
        assert_ne!(a.packed_ksk_root(), ksk_upload_dispute58_root(a.upload()));
        assert_eq!(b.packed_ksk_root(), ksk_upload_dispute58_root(b.upload()));
        assert_ne!(a.packed_ksk_root(), b.packed_ksk_root());
        assert_eq!(a.packed_ksk_root(), Some(expected));
        assert_eq!(a.sk_reads() + b.sk_reads(), 0);
    }

    #[test]
    fn packed_multi_row_exact_parity_padded_slots_and_wire_codec() {
        let mut rng = SplitMix64::new(0x5401_9ACE);
        // Covers: single-tile K <= n/R, ragged multi-tile K > n/R, ragged n_cols, active_rows < packed_rows,
        // and both i8 and direct i16 limb-fused activations!
        let cases = [
            // (n, k, n_cols, packed_rows, active_rows, explicit_bc, amp)
            (64usize, 16usize, 20usize, 4usize, 4usize, 16usize, 7i64),
            (64, 16, 20, 4, 3, 16, 7),
            (128, 16, 37, 8, 8, 16, 15),
            (128, 45, 70, 8, 5, 16, 15),
            (128, 8, 25, 16, 11, 8, 31),
        ];
        for (idx, (n, k, n_cols, packed_rows, active_rows, bc, amp)) in cases.into_iter().enumerate() {
            let p = StreamParams::insecure_test(n);
            let w = small_weight(k, n_cols, amp, &mut rng);
            let layer = 100 + idx as u64;
            let (server, mask) =
                PackedStreamServerLayer::setup(&p, &CRS, layer, &w, packed_rows, bc).expect("packed setup");
            let entropy = SeedSource::FixedForBenchmark(b"packed-stream-test");
            let session = StreamSession::new_single(&p, &CRS, &entropy).expect("single session");
            let sketch = PackedDirectStreamSketch::build(&server.public, &w, &entropy).expect("packed sketch");

            // 1. i8 packed query parity against exact integer GEMM AND unpacked StreamReinsPIRe
            let x_i8 = activations(&server.public.base, active_rows, &mut rng);
            let (query, pending) = session.query_packed_rows(&server.public, &x_i8, active_rows).expect("query_packed_rows");

            // Wire codec roundtrip for query and response
            let q_bytes = query.to_bytes();
            assert_eq!(q_bytes.len(), query.wire_bytes());
            assert_eq!(PackedStreamBatchQuery::from_bytes(&q_bytes).as_ref(), Some(&query));

            let (resp, _rec, resp_mask) = server
                .respond_packed_rows(&w, &query, &session.upload()[0])
                .expect("respond_packed_rows");
            assert!(resp_mask == mask, "packed resp_mask must equal setup mask");
            let r_bytes = resp.to_bytes();
            assert_eq!(r_bytes.len(), resp.wire_bytes());
            assert_eq!(PackedStreamResponse::from_bytes(&r_bytes).as_ref(), Some(&resp));

            let got = session
                .verify_and_decrypt_packed(pending, &server.public, &resp, &mask, &sketch)
                .expect("packed decrypt");
            assert_eq!(got, clear_product(&x_i8, &w, active_rows), "i8 exact parity case {idx}");
            assert_eq!(session.sk_reads(), 1, "single secret read decrypts all packed rows");

            // Secret reuse for same (layer, packed_rows, bc) MUST be refused!
            assert_eq!(
                session.query_packed_rows(&server.public, &x_i8, active_rows).err(),
                Some(StreamError::SecretReuse)
            );

            // 2. Direct i16 limb-fused packed query (B_act=10 range [-511, 511]) with prestaged mask
            let session2 = StreamSession::new_single(&p, &CRS, &SeedSource::FixedForBenchmark(b"packed-i16")).unwrap();
            let pre = server.prestage_mask(&w, &session2.upload()[0]).expect("prestage_mask");
            let x_i16: Vec<i16> = (0..active_rows * k)
                .map(|_| ((rng.next_u64() % 1023) as i16) - 511)
                .collect();
            let (q16, p16) = session2
                .query_packed_rows_i16(&server.public, &x_i16, active_rows)
                .expect("query_packed_rows_i16");
            let (r16, _rec16) = server.apply_prestaged_scan(&w, &q16, &pre).expect("apply_prestaged_scan");
            let got16 = session2
                .verify_and_decrypt_packed(p16, &server.public, &r16, &pre.public, &sketch)
                .expect("i16 packed decrypt");
            let xi64: Vec<i64> = x_i16.iter().map(|&v| v as i64).collect();
            let want16: Vec<i64> = exact_int_gemm(&xi64, &w.w, active_rows, w.k, w.n)
                .into_iter()
                .map(|v| v as i64)
                .collect();
            assert_eq!(got16, want16, "i16 limb-fused exact parity case {idx}");

            // 3. Compare against unpacked StreamReinsPIRe bit-for-bit
            let (u_srv, u_mask) = StreamServerLayer::setup(&p, &CRS, layer, &w, active_rows).unwrap();
            let u_sess = StreamSession::new(&p, &CRS, active_rows, &entropy).unwrap();
            let u_sk = DirectStreamSketch::build(&u_srv.public, &w, &entropy).unwrap();
            let (uq, up) = u_sess.encrypt(&u_srv.public, &x_i8).unwrap();
            let (ur, _, _) = u_srv.respond(&w, &uq, u_sess.upload()).unwrap();
            let u_got = u_sess.verify_and_decrypt(up, &u_srv.public, &ur, &u_mask, &u_sk).unwrap();
            assert_eq!(got, u_got, "packed == unpacked bit-for-bit case {idx}");
        }
    }

    #[test]
    fn packed_multi_row_tamper_rejected_before_secret_read_and_sketch_retires() {
        let mut rng = SplitMix64::new(0xBAD_5401);
        let p = StreamParams::insecure_test(128);
        let (k, n_cols, packed_rows, bc) = (32usize, 40usize, 8usize, 16usize);
        let w = small_weight(k, n_cols, 15, &mut rng);
        let (server, mask) = PackedStreamServerLayer::setup(&p, &CRS, 77, &w, packed_rows, bc).unwrap();
        let x = activations(&server.public.base, packed_rows, &mut rng);
        let half = (Q_STREAM + 1) / 2;

        type PackedTamper = Box<dyn Fn(&mut PackedStreamResponse)>;
        let tampers: Vec<(PackedTamper, StreamReject)> = vec![
            // 1. Single-coordinate +1 tamper
            (Box::new(|r| r.b_star[17] = addq(r.b_star[17], 1)), StreamReject::Direct),
            // 2. Twin (q+1)/2 attack across two coordinates
            (
                Box::new(move |r| {
                    r.b_star[5] = addq(r.b_star[5], half);
                    r.b_star[6] = addq(r.b_star[6], half);
                }),
                StreamReject::Direct,
            ),
            // 3. Cross-row swap between packed row 0 and row 3
            (
                Box::new(move |r| {
                    for c in 0..n_cols {
                        r.b_star.swap(c, 3 * n_cols + c);
                    }
                }),
                StreamReject::Direct,
            ),
            // 4. Non-canonical residue >= Q_STREAM
            (Box::new(|r| r.b_star[0] = Q_STREAM), StreamReject::Shape),
        ];

        for (i, (tamper, want)) in tampers.into_iter().enumerate() {
            let entropy = SeedSource::FixedForBenchmark(b"packed-tamper");
            let session = StreamSession::new_single(&p, &CRS, &entropy).unwrap();
            let sketch = PackedDirectStreamSketch::build(&server.public, &w, &entropy).unwrap();
            let (query, pending) = session.query_packed_rows(&server.public, &x, packed_rows).unwrap();
            let (mut bad, _rec, _m) = server.respond_packed_rows(&w, &query, &session.upload()[0]).unwrap();
            tamper(&mut bad);
            let err = session
                .verify_and_decrypt_packed(pending, &server.public, &bad, &mask, &sketch)
                .unwrap_err();
            assert_eq!(err, want, "tamper case {i}");
            assert_eq!(session.sk_reads(), 0, "sk_reads MUST remain 0 on tamper case {i}");
            if want == StreamReject::Direct {
                assert!(sketch.is_retired(), "sketch MUST permanently retire after direct tamper case {i}");
                // Even an honest reply is now refused by the retired sketch (no oracle retries!)
                let session_h = StreamSession::new_single(&p, &CRS, &SeedSource::FixedForBenchmark(b"packed-honest2")).unwrap();
                let (qh, ph) = session_h.query_packed_rows(&server.public, &x, packed_rows).unwrap();
                let (rh, _, _) = server.respond_packed_rows(&w, &qh, &session_h.upload()[0]).unwrap();
                assert_eq!(
                    session_h.verify_and_decrypt_packed(ph, &server.public, &rh, &mask, &sketch),
                    Err(StreamReject::Direct)
                );
                assert_eq!(session_h.sk_reads(), 0);
            }
        }

        // Wrong public mask is rejected before secret read
        let entropy = SeedSource::FixedForBenchmark(b"packed-bad-mask");
        let session = StreamSession::new_single(&p, &CRS, &entropy).unwrap();
        let sketch = PackedDirectStreamSketch::build(&server.public, &w, &entropy).unwrap();
        let (query, pending) = session.query_packed_rows(&server.public, &x, packed_rows).unwrap();
        let (resp, _, _) = server.respond_packed_rows(&w, &query, &session.upload()[0]).unwrap();
        let mut bad_mask = mask.clone();
        bad_mask.a1[0][0] = addq(bad_mask.a1[0][0], 1);
        assert_eq!(
            session.verify_and_decrypt_packed(pending, &server.public, &resp, &bad_mask, &sketch),
            Err(StreamReject::MaskPublic)
        );
        assert_eq!(session.sk_reads(), 0);
    }

    #[test]
    fn packed_multi_row_uplink_bandwidth_cut_across_t_4_8_16() {
        // Measure exact single-tile ring-slot uplink savings for T = 4, 8, 16 on Everyday80 (n=2048) & Standard128 (n=4096)
        for (profile, k_tile) in [
            (StreamReinsPireProfile::Everyday80, 128usize),
            (StreamReinsPireProfile::Standard128, 256usize),
        ] {
            let p = profile.params();
            for t_rows in [4usize, 8, 16] {
                let bc = default_packed_block_cols(p.n, k_tile, t_rows).unwrap();
                assert_eq!(bc, k_tile);
                assert!(t_rows * bc <= p.n);
                let q = PackedStreamBatchQuery {
                    layer: 1,
                    packed_rows: t_rows,
                    k: k_tile,
                    block_cols: bc,
                    ring_n: p.n,
                    k_tiles: 1,
                    b_packed: vec![0i64; t_rows * k_tile],
                };
                // Unpacked i8 limbs=2 vs packed i16 limb-fused (1 shared KSK + 1 packed ring query)
                let unpacked_total = q.naive_unpacked_uplink_with_ksk_bytes(&p, 2);
                let packed_total = q.packed_uplink_with_ksk_bytes(&p);
                let ratio = unpacked_total as f64 / packed_total as f64;
                assert!(
                    ratio >= (t_rows as f64) * 1.5,
                    "{} T={t_rows}: expected >= {:.1}x uplink cut, got {:.2}x ({unpacked_total} -> {packed_total})",
                    profile.name(),
                    (t_rows as f64) * 1.5,
                    ratio
                );
            }
        }
    }

    #[test]
    fn packed_subrow_slot_consumption_parity_reuse_rejection_and_tamper() {
        let mut rng = SplitMix64::new(0x5B0B_8888);
        // Ragged n_cols (75 across n=128) forces single-row slices to straddle output ring blocks `jb`.
        let p = StreamParams::insecure_test(128);
        let (k, n_cols, packed_rows, bc) = (45usize, 75usize, 8usize, 16usize);
        let w = small_weight(k, n_cols, 15, &mut rng);
        let (server, mask) = PackedStreamServerLayer::setup(&p, &CRS, 314, &w, packed_rows, bc).unwrap();
        let entropy = SeedSource::FixedForBenchmark(b"subrow-slot-consumption");
        let sketch = PackedDirectStreamSketch::build(&server.public, &w, &entropy).unwrap();

        // 1. Sequential 1-row consumption across all R = 8 slots of ONE StreamSession & ONE prestaged mask.
        let session = StreamSession::new_single(&p, &CRS, &entropy).unwrap();
        let pre = server.prestage_mask(&w, &session.upload()[0]).unwrap();
        let mut single_q_bytes = 0usize;
        let mut single_r_bytes = 0usize;
        for row_slot in 0..packed_rows {
            let x_i16: Vec<i16> = (0..k).map(|_| ((rng.next_u64() % 1023) as i16) - 511).collect();
            let (q, pend) = session
                .query_packed_slice_i16(&server.public, &x_i16, row_slot, 1)
                .expect("query_packed_slice_i16");
            assert_eq!(q.packed_rows, 1);
            assert_eq!(pend.row_offset(), row_slot);
            assert_eq!(pend.send_rows(), 1);
            assert_eq!(pend.active_rows(), 1);
            let q_bytes = q.to_bytes();
            assert_eq!(PackedStreamBatchQuery::from_bytes(&q_bytes).as_ref(), Some(&q));
            single_q_bytes = q_bytes.len();

            let (resp, _rec) = server
                .apply_prestaged_scan_slice(&w, &q, &pre, row_slot)
                .expect("apply_prestaged_scan_slice");
            assert_eq!(resp.packed_rows, 1);
            let r_bytes = resp.to_bytes();
            assert_eq!(PackedStreamResponse::from_bytes(&r_bytes).as_ref(), Some(&resp));
            single_r_bytes = r_bytes.len();

            let got = session
                .verify_and_decrypt_packed(pend, &server.public, &resp, &mask, &sketch)
                .expect("verify_and_decrypt_packed slice");
            let xi64: Vec<i64> = x_i16.iter().map(|&v| v as i64).collect();
            let want: Vec<i64> = exact_int_gemm(&xi64, &w.w, 1, w.k, w.n)
                .into_iter()
                .map(|v| v as i64)
                .collect();
            assert_eq!(got, want, "sub-row slot {row_slot} exact parity");
        }
        assert_eq!(session.sk_reads(), packed_rows as u64);
        // Any attempt to reuse ANY slot on the same session MUST fail closed with SecretReuse.
        let dummy = vec![1i16; k];
        for row_slot in 0..packed_rows {
            assert_eq!(
                session.query_packed_slice_i16(&server.public, &dummy, row_slot, 1).err(),
                Some(StreamError::SecretReuse)
            );
        }

        // 2. Mixed-width slices [0..3), [3..4), [4..6), [6..8) + overlap rejection + wire size check.
        let sess_mix = StreamSession::new_single(&p, &CRS, &SeedSource::FixedForBenchmark(b"subrow-mix")).unwrap();
        let pre_mix = server.prestage_mask(&w, &sess_mix.upload()[0]).unwrap();
        let mut cursor = 0usize;
        for width in [3usize, 1, 2, 2] {
            let x_i8 = activations(&server.public.base, width, &mut rng);
            let (q, pend) = sess_mix
                .query_packed_slice(&server.public, &x_i8, cursor, width)
                .unwrap();
            let (resp, _) = server.apply_prestaged_scan_slice(&w, &q, &pre_mix, cursor).unwrap();
            let got = sess_mix
                .verify_and_decrypt_packed(pend, &server.public, &resp, &mask, &sketch)
                .unwrap();
            assert_eq!(got, clear_product(&x_i8, &w, width));
            cursor += width;
        }
        assert_eq!(cursor, packed_rows);

        // Compare 1-row wire bytes vs full R-row wire bytes.
        let sess_full = StreamSession::new_single(&p, &CRS, &SeedSource::FixedForBenchmark(b"subrow-full")).unwrap();
        let x_full = activations(&server.public.base, packed_rows, &mut rng);
        let (q_full, _) = sess_full.query_packed_rows(&server.public, &x_full, packed_rows).unwrap();
        let (r_full, _, _) = server.respond_packed_rows(&w, &q_full, &sess_full.upload()[0]).unwrap();
        assert!(single_q_bytes * 6 < q_full.wire_bytes(), "1-row query must be ~8x smaller");
        assert!(single_r_bytes * 6 < r_full.wire_bytes(), "1-row response must be ~8x smaller");

        // 3. Tamper on non-zero row_offset slice MUST reject at sk_reads == 0 and retire the sketch.
        let sess_t = StreamSession::new_single(&p, &CRS, &SeedSource::FixedForBenchmark(b"subrow-tamper")).unwrap();
        let pre_t = server.prestage_mask(&w, &sess_t.upload()[0]).unwrap();
        let x_t = activations(&server.public.base, 1, &mut rng);
        let (q_t, pend_t) = sess_t.query_packed_slice(&server.public, &x_t, 5, 1).unwrap();
        let (mut bad_r, _) = server.apply_prestaged_scan_slice(&w, &q_t, &pre_t, 5).unwrap();
        bad_r.b_star[n_cols - 1] = addq(bad_r.b_star[n_cols - 1], 1);
        assert_eq!(
            sess_t.verify_and_decrypt_packed(pend_t, &server.public, &bad_r, &mask, &sketch),
            Err(StreamReject::Direct)
        );
        assert_eq!(sess_t.sk_reads(), 0, "sk_reads MUST remain 0 on tampered sub-row slice");
        assert!(sketch.is_retired(), "sketch MUST retire immediately on sub-row tamper");
    }

    #[test]
    fn streaming_adjoint_bit_exact_with_reference_across_shapes() {
        let mut rng = SplitMix64::new(0x57EA_AD10);
        // Covers team == 1 (n=64, 128), team > 1 (n=512), non-aligned n_cols, multi-row-per-block,
        // and cross-block row splits.
        let cases = [
            (64usize, 24usize, 30usize, 4usize, 16usize, 2usize),
            (128, 48, 150, 4, 32, 2),
            (512, 128, 300, 4, 128, 2),
        ];
        for (idx, &(n, k, n_cols, packed_rows, block_cols, tau)) in cases.iter().enumerate() {
            let p = StreamParams::insecure_test(n);
            let w = small_weight(k, n_cols, 7, &mut rng);
            let seed_label = format!("streaming-parity-{idx}");
            let entropy = SeedSource::FixedForBenchmark(seed_label.as_bytes());

            let (srv_ref, mask_ref) =
                PackedStreamServerLayer::setup(&p, &CRS, idx as u64, &w, packed_rows, block_cols).unwrap();
            let (srv_fused, mask_fused, sk_fused) =
                PackedStreamServerLayer::setup_and_build_sketch_streaming_tau(
                    &p,
                    &CRS,
                    idx as u64,
                    &w,
                    packed_rows,
                    block_cols,
                    &entropy,
                    tau,
                )
                .unwrap();

            assert_eq!(srv_fused.public, srv_ref.public, "case {idx}: layer params mismatch");
            assert_eq!(mask_fused.a1, mask_ref.a1, "case {idx}: mask a1 mismatch");
            assert_eq!(mask_fused.a2, mask_ref.a2, "case {idx}: mask a2 mismatch");

            let rho = sk_fused.probes_rho().to_vec();
            let sk_ref = PackedDirectStreamSketch::build_with_probes_reference(&srv_ref.public, &w, rho.clone()).unwrap();
            let sk_stream = PackedDirectStreamSketch::build_with_probes_streaming(&srv_ref.public, &w, rho).unwrap();

            {
                let g_stream = sk_stream.probes_inner.read().unwrap();
                let g_ref = sk_ref.probes_inner.read().unwrap();
                let g_fused = sk_fused.probes_inner.read().unwrap();
                assert_eq!(
                    (&g_stream.rho, &g_stream.u, &g_stream.c_rows),
                    (&g_ref.rho, &g_ref.u, &g_ref.c_rows),
                    "case {idx}: build_with_probes_streaming must be bit-identical to reference"
                );
                assert_eq!(
                    (&g_fused.rho, &g_fused.u, &g_fused.c_rows),
                    (&g_ref.rho, &g_ref.u, &g_ref.c_rows),
                    "case {idx}: setup_and_build_sketch_streaming must be bit-identical to reference"
                );
            }

            // End-to-end verify + decrypt with the streaming sketch.
            let sess = StreamSession::new_single(&p, &CRS, &entropy).unwrap();
            let x = activations(&srv_fused.public.base, packed_rows, &mut rng);
            let (q, pend) = sess.query_packed_rows(&srv_fused.public, &x, packed_rows).unwrap();
            let (resp, _, _) = srv_fused.respond_packed_rows(&w, &q, &sess.upload()[0]).unwrap();
            let got = sess.verify_and_decrypt_packed(pend, &srv_fused.public, &resp, &mask_fused, &sk_fused).unwrap();
            assert_eq!(got, clear_product(&x, &w, packed_rows), "case {idx}: decrypted output mismatch");
        }
    }

    #[cfg(unix)]
    fn test_peak_rss_bytes() -> u64 {
        extern "C" {
            fn getrusage(who: i32, usage: *mut u8) -> i32;
        }
        // POSIX `struct rusage` has `ru_maxrss: c_long` right after two `timeval`s (32 bytes on 64-bit Linux/macOS).
        #[repr(C)]
        struct RusagePrefix {
            _utime: [i64; 2],
            _stime: [i64; 2],
            ru_maxrss: i64,
            _pad: [i64; 32],
        }
        let mut ru = RusagePrefix { _utime: [0; 2], _stime: [0; 2], ru_maxrss: 0, _pad: [0; 32] };
        if unsafe { getrusage(0, (&mut ru as *mut RusagePrefix).cast()) } != 0 {
            return 0;
        }
        let max = ru.ru_maxrss.max(0) as u64;
        if cfg!(target_os = "macos") { max } else { max * 1024 }
    }

    #[test]
    #[cfg(unix)]
    fn streaming_adjoint_bonsai_2048_peak_rss_under_32mb() {
        let mut rng = SplitMix64::new(0xB045_A120);
        let p = StreamReinsPireProfile::Everyday80.params();
        assert_eq!(p.n, 2048);
        let (k, n_cols, packed_rows, block_cols) = (2048usize, 6144usize, 8usize, 256usize);
        let w = small_weight(k, n_cols, 7, &mut rng);
        let entropy = SeedSource::FixedForBenchmark(b"bonsai-2048-rss");

        let rss_before = test_peak_rss_bytes();
        let (srv, mask, sk) = PackedStreamServerLayer::setup_and_build_sketch_streaming(
            &p,
            &CRS,
            0,
            &w,
            packed_rows,
            block_cols,
            &entropy,
        )
        .unwrap();
        let rss_after = test_peak_rss_bytes();
        let rss_delta = rss_after.saturating_sub(rss_before);
        eprintln!(
            "STREAMING_ADJOINT_2048x6144 | before={:.2} MiB | after={:.2} MiB | delta={:.2} MiB",
            rss_before as f64 / (1 << 20) as f64,
            rss_after as f64 / (1 << 20) as f64,
            rss_delta as f64 / (1 << 20) as f64,
        );
        assert!(
            rss_delta < 32 * 1024 * 1024,
            "streaming adjoint RSS delta {:.2} MiB exceeded 32 MiB ceiling (before={:.2} MiB, after={:.2} MiB)",
            rss_delta as f64 / (1 << 20) as f64,
            rss_before as f64 / (1 << 20) as f64,
            rss_after as f64 / (1 << 20) as f64,
        );
        assert_eq!(mask.a1.len(), srv.public.out_blocks);
        assert_eq!(sk.probes(), STREAM_SKETCH_TAU);
    }

    #[test]
    fn client_simd_query_sketch_decrypt_and_adjoint_parity_all_degrees() {
        use std::time::Instant;

        let mut rng = SplitMix64::new(0xC11E_51AD);
        let backend = ntt_q_simd::active_simd_backend();
        eprintln!("Client StreamReinsPIRe SIMD e2e parity & throughput (backend={backend}):");

        // 1. Full end-to-end streaming setup + query_packed_slice_i16 + verify_packed_slice + decrypt for n in {64, 128, 512}.
        for &(n, k, n_cols, packed_rows, block_cols) in &[
            (64usize, 32usize, 48usize, 4usize, 16usize),
            (128, 64, 96, 4, 32),
            (512, 128, 256, 4, 128),
        ] {
            let p = StreamParams::insecure_test(n);
            let w = small_weight(k, n_cols, 7, &mut rng);
            let label = format!("client-simd-e2e-{n}");
            let ent = SeedSource::FixedForBenchmark(label.as_bytes());
            let (srv, mask, sketch) = PackedStreamServerLayer::setup_and_build_sketch_streaming(
                &p,
                &CRS,
                n as u64,
                &w,
                packed_rows,
                block_cols,
                &ent,
            )
            .unwrap();
            let sk_ref = PackedDirectStreamSketch::build_with_probes_reference(
                &srv.public,
                &w,
                sketch.probes_rho().to_vec(),
            )
            .unwrap();
            {
                let g_sk = sketch.probes_inner.read().unwrap();
                let g_ref = sk_ref.probes_inner.read().unwrap();
                assert_eq!(
                    (&g_sk.u, &g_sk.c_rows),
                    (&g_ref.u, &g_ref.c_rows),
                    "n={n}: streaming sketch mismatch vs reference"
                );
            }

            let sess = StreamSession::new_single(&p, &CRS, &ent).unwrap();
            let pre = srv.prestage_mask(&w, &sess.upload()[0]).unwrap();
            let amp = srv.public.base.x_abs_max().min(511).max(1);
            let x16: Vec<i16> = (0..2 * k)
                .map(|_| ((rng.next_u64() % (2 * amp as u64 + 1)) as i64 - amp) as i16)
                .collect();
            let (q, pend) = sess.query_packed_slice_i16(&srv.public, &x16, 1, 2).unwrap();
            let (resp, _) = srv.apply_prestaged_scan_slice(&w, &q, &pre, 1).unwrap();
            let got = sess
                .verify_and_decrypt_packed(pend, &srv.public, &resp, &mask, &sketch)
                .unwrap();
            let xi: Vec<i64> = x16.iter().map(|&v| v as i64).collect();
            let expected: Vec<i64> = exact_int_gemm(&xi, &w.w, 2, w.k, w.n)
                .into_iter()
                .map(|v| v as i64)
                .collect();
            assert_eq!(got, expected, "n={n}: query_packed_slice_i16 e2e decrypt mismatch");

            // Also verify non-packed StreamSession::encrypt + verify_and_decrypt parity.
            let (srv_std, mask_std) = StreamServerLayer::setup(&p, &CRS, n as u64 + 1, &w, 2).unwrap();
            let sk_std = DirectStreamSketch::build(&srv_std.public, &w, &ent).unwrap();
            let sess_std = StreamSession::new(&p, &CRS, 2, &ent).unwrap();
            let x8 = activations(&srv_std.public, 2, &mut rng);
            let (q_std, pend_std) = sess_std.encrypt(&srv_std.public, &x8).unwrap();
            let (r_std, _, _) = srv_std.respond(&w, &q_std, sess_std.upload()).unwrap();
            let got_std = sess_std
                .verify_and_decrypt(pend_std, &srv_std.public, &r_std, &mask_std, &sk_std)
                .unwrap();
            assert_eq!(got_std, clear_product(&x8, &w, 2), "n={n}: standard encrypt/decrypt mismatch");
        }

        // 2. Shipping-scale parity & throughput across n in {2048, 4096} for query_packed_slice_i16,
        //    PackedDirectStreamSketch::verify_packed_slice, decrypt_packed_verified,
        //    fill_block_chain_inputs_chunk (incl. 64-tile fold64 boundary), and 36-step chain_adjoint_streaming.
        for &(profile, k, n_cols, packed_rows) in &[
            (StreamReinsPireProfile::Everyday80, 2048usize, 2048usize, 4usize),
            (StreamReinsPireProfile::Standard128, 2048usize, 4096usize, 4usize),
        ] {
            let p = profile.params();
            let n = p.n;
            let block_cols = n / packed_rows;
            let w_small = small_weight(block_cols, n.min(256), 1, &mut rng);
            let label = format!("client-simd-ship-{n}");
            let ent = SeedSource::FixedForBenchmark(label.as_bytes());
            let sess = StreamSession::new_single(&p, &CRS, &ent).unwrap();

            // Build synthetic PackedStreamLayerParams matching (k, n_cols) without full-weight setup.
            let dummy_mask = StreamMaskPublic {
                a1: (0..(packed_rows * n_cols).div_ceil(n))
                    .map(|_| (0..n).map(|_| rng.next_u64() % Q_STREAM).collect())
                    .collect(),
                a2: (0..(packed_rows * n_cols).div_ceil(n))
                    .map(|_| (0..n).map(|_| rng.next_u64() % Q_STREAM).collect())
                    .collect(),
            };
            let w_dig = [0x42u8; 32];
            let mask_dig = packed_mask_public_digest(
                &p,
                &CRS,
                7,
                packed_rows,
                block_cols,
                &w_dig,
                &dummy_mask.a1,
                &dummy_mask.a2,
            );
            let plp = PackedStreamLayerParams {
                base: StreamLayerParams {
                    params: p,
                    seed: CRS,
                    layer: 7,
                    k,
                    n_cols,
                    w_digest: w_dig,
                    mask_digest: mask_dig,
                    delta_bits: 24,
                    msg_abs_max: 1 << 24,
                    col_l1_max: k as u64,
                    col_l2sq_max: k as u64,
                    max_rows: packed_rows,
                    noise_bound: 1 << 20,
                },
                packed_rows,
                block_cols,
                k_tiles: k.div_ceil(block_cols),
                out_blocks: (packed_rows * n_cols).div_ceil(n),
            };

            // (a) query_packed_slice_i16 parity + throughput.
            let x16: Vec<i16> = (0..k).map(|_| ((rng.next_u64() % 1023) as i64 - 511) as i16).collect();
            let t_enc = Instant::now();
            let (q, pend) = sess.query_packed_slice_i16(&plp, &x16, 1, 1).unwrap();
            let enc_us = t_enc.elapsed().as_secs_f64() * 1e6;

            // Independent scalar NTT + i128 reference for query_packed_slice_i16.
            let ntt = NttQ::for_degree(n);
            let mut s_ref: Vec<u64> = sess.secrets[0].iter().map(|&sv| res_small(sv as i64)).collect();
            ntt.fwd(&mut s_ref);
            let mut st_ref = stream_for_packed_row(&sess.noise_seed, plp.base.layer, packed_rows, block_cols, 1);
            let delta = plp.delta() as i128;
            let eta = p.cbd_eta();
            let mut expected_b = vec![0i64; k];
            for tb in 0..plp.k_tiles {
                let mut a = expand_packed_a_block(&plp.base.seed, &p, plp.base.layer, packed_rows, block_cols, tb);
                ntt.fwd(&mut a);
                for i in 0..n {
                    a[i] = mulq(a[i], s_ref[i]);
                }
                ntt.inv(&mut a);
                let k0 = tb * block_cols;
                let rem = block_cols.min(k - k0);
                for c in 0..rem {
                    let e = cbd_with_eta(&mut st_ref, eta);
                    let coeff = res_q(-(a[block_cols + c] as i128) + e as i128 + delta * x16[k0 + c] as i128);
                    expected_b[k0 + c] = center_q(coeff);
                }
            }
            assert_eq!(q.b_packed, expected_b, "n={n}: query_packed_slice_i16 bit-exact mismatch");

            // (b) PackedDirectStreamSketch::verify_packed_slice + decrypt_packed_verified parity + throughput.
            let ksk = &sess.upload()[0];
            let rho: Vec<Vec<u64>> = (0..STREAM_SKETCH_TAU)
                .map(|_| (0..packed_rows * n_cols).map(|_| rng.next_u64() % Q_STREAM).collect())
                .collect();
            let u: Vec<Vec<u64>> = (0..STREAM_SKETCH_TAU)
                .map(|_| (0..packed_rows * k).map(|_| rng.next_u64() % Q_STREAM).collect())
                .collect();
            let c_rows: Vec<Vec<Vec<Vec<u64>>>> = (0..packed_rows)
                .map(|_| {
                    (0..STREAM_SKETCH_TAU)
                        .map(|_| {
                            (0..p.ell)
                                .map(|_| (0..n).map(|_| rng.next_u64() % Q_STREAM).collect())
                                .collect()
                        })
                        .collect()
                })
                .collect();

            // Build exact phase + message b_star for row 1, then adjust last 2 coords of rho so sketch holds cleanly.
            let mut b_star: Vec<u64> = vec![0u64; n_cols];
            let msg_true: Vec<i64> = (0..n_cols).map(|_| (rng.next_u64() % 2001) as i64 - 1000).collect();
            let jb0 = n_cols / n;
            let jb1 = (2 * n_cols).div_ceil(n);
            for jb in jb0..jb1 {
                let mut a1h = dummy_mask.a1[jb].clone();
                let mut a2h = dummy_mask.a2[jb].clone();
                ntt.fwd(&mut a1h);
                ntt.fwd(&mut a2h);
                let mut ph = vec![0u64; n];
                for r in 0..n {
                    ph[r] = addq(mulq(a1h[r], s_ref[r]), mulq(a2h[r], s_ref[n - 1 - r]));
                }
                ntt.inv(&mut ph);
                let lo = n_cols.max(jb * n);
                let hi = (2 * n_cols).min((jb + 1) * n);
                for flat in lo..hi {
                    let c = flat - jb * n;
                    let idx = flat - n_cols;
                    let err = ((rng.next_u64() % 17) as i128) - 8;
                    b_star[idx] = res_q(delta * msg_true[idx] as i128 + err - ph[c] as i128);
                }
            }

            // Force probe equality on row 1 by adjusting u[t][k + 0] (assuming b_packed[0] != 0) or rho[t].
            let mut rho_adj = rho;
            for t in 0..STREAM_SKETCH_TAU {
                let mut rhs = ntt_q_simd::dot_q_signed_scalar(&u[t][k..2 * k], &pend.b_packed);
                for l in 0..p.ell {
                    rhs = addq(rhs, ntt_q_simd::dot_q_scalar(&c_rows[1][t][l], &ksk.b[l]));
                }
                let lhs_now = ntt_q_simd::dot_q_scalar(&rho_adj[t][n_cols..2 * n_cols], &b_star);
                let diff = subq(rhs, lhs_now);
                // Pick first non-zero b_star[idx] and solve rho'[idx] = rho[idx] + diff * b_star[idx]^{-1}.
                let piv = b_star.iter().position(|&v| v != 0).expect("non-zero b_star");
                let inv_piv = powq(b_star[piv], Q_STREAM - 2);
                rho_adj[t][n_cols + piv] = addq(rho_adj[t][n_cols + piv], mulq(diff, inv_piv));
            }
            let sketch = PackedDirectStreamSketch::new_internal(
                p,
                plp.base.layer,
                packed_rows,
                k,
                n_cols,
                block_cols,
                rho_adj,
                u,
                c_rows,
                false,
            );

            let t_ver = Instant::now();
            assert!(
                sketch.verify_packed_slice(&plp, 1, 1, &pend.b_packed, &b_star, ksk),
                "n={n}: verify_packed_slice should pass"
            );
            let ver_us = t_ver.elapsed().as_secs_f64() * 1e6;

            let t_dec = Instant::now();
            let dec = sess.decrypt_packed_verified(&plp, &b_star, &dummy_mask, 1, 1);
            let dec_us = t_dec.elapsed().as_secs_f64() * 1e6;
            assert_eq!(dec, msg_true, "n={n}: decrypt_packed_verified mismatch");

            // Tamper check MUST reject and retire.
            let mut bad_b = b_star.clone();
            bad_b[0] = addq(bad_b[0], 1);
            assert!(!sketch.verify_packed_slice(&plp, 1, 1, &pend.b_packed, &bad_b, ksk));
            assert!(sketch.is_retired());

            // (c) fill_block_chain_inputs_chunk parity (with i_tile = 64 -> 64 tiles at n = 4096!).
            let eng = PackedEngine::new(&p, &CRS, 9, &w_small, packed_rows, block_cols);
            let m = p.chain_len();
            let hk = inv5_powers(n, m);
            let k_lo = m - 16;
            let k_hi = m;
            let i_tile = 64usize;
            let mut tile_buf = vec![0u64; i_tile.max(w_small.n) * n];
            let mut wp_chunk = vec![0u64; (k_hi - k_lo) * n];
            let mut wm_chunk = vec![0u64; (k_hi - k_lo) * n];
            eng.fill_block_chain_inputs_chunk(0, k_lo, k_hi, &hk, i_tile, &mut tile_buf, &mut wp_chunk, &mut wm_chunk);
            let col_sp = eng.col_mask_spectra();
            let blk_sp = eng.packed_block_spectra(&col_sp, 0);
            let [wp_ref_all, wm_ref_all] = eng.chain_eng.chain_inputs_hat(&blk_sp);
            assert_eq!(wp_chunk, wp_ref_all[k_lo * n..k_hi * n], "n={n}: fill_block_chain_inputs_chunk w_plus mismatch");
            assert_eq!(wm_chunk, wm_ref_all[k_lo * n..k_hi * n], "n={n}: fill_block_chain_inputs_chunk w_minus mismatch");

            // (d) 36-step chain_adjoint_streaming parity (triggers 32-step zero-mul fold + 4-step flush!).
            let steps = 36usize;
            let k_lo_s = m - steps;
            let mut tau5_src = vec![0u32; n];
            for i in 0..n {
                let e = (5 * i) & (2 * n - 1);
                tau5_src[e & (n - 1)] = (i as u32) | (((e >= n) as u32) << 31);
            }
            let w_sub: Vec<u64> = (0..steps * n).map(|_| rng.next_u64() % Q_STREAM).collect();
            let rho_p: Vec<Vec<u64>> = (0..2).map(|_| (0..n).map(|_| rng.next_u64() % Q_STREAM).collect()).collect();
            let team = chain_team_size(n, p.ell, 2);
            let mut c1_mt = vec![0u64; n];
            let mut dig_mt = vec![0u64; p.ell * n];
            let acc_len = 2 * n * p.ell;
            let mut lo_mt = vec![0u64; acc_len];
            let mut mid_mt = vec![0u64; acc_len];
            let mut hi_mt = vec![0u64; acc_len];
            let mut chat_mt = vec![0u64; acc_len];
            let mut fold_mt = 0usize;
            let t_adj = Instant::now();
            eng.chain_eng.chain_adjoint_streaming(
                0,
                &w_sub,
                k_lo_s,
                m,
                &hk,
                &tau5_src,
                &rho_p,
                &mut c1_mt,
                &mut dig_mt,
                &mut lo_mt,
                &mut mid_mt,
                &mut hi_mt,
                &mut chat_mt,
                &mut fold_mt,
                team,
            );
            if fold_mt > 0 {
                ntt_q_simd::fold_limb29_acc_add_q_zero(&mut chat_mt, &mut lo_mt, &mut mid_mt, &mut hi_mt);
            }
            let adj_ms = t_adj.elapsed().as_secs_f64() * 1e3;

            let mut c1_st = vec![0u64; n];
            let mut dig_st = vec![0u64; p.ell * n];
            let mut lo_st = vec![0u64; acc_len];
            let mut mid_st = vec![0u64; acc_len];
            let mut hi_st = vec![0u64; acc_len];
            let mut chat_st = vec![0u64; acc_len];
            let mut fold_st = 0usize;
            eng.chain_eng.chain_adjoint_streaming(
                0,
                &w_sub,
                k_lo_s,
                m,
                &hk,
                &tau5_src,
                &rho_p,
                &mut c1_st,
                &mut dig_st,
                &mut lo_st,
                &mut mid_st,
                &mut hi_st,
                &mut chat_st,
                &mut fold_st,
                1,
            );
            if fold_st > 0 {
                ntt_q_simd::fold_limb29_acc_add_q_zero(&mut chat_st, &mut lo_st, &mut mid_st, &mut hi_st);
            }
            assert_eq!(c1_mt, c1_st, "n={n}: chain_adjoint_streaming team={team} vs 1 c1 mismatch");
            assert_eq!(chat_mt, chat_st, "n={n}: chain_adjoint_streaming team={team} vs 1 adjoint mismatch");

            eprintln!(
                "  n={n:4} (k={k}, n_cols={n_cols}) | encrypt_i16={enc_us:7.1}us | verify_sketch={ver_us:6.1}us | decrypt={dec_us:6.1}us | 36-step adjoint(team={team})={adj_ms:6.2}ms"
            );
        }
    }

    #[test]
    fn bsgs_subring_small_2x2_exact_adjoint_court_and_shift_equivariance() {
        // Exact algebraic parity against basis probing on n=16, d_feat=4, T=4, 2x2 BSGS.
        let cfg = BsgsSubringConfig::insecure_test(16, 4, 2, 2).unwrap();
        assert_eq!(cfg.t_slots(), 4);
        assert_eq!(cfg.generator(), 25);

        let mut rng = SplitMix64::new(0xB565_2026);
        let w = small_weight(7, 6, 15, &mut rng);
        let (srv, mask, sketch) =
            BsgsSubringServerLayer::setup_and_build_sketch(&cfg, &CRS, 11, &w, &SeedSource::OsEntropy).unwrap();
        assert_eq!(sketch.probes(), BSGS_SKETCH_TAU);
        assert_eq!(mask.a_pub.len(), 2);

        // Verify exact row-0 court matrix H'_0 against brute-force basis probing of `prestage_ksk`.
        let num_polys = cfg.num_ksk_polys();
        for j in 0..w.n {
            let h0_fast = srv.extract_h0_col(j).unwrap();
            assert_eq!(h0_fast.len(), num_polys * cfg.n);
            let ob = j / cfg.d_feat;
            let j_loc = j % cfg.d_feat;
            for pidx in 0..num_polys {
                for cidx in 0..cfg.n {
                    let mut b1 = vec![vec![vec![0u64; cfg.n]; cfg.ell]; cfg.b1];
                    let mut b2 = vec![vec![vec![0u64; cfg.n]; cfg.ell]; cfg.b2];
                    if pidx < cfg.b1 * cfg.ell {
                        b1[pidx / cfg.ell][pidx % cfg.ell][cidx] = 1;
                    } else {
                        let p2 = pidx - cfg.b1 * cfg.ell;
                        b2[p2 / cfg.ell][p2 % cfg.ell][cidx] = 1;
                    }
                    let basis_ksk = BsgsSubringKskUpload { b1, b2 };
                    let pre = srv.prestage_ksk(&basis_ksk).unwrap();
                    assert_eq!(
                        h0_fast[pidx * cfg.n + cidx],
                        pre.m_blocks[ob][j_loc],
                        "H'_0 mismatch at col={j}, pidx={pidx}, cidx={cidx}"
                    );
                }
            }
        }

        // Verify all T=4 slots decrypt cleanly under destination key v ONLY and satisfy H'_0(U^{-t} ksk).
        let session = BsgsSubringSession::new(&cfg, &CRS, &SeedSource::OsEntropy).unwrap();
        let ksk_bytes = session.ksk().to_bytes(&cfg);
        assert_eq!(BsgsSubringKskUpload::from_bytes(&ksk_bytes, &cfg).as_ref(), Some(session.ksk()));

        let prestaged = srv.prestage_ksk(session.ksk()).unwrap();
        for t in 0..cfg.t_slots() {
            let x: Vec<i8> = (0..w.k).map(|i| ((i as i8 + t as i8 * 3) % 11) - 5).collect();
            let (q, pending) = session.query_slice(&srv.public, &x, t, 1).unwrap();
            let resp = srv.respond_slice(&w, &q, &prestaged).unwrap();
            let got = session
                .verify_and_decrypt_slice(pending, &srv.public, &resp, &mask, &sketch)
                .unwrap();
            assert_eq!(got, clear_product(&x, &w, 1), "decryption mismatch at t={t}");

            // Check shift-equivariant court identity M[ob][t*d + j_loc] == <H'_0[j], U^{-t} ksk>.
            for j in 0..w.n {
                let h0 = srv.extract_h0_col(j).unwrap();
                let mut acc = 0u64;
                for (pidx, ksk_poly) in session.ksk().polys().enumerate() {
                    let shifted = bsgs_subring_shift_inv(ksk_poly, cfg.d_feat, t);
                    acc = addq(acc, dot_q(&h0[pidx * cfg.n..(pidx + 1) * cfg.n], &shifted));
                }
                assert_eq!(
                    acc,
                    prestaged.m_blocks[j / cfg.d_feat][t * cfg.d_feat + (j % cfg.d_feat)],
                    "shift-equivariant court mismatch at t={t}, col={j}"
                );
            }
        }
        assert_eq!(session.sk_reads(), cfg.t_slots() as u64);

        // Round-trip BsgsSketchRecord encoding/decoding and exact noise certificate.
        let cert = srv.certify_exact_noise_l2(&w, BSGS_CERTIFIED_LIFETIME_CELLS).unwrap();
        assert!(cert.exact_l2_sq_max.unwrap() <= cert.l2_sq_bound);
        let rec = BsgsSketchRecord::new(srv.public, mask, sketch).unwrap();
        let encoded = rec.encode().unwrap();
        let decoded = BsgsSketchRecord::decode(&encoded).unwrap();
        assert_eq!(decoded.layer, rec.layer);
        assert_eq!(decoded.mask, rec.mask);
        assert_eq!(decoded.sketch.probes(), BSGS_SKETCH_TAU);
        assert!(!decoded.sketch.is_retired());
    }

    #[test]
    fn bsgs_subring_everyday80_all_64_slots_mtp_slices_noise_and_guardrails() {
        let cfg = BsgsSubringConfig::everyday80();
        assert!(cfg.is_production());
        assert_eq!((cfg.n, cfg.d_feat, cfg.t_slots(), cfg.b1, cfg.b2, cfg.z_bits, cfg.ell), (2048, 32, 64, 8, 4, 7, 9));
        assert_eq!(cfg.num_keys(), 12);
        assert_eq!(cfg.num_ksk_polys(), 108);

        // Verify generator g = 5^{32} mod 4096 fixes U = X^{32} and has exact order 32.
        let g = cfg.generator();
        let mut u_poly = vec![0u64; cfg.n];
        u_poly[cfg.d_feat] = 1;
        assert_eq!(tau(g, &u_poly), u_poly, "generator must fix U = X^32");
        assert_eq!(pow_mod_usize(g, cfg.d_feat, 2 * cfg.n), 1);
        assert_ne!(pow_mod_usize(g, cfg.d_feat / 2, 2 * cfg.n), 1);

        // Verify 50.5x (Everyday80) and 101.1x (Standard128) digit-NTT speedup over S4 R=8!
        let sp_ev80 = cfg.digit_ntt_speedup_vs_s4_r8(34_816);
        let sp_std128 = BsgsSubringConfig::standard128().digit_ntt_speedup_vs_s4_r8(34_816);
        assert!((50.0..=51.0).contains(&sp_ev80), "Everyday80 speedup={sp_ev80}");
        assert!((100.5..=101.6).contains(&sp_std128), "Standard128 speedup={sp_std128}");

        // Verify exact coherent MGF noise certificate on worst-case Bonsai-27B column (K=17408, |W|<=127).
        let bonsai_l2sq = 17_408u64 * 127 * 127;
        let cert_27b = cfg.noise_certificate(bonsai_l2sq, 26, BSGS_CERTIFIED_LIFETIME_CELLS).unwrap();
        assert_eq!(cert_27b.l2_sq_bound, 10_246_439_936);
        assert!(cert_27b.log2_fail_per_cell < -308.0, "per-cell={}", cert_27b.log2_fail_per_cell);
        assert!(cert_27b.log2_fail_union < -278.0, "union={}", cert_27b.log2_fail_union);
        assert!(cert_27b.msg_abs_max > 17_408 * 511 * 127, "10-bit L1 box must fit 1 limb at Delta=2^26");

        // Subring-secret guardrail: ANY secret supported only in L = F_q[U]/(U^T + 1) MUST be rejected!
        let mut full_s = vec![1i8; cfg.n];
        let full_u = vec![2i8; cfg.n];
        let full_v = vec![3i8; cfg.n];
        let mut subring_s = vec![0i8; cfg.n];
        for t in 0..cfg.t_slots() {
            subring_s[t * cfg.d_feat] = 1;
        }
        assert_eq!(
            BsgsSubringSession::from_secrets(&cfg, &CRS, [0xAA; 32], subring_s.clone(), full_u.clone(), full_v.clone()).err(),
            Some(StreamError::SecretReuse),
            "subring secret s in L must be rejected"
        );
        assert_eq!(
            BsgsSubringSession::from_secrets(&cfg, &CRS, [0xAA; 32], full_s.clone(), subring_s.clone(), full_v.clone()).err(),
            Some(StreamError::SecretReuse),
            "subring secret u in L must be rejected"
        );
        assert_eq!(
            BsgsSubringSession::from_secrets(&cfg, &CRS, [0xAA; 32], full_s.clone(), full_u.clone(), subring_s).err(),
            Some(StreamError::SecretReuse),
            "subring secret v in L must be rejected"
        );
        // Distinctness guardrail: `s == u` must also be rejected.
        full_s[0] = 2;
        assert_eq!(
            BsgsSubringSession::from_secrets(&cfg, &CRS, [0xAA; 32], full_u.clone(), full_u, full_v).err(),
            Some(StreamError::SecretReuse)
        );

        // Compile real Everyday80 n=2048 layer (K=96, N=64 -> 2 output blocks of 32 cols, 64 time slots!)
        // and exercise ALL T = 64 time slots as T_turns=16 x B_MTP=4 multiplicative slices with 10-bit i16 activations!
        let mut rng = SplitMix64::new(0xE80_64_32);
        let w = small_weight(96, 64, 127, &mut rng);
        let (srv, mask, sketch) =
            BsgsSubringServerLayer::setup_and_build_sketch(&cfg, &CRS, 7, &w, &SeedSource::OsEntropy).unwrap();
        assert_eq!(srv.public.delta_bits, 26);
        assert!(srv.public.delta_is_proth_aligned());
        assert_eq!(mask.a_pub.len(), 2);
        assert_eq!(sketch.probes(), 3);
        assert_eq!(sketch.row0_adjoint().len(), 3);
        assert_eq!(sketch.row0_adjoint()[0].len(), 108);

        let session = BsgsSubringSession::new(&cfg, &CRS, &SeedSource::OsEntropy).unwrap();
        let prestaged = srv.prestage_ksk(session.ksk()).unwrap();

        // Check multiplicative T = 16 turns x B_MTP = 4 rows = ALL 64 slots!
        for turn in 0..16 {
            let row_offset = turn * 4;
            let x16: Vec<i16> = (0..4 * w.k)
                .map(|_| ((rng.next_u64() % 1023) as i64 - 511) as i16)
                .collect();
            let (q, pending) = session.query_slice_i16(&srv.public, &x16, row_offset, 4).unwrap();
            let resp = srv.respond_slice(&w, &q, &prestaged).unwrap();
            let got = session
                .verify_and_decrypt_slice(pending, &srv.public, &resp, &mask, &sketch)
                .unwrap();
            let xi: Vec<i64> = x16.iter().map(|&v| v as i64).collect();
            let want: Vec<i64> = exact_int_gemm(&xi, &w.w, 4, w.k, w.n).into_iter().map(|v| v as i64).collect();
            assert_eq!(got, want, "Everyday80 64-slot decryption mismatch at turn={turn} (rows {row_offset}..{})", row_offset + 4);
        }
        assert_eq!(session.sk_reads(), 16);

        // Slot reuse MUST be rejected.
        let dummy_x = vec![1i8; w.k];
        assert_eq!(
            session.query_slice(&srv.public, &dummy_x, 7, 1).err(),
            Some(StreamError::SecretReuse)
        );

        // Verify cross-row cancelling tamper on a multi-row MTP slice is caught BEFORE any secret read (`sk_reads == 0`)!
        let sess_tamper = BsgsSubringSession::new(&cfg, &CRS, &SeedSource::OsEntropy).unwrap();
        let pre_t = srv.prestage_ksk(sess_tamper.ksk()).unwrap();
        let x_mtp: Vec<i8> = (0..4 * w.k).map(|i| ((i % 7) as i8) - 3).collect();
        let (q_t, pend_t) = sess_tamper.query_slice(&srv.public, &x_mtp, 20, 4).unwrap();
        let mut resp_t = srv.respond_slice(&w, &q_t, &pre_t).unwrap();
        // Inject delta = +1 on row 0 and delta = -1 on row 1 at the same column: equal-weight row sum would miss this!
        resp_t.b_star[5] = addq(resp_t.b_star[5], 1);
        resp_t.b_star[w.n + 5] = subq(resp_t.b_star[w.n + 5], 1);
        assert_eq!(
            sess_tamper.verify_and_decrypt_slice(pend_t, &srv.public, &resp_t, &mask, &sketch),
            Err(StreamReject::Direct)
        );
        assert_eq!(sess_tamper.sk_reads(), 0, "sk_reads MUST remain 0 on tampered MTP slice");
        assert!(sketch.is_retired(), "failed relation must retire sketch");

        // Verify shift-equivariant court H'_0 on wraparound slots t in {0, 7, 32, 63}.
        let h0_col0 = srv.extract_h0_col(0).unwrap();
        let h0_col33 = srv.extract_h0_col(33).unwrap();
        for &(col, ref h0) in &[(0usize, h0_col0), (33usize, h0_col33)] {
            for t in [0usize, 7, 32, 63] {
                let mut acc = 0u64;
                for (pidx, ksk_poly) in session.ksk().polys().enumerate() {
                    let c_sl = &h0[pidx * cfg.n..(pidx + 1) * cfg.n];
                    acc = addq(acc, dot_q_subring_shift_inv(c_sl, ksk_poly, cfg.d_feat, t));
                }
                assert_eq!(
                    acc,
                    prestaged.m_blocks[col / cfg.d_feat][t * cfg.d_feat + (col % cfg.d_feat)],
                    "Everyday80 shift-equivariant H'_0 mismatch at col={col}, t={t}"
                );
            }
        }
    }

    #[test]
    fn bsgs_subring_standard128_smoke_and_3probe_sketch() {
        let cfg = BsgsSubringConfig::standard128();
        assert!(cfg.is_production());
        assert_eq!((cfg.n, cfg.d_feat, cfg.t_slots()), (4096, 32, 128));

        let bonsai_l2sq = 17_408u64 * 127 * 127;
        let cert = cfg.noise_certificate(bonsai_l2sq, 26, BSGS_CERTIFIED_LIFETIME_CELLS).unwrap();
        assert_eq!(cert.l2_sq_bound, 20_212_106_240);
        assert!(cert.log2_fail_per_cell < -312.0);
        assert!(cert.log2_fail_union < -282.0);

        let mut rng = SplitMix64::new(0x57D_128_32);
        let w = small_weight(64, 32, 127, &mut rng);
        let (srv, mask, sketch) =
            BsgsSubringServerLayer::setup_and_build_sketch(&cfg, &CRS, 3, &w, &SeedSource::OsEntropy).unwrap();
        let session = BsgsSubringSession::new(&cfg, &CRS, &SeedSource::OsEntropy).unwrap();
        let prestaged = srv.prestage_ksk(session.ksk()).unwrap();

        // Check t=0, t=37, and tail 4-row MTP slice t=124..128 (maximum -X^n wraparound!).
        for &(row_offset, active_rows) in &[(0usize, 1usize), (37, 1), (124, 4)] {
            let x16: Vec<i16> = (0..active_rows * w.k)
                .map(|_| ((rng.next_u64() % 1023) as i64 - 511) as i16)
                .collect();
            let (q, pend) = session.query_slice_i16(&srv.public, &x16, row_offset, active_rows).unwrap();
            let resp = srv.respond_slice(&w, &q, &prestaged).unwrap();
            let got = session
                .verify_and_decrypt_slice(pend, &srv.public, &resp, &mask, &sketch)
                .unwrap();
            let xi: Vec<i64> = x16.iter().map(|&v| v as i64).collect();
            let want: Vec<i64> =
                exact_int_gemm(&xi, &w.w, active_rows, w.k, w.n).into_iter().map(|v| v as i64).collect();
            assert_eq!(got, want, "Standard128 decrypt mismatch at offset={row_offset}, rows={active_rows}");
        }
        assert_eq!(session.sk_reads(), 3);

        // Tamper on slot 120 must reject with sk_reads untouched!
        let (q_bad, pend_bad) = session.query_slice(&srv.public, &vec![2i8; w.k], 120, 1).unwrap();
        let mut resp_bad = srv.respond_slice(&w, &q_bad, &prestaged).unwrap();
        resp_bad.b_star[17] = addq(resp_bad.b_star[17], 1);
        assert_eq!(
            session.verify_and_decrypt_slice(pend_bad, &srv.public, &resp_bad, &mask, &sketch),
            Err(StreamReject::Direct)
        );
        assert_eq!(session.sk_reads(), 3, "sk_reads must not advance on tampered Standard128 reply");
        assert!(sketch.is_retired());
    }

    #[test]
    fn direct_and_packed_sketch_3probe_constant_time_and_per_row_checks() {
        let p = StreamParams::insecure_test(64);
        let mut rng = SplitMix64::new(0xC7_3B0B);
        let w = small_weight(32, 24, 7, &mut rng);

        // 1. DirectStreamSketch with tau = 3 constant-time path.
        let (dsrv, dmask) = StreamServerLayer::setup(&p, &CRS, 1, &w, 1).unwrap();
        let dsk = DirectStreamSketch::build_tau(&dsrv.public, &w, &SeedSource::OsEntropy, 3).unwrap();
        assert_eq!(dsk.probes(), 3);
        let dsess = StreamSession::new(&p, &CRS, 1, &SeedSource::OsEntropy).unwrap();
        let x1 = vec![2i8; 32];
        let (dq, dpend) = dsess.encrypt(&dsrv.public, &x1).unwrap();
        let (dresp, _, _) = dsrv.respond(&w, &dq, dsess.upload()).unwrap();
        assert_eq!(dsess.verify_and_decrypt(dpend, &dsrv.public, &dresp, &dmask, &dsk).unwrap(), clear_product(&x1, &w, 1));

        let dsess2 = StreamSession::new(&p, &CRS, 1, &SeedSource::OsEntropy).unwrap();
        let (dq2, dpend2) = dsess2.encrypt(&dsrv.public, &x1).unwrap();
        let (mut dresp2, _, _) = dsrv.respond(&w, &dq2, dsess2.upload()).unwrap();
        dresp2.b_star[0] = addq(dresp2.b_star[0], 1);
        assert_eq!(
            dsess2.verify_and_decrypt(dpend2, &dsrv.public, &dresp2, &dmask, &dsk),
            Err(StreamReject::Direct)
        );
        assert_eq!(dsess2.sk_reads(), 0);
        assert!(dsk.is_retired());

        // 2. PackedDirectStreamSketch with tau = 3 constant-time per-row path.
        let (psrv, pmask) = PackedStreamServerLayer::setup(&p, &CRS, 2, &w, 2, 32).unwrap();
        let psk = PackedDirectStreamSketch::build_tau(&psrv.public, &w, &SeedSource::OsEntropy, 3).unwrap();
        assert_eq!(psk.probes(), 3);
        let psess = StreamSession::new_single(&p, &CRS, &SeedSource::OsEntropy).unwrap();
        let x2 = vec![3i8; 2 * 32];
        let (pq, ppend) = psess.query_packed_rows(&psrv.public, &x2, 2).unwrap();
        let (presp, _, _) = psrv.respond_packed_rows(&w, &pq, &psess.upload()[0]).unwrap();
        assert_eq!(psess.verify_and_decrypt_packed(ppend, &psrv.public, &presp, &pmask, &psk).unwrap(), clear_product(&x2, &w, 2));

        let psess2 = StreamSession::new_single(&p, &CRS, &SeedSource::OsEntropy).unwrap();
        let (pq2, ppend2) = psess2.query_packed_rows(&psrv.public, &x2, 2).unwrap();
        let (mut presp2, _, _) = psrv.respond_packed_rows(&w, &pq2, &psess2.upload()[0]).unwrap();
        presp2.b_star[w.n + 3] = addq(presp2.b_star[w.n + 3], 1);
        assert_eq!(
            psess2.verify_and_decrypt_packed(ppend2, &psrv.public, &presp2, &pmask, &psk),
            Err(StreamReject::Direct)
        );
        assert_eq!(psess2.sk_reads(), 0);
        assert!(psk.is_retired());
    }

    #[test]
    fn retired_stream_sketches_immediately_zeroize_probe_secrets() {
        let p = StreamParams::insecure_test(64);
        let mut rng = SplitMix64::new(0xF17D_0001);
        let w = small_weight(32, 24, 7, &mut rng);

        // 1. DirectStreamSketch: non-zero live probes -> immediate heap zeroization upon 1-ulp tamper!
        let (dsrv, _) = StreamServerLayer::setup(&p, &CRS, 11, &w, 1).unwrap();
        let dsk = DirectStreamSketch::build_tau(&dsrv.public, &w, &SeedSource::OsEntropy, 3).unwrap();
        let d_bytes = dsk.state_bytes();
        {
            let g = dsk.probes_inner.read().unwrap();
            assert!(g.rho_seed.iter().any(|&b| b != 0));
            assert!(g.rho.iter().flatten().any(|&v| v != 0));
            assert!(g.u.iter().flatten().any(|&v| v != 0));
            assert!(g.c.iter().flatten().flatten().any(|&v| v != 0));
        }
        let dsess = StreamSession::new(&p, &CRS, 1, &SeedSource::OsEntropy).unwrap();
        let x1 = vec![2i8; 32];
        let (dq, dpend) = dsess.encrypt(&dsrv.public, &x1).unwrap();
        let (dresp, _, _) = dsrv.respond(&w, &dq, dsess.upload()).unwrap();
        let mut bad_d = dresp.b_star.clone();
        bad_d[0] = addq(bad_d[0], 1);
        assert!(!dsk.verify_row(&dsrv.public, dpend.centered(), &bad_d, &dsess.upload()[0]));
        assert!(dsk.is_retired());
        assert_eq!(dsk.probes(), 3);
        assert_eq!(dsk.state_bytes(), d_bytes);
        {
            let g = dsk.probes_inner.read().unwrap();
            assert!(g.rho_seed.iter().all(|&b| b == 0), "DirectStreamSketch rho_seed must be zeroized on retire");
            assert!(g.rho.iter().flatten().all(|&v| v == 0), "DirectStreamSketch rho must be zeroized on retire");
            assert!(g.u.iter().flatten().all(|&v| v == 0), "DirectStreamSketch u must be zeroized on retire");
            assert!(g.c.iter().flatten().flatten().all(|&v| v == 0), "DirectStreamSketch c must be zeroized on retire");
        }
        assert!(!dsk.verify_row(&dsrv.public, dpend.centered(), &dresp.b_star, &dsess.upload()[0]));

        // 2. PackedDirectStreamSketch: immediate heap zeroization upon 1-ulp tamper!
        let (psrv, _) = PackedStreamServerLayer::setup(&p, &CRS, 12, &w, 2, 32).unwrap();
        let psk = PackedDirectStreamSketch::build_tau(&psrv.public, &w, &SeedSource::OsEntropy, 3).unwrap();
        let p_bytes = psk.state_bytes();
        {
            let g = psk.probes_inner.read().unwrap();
            assert!(g.rho.iter().flatten().any(|&v| v != 0));
            assert!(g.u.iter().flatten().any(|&v| v != 0));
            assert!(g.c_rows.iter().flatten().flatten().flatten().any(|&v| v != 0));
        }
        let psess = StreamSession::new_single(&p, &CRS, &SeedSource::OsEntropy).unwrap();
        let x2 = vec![3i8; 2 * 32];
        let (pq, ppend) = psess.query_packed_rows(&psrv.public, &x2, 2).unwrap();
        let (presp, _, _) = psrv.respond_packed_rows(&w, &pq, &psess.upload()[0]).unwrap();
        let mut bad_p = presp.b_star.clone();
        bad_p[0] = addq(bad_p[0], 1);
        assert!(!psk.verify_packed(&psrv.public, ppend.centered(), &bad_p, &psess.upload()[0]));
        assert!(psk.is_retired());
        assert_eq!(psk.probes(), 3);
        assert_eq!(psk.state_bytes(), p_bytes);
        {
            let g = psk.probes_inner.read().unwrap();
            assert!(g.rho.iter().flatten().all(|&v| v == 0), "PackedDirectStreamSketch rho must be zeroized on retire");
            assert!(g.u.iter().flatten().all(|&v| v == 0), "PackedDirectStreamSketch u must be zeroized on retire");
            assert!(
                g.c_rows.iter().flatten().flatten().flatten().all(|&v| v == 0),
                "PackedDirectStreamSketch c_rows must be zeroized on retire"
            );
        }
        assert!(!psk.verify_packed(&psrv.public, ppend.centered(), &presp.b_star, &psess.upload()[0]));

        // 3. BsgsSubringSketch: immediate heap zeroization upon 1-ulp tamper + retired BsgsSketchRecord roundtrip!
        let bcfg = BsgsSubringConfig::insecure_test(64, 16, 4, 4).unwrap();
        let bw = small_weight(16, 16, 7, &mut rng);
        let (bsrv, bmask, bsk) =
            BsgsSubringServerLayer::setup_and_build_sketch(&bcfg, &CRS, 13, &bw, &SeedSource::OsEntropy).unwrap();
        let b_bytes = bsk.state_bytes();
        {
            let g = bsk.probes_inner.read().unwrap();
            assert!(g.rho.iter().flatten().any(|&v| v != 0));
            assert!(g.u.iter().flatten().any(|&v| v != 0));
            assert!(g.c0.iter().flatten().flatten().any(|&v| v != 0));
        }
        let bsess = BsgsSubringSession::new(&bcfg, &CRS, &SeedSource::OsEntropy).unwrap();
        let bpre = bsrv.prestage_ksk(bsess.ksk()).unwrap();
        let bx = vec![1i8; 16];
        let (bq, bpend) = bsess.query_slice(&bsrv.public, &bx, 0, 1).unwrap();
        let bresp = bsrv.respond_slice(&bw, &bq, &bpre).unwrap();
        let mut bad_b = bresp.b_star.clone();
        bad_b[0] = addq(bad_b[0], 1);
        assert!(!bsk.verify_slice(&bsrv.public, 0, 1, &bpend.b_packed, &bad_b, bsess.ksk()));
        assert!(bsk.is_retired());
        assert_eq!(bsk.probes(), BSGS_SKETCH_TAU);
        assert_eq!(bsk.state_bytes(), b_bytes);
        {
            let g = bsk.probes_inner.read().unwrap();
            assert!(g.rho.iter().flatten().all(|&v| v == 0), "BsgsSubringSketch rho must be zeroized on retire");
            assert!(g.u.iter().flatten().all(|&v| v == 0), "BsgsSubringSketch u must be zeroized on retire");
            assert!(
                g.c0.iter().flatten().flatten().all(|&v| v == 0),
                "BsgsSubringSketch c0 must be zeroized on retire"
            );
        }
        assert!(!bsk.verify_slice(&bsrv.public, 0, 1, &bpend.b_packed, &bresp.b_star, bsess.ksk()));
        let rec_retired = BsgsSketchRecord { layer: bsrv.public, mask: bmask, sketch: bsk };
        let rec_bytes = rec_retired.encode().unwrap();
        let rec_decoded = BsgsSketchRecord::decode(&rec_bytes).unwrap();
        assert!(rec_decoded.sketch.is_retired());
    }

    #[test]
    fn secrets_related_ntt_matches_bruteforce_and_runs_sub20ms_at_n4096() {
        use std::time::Instant;

        let mut rng = SplitMix64::new(0x5EC4_E750);
        let apply_galois_shift = |a: &[i8], g: usize, c: usize, sign: i8| -> Vec<i8> {
            let n = a.len();
            let two_n = 2 * n;
            let mut out = vec![0i8; n];
            for (i, &v) in a.iter().enumerate() {
                let e = (i * g + c) % two_n;
                if e < n {
                    out[e] = v * sign;
                } else {
                    out[e - n] = -(v * sign);
                }
            }
            out
        };

        // 1. 100% parity against brute-force across n in {8, 16, 32, 64}:
        //    zero, monomial, sparse, periodic/subring (`1 + 2 X^2 + 3 X^4`), and dense CBD,
        //    covering positive (`b = +- X^c tau_g(a)`) and same-histogram negative pairs!
        for n in [8usize, 16, 32, 64] {
            let zero = vec![0i8; n];
            assert_eq!(secrets_related(&zero, &zero), secrets_related_bruteforce(&zero, &zero));

            // Monomial pairs
            let mut m0 = vec![0i8; n];
            let mut m1 = vec![0i8; n];
            m0[1] = 5;
            m1[n - 2] = -5;
            assert!(secrets_related(&m0, &m1));
            assert_eq!(secrets_related(&m0, &m1), secrets_related_bruteforce(&m0, &m1));
            m1[n - 2] = -4;
            assert!(!secrets_related(&m0, &m1));
            assert_eq!(secrets_related(&m0, &m1), secrets_related_bruteforce(&m0, &m1));

            // Periodic / subring polynomial `a` in Z[X^4] (periodic invariant sequence V!)
            let mut sub = vec![0i8; n];
            sub[0] = 1;
            sub[4 % n] = 3;
            if n >= 8 {
                sub[4] = 2;
                sub[n / 2] = -3;
            }
            for &g in &[1usize, 3, 5, 2 * n - 5, 2 * n - 1] {
                for &c in &[0usize, 1, n / 2, n, 2 * n - 1] {
                    for &sgn in &[1i8, -1] {
                        let b = apply_galois_shift(&sub, g, c, sgn);
                        assert!(secrets_related(&sub, &b), "periodic positive failed n={n} g={g} c={c} sgn={sgn}");
                        assert_eq!(secrets_related(&sub, &b), secrets_related_bruteforce(&sub, &b));
                    }
                }
            }

            // Sparse & dense random positive + same-histogram negative cases
            for trial in 0..12 {
                let a: Vec<i8> = (0..n)
                    .map(|_| {
                        if trial < 4 {
                            if rng.next_u64() % 4 == 0 {
                                ((rng.next_u64() % 15) as i8) - 7
                            } else {
                                0
                            }
                        } else {
                            ((rng.next_u64() % 17) as i8) - 8
                        }
                    })
                    .collect();
                let g = ((rng.next_u64() as usize) % n) * 2 + 1;
                let c = (rng.next_u64() as usize) % (2 * n);
                let sgn = if rng.next_u64() & 1 == 0 { 1i8 } else { -1 };
                let b_pos = apply_galois_shift(&a, g, c, sgn);
                assert_eq!(
                    secrets_related(&a, &b_pos),
                    secrets_related_bruteforce(&a, &b_pos),
                    "positive mismatch n={n} trial={trial}"
                );
                assert!(secrets_related(&a, &b_pos));

                // Same-histogram negative perturbation (swap two distinct entries to bypass histogram prefilter!)
                let mut b_neg = b_pos.clone();
                b_neg.swap(0, 1);
                b_neg.swap(2, n - 1);
                assert_eq!(
                    secrets_related(&a, &b_neg),
                    secrets_related_bruteforce(&a, &b_neg),
                    "same-histogram negative mismatch n={n} trial={trial}"
                );

                // Independent random negative
                let b_ind: Vec<i8> = (0..n).map(|_| ((rng.next_u64() % 17) as i8) - 8).collect();
                assert_eq!(
                    secrets_related(&a, &b_ind),
                    secrets_related_bruteforce(&a, &b_ind),
                    "independent mismatch n={n} trial={trial}"
                );
            }
        }

        // 2. Dense CBD `n = 4096` (`nnz > 3000`) positive + same-histogram negative benchmark (< 50 ms)!
        let n = 4096usize;
        let _ = NttQ::for_degree(n); // warm cached NTT table before timing
        let a_4096: Vec<i8> = (0..n)
            .map(|_| {
                let u = rng.next_u64() as u32;
                let ones = (u & 0xff).count_ones() as i8;
                let minus = ((u >> 8) & 0xff).count_ones() as i8;
                ones - minus
            })
            .collect();
        let nnz_4096 = a_4096.iter().filter(|&&v| v != 0).count();
        assert!(nnz_4096 > 2800, "dense CBD(8) at n=4096 must have > 2800 nonzeros, got {nnz_4096}");
        let b_pos_4096 = apply_galois_shift(&a_4096, 5793, 6117, -1);
        let mut b_neg_4096 = b_pos_4096.clone();
        b_neg_4096.swap(13, 1029);
        b_neg_4096.swap(77, 3331);

        let t0 = Instant::now();
        assert!(secrets_related(&a_4096, &b_pos_4096), "n=4096 positive Galois+shift must match");
        assert!(!secrets_related(&a_4096, &b_neg_4096), "n=4096 same-histogram negative must reject");
        let elapsed_ms = t0.elapsed().as_secs_f64() * 1e3;
        eprintln!("secrets_related O(n log n) n=4096 (nnz={nnz_4096}): pos+neg={elapsed_ms:.3} ms");
        assert!(
            elapsed_ms < 50.0,
            "O(n log n) secrets_related at n=4096 took {elapsed_ms:.2} ms (exceeded 50 ms budget)"
        );
    }
}
