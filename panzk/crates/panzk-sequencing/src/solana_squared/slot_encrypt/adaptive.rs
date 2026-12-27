// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compact loss-free adaptive-opening wrap (`Mode::RomCompact`) for Construction S.
//!
//! ### Why `Rom48` spent 48 B/member and why naive 1-bit rounding (`du_wrap = 1`) fails
//!
//! `Mode::Rom48` spent 48 B/member (`8,240 B` ciphertext overhead at `N = 128`):
//! 1. `32 B` to encrypt a chosen 128-bit ROM seed `r_i` at 2 bits per ring coefficient
//!    (`compress(dot + flood + (q/2)*bit, q, 2)`), plus
//! 2. `16 B` to mask an 8-lane `Exact128` share `w_i = H(dom, id, i, r_i) XOR s_i`.
//!
//! Naive 1-bit rounding of a *chosen* bit (`compress(dot + flood + (q/2)*bit, q, 1)`) has
//! zero worst-case margin (`q/4 - q/4 = 0`): whenever `<u_i, r>_h mod q` falls near `q/4` or
//! `3q/4`, a tiny flood perturbation flips the transmitted bit with ~50% error probability.
//!
//! ### Two insights breaking `8,240 B -> 3,536 B` (`10 B/member`, `< 2^-249` wrap failure)
//!
//! 1. **Exact Zero-Bias Multi-Bit Peikert KEM Reconciliation over `Z_{8q}` (`B = 2, C = 1`):**
//!    Because `r_i in {0, 1}^128` is a *random* ROM seed rather than an external chosen payload,
//!    the sender randomizes each coordinate via `x_bar = 8 * x + beta in Z_{8q}` (`x in Z_q`,
//!    `beta <- {0..7}` from the deterministic tape XOF) and computes `idx = floor(x_bar / q)`
//!    in `{0..7}`:
//!    - Wire reconciliation hint: `h = idx & 1` (`1` bit sent on the wire).
//!    - Extracted seed chunk: `k_2 = (idx >> 1) & 3` (`2` bits of `r_i`, `0` bits on the wire).
//!    Because `(x, beta) |-> 8*x + beta` is a bijection `Z_q x {0..7} -> Z_{8q}`, each of the
//!    8 pairs `(k_2, h)` has exact fiber size `q`: `r_i` is **exactly uniform on `{0, 1}^128`
//!    and statistically independent of the 8-byte wire hint** (`0` bias, `128.000` bits of
//!    conditional min-entropy). Across `64` coordinates, `8 B` of wire hints extract `128` bits
//!    of `r_i`, and centered `Z_{16q}` Voronoi reconciliation recovers `k_2` whenever
//!    `|E_h| <= floor((q - 7) / 16)`.
//!
//! 2. **Stride-4 Polyphase Parseval Spectral Norm Bound on Sliced Hint-MLWE (`m = 64`):**
//!    Evaluating `<u_i, r>` on the `64` stride-4 coefficients `{4*h : 0 <= h < 64}` decomposes
//!    each `256 x 256` negacyclic Toeplitz block `P_{stride 4} M_{256}(z)` (`||z||_inf <= 4`)
//!    into four horizontal `64 x 64` negacyclic blocks over `R[Y]/(Y^64 + 1)`, giving the exact
//!    tight operator-norm bound:
//!    `s_1(P_{stride 4} M_{256}(z)) <= sqrt(4) * (4 / sin(pi / 128)) = 325.982051`.
//!    The bound is attained (by the all-`+4` key among others), so it cannot be lowered.
//!    Using `COMPACT_L_EFF = 327.0` leaves the flooding variance that remains after the
//!    leakage of all `N` members at least `1.4 * 10^5 x` above `eta_{2^-128}(Z^64)^2` at
//!    `N = 16`, growing linearly in `N` (`1.1 * 10^6 x` at `N = 128`), in `Lemma CSR`, while
//!    cutting flooding std by `3.13x`. Together with `14`-bit `c_1` at rank 5 (`+160 B` once across the whole committee)
//!    and a `2 B` `GF(2^16)` ROM-masked ramp share `w_i = H_16(dom, id, i, r_i) XOR share_i`
//!    plus a hashed 256-bit AEAD key `K_aead = H_key(dom, id, tau)`, `Mode::RomCompact` achieves:
//!    - **`10 B/member`** wraps (`8 B` reconciliation hint + `2 B` ROM-masked `GF(2^16)` share);
//!    - **`3,536 B`** total ciphertext overhead at `N = 128` (`7,376 B` at `N = 512`;
//!      `22,736 B` at `N = 2,048`), with a **`32 B`** compact seed tape in `B[n+2]`;
//!    - **`18.63 sigma`** worst-admitted-key (`||z||_inf = 4`) decoding margin at rank 5 across
//!      all `N in [1, 2048]` (`< 2^-254` per coordinate, **`< 2^-248`** per member wrap;
//!      **`25.62 sigma` / `< 2^-472`** for honest keys);
//!    - **Loss-free sequential adaptive-opening ROM security** (`O(N * q_H)`, zero `C(N, |O|)`
//!      guessing loss) with 256-bit seed privacy up to `|C_end u O*| <= t - 16` (`70` shares at
//!      `N = 128, t = 86`, covering `f = 42` corruptions + all `28` worst-case Reed-Solomon twin
//!      challenge agreements) and `>= 128`-bit ROM seed min-entropy all the way up to `t - 8`
//!      (`78` shares at `N = 128, t = 86`).

use super::{
    Hash, Mode, Setup, read,
    ring::{D, Poly},
    wire::unpack,
    xof,
};

/// Ring stride between evaluated wrap coordinates (`256 / 4 = 64` coordinates).
pub const COMPACT_STRIDE: usize = 4;
/// Number of strided coordinates evaluated per member in `Mode::RomCompact`.
pub const COMPACT_COORDS: usize = D / COMPACT_STRIDE;
/// Reconciled per-member ROM seed length in bytes (`64 * 2 = 128` bits).
pub const COMPACT_SEED_BYTES: usize = 16;
/// Per-member wire reconciliation hint length in bytes (`64 * 1 = 64` bits).
pub const COMPACT_HINT_BYTES: usize = COMPACT_COORDS / 8;
/// Per-member ROM-masked `GF(2^16)` ramp share length in bytes.
pub const COMPACT_SHARE_BYTES: usize = 2;
/// Total per-member wrap size in `Mode::RomCompact` (`8 + 2 = 10` bytes).
pub const COMPACT_WRAP_BYTES: usize = COMPACT_HINT_BYTES + COMPACT_SHARE_BYTES;
/// Deterministic dither coin bytes per member (`64 * 3 = 192` bits = `24` bytes).
pub const COMPACT_DITHER_BYTES: usize = (COMPACT_COORDS * 3) / 8;

/// Provable stride-4 polyphase operator-norm factor (`> 2 * 4 / sin(pi / 128) = 325.982051`,
/// a bound some admitted keys attain), leaving at least `1.4e5 x eta_{2^-128}(Z^64)^2` of
/// flooding variance after the leakage of all members at every `16 <= N <= 2048`.
pub const COMPACT_L_EFF: f64 = 327.0;

/// Bits per coefficient of `c_1` for a given `(Setup, Mode)`.
/// `Mode::RomCompact` adds 1 bit to `c_1` (`+160 B` once at rank 5, saving `38 B * N = 4,864 B`
/// at `N = 128`) so `Z_{8q}` 2-bit-per-coordinate reconciliation exceeds `18.6 sigma` (`< 2^-248`)
/// even for the pathological all-`+-4` worst admitted key.
pub(crate) fn c1_bits(setup: &Setup, mode: Mode) -> usize {
    match mode {
        Mode::RomCompact => setup.du + 1,
        Mode::Ramp | Mode::Exact128 | Mode::Rom48 => setup.du,
    }
}

/// Flooding Gaussian standard deviation for `Mode::RomCompact` (`m = 64`, stride 4).
pub(crate) fn compact_flood_std(n: usize, k: usize) -> f64 {
    let sender_std = 15.9 / libm::sqrt(std::f64::consts::TAU);
    sender_std * libm::sqrt((n * 2 * k) as f64) * COMPACT_L_EFF
}

/// Evaluate `<left, right>` in `R_q^k` (`R_q = Z_q[X]/(X^256 + 1)`) at the `64` stride-4
/// positions `0, 4, 8, ..., 252`.
pub(crate) fn inner_stride4(left: &[Poly], right: &[Poly]) -> [i64; COMPACT_COORDS] {
    let mut out = [0i64; COMPACT_COORDS];
    for (p, r) in left.iter().zip(right) {
        let mut row = [0i32; 2 * D];
        for i in 0..D {
            row[D - 1 - i] = r[i];
            row[2 * D - 1 - i] = -r[i];
        }
        for (h, v) in out.iter_mut().enumerate() {
            let start = D - 1 - COMPACT_STRIDE * h;
            for i in 0..D {
                *v += p[i] as i64 * row[start + i] as i64;
            }
        }
    }
    out
}

/// Exact zero-bias `(B = 2, C = 1)` Peikert reconciliation seal on a single coordinate in `Z_q`.
///
/// Maps `(x_mod_q in [0, q), beta3 in [0, 8))` bijectively to `x_bar = 8 * x_mod_q + beta3 in [0, 8q)`,
/// returning `(hint1 in {0, 1}, seed2 in {0, 1, 2, 3})`. Every `(seed2, hint1)` pair has exact
/// fiber cardinality `q`, so `seed2` is uniformly distributed and independent of `hint1`.
#[inline]
pub fn reconcile_seal_coord(x: i64, beta3: u8, q: i32) -> (u8, u8) {
    debug_assert!(beta3 < 8);
    let q64 = q as i64;
    let x_can = x.rem_euclid(q64);
    let x_bar = 8 * x_can + (beta3 as i64);
    let idx = (x_bar / q64) as u8;
    let hint1 = idx & 1;
    let seed2 = (idx >> 1) & 3;
    (hint1, seed2)
}

/// Centered `Z_{16q}` Voronoi reconciliation open on a single coordinate in `Z_q`.
///
/// Given `y` with `y == x + e (mod q)` and `hint1 in {0, 1}`, recovers `seed2 in {0, 1, 2, 3}`
/// with probability 1 whenever `|e| <= floor((q - 7) / 16)`.
#[inline]
pub fn reconcile_open_coord(y: i64, hint1: u8, q: i32) -> u8 {
    debug_assert!(hint1 <= 1);
    let q64 = q as i64;
    let y_can = y.rem_euclid(q64);
    let w = (16 * y_can + 8 - 2 * (hint1 as i64) * q64 + q64).rem_euclid(16 * q64);
    ((w / (4 * q64)) & 3) as u8
}

/// The largest `|e|` at which [`reconcile_open_coord`] reads what [`reconcile_seal_coord`] wrote, at every `x` and `beta3`: `floor((q - 7) / 16)`.
pub const fn reconcile_radius(q: i32) -> i64 {
    (q as i64 - 7) / 16
}

/// Reconcile 64 strided coordinates on the sender side into an 8-byte wire hint and
/// a 16-byte (128-bit) unbiased ROM seed `r_seed`.
pub(crate) fn reconcile_seal_64(
    dot: &[i64; COMPACT_COORDS],
    flood: &[i32; COMPACT_COORDS],
    dither24: &[u8; COMPACT_DITHER_BYTES],
    q: i32,
) -> ([u8; COMPACT_HINT_BYTES], [u8; COMPACT_SEED_BYTES]) {
    let mut hint_bytes = [0u8; COMPACT_HINT_BYTES];
    let mut r_seed = [0u8; COMPACT_SEED_BYTES];
    for (h, beta) in unpack(dither24, 3).take(COMPACT_COORDS).enumerate() {
        let (hint1, seed2) = reconcile_seal_coord(dot[h] + flood[h] as i64, beta as u8, q);
        hint_bytes[h / 8] |= hint1 << (h % 8);
        r_seed[h / 4] |= seed2 << (2 * (h % 4));
    }
    (hint_bytes, r_seed)
}

/// Reconcile 64 strided coordinates on the receiver side from `<c_1, z_i>` and the 8-byte
/// wire hint into the 16-byte (128-bit) ROM seed `r_seed`.
pub(crate) fn reconcile_open_64(
    dot: &[i64; COMPACT_COORDS],
    hint_bytes: &[u8; COMPACT_HINT_BYTES],
    q: i32,
) -> [u8; COMPACT_SEED_BYTES] {
    let mut r_seed = [0u8; COMPACT_SEED_BYTES];
    for (h, &dot_h) in dot.iter().enumerate() {
        let hint1 = (hint_bytes[h / 8] >> (h % 8)) & 1;
        let seed2 = reconcile_open_coord(dot_h, hint1, q);
        r_seed[h / 4] |= seed2 << (2 * (h % 4));
    }
    r_seed
}

/// Expand the `t` degree-`< t` `GF(2^16)` polynomial evaluation words at `N+1 ..= N+t`
/// from the 32-byte master seed `tape` (`16` seed words + `t - 16` domain-separated mask words).
pub(crate) fn rom_compact_poly_words(domain: &Hash, id: &Hash, tape: &[u8], t: usize) -> Vec<u16> {
    debug_assert_eq!(tape.len(), 32);
    debug_assert!(t >= 16);
    let mut full = Vec::with_capacity(t);
    for chunk in tape.as_chunks::<2>().0 {
        full.push(u16::from_le_bytes(*chunk));
    }
    let extra = t - full.len();
    let mut mask_rng = xof(&[b"srpw/1/rom-compact/poly", domain, id, tape]);
    for _ in 0..extra {
        full.push(u16::from_le_bytes(read(&mut mask_rng)));
    }
    full
}

/// Random-oracle `GF(2^16)` share mask `H_16("srpw/1/rom-compact/wrap", domain, id, member, r_seed)`.
pub(crate) fn rom_compact_wrap_mask(
    domain: &Hash,
    id: &Hash,
    member: usize,
    r_seed: &[u8; COMPACT_SEED_BYTES],
) -> u16 {
    u16::from_le_bytes(read(&mut xof(&[
        b"srpw/1/rom-compact/wrap",
        domain,
        id,
        &(member as u32).to_le_bytes(),
        r_seed,
    ])))
}

/// Random-oracle 256-bit AEAD key derivation `H_key("srpw/1/rom-compact/key", domain, id, tape)`.
///
/// Hashing `tape` with `(domain, id)` turns `>= 128` bits of Vandermonde min-entropy in `tape`
/// (which holds for all `|C_end u O*| <= t - 8`) into a uniform 256-bit ChaCha20-Poly1305 key
/// whenever the adversary has not queried `tape` directly.
pub(crate) fn rom_compact_aead_key(domain: &Hash, id: &Hash, tape: &[u8]) -> [u8; 32] {
    read(&mut xof(&[b"srpw/1/rom-compact/key", domain, id, tape]))
}

/// Exact analytical noise margin and Gaussian failure-tail report for `Mode::RomCompact`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct CompactMargin {
    /// Deterministic zero-error threshold `floor((q - 7) / 16)`.
    pub threshold: i64,
    /// Combined standard deviation `sqrt(flood^2 + rounding^2 + cross^2)`.
    pub total_std: f64,
    /// `threshold / total_std` in standard deviations.
    pub sigma_margin: f64,
    /// `log2(erfc(sigma_margin / sqrt(2)))` two-sided Gaussian failure bound per coordinate.
    pub per_coord_log2_err: f64,
    /// Union bound over all 64 strided coordinates of one member's wrap (requires no independence
    /// across coordinates, covering correlated `z_i = (+4, ..., +4)` worst-case keys).
    pub per_member_log2_err: f64,
}

/// Compute the analytical decoding margin of `Mode::RomCompact` for a member key whose
/// coefficients have second moment `key_variance` (`8.0 / 3.0` for honest 3-ternary-mask keys;
/// `16.0` for the worst key admitted by the registration proof, `||z_i||_inf = 4`).
pub fn compact_margin(setup: &Setup, key_variance: f64) -> CompactMargin {
    let q_f = setup.ring.q as f64;
    let k_f = setup.k as f64;
    let d_f = D as f64;
    let du_c1 = c1_bits(setup, Mode::RomCompact);
    let sender = 15.9 / libm::sqrt(std::f64::consts::TAU);
    let flood = compact_flood_std(setup.n, setup.k);
    let rounding =
        q_f / ((1u64 << du_c1) as f64) / libm::sqrt(12.0) * libm::sqrt(k_f * d_f * key_variance);
    let cross = libm::sqrt(2.0 * k_f * d_f * key_variance) * sender;
    let total_std = libm::sqrt(flood * flood + rounding * rounding + cross * cross);
    let threshold = reconcile_radius(setup.ring.q);
    let sigma_margin = (threshold as f64) / total_std;
    let tail = libm::erfc(sigma_margin / std::f64::consts::SQRT_2);
    let per_coord_log2_err = if tail > 0.0 {
        libm::log2(tail)
    } else {
        // Asymptotic Mills-ratio upper bound erfc(z/sqrt(2)) <= sqrt(2/pi)/z * exp(-z^2/2)
        // for z > 37 where IEEE-754 f64 underflows to 0.
        let ln_upper = 0.5 * libm::log(2.0 / std::f64::consts::PI)
            - libm::log(sigma_margin)
            - 0.5 * sigma_margin * sigma_margin;
        ln_upper / std::f64::consts::LN_2
    };
    let per_member_log2_err = per_coord_log2_err + libm::log2(COMPACT_COORDS as f64);
    CompactMargin {
        threshold,
        total_std,
        sigma_margin,
        per_coord_log2_err,
        per_member_log2_err,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::{Error, ring::Ring};

    #[test]
    fn z8q_fiber_is_exact_zero_bias_and_boundary_exact() {
        // 1. Exhaustive zero-bias fiber check on odd primes: every (seed2, hint1) in {0..3} x {0, 1}
        // occurs on EXACTLY q of the 8*q uniform (x, beta) pairs.
        for q in [17i32, 257, 521] {
            let mut counts = [[0usize; 2]; 4];
            for x in 0..q as i64 {
                for beta in 0..8u8 {
                    let (h1, s2) = reconcile_seal_coord(x, beta, q);
                    counts[s2 as usize][h1 as usize] += 1;
                }
            }
            for row in &counts {
                for &cnt in row {
                    assert_eq!(cnt, q as usize);
                }
            }
        }

        // 2. Exact Voronoi boundary recovery across all three Construction S primes.
        for bits in [25, 26, 27] {
            let q = Ring::new(bits).q;
            let emax = (q as i64 - 7) / 16;
            let mut state = 0x9e37_79b9_7f4a_7c15u64 ^ (bits as u64);
            for _ in 0..4_000 {
                state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
                let x = (state % (q as u64)) as i64;
                let beta = ((state >> 32) & 7) as u8;
                let (h1, s2) = reconcile_seal_coord(x, beta, q);
                for err in [-emax, -emax + 1, -emax / 3, 0, emax / 3, emax - 1, emax] {
                    let got = reconcile_open_coord(x + err, h1, q);
                    assert_eq!(got, s2, "q={q}, x={x}, beta={beta}, err={err}");
                }
            }
        }
    }

    #[test]
    fn stride4_inner_matches_full_ring_transform() {
        for bits in 24..=27 {
            let ring = Ring::new(bits);
            let p0: Poly = std::array::from_fn(|i| (ring.q - 17 * i as i32 - 3).rem_euclid(ring.q));
            let p1: Poly = std::array::from_fn(|i| (29 * i as i32 + 5).rem_euclid(ring.q));
            let r0: Poly = std::array::from_fn(|i| (i as i32 % 7) - 3);
            let r1: Poly = std::array::from_fn(|i| ((3 * i) as i32 % 9) - 4);
            let stride_vals = inner_stride4(&[p0, p1], &[r0, r1]);
            // Compare against full prefix inner() at 0, 4, ..., 124 and direct negacyclic convolution at 0..256.
            let mut full = [0i64; D];
            for (p, r) in [(&p0, &r0), (&p1, &r1)] {
                for i in 0..D {
                    for j in 0..D {
                        let sign = if i + j < D { 1 } else { -1 };
                        full[(i + j) % D] += p[i] as i64 * r[j] as i64 * sign;
                    }
                }
            }
            for (h, &got) in stride_vals.iter().enumerate() {
                assert_eq!(got, full[COMPACT_STRIDE * h], "bits={bits}, h={h}");
            }
        }
    }

    #[test]
    fn polyphase_spectral_bound_and_worst_key_margins_exceed_target() {
        let exact_polyphase_s1 = 2.0 * (4.0 / libm::sin(std::f64::consts::PI / 128.0));
        assert!(
            COMPACT_L_EFF > exact_polyphase_s1 + 1.0,
            "COMPACT_L_EFF={} must strictly exceed {}",
            COMPACT_L_EFF,
            exact_polyphase_s1
        );

        // At the specified rank 5, even the worst admitted key (||z||_inf = 4, key_variance = 16.0)
        // exceeds 18.6 sigma (per-member wrap failure < 2^-248, well below 2^-128) at every
        // committee boundary in 1..=2048.
        for n in [16, 128, 129, 256, 257, 512, 513, 1024, 1025, 2048] {
            let s = Setup::new([0; 32], n).unwrap();
            let worst = compact_margin(&s, 16.0);
            let honest = compact_margin(&s, 8.0 / 3.0);
            assert!(
                worst.sigma_margin >= 18.6 && worst.per_member_log2_err <= -248.0,
                "n={n}: worst={worst:?}"
            );
            assert!(
                honest.sigma_margin >= 25.5 && honest.per_member_log2_err <= -470.0,
                "n={n}: honest={honest:?}"
            );
        }
    }

    /// The stride-4 operator `r -> (z * r)[0, 4, .., 252]` as a `64 x 256` real matrix.
    fn stride4_matrix(z: &Poly) -> Vec<Vec<f64>> {
        (0..COMPACT_COORDS)
            .map(|h| {
                (0..D)
                    .map(|j| {
                        let pos = COMPACT_STRIDE * h;
                        if j <= pos {
                            z[pos - j] as f64
                        } else {
                            -(z[D + pos - j] as f64)
                        }
                    })
                    .collect()
            })
            .collect()
    }

    /// Largest singular value by power iteration on `M M^T`.
    fn spectral_norm(m: &[Vec<f64>]) -> f64 {
        let rows = m.len();
        let cols = m[0].len();
        let mut v: Vec<f64> = (0..rows).map(|i| 1.0 + (i as f64 * 0.37).sin()).collect();
        let mut lambda = 0.0;
        for _ in 0..600 {
            let mut u = vec![0.0; cols];
            for (row, &vi) in m.iter().zip(&v) {
                for (uj, &a) in u.iter_mut().zip(row) {
                    *uj += a * vi;
                }
            }
            let mut w: Vec<f64> = m
                .iter()
                .map(|row| row.iter().zip(&u).map(|(&a, &b)| a * b).sum())
                .collect();
            lambda = libm::sqrt(w.iter().map(|x| x * x).sum::<f64>());
            for x in &mut w {
                *x /= lambda;
            }
            v = w;
        }
        libm::sqrt(lambda)
    }

    /// The polyphase bound, measured rather than assumed. The matrix of the stride-4
    /// operator is built from the definition of `inner_stride4`, and its largest singular
    /// value is found by power iteration: (1) it matches the operator `inner_stride4`
    /// computes; (2) the key whose four polyphase components are the sign pattern
    /// maximising `|z_b(zeta)|` at a primitive 128th root attains
    /// `2 * 4 / sin(pi / 128) = 325.98` to nine digits, so the bound is tight and
    /// `COMPACT_L_EFF = 327` leaves 0.3% over it; (3) no other key tried exceeds it;
    /// (4) the flooding variance left after the leakage of all `N` members is positive
    /// and far above the smoothing parameter of `Z^64` at every committee size.
    #[test]
    fn stride4_operator_norm_is_attained_at_the_polyphase_bound_and_flooding_covers_it() {
        let bound = 2.0 * 4.0 / libm::sin(std::f64::consts::PI / 128.0);
        assert!((bound - 325.982051).abs() < 1e-5);

        // (1) The matrix is the operator.
        let z: Poly = std::array::from_fn(|i| ((7 * i + 3) % 9) as i32 - 4);
        let r: Poly = std::array::from_fn(|i| ((5 * i * i + 1) % 23) as i32 - 11);
        let direct = inner_stride4(&[z], &[r]);
        for (h, row) in stride4_matrix(&z).iter().enumerate() {
            let got: f64 = row.iter().zip(&r).map(|(&a, &b)| a * b as f64).sum();
            assert_eq!(got as i64, direct[h], "h={h}");
        }

        // (2) The extremal key: z[4 i + b] = 4 sign(cos(i pi / 64 - pi / 128)) for every
        // component b, shifted by one position for b > 0 so that all four blocks
        // `z_0, Y z_3, Y z_2, Y z_1` share one top singular vector.
        let component = |i: usize| -> i32 {
            let angle = std::f64::consts::PI * (i as f64 / 64.0 - 1.0 / 128.0);
            if libm::cos(angle) >= 0.0 { 4 } else { -4 }
        };
        let mut single: Poly = [0; D];
        for i in 0..COMPACT_COORDS {
            single[4 * i] = component(i);
        }
        let one_block = spectral_norm(&stride4_matrix(&single));
        assert!(
            (one_block - bound / 2.0).abs() < 1e-6,
            "one polyphase block attains 4 / sin(pi / 128): {one_block}"
        );
        let mut extremal: Poly = [0; D];
        for i in 0..COMPACT_COORDS {
            extremal[4 * i] = component(i);
            for b in 1..COMPACT_STRIDE {
                // Y z_b = z_0 as elements of R[Y]/(Y^64 + 1): z_b = Y^{-1} z_0.
                let (src, sign) = if i + 1 < COMPACT_COORDS {
                    (i + 1, 1)
                } else {
                    (0, -1)
                };
                extremal[4 * i + b] = sign * component(src);
            }
        }
        assert!(extremal.iter().all(|&c| c.abs() == 4));
        let attained = spectral_norm(&stride4_matrix(&extremal));
        assert!(
            (attained - bound).abs() < 1e-6,
            "attained {attained} against the bound {bound}"
        );
        assert!(attained < COMPACT_L_EFF);

        // (3) Pseudo-random keys with every coefficient in [-4, 4], and the all-(+4) and
        // alternating keys, stay below the bound.
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut worst: f64 = 0.0;
        for trial in 0..40 {
            let z: Poly = std::array::from_fn(|i| match trial {
                0 => 4,
                1 => {
                    if i % 2 == 0 {
                        4
                    } else {
                        -4
                    }
                }
                _ => {
                    state = state
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add(1442695040888963407);
                    if trial % 2 == 0 {
                        ((state >> 33) % 9) as i32 - 4
                    } else if (state >> 40) & 1 == 0 {
                        4
                    } else {
                        -4
                    }
                }
            });
            worst = worst.max(spectral_norm(&stride4_matrix(&z)));
        }
        assert!(worst <= bound + 1e-6, "worst sampled key {worst}");

        // (4) Residual covariance. The leakage matrix stacks, per member, 2k blocks
        // (k of z'_i against r, k of z_i against e), each of norm at most `bound`, so
        // sigma_y^2 s_1(C)^2 <= sigma_y^2 * N * 2k * bound^2, and the flood variance is
        // sigma_y^2 * N * 2k * COMPACT_L_EFF^2. What is left is at least their
        // difference in every direction.
        let sigma_y2 = (15.9 * 15.9) / std::f64::consts::TAU;
        let eta2 = libm::log(2.0 * 64.0 * (1.0 + libm::pow(2.0, 128.0))) / std::f64::consts::PI;
        let mut least = f64::INFINITY;
        for n in 16..=2048usize {
            let flood = compact_flood_std(n, super::super::RANK);
            let leak2 = sigma_y2 * (n * 2 * super::super::RANK) as f64 * bound * bound;
            let left = flood * flood - leak2;
            assert!(left > 0.0, "n={n}");
            least = least.min(left / eta2);
        }
        assert!(
            least > 1.0e5,
            "residual variance over eta^2 at the smallest committee: {least}"
        );
        println!(
            "stride-4 s_1: bound {bound:.6}, attained {attained:.6}, worst sampled {worst:.3}; residual variance / eta_(2^-128)(Z^64)^2 >= {least:.3e} for all 16 <= N <= 2048"
        );
    }

    #[test]
    fn sizes_and_margins_at_reference_committees() {
        let cases = [
            (16usize, 16usize, 2_160usize, 2_416usize, 2_864usize),
            (128, 86, 2_608, 3_536, 8_240),
            (512, 342, 4_144, 7_376, 26_672),
            (2048, 1366, 10_288, 22_736, 100_400),
        ];
        for (n, t, want_ramp, want_compact, want_rom48) in cases {
            let s = Setup::new([0x23; 32], n).unwrap();
            let ramp = super::super::cipher::header_len_for(&s, Mode::Ramp) + 16;
            let compact = super::super::cipher::header_len_for(&s, Mode::RomCompact) + 16;
            let rom48 = super::super::cipher::header_len_for(&s, Mode::Rom48) + 16;
            assert_eq!(ramp, want_ramp, "N={n} Ramp overhead");
            assert_eq!(compact, want_compact, "N={n} RomCompact overhead");
            assert_eq!(rom48, want_rom48, "N={n} Rom48 overhead");
            assert_eq!(super::super::cipher::tape_len_for(t, Mode::RomCompact), 32);

            let worst = compact_margin(&s, 16.0);
            let honest = compact_margin(&s, 8.0 / 3.0);
            assert!(worst.per_member_log2_err < -128.0);
            println!(
                "N={n:>4} t={t:>4} q={} | Ramp={ramp:>6}B RomCompact={compact:>6}B Rom48={rom48:>6}B ({:.2}x vs Rom48) | worst={:.2}sigma (2^{:.2}/coord, 2^{:.2}/wrap) | honest={:.2}sigma (2^{:.2}/wrap)",
                s.ring.q,
                rom48 as f64 / compact as f64,
                worst.sigma_margin,
                worst.per_coord_log2_err,
                worst.per_member_log2_err,
                honest.sigma_margin,
                honest.per_member_log2_err,
            );
        }
    }

    #[test]
    fn reconcile_voronoi_bound_is_sharp_at_emax_plus_one() {
        // Matches ConstructionS.lean `#tooth tooth_reconcile_B2_C1_fails_at_emax_plus_one`.
        let q = Ring::new(25).q;
        assert_eq!(q, 33_550_337);
        let x = 4_193_792i64;
        assert_eq!(8 * x, q as i64 - 1);
        let emax = (q as i64 - 7) / 16;
        assert_eq!(emax, 2_096_895);
        let (h1, s2) = reconcile_seal_coord(x, 0, q);
        assert_eq!((h1, s2), (0, 0));
        assert_eq!(reconcile_open_coord(x + emax, h1, q), s2);
        assert_ne!(reconcile_open_coord(x + emax + 1, h1, q), s2);
    }

    #[test]
    fn rom_compact_mutations_and_void_key_part_rejection() {
        let s = super::super::tests::quick([0x41; 32], 24, super::super::RANK);
        let (pairs, secrets) = super::super::tests::roster(&s);
        let id = [0x67; 32];
        let c = s.committee(42, &pairs, 16, Mode::RomCompact).unwrap();
        let rs: Vec<_> = secrets.into_iter().map(|sk| sk.release(&id)).collect();
        let key = c.combine(&id, &rs[..16]).unwrap();

        let msg = b"compact adaptive payload";
        let ct = c.encrypt(&id, msg).unwrap();
        let (tape, pt) = key.open(&ct).unwrap();
        assert_eq!(tape.len(), 32);
        assert_eq!(pt, msg);
        assert_eq!(c.reopen(&id, &ct, &tape).unwrap(), msg);

        // Flipping any bit in the 32-byte seed tape breaks deterministic `reopen`.
        for at in [0, 15, 31] {
            let mut bad_tape = tape.clone();
            bad_tape[at] ^= 1;
            assert_eq!(c.reopen(&id, &ct, &bad_tape), Err(Error::Ciphertext));
        }

        // Flipping any region of the ciphertext (c1, hint, masked share, payload, tag)
        // is rejected with Error::Ciphertext and confirmed as Entry::Void in KeyPart.
        let c1_len = s.k * D * c1_bits(&s, Mode::RomCompact) / 8;
        let hdr_len = c.header_len();
        let end = ct.len();
        let mut mutated_cts = vec![ct.clone()];
        for idx in [
            0,
            c1_len - 1,
            c1_len,
            c1_len + COMPACT_HINT_BYTES,
            hdr_len - 1,
            hdr_len,
            end - 1,
        ] {
            let mut bad = ct.clone();
            bad[idx] ^= 1;
            assert_eq!(
                key.decrypt(&bad),
                Err(Error::Ciphertext),
                "bit flip at {idx}"
            );
            mutated_cts.push(bad);
        }
        // Truncated ciphertext is also rejected and voided.
        mutated_cts.push(ct[..hdr_len].to_vec());

        let listed: Vec<(u32, &[u8])> = (0u32..)
            .zip(mutated_cts.iter().map(Vec::as_slice))
            .collect();
        let part = c.key_part(&id, &listed, &rs).unwrap();
        assert!(
            matches!(part.entries[0], super::super::block::Entry::Opened { ref tape, .. } if tape.len() == 32)
        );
        for e in &part.entries[1..] {
            assert!(matches!(e, super::super::block::Entry::Void { .. }));
        }
        assert_eq!(part.keys.as_ref().unwrap().len(), 16);
        let opened = c.check_key_part(&id, &listed, &part).unwrap();
        assert_eq!(opened[0], (0, Some(msg.to_vec())));
        assert!(opened[1..].iter().all(|(_, o)| o.is_none()));

        // A malicious builder cannot mark the valid RomCompact ciphertext as Void.
        let mut framed = part.clone();
        framed.entries[0] = super::super::block::Entry::Void { ticket: 0 };
        assert_eq!(
            c.check_key_part(&id, &listed, &framed),
            Err(super::super::block::Invalid::NotVoid(0))
        );
    }

    #[test]
    fn rom_compact_worst_admitted_key_roundtrip() {
        let s = super::super::tests::quick([0x88; 32], 16, super::super::RANK);
        let epoch = super::super::Epoch {
            number: 3,
            first_slot: 42,
            slots: 1,
        };
        let id = [0xab; 32];
        let (shift, sign) = s.code.challenge(&id, 0);
        let mul_c = |v: &[Poly]| -> Vec<Poly> {
            v.iter()
                .map(|b| {
                    std::array::from_fn(|h| {
                        let val = b[(D + h - shift) % D] * sign;
                        if h < shift { -val } else { val }
                    })
                })
                .collect()
        };
        // Construct worst-case ternary summands for member 0: x_1 = x_2 = x_3 = c_0 * y
        // and x'_1 = x'_2 = x'_3 = c_0 * y' with every entry in {-1, +1}, so z_0 and z'_0
        // have EVERY coefficient equal to +-4 (||z_0||_inf = 4, variance = 16.0).
        let y: Vec<Poly> = (0..s.k)
            .map(|j| std::array::from_fn(|h| if (j + h) % 2 == 0 { 1 } else { -1 }))
            .collect();
        let yp: Vec<Poly> = (0..s.k)
            .map(|j| std::array::from_fn(|h| if (3 * j + h) % 2 == 0 { -1 } else { 1 }))
            .collect();
        let cy = mul_c(&y);
        let cyp = mul_c(&yp);
        let worst_samples = vec![[
            cy.clone(),
            cy.clone(),
            cy,
            cyp.clone(),
            cyp.clone(),
            cyp,
            y,
            yp,
        ]];
        let (raw_pairs, mut worst_secrets, witness) = s.build(0, worst_samples);
        let reg0 = s.register_with(&epoch, 0, raw_pairs, &witness);
        let admitted0 = s
            .admit(&epoch, 0, &reg0)
            .expect("worst ternary key is admitted");
        let rel0 = worst_secrets.remove(0).release(&id);
        let z0: Vec<i32> = unpack(&rel0.bytes, 4).map(|v| v - 4).collect();
        assert_eq!(z0.len(), s.k * D);
        assert!(
            z0.iter().all(|&c| c.abs() == 4),
            "every coeff of z_0 must be +-4"
        );

        let mut admitted = vec![admitted0];
        let mut releases = vec![rel0];
        for i in 1..16 {
            let (reg, mut sks) = s.register(&epoch, i).unwrap();
            admitted.push(s.admit(&epoch, i, &reg).unwrap());
            releases.push(sks.remove(0).release(&id));
        }

        let c = s.committee(42, &admitted, 16, Mode::RomCompact).unwrap();
        let combined = c.combine(&id, &releases).unwrap();
        for trial in 0..16u8 {
            let msg = format!("worst-key trial {trial}");
            let ct = c.encrypt(&id, msg.as_bytes()).unwrap();
            let (tape, pt) = combined.open(&ct).unwrap();
            assert_eq!(tape.len(), 32);
            assert_eq!(pt, msg.as_bytes());
            assert_eq!(c.reopen(&id, &ct, &tape).unwrap(), msg.as_bytes());
        }
    }
}
