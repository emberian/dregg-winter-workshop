// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verify the first maximum of signed row dots after Euclidean division by 256.
//!
//! Authenticate the release ID and reconstruct the public input rows locally.
//! [`RegisteredReadout::register`] checks the integer coefficient bound (255)
//! once. Reuse [`RegisteredReadout::verify_bound`] to check successive jobs.
//! The lower-level [`Verifier::verify`] assumes independent enrollment of
//! that bound. The release ID alone does not certify bounds or provenance.
//! No private openings enter either check. See `Hfhss.FoldedReadout` for the
//! arithmetic contract. Its `block_iff` starts from the individual equations.
//! Its `mixed_sound` counts bad challenge pairs for a fixed false block.
//! This experimental argument assumes binding and Fiat–Shamir soundness.
//!
//! The two public MSMs use variable-time arithmetic. Only fixed generators survive
//! across calls. There are no per-job values or proof verdicts in the cache.

use curve25519_dalek::{
    ristretto::{CompressedRistretto, RistrettoPoint},
    scalar::Scalar,
    traits::{IsIdentity, VartimeMultiscalarMul},
};
use sha2::{Digest, Sha512};

mod enrollment;
pub use enrollment::RegisteredReadout;
mod opening;
#[cfg(test)]
mod prover;

const DOMAIN: &[u8] = b"epoch27/readout-fold/first-i32-floor256/v1";
const OFFSET: i64 = 1 << 31;

fn hasher(domain: &[u8]) -> Sha512 {
    let mut hash = Sha512::new();
    hash.update(b"epoch27/hidden-linear/v1/");
    hash.update(domain);
    hash
}

fn absorb(hash: &mut Sha512, part: &[u8]) {
    hash.update((part.len() as u64).to_le_bytes());
    hash.update(part);
}

fn digest(domain: &[u8], parts: &[&[u8]]) -> [u8; 64] {
    let mut hash = hasher(domain);
    for part in parts {
        absorb(&mut hash, part);
    }
    hash.finalize().into()
}

fn challenge(parts: &[&[u8]]) -> Scalar {
    Scalar::from_bytes_mod_order_wide(&digest(b"challenge", parts))
}

fn generator(label: &[u8]) -> RistrettoPoint {
    let p = RistrettoPoint::from_uniform_bytes(&digest(b"generator", &[label]));
    assert!(!p.is_identity());
    p
}

fn h() -> RistrettoPoint {
    generator(b"blind")
}

fn u() -> RistrettoPoint {
    generator(b"epoch27/weight-opening/v1/evaluation")
}

fn column(i: usize) -> RistrettoPoint {
    generator(&[b"column".as_slice(), &(i as u64).to_le_bytes()].concat())
}

fn base(label: &[u8], i: usize) -> RistrettoPoint {
    generator(&[DOMAIN, label, Scalar::from(i as u64).as_bytes()].concat())
}

fn scalar(raw: &[u8]) -> Option<Scalar> {
    Scalar::from_canonical_bytes(raw.try_into().ok()?).into()
}

fn point(raw: &[u8]) -> Option<RistrettoPoint> {
    CompressedRistretto(raw.try_into().ok()?).decompress()
}

fn encode(xs: &[Scalar]) -> Vec<u8> {
    xs.iter().flat_map(|s| s.to_bytes()).collect()
}

fn dot(a: &[Scalar], b: &[Scalar]) -> Scalar {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

fn signed(v: i64) -> Scalar {
    let x = Scalar::from(v.unsigned_abs());
    if v < 0 {
        -x
    } else {
        x
    }
}

/// Pin the ordered effective commitments and the exact number of live columns.
/// Obtain the expected pin from enrollment, independently of the proof.
pub fn release_id(rows: &[[u8; 32]], width: usize) -> [u8; 32] {
    let mut hash = hasher(b"matrix");
    absorb(&mut hash, &(width as u64).to_le_bytes());
    for row in rows {
        absorb(&mut hash, row);
    }
    hash.finalize()[..32].try_into().unwrap()
}

// The bit commitment precedes both independent mixtures. The public input
// includes one separately length-prefixed, canonical signed scalar row per draw.
fn bind(
    pin: &[u8; 32],
    job: &[u8],
    xs: &[Vec<i16>],
    n: usize,
    winners: &[usize],
    a: &[u8],
) -> ([u8; 64], Vec<Scalar>, Vec<Scalar>, Vec<Scalar>) {
    let mut hash = hasher(DOMAIN);
    absorb(&mut hash, b"mix");
    absorb(&mut hash, pin);
    absorb(&mut hash, job);
    absorb(&mut hash, Scalar::from(n as u64).as_bytes());
    let ids: Vec<_> = winners.iter().map(|&i| Scalar::from(i as u64)).collect();
    absorb(&mut hash, &encode(&ids));
    let mut row = Vec::with_capacity(32 * xs[0].len());
    for x in xs {
        row.clear();
        for &v in x {
            row.extend_from_slice(signed(i64::from(v)).as_bytes());
        }
        absorb(&mut hash, &row);
    }
    absorb(&mut hash, a);
    let ctx: [u8; 64] = hash.finalize().into();
    let mix = |label: &[u8], count: usize| -> Vec<Scalar> {
        (0..count)
            .map(|i| challenge(&[DOMAIN, label, &ctx, Scalar::from(i as u64).as_bytes()]))
            .collect()
    };
    let alpha = mix(b"row", n);
    let time = mix(b"time", xs.len());
    let mut right = vec![Scalar::ZERO; xs[0].len()];
    for (x, weight) in xs.iter().zip(&time) {
        for (acc, &v) in right.iter_mut().zip(x) {
            *acc += weight * signed(i64::from(v));
        }
    }
    (ctx, alpha, time, right)
}

fn radix(f: &mut Vec<Scalar>, mut coefficient: Scalar, bits: usize) {
    for _ in 0..bits {
        f.push(coefficient);
        coefficient += coefficient;
    }
}

// Hfhss.FoldedReadout: s_j = 256q + (-1 if j<c else 255) - 2^31 - gap_j.
// The winner's 8-bit gap enforces its lower bound as well as its upper bound.
// Interpolate the cutoff for each draw separately, before mixing across time.
fn affine(winners: &[usize], alpha: &[Scalar], time: &[Scalar]) -> (Scalar, Vec<Scalar>) {
    let m = (32 * winners.len() * alpha.len()).next_power_of_two();
    let total: Scalar = alpha.iter().sum();
    let mut k = Scalar::ZERO;
    let mut f = Vec::with_capacity(m);
    for (&c, &weight) in winners.iter().zip(time) {
        radix(&mut f, weight * total * Scalar::from(256u64), 24);
        for (i, a) in alpha.iter().enumerate() {
            let t = weight * a;
            k += t * signed((if i < c { -1 } else { 255 }) - OFFSET);
            radix(&mut f, -t, if i == c { 8 } else { 32 });
        }
    }
    f.resize(m, Scalar::ZERO);
    (k, f)
}

fn nz(state: &[u8; 64], label: &[u8], i: usize) -> Scalar {
    let mut seed = *state;
    loop {
        let x = challenge(&[DOMAIN, label, &seed, Scalar::from(i as u64).as_bytes()]);
        if x != Scalar::ZERO {
            return x;
        }
        seed = digest(DOMAIN, &[b"retry", &seed]);
    }
}

fn params(ctx: &[u8; 64], packet: &[u8], m: usize) -> ([u8; 64], Vec<Scalar>, Scalar, Scalar) {
    let state = digest(DOMAIN, &[b"bits", ctx, packet]);
    let y = (0..m).map(|i| nz(&state, b"y", i)).collect();
    (state, y, nz(&state, b"z", 0), nz(&state, b"scale", 0))
}

fn step(state: &[u8; 64], pair: &[u8]) -> ([u8; 64], Scalar, Scalar) {
    let next = digest(DOMAIN, &[b"fold", state, pair]);
    let x = nz(&next, b"x", 0);
    (next, x, x.invert())
}

/// Exact proof size for nonempty, representable dimensions. One commitment,
/// one standalone score opening, two points per bit fold and a masked leaf.
pub fn proof_len(draws: usize, rows: usize, width: usize) -> Option<usize> {
    if draws == 0 || rows == 0 || width == 0 {
        return None;
    }
    let m = draws
        .checked_mul(rows)?
        .checked_mul(32)?
        .checked_next_power_of_two()?;
    let d = width.checked_next_power_of_two()?;
    Some(32 * (13 + 2 * (m.ilog2() + d.ilog2()) as usize))
}

/// Reusable, local cache for public Ristretto generator prefixes.
#[derive(Default)]
pub struct Verifier {
    columns: Vec<RistrettoPoint>,
    g: Vec<RistrettoPoint>,
    j: Vec<RistrettoPoint>,
    #[cfg(test)]
    direct_bit_sum: bool,
}

impl Verifier {
    /// Verify a block against an independently bound job and input vectors.
    /// Each public answer is the first maximal floor(dot / 256) row.
    /// `rows` and `xs` are sized by the application, never by packet data.
    pub fn verify(
        &mut self,
        pin: &[u8; 32],
        job: &[u8],
        rows: &[[u8; 32]],
        xs: &[Vec<i16>],
        winners: &[usize],
        proof: &[u8],
    ) -> bool {
        let Some(first) = xs.first() else {
            return false;
        };
        let d = first.len();
        if job.is_empty()
            || d > ((OFFSET - 1) / (511 * 255)) as usize
            || proof_len(xs.len(), rows.len(), d) != Some(proof.len())
            || winners.len() != xs.len()
            || winners.iter().any(|&c| c >= rows.len())
            || xs
                .iter()
                .any(|x| x.len() != d || x.iter().any(|v| v.unsigned_abs() > 511))
        {
            return false;
        }

        let (a, rest) = proof.split_at(32);
        let (packet, ipa) = rest.split_at(32 * (7 + 2 * d.next_power_of_two().ilog2() as usize));
        let Some(commitment) = point(a) else {
            return false;
        };
        let (ctx, alpha, time, right) = bind(pin, job, xs, rows.len(), winners, a);
        self.columns.extend((self.columns.len()..d).map(column));
        if !opening::verify_opening(pin, &ctx, rows, &alpha, &right, packet, &self.columns[..d]) {
            return false;
        }
        let (constant, f) = affine(winners, &alpha, &time);
        self.verify_bits(commitment, &ctx, packet, constant, &f, ipa) == Some(true)
    }

    fn verify_bits(
        &mut self,
        commitment: RistrettoPoint,
        ctx: &[u8; 64],
        packet: &[u8],
        constant: Scalar,
        f: &[Scalar],
        ipa: &[u8],
    ) -> Option<bool> {
        let (pairs, leaf) = ipa.split_at(ipa.len() - 160);
        let s = scalar(&leaf[64..96])?;
        let t = scalar(&leaf[96..128])?;
        let k = scalar(&leaf[128..])?;
        let m = f.len();
        let (mut state, mut y, z, scale) = params(ctx, packet, m);
        let delta =
            (z - z * z) * y.iter().sum::<Scalar>() - z * f.iter().sum::<Scalar>() - constant;

        // Reconstruct the two final folded bases as scalar coefficients.
        // The blinded round points enter the target with reciprocal weights.
        let mut points = vec![commitment, point(&packet[..32])?];
        let mut scalars = vec![Scalar::ONE, scale];
        let mut gl = vec![Scalar::ONE];
        let mut jr = vec![Scalar::ONE];
        for pair in pairs.chunks_exact(64) {
            points.push(point(&pair[..32])?);
            points.push(point(&pair[32..])?);
            let (next, x, inv) = step(&state, pair);
            state = next;
            scalars.extend([x, inv]);
            gl = gl.iter().flat_map(|&v| [v, v * inv]).collect();
            jr = jr.iter().flat_map(|&v| [v, v * x]).collect();
        }
        let ann = &leaf[..64];
        let e = nz(&state, &[b"leaf".as_slice(), ann].concat(), 0);
        points.extend([point(&ann[..32])?, point(&ann[32..])?, u(), h()]);
        scalars.extend([e, e * e, scale * (delta - s * t), -k]);

        // One inversion for all nonzero y. The final leaf equality and the
        // affine bit check form a single equation, without random batching.
        Scalar::batch_invert(&mut y);
        scalars.extend(gl.iter().map(|v| -z - s * v));
        scalars.extend((0..m).map(|i| z + (f[i] - t * jr[i]) * y[i]));
        self.g.extend((self.g.len()..m).map(|i| base(b"G", i)));
        self.j.extend((self.j.len()..m).map(|i| base(b"J", i)));
        let bases = points.iter().chain(&self.g[..m]).chain(&self.j[..m]);
        #[cfg(test)]
        if self.direct_bit_sum {
            // Deliberately slow control for the *same* packet and bases.
            assert_eq!(scalars.len(), points.len() + 2 * m);
            let sum = bases
                .zip(scalars)
                .fold(RistrettoPoint::default(), |sum, (p, s)| sum + p * s);
            return Some(sum.is_identity());
        }
        Some(RistrettoPoint::vartime_multiscalar_mul(scalars, bases).is_identity())
    }

    /// Synthetic three-row benchmark. Enforce the expected length independently
    /// of the response. The application pins the registered release root and
    /// effective matrix together. Every input uses only the earlier answer IDs.
    #[allow(clippy::too_many_arguments)]
    pub fn verify_benchmark(
        &mut self,
        pin: &[u8; 32],
        job: &[u8; 32],
        prompt: &[u8; 32],
        root: &[u8; 64],
        rows: &[[u8; 32]],
        width: usize,
        draws: usize,
        labels: &[u8],
        proof: &[u8],
    ) -> bool {
        if rows.len() != 3
            || !(1..=5120).contains(&width)
            || !matches!(draws, 1 | 8 | 64)
            || labels.len() != draws
            || labels.iter().any(|&c| c >= 3)
            || proof_len(draws, rows.len(), width) != Some(proof.len())
        {
            return false;
        }
        let job = benchmark_job(job, prompt, root, draws);
        let xs: Vec<_> = (0..draws)
            .map(|i| benchmark_input(prompt, &labels[..i], width))
            .collect();
        let ids: Vec<_> = labels.iter().map(|&i| usize::from(i)).collect();
        self.verify(pin, &job, rows, &xs, &ids, proof)
    }
}

fn benchmark_job(job: &[u8; 32], prompt: &[u8; 32], root: &[u8; 64], draws: usize) -> [u8; 64] {
    digest(
        DOMAIN,
        &[
            b"chain",
            job,
            prompt,
            root,
            Scalar::from(draws as u64).as_bytes(),
        ],
    )
}

fn benchmark_input(prompt: &[u8; 32], prefix: &[u8], width: usize) -> Vec<i16> {
    use sha3::{
        digest::{ExtendableOutput, Update, XofReader},
        Shake256,
    };
    let mut xof = Shake256::default();
    xof.update(b"syndropil/public-claim/private-block/floor256-i32/v1");
    xof.update(prompt);
    xof.update(prefix);
    let mut buf = vec![0; width];
    xof.finalize_xof().read(&mut buf);
    buf.into_iter().map(|v| i16::from(v) - 128).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn transcript_framing_and_prefix_vector() {
        // Independent SHA-512 / little-endian bigint and SHAKE256 calculations.
        // Commitments here are opaque bytes to the framing layer.
        let pin = release_id(&[[17; 32], [34; 32], [51; 32]], 3);
        let xs = vec![vec![-257, -256, -1], vec![300, 511, 10]];
        let (ctx, alpha, time, right) = bind(&pin, b"readout", &xs, 3, &[1, 0], &[7; 32]);
        let check = digest(
            b"frame",
            &[&pin, &ctx, &encode(&alpha), &encode(&time), &encode(&right)],
        );
        assert_eq!(
            &check[..32],
            &[
                126, 139, 73, 28, 247, 171, 39, 20, 192, 160, 234, 140, 124, 60, 35, 165, 111, 245,
                177, 123, 248, 222, 170, 247, 13, 74, 171, 52, 249, 218, 59, 48
            ]
        );
        let prompt = std::array::from_fn(|i| i as u8);
        assert_eq!(
            benchmark_input(&prompt, &[1, 0], 8),
            [-74, -44, -74, -75, -119, 104, 100, 62]
        );
    }

    #[test]
    fn packed_affine_matches_signed_band_at_endpoints_and_ties() {
        // Check each individual equation by selecting basis rows and draws.
        // Include the first and last possible quotient and 32-bit gap.
        let lo = i64::from(i32::MIN);
        let hi = i64::from(i32::MAX);
        let scores = [
            [lo, lo, lo],
            [lo, hi, hi],
            [-257, -256, -1],
            [lo, lo, hi],
            [hi, lo, lo],
        ];
        let winners = [0, 1, 1, 2, 0];
        let mut witness = Vec::new();
        let mut push = |v: i64, width: u32| {
            assert!((0..(1i64 << width)).contains(&v));
            witness.extend((0..width).map(|i| signed((v >> i) & 1)));
        };
        for (row, c) in scores.iter().zip(winners) {
            let q = (row[c] - lo).div_euclid(256);
            push(q, 24);
            for (j, &v) in row.iter().enumerate() {
                let bound = lo + 256 * q + if j < c { -1 } else { 255 };
                push(bound - v, if j == c { 8 } else { 32 });
            }
        }
        witness.resize(512, Scalar::ZERO);
        for (i, row) in scores.iter().enumerate() {
            for (j, &v) in row.iter().enumerate() {
                let mut time = [Scalar::ZERO; 5];
                let mut alpha = [Scalar::ZERO; 3];
                time[i] = Scalar::ONE;
                alpha[j] = Scalar::ONE;
                let (k, f) = affine(&winners, &alpha, &time);
                assert_eq!(k + dot(&witness, &f), signed(v));
            }
        }
    }

    #[test]
    fn dimensions_and_public_bounds_checked_before_cache_growth() {
        assert_eq!(proof_len(64, 3, 5120), Some(2080));
        assert_eq!(proof_len(8, 3, 8), Some(1248));
        assert_eq!(proof_len(0, 3, 8), None);
        assert_eq!(proof_len(usize::MAX, 2, 1), None);
        let mut verifier = Verifier::default();
        let rows = [[0; 32]];
        let mut bad = |xs: &[Vec<i16>], ids: &[usize]| {
            let d = xs[0].len();
            let p = vec![0; proof_len(xs.len(), 1, d).unwrap()];
            assert!(!verifier.verify(&release_id(&rows, d), b"x", &rows, xs, ids, &p));
        };
        bad(&[vec![i16::MIN]], &[0]);
        bad(&[vec![0]], &[1]);
        bad(&[vec![0], vec![0, 0]], &[0, 0]);
        bad(&[vec![0; (OFFSET / (511 * 255) + 1) as usize]], &[0]);
        assert!(verifier.columns.is_empty() && verifier.g.is_empty() && verifier.j.is_empty());
    }
}
