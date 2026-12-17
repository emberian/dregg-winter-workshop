// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Test-only issuer for the public folded readout verifier. Variable time,
//! deterministic public coins and synthetic weights. Never use with secrets.
//! Mirrors scripts/epoch27/syndropil/private_readout_fold.py.
use super::*;
use curve25519_dalek::traits::VartimeMultiscalarMul;
use std::time::Instant;

fn test_coins(seed: &[u8]) -> impl FnMut() -> Scalar + '_ {
    let mut counter = 0u64;
    move || {
        counter += 1;
        challenge(&[b"folded-readout/test-only", seed, &counter.to_le_bytes()])
    }
}

fn append_bits(out: &mut Vec<Scalar>, v: i64, width: usize) {
    assert!((0..1i64 << width).contains(&v));
    out.extend((0..width).map(|i| signed((v >> i) & 1)));
}

/// The first maximum of signed floor scores, with one short gap for the winner.
fn witness(weights: &[Vec<i16>], xs: &[Vec<i16>]) -> (Vec<usize>, Vec<Scalar>) {
    let mut winners = Vec::new();
    let mut bits = Vec::new();
    for x in xs {
        let scores: Vec<i64> = weights
            .iter()
            .map(|row| {
                assert_eq!(row.len(), x.len());
                OFFSET
                    + row
                        .iter()
                        .zip(x)
                        .map(|(&a, &b)| i64::from(a) * i64::from(b))
                        .sum::<i64>()
            })
            .collect();
        let q = scores.iter().max().unwrap() / 256;
        let c = scores.iter().position(|v| v / 256 == q).unwrap();
        winners.push(c);
        append_bits(&mut bits, q, 24);
        for (i, s) in scores.into_iter().enumerate() {
            let gap = q * 256 + if i < c { -1 } else { 255 } - s;
            append_bits(&mut bits, gap, if i == c { 8 } else { 32 });
        }
    }
    bits.resize(bits.len().next_power_of_two(), Scalar::ZERO);
    (winners, bits)
}

fn msm(s: &[Scalar], p: &[RistrettoPoint]) -> RistrettoPoint {
    RistrettoPoint::vartime_multiscalar_mul(s, p)
}

fn cross(
    l: &[Scalar],
    r: &[Scalar],
    g: &[RistrettoPoint],
    j: &[RistrettoPoint],
    v: RistrettoPoint,
    blind: Scalar,
) -> [u8; 32] {
    (RistrettoPoint::vartime_multiscalar_mul(l.iter().chain(r), g.iter().chain(j))
        + dot(l, r) * v
        + blind * h())
    .compress()
    .to_bytes()
}

#[allow(clippy::too_many_arguments)]
fn compress(
    out: &mut Vec<u8>,
    mut state: [u8; 64],
    mut l: Vec<Scalar>,
    mut r: Vec<Scalar>,
    mut g: Vec<RistrettoPoint>,
    mut j: Vec<RistrettoPoint>,
    v: RistrettoPoint,
    mut blind: Scalar,
    fresh: &mut impl FnMut() -> Scalar,
) {
    while l.len() > 1 {
        let mid = l.len() / 2;
        let (a, d) = (fresh(), fresh());
        let start = out.len();
        out.extend(cross(&l[mid..], &r[..mid], &g[..mid], &j[mid..], v, a));
        out.extend(cross(&l[..mid], &r[mid..], &g[mid..], &j[..mid], v, d));
        let (next, x, inv) = step(&state, &out[start..]);
        state = next;
        blind += x * a + inv * d;
        for i in 0..mid {
            l[i] = l[i] + x * l[mid + i];
            r[i] = r[i] + inv * r[mid + i];
            g[i] = g[i] + inv * g[mid + i];
            j[i] = j[i] + x * j[mid + i];
        }
        l.truncate(mid);
        r.truncate(mid);
        g.truncate(mid);
        j.truncate(mid);
    }
    // Hide the surviving coefficients with linear and quadratic masks.
    let (a, d, s, w) = (fresh(), fresh(), fresh(), fresh());
    let m = a * g[0] + d * j[0] + (a * r[0] + d * l[0]) * v + s * h();
    let n = (a * d) * v + w * h();
    let start = out.len();
    out.extend(m.compress().to_bytes());
    out.extend(n.compress().to_bytes());
    let t = nz(&state, &[&b"leaf"[..], &out[start..]].concat(), 0);
    out.extend(encode(&[
        l[0] + t * a,
        r[0] + t * d,
        blind + t * s + t * t * w,
    ]));
}

/// The verifier receives only the independently pinned compressed rows,
/// public statement and proofs.
struct Fixture {
    weights: Vec<Vec<i16>>,
    columns: Vec<RistrettoPoint>,
    blinds: Vec<Scalar>,
    rows: Vec<[u8; 32]>,
    pin: [u8; 32],
}

impl Fixture {
    fn enroll(weights: Vec<Vec<i16>>, fresh: &mut impl FnMut() -> Scalar) -> Self {
        assert!(weights.iter().flatten().all(|x| x.unsigned_abs() <= 255));
        Self::commit_rows(weights, fresh)
    }

    // Also allow a genuinely committed out-of-range entry for the negative test.
    fn commit_rows(weights: Vec<Vec<i16>>, fresh: &mut impl FnMut() -> Scalar) -> Self {
        let width = weights[0].len();
        assert!(width as i64 * 511 * 255 < OFFSET);
        let columns: Vec<_> = (0..width).map(column).collect();
        let blinds: Vec<_> = weights.iter().map(|_| fresh()).collect();
        let rows: Vec<_> = weights
            .iter()
            .zip(&blinds)
            .map(|(row, b)| {
                assert_eq!(row.len(), width);
                let w: Vec<_> = row.iter().map(|&v| signed(i64::from(v))).collect();
                (msm(&w, &columns) + b * h()).compress().to_bytes()
            })
            .collect();
        let pin = release_id(&rows, width);
        Self {
            weights,
            columns,
            blinds,
            rows,
            pin,
        }
    }

    fn coefficient_bits(&self) -> Vec<Scalar> {
        let mut bits = Vec::new();
        for w in self.weights.iter().flatten().copied().map(i64::from) {
            append_bits(&mut bits, w.max(0), 8);
            append_bits(&mut bits, (-w).max(0), 8);
        }
        bits.resize(bits.len().next_power_of_two(), Scalar::ZERO);
        bits
    }

    fn eligibility(&self, bits: &[Scalar], fresh: &mut impl FnMut() -> Scalar) -> Vec<u8> {
        self.issue_affine(bits, fresh, |a| {
            enrollment::query(&self.pin, self.rows.len(), self.columns.len(), a)
        })
    }

    // Accept explicit witnesses so negative tests can rebuild all challenges
    // and the correct opening for a false decision or a malformed bit.
    fn issue(
        &self,
        job: &[u8],
        xs: &[Vec<i16>],
        winners: &[usize],
        bits: &[Scalar],
        fresh: &mut impl FnMut() -> Scalar,
    ) -> Vec<u8> {
        self.issue_affine(bits, fresh, |a| {
            let (ctx, alpha, time, right) = bind(&self.pin, job, xs, self.rows.len(), winners, a);
            let (_, f) = affine(winners, &alpha, &time);
            (ctx, alpha, right, f)
        })
    }

    // Each relation commits to its bits before deriving its domain-specific
    // query. Both use exactly the same hidden evaluation and bit argument.
    fn issue_affine(
        &self,
        bits: &[Scalar],
        fresh: &mut impl FnMut() -> Scalar,
        query: impl FnOnce(&[u8]) -> ([u8; 64], Vec<Scalar>, Vec<Scalar>, Vec<Scalar>),
    ) -> Vec<u8> {
        let m = bits.len();
        assert!(m.is_power_of_two());
        let g: Vec<_> = (0..m).map(|i| base(b"G", i)).collect();
        let mut j: Vec<_> = (0..m).map(|i| base(b"J", i)).collect();
        let blind = fresh();
        let shift: Vec<_> = bits.iter().map(|b| b - Scalar::ONE).collect();
        let a = msm(bits, &g) + msm(&shift, &j) + blind * h();
        let mut proof = a.compress().to_bytes().to_vec();
        let (ctx, alpha, right, f) = query(&proof);
        assert_eq!(f.len(), m);
        let (packet, gamma) = opening::prove_opening(
            &self.pin,
            &ctx,
            &self.weights,
            &self.blinds,
            &alpha,
            &right,
            &self.columns,
            fresh,
        );
        let (state, mut y, z, scale) = params(&ctx, &packet, m);
        proof.extend(packet);
        let l = bits.iter().map(|b| b - z).collect();
        let r = (0..m).map(|i| (shift[i] + z) * y[i] + f[i]).collect();
        Scalar::batch_invert(&mut y);
        for (p, inv) in j.iter_mut().zip(y) {
            *p = inv * *p;
        }
        compress(
            &mut proof,
            state,
            l,
            r,
            g,
            j,
            scale * u(),
            blind + scale * gamma,
            fresh,
        );
        proof
    }
}

#[test]
fn registered_eight_decisions() {
    const D: usize = 16;
    let mut fresh = test_coins(b"registered-8");
    let f = Fixture::enroll(
        vec![
            [255, -255, 0, -1].repeat(4),
            [1, 2, 127, -128].repeat(4),
            [-127, 4, -5, 239].repeat(4),
        ],
        &mut fresh,
    );
    let mut verifier = Verifier::default();
    let mut digits = f.coefficient_bits();
    let eligibility = f.eligibility(&digits, &mut fresh);
    // Independent SHA-512 and libsodium construction of the entire packet.
    assert_eq!(
        &Sha512::digest(&eligibility)[..],
        &[
            17, 11, 96, 131, 44, 139, 192, 138, 234, 104, 242, 195, 125, 143, 114, 243, 131, 131,
            185, 26, 43, 204, 58, 43, 185, 18, 245, 171, 1, 232, 212, 98, 43, 197, 114, 169, 143,
            174, 139, 16, 56, 182, 156, 153, 235, 154, 150, 146, 116, 103, 4, 184, 49, 240, 128,
            187, 153, 100, 102, 157, 187, 55, 81, 107
        ]
    );
    let registered = RegisteredReadout::register(&mut verifier, &f.pin, &f.rows, D, &eligibility)
        .expect("bounded effective rows");

    // Independently computed with SHAKE256 and signed Math.floor(dot / 256).
    // Each tested public input depends on the preceding ID claims.
    let prompt = std::array::from_fn(|i| i as u8);
    let expected = [2u8, 1, 2, 2, 2, 1, 0, 0];
    let xs: Vec<_> = (0..expected.len())
        .map(|t| benchmark_input(&prompt, &expected[..t], D))
        .collect();
    let (ids, bits) = witness(&f.weights, &xs);
    assert_eq!(ids, expected.map(usize::from));
    let job = b"registered decisions";
    let proof = f.issue(job, &xs, &ids, &bits, &mut fresh);
    assert!(registered.verify_bound(&mut verifier, job, &xs, &ids, &proof));
    assert!(!registered.verify_bound(&mut verifier, b"other job", &xs, &ids, &proof));
    // A second job under the same registration, with a smaller cached prefix.
    let zeros = [vec![0; D]];
    let (winner, tie_bits) = witness(&f.weights, &zeros);
    assert_eq!(winner, [0]);
    let tie = f.issue(b"other job", &zeros, &winner, &tie_bits, &mut fresh);
    assert!(registered.verify_bound(&mut verifier, b"other job", &zeros, &winner, &tie));

    // D = 2 * draws means the two statements have the same bit count and
    // packet length. Substitution must fail even with identical public rows.
    assert_eq!(eligibility.len(), 1312);
    assert_eq!(proof.len(), eligibility.len());
    assert!(!registered.verify_bound(&mut verifier, job, &xs, &ids, &eligibility));
    assert!(RegisteredReadout::register(&mut verifier, &f.pin, &f.rows, D, &proof).is_none());

    // The relation admits different byte pairs for the same coefficient.
    // The third entry is zero, so 1 - 1 is a valid alternative to 0 - 0.
    digits[32] = Scalar::ONE;
    digits[40] = Scalar::ONE;
    let alt = f.eligibility(&digits, &mut fresh);
    assert!(RegisteredReadout::register(&mut verifier, &f.pin, &f.rows, D, &alt).is_some());

    // Commit to +256. This preserves all eight decisions. A freshly issued
    // readout for those new rows cannot be used under the earlier release.
    let mut invalid = f.weights.clone();
    invalid[0][0] = 256;
    let other = Fixture::commit_rows(invalid, &mut fresh);
    let (same_ids, changed_bits) = witness(&other.weights, &xs);
    assert_eq!(ids, same_ids);
    let changed = other.issue(job, &xs, &ids, &changed_bits, &mut fresh);
    assert!(!registered.verify_bound(&mut verifier, job, &xs, &ids, &changed));
    // Legal digits encoding +255 must fail against the real +256 opening.
    let different = other.eligibility(&digits, &mut fresh);
    assert!(
        RegisteredReadout::register(&mut verifier, &other.pin, &other.rows, D, &different)
            .is_none()
    );
    // 2 * 2^7 represents the actual new entry in the field. Even the
    // correct opening and mixed equality must fail the bit test.
    digits[..8].fill(Scalar::ZERO);
    digits[7] = signed(2);
    let fabricated = other.eligibility(&digits, &mut fresh);
    assert!(
        RegisteredReadout::register(&mut verifier, &other.pin, &other.rows, D, &fabricated)
            .is_none()
    );
}

#[test]
fn malformed_and_reissued_claims() {
    let mut fresh = test_coins(b"small");
    let f = Fixture::enroll(
        vec![
            vec![1, 0, 0, 1, -1],
            vec![0, 1, 0, 1, -1],
            vec![0, 0, 1, 1, -1],
        ],
        &mut fresh,
    );
    let xs = vec![vec![-257, -256, -1, 0, 0], vec![300, 511, 10, 1, 1]];
    let job = b"ties";
    let (ids, bits) = witness(&f.weights, &xs);
    assert_eq!(ids, [1, 0]); // First raw maximum is 2. Floor(-256/256) ties floor(-1/256).
    let proof = f.issue(job, &xs, &ids, &bits, &mut fresh);
    // Independent Ruby bigint / libsodium Ristretto reconstruction, with
    // explicit witness words and direct folding of G_i + scale*right_i*U.
    // Pin the entire transcript to catch shared prover/verifier drift.
    assert_eq!(proof.len(), 1120);
    assert_eq!(
        &Sha512::digest(&proof)[..],
        &[
            109, 114, 149, 177, 67, 14, 233, 121, 250, 103, 184, 143, 167, 157, 143, 211, 191, 218,
            197, 182, 173, 232, 32, 147, 35, 64, 253, 81, 111, 206, 75, 121, 44, 101, 63, 22, 101,
            31, 95, 122, 142, 245, 235, 252, 87, 47, 24, 78, 252, 153, 175, 134, 86, 177, 139, 200,
            138, 187, 74, 48, 131, 50, 4, 199
        ]
    );
    let mut verifier = Verifier::default();
    assert!(verifier.verify(&f.pin, job, &f.rows, &xs, &ids, &proof));
    assert!(!verifier.verify(&f.pin, b"other", &f.rows, &xs, &ids, &proof));
    let mut rows = f.rows.clone();
    rows.reverse();
    assert!(!verifier.verify(&f.pin, job, &rows, &xs, &ids, &proof));
    let mut altered = xs.clone();
    altered.reverse();
    assert!(!verifier.verify(&f.pin, job, &f.rows, &altered, &ids, &proof));
    // A matching proof of the integer relation must still fail the input bound.
    let mut outside = xs.clone();
    outside[0][0] = 512;
    let (other, raw) = witness(&f.weights, &outside);
    let outside_proof = f.issue(job, &outside, &other, &raw, &mut fresh);
    assert!(!verifier.verify(&f.pin, job, &f.rows, &outside, &other, &outside_proof));
    let mut check = |cs: &[usize], p: &[u8]| verifier.verify(&f.pin, job, &f.rows, &xs, cs, p);
    let bad = [2, 0];
    assert!(!check(&bad, &proof));
    assert!(!check(&ids, &proof[1..]));
    assert!(!check(&ids, &[proof.as_slice(), b"!"].concat()));
    let mut invalid = proof.clone();
    invalid[proof.len() - 32..].fill(255);
    assert!(!check(&ids, &invalid));
    for start in (0..proof.len()).step_by(32) {
        let mut changed = proof.clone();
        changed[start] ^= 1;
        assert!(!check(&ids, &changed), "accepted edit at byte {start}");
    }
    for start in [
        0,
        32,
        proof.len() - 224,
        proof.len() - 160,
        proof.len() - 128,
    ] {
        let mut changed = proof.clone();
        let p = point(&changed[start..start + 32]).unwrap();
        changed[start..start + 32].copy_from_slice((p + h()).compress().as_bytes());
        assert!(
            !check(&ids, &changed),
            "accepted valid point substitution at byte {start}"
        );
    }

    // Recompute the proof and its valid weight opening for each altered
    // witness, instead of merely changing bytes in an accepted transcript.
    let mut tie = Vec::new();
    append_bits(&mut tie, OFFSET / 256 - 1, 24);
    append_bits(&mut tie, 0, 32);
    append_bits(&mut tie, 255, 32); // Non-strict bound for earlier tied row. Strict gap is -1.
    append_bits(&mut tie, 0, 8);
    tie.extend_from_slice(&bits[96..]);
    assert!(!check(&bad, &f.issue(job, &xs, &bad, &tie, &mut fresh)));

    let mut opposite = bits.clone();
    opposite[24] = Scalar::ONE; // earlier gap 0 -> 1
    opposite[96 + 24] = Scalar::ZERO; // next winner gap 211 -> 210
    let alpha = [signed(3), signed(7), signed(11)];
    for u1 in [1, 2] {
        let (_, coeff) = affine(&ids, &alpha, &[signed(1), signed(u1)]);
        assert_eq!(dot(&bits, &coeff) == dot(&opposite, &coeff), u1 == 1);
    }
    assert!(!check(
        &ids,
        &f.issue(job, &xs, &ids, &opposite, &mut fresh)
    ));

    let mut nonbit = bits.clone();
    nonbit[24..26].copy_from_slice(&[signed(2), signed(-1)]);
    let (_, coeff) = affine(&ids, &alpha, &[signed(1), signed(2)]);
    assert_eq!(dot(&bits, &coeff), dot(&nonbit, &coeff));
    assert!(!check(&ids, &f.issue(job, &xs, &ids, &nonbit, &mut fresh)));

    // Upper exclusions alone permit an empty winning band above every score.
    // The candidate's upper gap should be 512, which will not fit in 8 bits.
    let mut high = Vec::new();
    append_bits(&mut high, OFFSET / 256 + 1, 24);
    append_bits(&mut high, 255 + 257, 32);
    append_bits(&mut high, 255 + 256, 32);
    append_bits(&mut high, 0, 8);
    high.extend_from_slice(&bits[96..]);
    assert!(!check(&bad, &f.issue(job, &xs, &bad, &high, &mut fresh)));
}

fn prefix_release(width: usize, fresh: &mut impl FnMut() -> Scalar) -> (Fixture, [u8; 64]) {
    use sha3::{
        digest::{ExtendableOutput, Update, XofReader},
        Shake256,
    };
    let scales = [46i16, 55, 62];
    let trits = (0..3)
        .map(|i| {
            let mut state = Shake256::default();
            state.update(b"fixed trits");
            state.update(&[i]);
            let mut stream = vec![0u8; width];
            state.finalize_xof().read(&mut stream);
            stream.iter().map(|b| i16::from(b % 3) - 1).collect()
        })
        .collect();
    let raw = Fixture::enroll(trits, fresh);
    let scale_points: Vec<_> = scales
        .iter()
        .map(|&s| {
            (signed(i64::from(s)) * u() + fresh() * h())
                .compress()
                .to_bytes()
        })
        .collect();
    let weights = raw
        .weights
        .iter()
        .zip(scales)
        .map(|(row, s)| row.iter().map(|w| w * s).collect())
        .collect();
    let effective = Fixture::enroll(weights, fresh);
    // Bind the same enrollment fields as private_scales.statement. This
    // fixture trusts their derivation and does not prove registration.
    let width_bytes = signed(width as i64).to_bytes();
    let n = signed(scales.len() as i64).to_bytes();
    let mut parts = vec![&width_bytes[..], &n[..]];
    parts.extend(
        raw.rows
            .iter()
            .chain(&scale_points)
            .chain(&effective.rows)
            .map(|v| &v[..]),
    );
    let root = digest(b"epoch27/private-scales/registered-floor-v1", &parts);
    (effective, root)
}

#[test]
fn prefix_64_5120() {
    const D: usize = 5120;
    const T: usize = 64;
    // Independent SHAKE256 byte stream and signed Math.floor(dot / 256).
    let expected = b"0122011100112211101211002020211122210002002020001120010012121112";
    let mut fresh = test_coins(b"prefix");
    let (f, root) = prefix_release(D, &mut fresh);
    let prompt = std::array::from_fn(|i| i as u8);
    let job = [91u8; 32];
    let start = Instant::now();
    let mut xs = Vec::new();
    let mut labels = Vec::new();
    for &digit in expected {
        let x = benchmark_input(&prompt, &labels, D);
        let (cs, _) = witness(&f.weights, std::slice::from_ref(&x));
        assert_eq!(cs[0] as u8, digit - b'0');
        labels.push(cs[0] as u8);
        xs.push(x);
    }
    let (ids, bits) = witness(&f.weights, &xs);
    assert_eq!(ids.len(), T);
    assert!(ids.iter().zip(&labels).all(|(&i, &b)| i == usize::from(b)));
    let ctx = benchmark_job(&job, &prompt, &root, T);
    let issued = Instant::now();
    let proof = f.issue(&ctx, &xs, &ids, &bits, &mut fresh);
    assert_eq!(proof.len(), 2080);
    // Independent reconstruction using Ruby integers, OpenSSL SHAKE256
    // and libsodium. This pins all responses, including the 64-draw mix.
    assert_eq!(
        &Sha512::digest(&proof)[..],
        &[
            63, 11, 183, 241, 62, 84, 161, 130, 196, 222, 196, 184, 68, 5, 9, 48, 206, 77, 255,
            137, 254, 115, 33, 253, 192, 184, 233, 79, 38, 56, 179, 211, 227, 212, 56, 238, 63,
            231, 93, 111, 131, 197, 120, 252, 154, 243, 217, 232, 37, 106, 153, 26, 242, 21, 233,
            30, 72, 153, 150, 208, 178, 65, 154, 167
        ]
    );
    let cold = Instant::now();
    let mut verifier = Verifier::default();
    let check = |verifier: &mut Verifier, job: &[u8; 32], labels: &[u8]| {
        verifier.verify_benchmark(&f.pin, job, &prompt, &root, &f.rows, D, T, labels, &proof)
    };
    assert!(check(&mut verifier, &job, &labels));
    let first = cold.elapsed();
    let mut warm = Vec::new();
    for _ in 0..3 {
        let now = Instant::now();
        assert!(check(&mut verifier, &job, &labels));
        warm.push(now.elapsed());
    }
    // Switch only the final bit equation to separate point multiplications,
    // keeping the proof, cached bases and public input derivation identical.
    verifier.direct_bit_sum = true;
    let now = Instant::now();
    assert!(check(&mut verifier, &job, &labels));
    let direct = now.elapsed();
    verifier.direct_bit_sum = false;
    assert!(verifier.verify(&f.pin, &ctx, &f.rows, &xs, &ids, &proof));
    eprintln!("folded 64x3x5120 labels={} proof_bytes={} chain_and_witness={:?} prove={:?} cold_verify={first:?} warm_verify={warm:?} warm_direct_bit_sum={direct:?}",
        std::str::from_utf8(expected).unwrap(),proof.len(),issued-start,cold-issued);
    assert!(!check(&mut verifier, &[92; 32], &labels));
    for i in [0, T / 2, T - 1] {
        let mut other = labels.clone();
        other[i] = (other[i] + 1) % 3;
        assert!(!check(&mut verifier, &job, &other));
    }
}

/// Run manually on a benchmark host. Enrollment pads 245,760 bits to
/// 262,144 and constructs two public generator arrays at that size.
#[test]
#[ignore = "full 3x5120 enrollment, then two 64-draw jobs"]
fn registered_prefix_64_5120() {
    const D: usize = 5120;
    let mut fresh = test_coins(b"prefix");
    let (f, root) = prefix_release(D, &mut fresh);
    let start = Instant::now();
    let proof = f.eligibility(&f.coefficient_bits(), &mut fresh);
    let made = Instant::now();
    assert_eq!(proof.len(), 2400);
    // Discard the one-time enrollment generator arrays before serving jobs.
    let registered =
        RegisteredReadout::register(&mut Verifier::default(), &f.pin, &f.rows, D, &proof).unwrap();
    eprintln!(
        "effective enrollment bytes={} issue={:?} check={:?}",
        proof.len(),
        made - start,
        made.elapsed()
    );
    let mut verifier = Verifier::default();
    for b in [0u8, 1] {
        let prompt = std::array::from_fn(|i| i as u8 + b);
        let job = [91u8 + b; 32];
        let mut labels = Vec::new();
        let mut xs = Vec::new();
        for _ in 0..64 {
            let x = benchmark_input(&prompt, &labels, D);
            labels.push(witness(&f.weights, std::slice::from_ref(&x)).0[0] as u8);
            xs.push(x);
        }
        let (ids, bits) = witness(&f.weights, &xs);
        let ctx = benchmark_job(&job, &prompt, &root, 64);
        let packet = f.issue(&ctx, &xs, &ids, &bits, &mut fresh);
        assert_eq!(packet.len(), 2080);
        let now = Instant::now();
        assert!(registered.verify_bound(&mut verifier, &ctx, &xs, &ids, &packet));
        eprintln!(
            "enrolled job {b} decisions={} bytes={} verify={:?}",
            ids.len(),
            packet.len(),
            now.elapsed()
        );
    }
}
