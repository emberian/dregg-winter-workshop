//! Several multilinear claims on one packed bit table, reduced to one.
//!
//! Claims `T~(z_j) = v_j` over `GF(2^320)` on the same table `T : {0,1}^n -> {0,1}` become, with a
//! challenge `gamma`, the single sum `sum_x T(x) W(x) = sum_j gamma^j v_j` for
//! `W = sum_j gamma^j eq(z_j, .)`. A degree-2 sumcheck reduces it to `T~(r) = v` at a fresh point
//! `r`, with the verifier evaluating `W~(r) = sum_j gamma^j eq(z_j, r)` itself.
//!
//! Each round sends `(c0, c2)` of the round polynomial `c0 + c1 X + c2 X^2`; in characteristic 2
//! the round claim `g(0) + g(1)` equals `c1 + c2`, which fixes `c1`.
//!
//! Soundness: if some claim is false, `sum_j gamma^j (T~(z_j) - v_j)` is a nonzero polynomial of
//! degree below the number of claims in `gamma`, and a false sum survives `n` degree-2 rounds
//! with probability at most `2n / 2^320`.

use dsig_binfield::poly::{eq_eval, eq_table, fold};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript};
use dsig_field::par;

/// `T~(point) = value` on a packed bit table (`point[i]` binds index bit `i`).
pub type BinClaim = (Vec<BinExt>, BinExt);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BatchProof {
    /// `(c0, c2)` of each round polynomial, variable `0` first.
    pub rounds: Vec<[BinExt; 2]>,
    /// `T~(r)` at the sumcheck point `r`.
    pub value: BinExt,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BatchError {
    /// No claims, claims on different numbers of variables, or a proof with the wrong round count.
    Shape,
    /// The final round claim is not `value * W~(r)`.
    FinalCheck,
}

impl BatchProof {
    pub fn byte_len(&self) -> usize {
        (2 * self.rounds.len() + 1) * BIN_EXT_BYTES
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.byte_len());
        for e in self.rounds.iter().flatten().chain([&self.value]) {
            out.extend_from_slice(&e.to_bytes());
        }
        out
    }

    /// Decode a proof over `num_vars` variables; `None` unless the length is exact.
    pub fn from_bytes(num_vars: usize, bytes: &[u8]) -> Option<Self> {
        if bytes.len() != (2 * num_vars + 1) * BIN_EXT_BYTES {
            return None;
        }
        let mut elems = bytes.chunks_exact(BIN_EXT_BYTES).map(|c| BinExt::from_bytes(c.try_into().unwrap()));
        let rounds = (0..num_vars).map(|_| Some([elems.next()?, elems.next()?])).collect::<Option<_>>()?;
        Some(Self { rounds, value: elems.next()? })
    }
}

/// Absorb the claims and draw the batching coefficients `gamma^0, gamma^1, ...`.
fn bind_claims(t: &mut BinTranscript, num_vars: usize, claims: &[BinClaim]) -> Vec<BinExt> {
    let mut head = [0u8; 16];
    head[..8].copy_from_slice(&(num_vars as u64).to_le_bytes());
    head[8..].copy_from_slice(&(claims.len() as u64).to_le_bytes());
    t.absorb(b"dsig-compress/batch", &head);
    for (z, v) in claims {
        t.absorb_ext(b"dsig-compress/batch-point", z);
        t.absorb_ext(b"dsig-compress/batch-value", &[*v]);
    }
    let gamma = t.challenge_ext();
    core::iter::successors(Some(BinExt::ONE), |p| Some(*p * gamma)).take(claims.len()).collect()
}

fn shape(claims: &[BinClaim]) -> Result<usize, BatchError> {
    let n = claims.first().ok_or(BatchError::Shape)?.0.len();
    if n == 0 || claims.iter().any(|(z, _)| z.len() != n) {
        return Err(BatchError::Shape);
    }
    Ok(n)
}

/// `g(r)` for the round polynomial with `g(0) = c0`, leading coefficient `c2` and
/// `g(0) + g(1) = claim`.
#[inline]
fn round_eval(claim: BinExt, [c0, c2]: [BinExt; 2], r: BinExt) -> BinExt {
    c0 ^ (r * ((claim ^ c2) ^ (c2 * r)))
}

fn send(t: &mut BinTranscript, msg: [BinExt; 2]) -> BinExt {
    t.absorb_ext(b"dsig-compress/batch-round", &msg);
    t.challenge_ext()
}

/// Reduce `claims` on the packed bit table `words` (bit `b` of word `w` is index `64 w + b`) to
/// one claim. Returns the proof and the point `r`; the reduced claim is `(r, proof.value)`.
///
/// The claims are not checked against the table: a false claim yields a proof the verifier's
/// later opening of `(r, proof.value)` cannot satisfy.
pub fn prove_batch(
    words: &[u64],
    claims: &[BinClaim],
    t: &mut BinTranscript,
) -> Result<(BatchProof, Vec<BinExt>), BatchError> {
    let n = shape(claims)?;
    if n < 7 || words.len() != 1usize << (n - 6) {
        return Err(BatchError::Shape);
    }
    let coef = bind_claims(t, n, claims);
    let mut w = vec![BinExt::ZERO; 1usize << n];
    for ((z, _), c) in claims.iter().zip(&coef) {
        let eq = eq_table(z);
        par::for_each_chunk_mut(&mut w, 1 << 12, |off, part| {
            for (k, slot) in part.iter_mut().enumerate() {
                *slot ^= *c * eq[off + k];
            }
        });
    }
    let bit = |i: usize| (words[i >> 6] >> (i & 63)) & 1 == 1;
    let xor2 = |a: [BinExt; 2], b: [BinExt; 2]| [a[0] ^ b[0], a[1] ^ b[1]];

    // Round 0 reads the bits directly.
    let msg = par::fold_range(
        1usize << (n - 1),
        1 << 12,
        || [BinExt::ZERO; 2],
        |mut acc, j| {
            let (b0, b1) = (bit(2 * j), bit(2 * j + 1));
            if b0 {
                acc[0] ^= w[2 * j];
            }
            if b0 != b1 {
                acc[1] ^= w[2 * j] ^ w[2 * j + 1];
            }
            acc
        },
        xor2,
    );
    let mut rounds = Vec::with_capacity(n);
    let mut point = Vec::with_capacity(n);
    let r = send(t, msg);
    rounds.push(msg);
    point.push(r);
    let mut b: Vec<BinExt> = par::map_range(1usize << (n - 1), 1 << 13, |j| match (bit(2 * j), bit(2 * j + 1)) {
        (false, false) => BinExt::ZERO,
        (true, true) => BinExt::ONE,
        (false, true) => r,
        (true, false) => BinExt::ONE ^ r,
    });
    w = fold(&w, r);

    for _ in 1..n {
        let msg = par::fold_range(
            b.len() / 2,
            1 << 10,
            || [BinExt::ZERO; 2],
            |mut acc, j| {
                acc[0] ^= b[2 * j] * w[2 * j];
                acc[1] ^= (b[2 * j] ^ b[2 * j + 1]) * (w[2 * j] ^ w[2 * j + 1]);
                acc
            },
            xor2,
        );
        let r = send(t, msg);
        rounds.push(msg);
        point.push(r);
        b = fold(&b, r);
        w = fold(&w, r);
    }
    let value = b[0];
    t.absorb_ext(b"dsig-compress/batch-final", &[value]);
    Ok((BatchProof { rounds, value }, point))
}

/// Verify [`prove_batch`] for `claims`; returns the reduced claim `(r, T~(r))`, which the caller
/// must still discharge against the table's commitment.
pub fn verify_batch(claims: &[BinClaim], proof: &BatchProof, t: &mut BinTranscript) -> Result<BinClaim, BatchError> {
    let n = shape(claims)?;
    if proof.rounds.len() != n {
        return Err(BatchError::Shape);
    }
    let coef = bind_claims(t, n, claims);
    let mut claim = claims.iter().zip(&coef).fold(BinExt::ZERO, |acc, ((_, v), c)| acc ^ (*c * *v));
    let mut point = Vec::with_capacity(n);
    for msg in &proof.rounds {
        let r = send(t, *msg);
        claim = round_eval(claim, *msg, r);
        point.push(r);
    }
    let w_at = claims.iter().zip(&coef).fold(BinExt::ZERO, |acc, ((z, _), c)| acc ^ (*c * eq_eval(z, &point)));
    if claim != proof.value * w_at {
        return Err(BatchError::FinalCheck);
    }
    t.absorb_ext(b"dsig-compress/batch-final", &[proof.value]);
    Ok((point, proof.value))
}

#[cfg(test)]
mod tests {
    use dsig_binfield::poly::mle_eval_bits;

    use super::*;

    fn table(n: usize, seed: u64) -> Vec<u64> {
        let mut x = seed | 1;
        (0..1usize << (n - 6))
            .map(|_| {
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                x
            })
            .collect()
    }

    fn claims_on(words: &[u64], n: usize, count: usize) -> Vec<BinClaim> {
        let mut t = BinTranscript::new(b"batch-test/points");
        (0..count)
            .map(|_| {
                let z = t.challenge_exts(n);
                let v = mle_eval_bits(words, &z);
                (z, v)
            })
            .collect()
    }

    #[test]
    fn reduced_claim_is_the_table_at_the_sumcheck_point() {
        for (n, count) in [(7usize, 1usize), (9, 3), (14, 4)] {
            let words = table(n, 0x9e37 + n as u64);
            let claims = claims_on(&words, n, count);
            let (proof, point) = prove_batch(&words, &claims, &mut BinTranscript::new(b"batch-test")).unwrap();
            assert_eq!(proof.value, mle_eval_bits(&words, &point));
            let (r, v) = verify_batch(&claims, &proof, &mut BinTranscript::new(b"batch-test")).unwrap();
            assert_eq!((r, v), (point, proof.value));
            assert_eq!(BatchProof::from_bytes(n, &proof.to_bytes()).unwrap(), proof);
            assert!(BatchProof::from_bytes(n + 1, &proof.to_bytes()).is_none());
        }
    }

    /// A verifier that skipped the final check `claim == value * W~(r)` would accept each of
    /// these.
    #[test]
    fn regression_false_claims_and_tampered_rounds_are_rejected() {
        let n = 10;
        let words = table(n, 77);
        let claims = claims_on(&words, n, 3);
        let (proof, _) = prove_batch(&words, &claims, &mut BinTranscript::new(b"batch-test")).unwrap();
        let check = |claims: &[BinClaim], proof: &BatchProof| verify_batch(claims, proof, &mut BinTranscript::new(b"batch-test"));
        check(&claims, &proof).unwrap();

        // The honest proof against a statement with one false value.
        for j in 0..claims.len() {
            let mut bad = claims.clone();
            bad[j].1 ^= BinExt::ONE;
            assert_eq!(check(&bad, &proof), Err(BatchError::FinalCheck));
        }
        // A proof made for the false statement: the reduced value is no longer the table's.
        let mut false_claims = claims.clone();
        false_claims[1].1 ^= BinExt::ONE;
        let (forged, point) = prove_batch(&words, &false_claims, &mut BinTranscript::new(b"batch-test")).unwrap();
        assert_eq!(forged.value, mle_eval_bits(&words, &point));
        assert_eq!(check(&false_claims, &forged), Err(BatchError::FinalCheck));
        // Tampered round messages and final value.
        for rnd in [0, n / 2, n - 1] {
            for k in 0..2 {
                let mut bad = proof.clone();
                bad.rounds[rnd][k] ^= BinExt::ONE;
                assert_eq!(check(&claims, &bad), Err(BatchError::FinalCheck));
            }
        }
        let mut bad = proof.clone();
        bad.value ^= BinExt::ONE;
        assert_eq!(check(&claims, &bad), Err(BatchError::FinalCheck));
        // Shapes.
        let mut short = proof.clone();
        short.rounds.pop();
        assert_eq!(check(&claims, &short), Err(BatchError::Shape));
        assert_eq!(check(&[], &proof), Err(BatchError::Shape));
    }

    /// Two false values chosen to cancel under the honest statement's `gamma`: `v_0 += gamma d`
    /// and `v_1 += d` leave `v_0 + gamma v_1` unchanged in characteristic 2. A verifier that drew
    /// `gamma` without absorbing the claimed values would accept the honest proof for them. Here
    /// the changed values change `gamma`, the cancellation is lost, and the proof is rejected.
    #[test]
    fn regression_values_that_cancel_under_an_unbound_gamma_are_rejected() {
        let n = 10;
        let words = table(n, 78);
        let claims = claims_on(&words, n, 3);
        let (proof, _) = prove_batch(&words, &claims, &mut BinTranscript::new(b"batch-test")).unwrap();
        let coef = bind_claims(&mut BinTranscript::new(b"batch-test"), n, &claims);
        let gamma = coef[1];
        let d = claims[2].1 ^ BinExt::ONE;
        assert_ne!(d, BinExt::ZERO);
        let mut bad = claims.clone();
        bad[0].1 ^= gamma * d;
        bad[1].1 ^= d;
        // Under the honest coefficients the batched sums agree, so every later check would pass.
        let sum = |cs: &[BinClaim]| cs.iter().zip(&coef).fold(BinExt::ZERO, |acc, ((_, v), c)| acc ^ (*c * *v));
        assert_eq!(sum(&bad), sum(&claims));
        assert!(bad[0].1 != claims[0].1 && bad[1].1 != claims[1].1);
        // With the values bound, the verifier's coefficients differ and it rejects.
        assert_ne!(bind_claims(&mut BinTranscript::new(b"batch-test"), n, &bad), coef);
        assert_eq!(verify_batch(&bad, &proof, &mut BinTranscript::new(b"batch-test")), Err(BatchError::FinalCheck));
    }
}
