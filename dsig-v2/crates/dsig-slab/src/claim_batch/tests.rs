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
    let mut t = BinTranscript::new(b"claim-batch-test/points");
    (0..count)
        .map(|_| {
            let z = t.challenge_exts(n);
            let v = mle_eval_bits(words, &z);
            (z, v)
        })
        .collect()
}

/// Claims lifted from aligned sub-cubes: the top coordinates are bits, so `eq(hi, .)` vanishes
/// outside the sub-cube and the lane pass skips it.
fn lifted_claims_on(words: &[u64], n: usize, subs: &[(usize, usize)]) -> Vec<BinClaim> {
    let mut t = BinTranscript::new(b"claim-batch-test/lifted");
    subs.iter()
        .filter(|&&(vars, sel)| vars <= n && sel < 1 << (n - vars))
        .map(|&(vars, sel)| {
            let mut z = t.challenge_exts(vars);
            z.extend((0..n - vars).map(|i| BinExt::from_bit((sel >> i) & 1 == 1)));
            let v = mle_eval_bits(words, &z);
            (z, v)
        })
        .collect()
}

/// The protocol written out over the dense `2^n` tables: the streamed prover must send the same
/// messages.
fn dense_reference(words: &[u64], claims: &[BinClaim], t: &mut BinTranscript) -> (ClaimBatchProof, Vec<BinExt>) {
    let n = claims[0].0.len();
    let coef = bind_claims(t, n, claims);
    let mut w = vec![BinExt::ZERO; 1 << n];
    for ((z, _), c) in claims.iter().zip(&coef) {
        for (slot, e) in w.iter_mut().zip(eq_table(z)) {
            *slot ^= *c * e;
        }
    }
    let mut m: Vec<BinExt> = (0..1usize << n).map(|i| BinExt::from_bit((words[i >> 6] >> (i & 63)) & 1 == 1)).collect();
    let (mut rounds, mut point) = (Vec::new(), Vec::new());
    for _ in 0..n {
        let msg = pair_products_c02(&w, &m);
        let r = send(t, msg);
        rounds.push(msg);
        point.push(r);
        w = fold(&w, r);
        m = fold(&m, r);
    }
    t.absorb_ext(LABEL_FINAL, &[m[0]]);
    (ClaimBatchProof { rounds, value: m[0] }, point)
}

fn check(claims: &[BinClaim], proof: &ClaimBatchProof) -> Result<BinClaim, ClaimBatchError> {
    verify_claim_batch(claims, proof, &mut BinTranscript::new(b"claim-batch-test"))
}

#[test]
fn streamed_prover_matches_the_dense_protocol_and_reduces_to_the_table() {
    for (n, count) in [(7usize, 1usize), (9, 3), (14, 4), (16, 2)] {
        let words = table(n, 0x9e37 + n as u64);
        let mut claims = claims_on(&words, n, count);
        claims.extend(lifted_claims_on(&words, n, &[(n - 2, 1), (8, 3), (n - 1, 0)]));
        let mut tp = BinTranscript::new(b"claim-batch-test");
        let (proof, point) = prove_claim_batch(&words, &claims, &mut tp).unwrap();
        let mut tr = BinTranscript::new(b"claim-batch-test");
        let (dense, dense_point) = dense_reference(&words, &claims, &mut tr);
        assert_eq!((&proof, &point), (&dense, &dense_point), "n = {n}");
        assert_eq!(proof.value, mle_eval_bits(&words, &point));
        let mut tv = BinTranscript::new(b"claim-batch-test");
        let (r, v) = verify_claim_batch(&claims, &proof, &mut tv).unwrap();
        assert_eq!((r, v), (point, proof.value));
        let next = tp.challenge_ext();
        assert_eq!((tr.challenge_ext(), tv.challenge_ext()), (next, next), "transcripts end in the same state");
        assert_eq!(ClaimBatchProof::from_bytes(n, &proof.to_bytes()).unwrap(), proof);
        assert!(ClaimBatchProof::from_bytes(n + 1, &proof.to_bytes()).is_none());
    }
}

/// Each lie is told in the statement; the honest proof, and a proof made for the lie, are both
/// rejected or reduce to a false claim on the table.
#[test]
fn false_moved_and_dropped_claims_are_rejected() {
    let n = 12;
    let words = table(n, 77);
    let mut claims = claims_on(&words, n, 3);
    claims.extend(lifted_claims_on(&words, n, &[(9, 5)]));
    let (proof, _) = prove_claim_batch(&words, &claims, &mut BinTranscript::new(b"claim-batch-test")).unwrap();
    check(&claims, &proof).unwrap();

    // One false value: the honest proof fails the final check; a proof made for the false
    // statement passes the batch and reduces to a claim the table does not satisfy.
    for j in 0..claims.len() {
        let mut bad = claims.clone();
        bad[j].1 ^= BinExt::ONE;
        assert_eq!(check(&bad, &proof), Err(ClaimBatchError::FinalCheck));
        let (forged, point) = prove_claim_batch(&words, &bad, &mut BinTranscript::new(b"claim-batch-test")).unwrap();
        assert_eq!(forged.value, mle_eval_bits(&words, &point));
        assert_eq!(check(&bad, &forged), Err(ClaimBatchError::FinalCheck));
        // The forger's only way through the final check is a value that is not the table's.
        let mut lying = forged.clone();
        let (r, _) = (point.clone(), ());
        let coef = bind_claims(&mut BinTranscript::new(b"claim-batch-test"), n, &bad);
        let w_at = bad.iter().zip(&coef).fold(BinExt::ZERO, |acc, ((z, _), c)| acc ^ (*c * eq_eval(z, &r)));
        let mut running = bad.iter().zip(&coef).fold(BinExt::ZERO, |acc, ((_, v), c)| acc ^ (*c * *v));
        let mut tt = BinTranscript::new(b"claim-batch-test");
        bind_claims(&mut tt, n, &bad);
        for msg in &forged.rounds {
            let r = send(&mut tt, *msg);
            running = round_eval(running, *msg, r);
        }
        lying.value = running * w_at.inverse();
        let (_, v) = check(&bad, &lying).expect("the batch alone cannot see the lie");
        assert_ne!(v, mle_eval_bits(&words, &point), "the reduced claim carries the lie to the opening");
    }

    // A delta moved between two claims (sum unchanged under gamma = 1).
    let d = claims[2].1 ^ BinExt::ONE;
    let mut moved = claims.clone();
    moved[0].1 ^= d;
    moved[1].1 ^= d;
    assert_eq!(check(&moved, &proof), Err(ClaimBatchError::FinalCheck));
    let (forged, point) = prove_claim_batch(&words, &moved, &mut BinTranscript::new(b"claim-batch-test")).unwrap();
    assert_eq!(check(&moved, &forged), Err(ClaimBatchError::FinalCheck));
    assert_eq!(forged.value, mle_eval_bits(&words, &point));

    // A dropped claim: the proof for all claims does not verify for fewer, nor the reverse.
    let dropped = &claims[..claims.len() - 1];
    assert_eq!(check(dropped, &proof), Err(ClaimBatchError::FinalCheck));
    let (short, _) = prove_claim_batch(&words, dropped, &mut BinTranscript::new(b"claim-batch-test")).unwrap();
    assert_eq!(check(&claims, &short), Err(ClaimBatchError::FinalCheck));

    // Tampered rounds and final value.
    for rnd in [0, LANE_VARS - 1, LANE_VARS, n - 1] {
        for k in 0..2 {
            let mut bad = proof.clone();
            bad.rounds[rnd][k] ^= BinExt::ONE;
            assert_eq!(check(&claims, &bad), Err(ClaimBatchError::FinalCheck));
        }
    }
    let mut bad = proof.clone();
    bad.value ^= BinExt::ONE;
    assert_eq!(check(&claims, &bad), Err(ClaimBatchError::FinalCheck));
    // Shapes.
    let mut short = proof.clone();
    short.rounds.pop();
    assert_eq!(check(&claims, &short), Err(ClaimBatchError::Shape));
    assert_eq!(check(&[], &proof), Err(ClaimBatchError::Shape));
    let mut ragged = claims.clone();
    ragged[1].0.pop();
    assert_eq!(check(&ragged, &proof), Err(ClaimBatchError::Shape));
    assert_eq!(prove_claim_batch(&words[1..], &claims, &mut BinTranscript::new(b"x")).unwrap_err(), ClaimBatchError::Shape);
}

/// A prover that picks its values after seeing `gamma`: `v_0 + gamma d` and `v_1 + d` leave
/// `v_0 + gamma v_1` unchanged in characteristic 2, so a verifier that drew `gamma` before
/// absorbing the values would accept the honest proof for them. The values are bound, the
/// coefficients change, and the proof is rejected.
#[test]
fn values_that_cancel_under_an_unbound_gamma_are_rejected() {
    let n = 10;
    let words = table(n, 78);
    let claims = claims_on(&words, n, 3);
    let (proof, _) = prove_claim_batch(&words, &claims, &mut BinTranscript::new(b"claim-batch-test")).unwrap();
    let coef = bind_claims(&mut BinTranscript::new(b"claim-batch-test"), n, &claims);
    let gamma = coef[1];
    let d = claims[2].1 ^ BinExt::ONE;
    assert_ne!(d, BinExt::ZERO);
    let mut bad = claims.clone();
    bad[0].1 ^= gamma * d;
    bad[1].1 ^= d;
    let sum = |cs: &[BinClaim]| cs.iter().zip(&coef).fold(BinExt::ZERO, |acc, ((_, v), c)| acc ^ (*c * *v));
    assert_eq!(sum(&bad), sum(&claims));
    assert!(bad[0].1 != claims[0].1 && bad[1].1 != claims[1].1);
    assert_ne!(bind_claims(&mut BinTranscript::new(b"claim-batch-test"), n, &bad), coef);
    assert_eq!(check(&bad, &proof), Err(ClaimBatchError::FinalCheck));
}
