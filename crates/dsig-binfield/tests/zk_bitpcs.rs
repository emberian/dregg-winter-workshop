//! The hiding bit-table commitment: round trips, refusals, and the leak it closes.

use dsig_binfield::pcs::{self, BinPcsParams};
use dsig_binfield::poly::{eq_table, mle_eval_bits};
use dsig_binfield::zk_bitpcs::{self, LANE_VARS, ZkBitError, ZkBitParams, blinding_spans, lanes};
use dsig_binfield::{BinExt, BinTranscript, GF2_64};
use dsig_field::rng::XofRng;

const N: usize = 18;

fn ext(rng: &mut XofRng) -> BinExt {
    BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
}

fn point(rng: &mut XofRng) -> Vec<BinExt> {
    (0..N).map(|_| ext(rng)).collect()
}

fn random_table(rng: &mut XofRng) -> Vec<u64> {
    (0..1usize << (N - 6)).map(|_| rng.next_u64()).collect()
}

fn prove(words: &[u64], z: &[BinExt], seed: u8) -> (zk_bitpcs::ZkBitCommitment, zk_bitpcs::ZkBitProof) {
    let params = ZkBitParams::qrom_128(N).unwrap();
    let mut rng = XofRng::from_seed([seed; 32]);
    let state = zk_bitpcs::commit(&params, words, || ext(&mut rng));
    let c = state.commitment();
    let v = mle_eval_bits(words, z);
    let proof = zk_bitpcs::open(state, z, v, &mut BinTranscript::new(b"zkbit-test")).unwrap();
    (c, proof)
}

fn check(c: &zk_bitpcs::ZkBitCommitment, z: &[BinExt], v: BinExt, proof: &zk_bitpcs::ZkBitProof) -> Result<(), ZkBitError> {
    zk_bitpcs::verify(&ZkBitParams::qrom_128(N).unwrap(), c, z, v, proof, &mut BinTranscript::new(b"zkbit-test"))
}

#[test]
fn an_honest_opening_verifies_and_a_wrong_value_or_lane_does_not() {
    let mut rng = XofRng::from_seed([1; 32]);
    let words = random_table(&mut rng);
    let z = point(&mut rng);
    assert!(blinding_spans(&z));
    let (c, proof) = prove(&words, &z, 2);
    let v = mle_eval_bits(&words, &z);
    check(&c, &z, v, &proof).unwrap();
    assert_eq!(check(&c, &z, v + BinExt::ONE, &proof), Err(ZkBitError::Lanes));
    // A lane changed in an old proof together with the claimed value (a fresh proof for such a
    // false query is the unit test `a_false_ring_query_is_rejected` in the module).
    let mut bad = proof.clone();
    bad.lanes[0] += BinExt::ONE;
    let v_bad = v + eq_table(&z[..LANE_VARS])[0];
    assert!(matches!(check(&c, &z, v_bad, &bad), Err(ZkBitError::Pcs(_))));
    let encoded = proof.to_bytes();
    assert_eq!(encoded.len(), proof.byte_len());
    assert_eq!(dsig_binfield::zk_bitpcs::ZkBitProof::from_bytes(&encoded), Some(proof.clone()));
    assert!(dsig_binfield::zk_bitpcs::ZkBitProof::from_bytes(&encoded[..encoded.len()-1]).is_none());
    let pcs = proof.pcs.to_bytes();
    assert_eq!(dsig_binfield::zk_pcs::ZkPcsProof::from_bytes(&pcs), Some(proof.pcs.clone()));
    println!("zk bit opening at 2^{N} bits: {} bytes", proof.byte_len());
}

#[test]
fn points_that_do_not_hide_are_refused() {
    let mut rng = XofRng::from_seed([3; 32]);
    let words = random_table(&mut rng);
    let mut z = point(&mut rng);
    z[N - 1] = BinExt::ZERO;
    assert!(!blinding_spans(&z));
    let params = ZkBitParams::qrom_128(N).unwrap();
    let state = zk_bitpcs::commit(&params, &words, || ext(&mut rng));
    let v = mle_eval_bits(&words, &z);
    assert_eq!(zk_bitpcs::open(state, &z, v, &mut BinTranscript::new(b"t")).err(), Some(ZkBitError::Blinding));
    // Coordinates in GF(2^64) only span a 64-dimensional subspace.
    let mut z = point(&mut rng);
    for c in &mut z[LANE_VARS..N - 1] {
        *c = BinExt::from_gf64(c.0[0]);
    }
    assert!(!blinding_spans(&z));
    let state = zk_bitpcs::commit(&params, &words, || ext(&mut rng));
    let v = mle_eval_bits(&words, &z);
    assert_eq!(zk_bitpcs::open(state, &z, v, &mut BinTranscript::new(b"t")).err(), Some(ZkBitError::Blinding));
    // And the prover refuses a value its table does not have.
    let z = point(&mut rng);
    let state = zk_bitpcs::commit(&params, &words, || ext(&mut rng));
    let v = mle_eval_bits(&words, &z) + BinExt::ONE;
    assert_eq!(zk_bitpcs::open(state, &z, v, &mut BinTranscript::new(b"t")).err(), Some(ZkBitError::Lanes));
}

/// Solve `Σ_y c_y e_y = target` over `GF(2)`; `None` if `target` is outside the span.
fn gf2_solve(e: &[BinExt], target: BinExt) -> Option<Vec<bool>> {
    let to = |v: &BinExt| -> [u64; 5] { core::array::from_fn(|i| v.0[i].0) };
    // Rows of (vector, combination of inputs).
    let mut rows: Vec<([u64; 5], Vec<u64>, usize)> = Vec::new();
    let words = e.len().div_ceil(64);
    for (y, v) in e.iter().enumerate() {
        let mut x = to(v);
        let mut comb = vec![0u64; words];
        comb[y / 64] |= 1 << (y % 64);
        for (r, rc, p) in &rows {
            if (x[p / 64] >> (p % 64)) & 1 == 1 {
                (0..5).for_each(|i| x[i] ^= r[i]);
                (0..words).for_each(|i| comb[i] ^= rc[i]);
            }
        }
        if let Some(p) = (0..320).find(|&p| (x[p / 64] >> (p % 64)) & 1 == 1) {
            rows.push((x, comb, p));
        }
    }
    let mut x = to(&target);
    let mut comb = vec![0u64; words];
    for (r, rc, p) in &rows {
        if (x[p / 64] >> (p % 64)) & 1 == 1 {
            (0..5).for_each(|i| x[i] ^= r[i]);
            (0..words).for_each(|i| comb[i] ^= rc[i]);
        }
    }
    (x == [0; 5]).then(|| (0..e.len()).map(|y| (comb[y / 64] >> (y % 64)) & 1 == 1).collect())
}

fn bit(words: &[u64], p: usize) -> bool {
    (words[p / 64] >> (p % 64)) & 1 == 1
}

fn flip(words: &mut [u64], p: usize) {
    words[p / 64] ^= 1 << (p % 64);
}

/// **The leak, and the commitment that closes it.** Two tables with the same claim value at `z`
/// whose data halves differ in a known bit:
///
/// * the plain `BinPcs` opening sends the lanes of the committed table, which differ between the
///   two, so a distinguisher that knows both candidates reads off the bit, every time;
/// * the hiding opening: for every blinding half of the first table there is one of the second
///   (an XOR translation, solved here) under which every lane, and so the claim and the ring
///   switch's linear query, is the same. This test checks the lanes only. The rest of the view
///   is the zero-knowledge BaseFold's, which depends on the table only through that query in the
///   interactive ideal-commitment model of `Dsig.Crypto.ZkBaseFold.basefold_simulator_bijection`;
///   nothing here checks it.
#[test]
fn regression_plain_openings_reveal_a_bit_and_hiding_ones_do_not() {
    let mut rng = XofRng::from_seed([5; 32]);
    let z = point(&mut rng);
    assert!(blinding_spans(&z));
    let half = 1usize << (N - 1);
    let t0 = random_table(&mut rng);

    // A data-half difference with no effect on m~(z): 321 positions are GF(2)-dependent.
    let eq = eq_table(&z);
    let cand: Vec<usize> = (0..330).map(|i| (i * 97) % half).collect();
    let dep = {
        let e: Vec<BinExt> = cand[1..].iter().map(|&p| eq[p]).collect();
        let c = gf2_solve(&e, eq[cand[0]]).expect("330 vectors of dimension 320 are dependent");
        let mut d = vec![cand[0]];
        d.extend(cand[1..].iter().zip(c).filter(|(_, b)| *b).map(|(&p, _)| p));
        d
    };
    let mut t1 = t0.clone();
    dep.iter().for_each(|&p| flip(&mut t1, p));
    let witness_bit = dep[0];
    assert_ne!(bit(&t0, witness_bit), bit(&t1, witness_bit));
    assert_eq!(mle_eval_bits(&t0, &z), mle_eval_bits(&t1, &z), "the same claim");

    // Plain BinPcs: the lanes in the proof are the committed table's, and they tell the two apart.
    let params = BinPcsParams::qrom_128(N).unwrap();
    let plain = |words: &[u64]| {
        let (_, state) = pcs::commit(&params, words);
        pcs::open(&params, &state, &[(z.clone(), mle_eval_bits(words, &z))], &mut BinTranscript::new(b"plain")).unwrap()
    };
    let (l0, l1) = (lanes(&t0, &z[LANE_VARS..]), lanes(&t1, &z[LANE_VARS..]));
    assert_ne!(l0, l1);
    for (committed, expect_bit) in [(&t0, bit(&t0, witness_bit)), (&t1, bit(&t1, witness_bit))] {
        let proof = plain(committed);
        let guess = if proof.lane_evals[0] == l0 { bit(&t0, witness_bit) } else { bit(&t1, witness_bit) };
        assert_eq!(guess, expect_bit, "the distinguisher recovers the witness bit from a plain opening");
    }

    // Hiding: choose t1's blinding half so that every lane equals t0's.
    let zb = z[N - 1];
    let e_prime = eq_table(&z[LANE_VARS..N - 1]);
    let data_lanes = |w: &[u64]| {
        let mut d = w.to_vec();
        d[half / 64..].iter_mut().for_each(|x| *x = 0);
        lanes(&d, &z[LANE_VARS..])
    };
    let (d0, d1) = (data_lanes(&t0), data_lanes(&t1));
    let mut t1h = t1.clone();
    for u in 0..64 {
        // The data halves' lanes already carry the factor (1 + zb); the blinding half's carry zb:
        // d0_u + d1_u = zb Σ_y c_y e'_y.
        let target = (d0[u] + d1[u]) * zb.inverse();
        let c = gf2_solve(&e_prime, target).expect("the blinding bits of a lane span the field");
        for (y, on) in c.into_iter().enumerate() {
            if on {
                flip(&mut t1h, half + 64 * y + u);
            }
        }
    }
    assert_eq!(lanes(&t1h, &z[LANE_VARS..]), l0, "every lane matches");
    assert_eq!(mle_eval_bits(&t1h, &z), mle_eval_bits(&t0, &z));
    assert_ne!(bit(&t1h, witness_bit), bit(&t0, witness_bit), "with the data bit still different");
    // Both open and verify, with the same lanes in the proof.
    let (c0, p0) = prove(&t0, &z, 7);
    let (c1, p1) = prove(&t1h, &z, 8);
    assert_eq!(p0.lanes, p1.lanes);
    check(&c0, &z, mle_eval_bits(&t0, &z), &p0).unwrap();
    check(&c1, &z, mle_eval_bits(&t1h, &z), &p1).unwrap();
}
