//! Completeness and soundness falsifiers of the commitment.

use dsig_field::poly::mle_eval_base;
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp, Transcript};
use dsig_whir::{Commitment, WhirError, WhirParams, WhirProof, commit, open, stack_columns, stacked_point, verify};

type Claims = Vec<(Vec<Ext5>, Ext5)>;

struct Case {
    params: WhirParams,
    evals: Vec<Fp>,
    commitment: Commitment,
    claims: Claims,
    proof: WhirProof,
}

fn transcript() -> Transcript {
    let mut t = Transcript::new(b"dsig-whir/test");
    t.absorb(b"context", b"caller context");
    t
}

fn claims_for(evals: &[Fp], n: usize, count: usize, rng: &mut XofRng) -> Claims {
    (0..count)
        .map(|_| {
            let z: Vec<Ext5> = (0..n).map(|_| rng.ext5()).collect();
            let v = mle_eval_base(evals, &z);
            (z, v)
        })
        .collect()
}

fn case(n: usize, zk: bool, claims: usize, seed: u8) -> Case {
    let params = WhirParams::new(n, zk).expect("schedule");
    let mut rng = XofRng::from_seed([seed; 32]);
    let evals: Vec<Fp> = (0..1usize << n).map(|_| rng.fp()).collect();
    let (commitment, state) = commit(&params, &evals, &mut rng);
    let claims = claims_for(&evals, n, claims, &mut rng);
    let proof = open(&params, state, &claims, &mut transcript()).expect("open");
    Case { params, evals, commitment, claims, proof }
}

fn check(c: &Case, proof: &WhirProof) -> Result<(), WhirError> {
    verify(&c.params, &c.commitment, &c.claims, proof, &mut transcript())
}

fn complete(n: usize) {
    for zk in [false, true] {
        for claims in [1, 3] {
            let c = case(n, zk, claims, n as u8 + 2 * claims as u8 + zk as u8);
            assert_eq!(check(&c, &c.proof), Ok(()), "n={n} zk={zk} claims={claims}");
            let bytes = c.proof.to_bytes();
            assert!(bytes.len() <= c.params.schedule.proof_bytes_max, "size bound n={n} zk={zk}");
            assert_eq!(WhirProof::from_bytes(&bytes).as_ref(), Ok(&c.proof));
            assert_eq!(Commitment::from_bytes(&c.commitment.to_bytes()), Ok(c.commitment));
        }
    }
}

#[test]
fn completeness_n10() {
    complete(10);
}

#[test]
fn completeness_n14() {
    complete(14);
}

#[test]
#[cfg_attr(debug_assertions, ignore)]
fn completeness_n18() {
    complete(18);
}

#[test]
#[cfg_attr(debug_assertions, ignore)]
fn completeness_n22() {
    complete(22);
}

#[test]
fn stacked_columns_open_per_column() {
    let mut rng = XofRng::from_seed([77; 32]);
    let cols: Vec<Vec<Fp>> = (0..5).map(|_| (0..1 << 9).map(|_| rng.fp()).collect()).collect();
    let refs: Vec<&[Fp]> = cols.iter().map(|c| c.as_slice()).collect();
    let stacked = stack_columns(&refs);
    let n = stacked.len().trailing_zeros() as usize;
    let params = WhirParams::new(n, true).unwrap();
    let (commitment, state) = commit(&params, &stacked, &mut rng);
    let z: Vec<Ext5> = (0..9).map(|_| rng.ext5()).collect();
    let claims: Claims = [0usize, 3, 4].iter().map(|&i| (stacked_point(i, 5, &z), mle_eval_base(&cols[i], &z))).collect();
    let proof = open(&params, state, &claims, &mut transcript()).unwrap();
    assert_eq!(verify(&params, &commitment, &claims, &proof, &mut transcript()), Ok(()));
}

// ---- falsifiers: each plants one specific defect and must be rejected ----

/// A size whose shipped schedule has a second round with at least two sumcheck variables and
/// Merkle siblings in both settings (`2^14`: folds 4,2 and 4,3), which the falsifiers below tamper with.
fn falsifier_case(zk: bool) -> Case {
    let c = case(14, zk, 2, 40 + zk as u8);
    let r = &c.params.schedule.rounds;
    assert!(r.len() >= 2 && r[1].fold_vars >= 2, "zk={zk}: the falsifiers need a second round of two or more variables");
    c
}

#[test]
fn wrong_claimed_value_is_rejected() {
    for zk in [false, true] {
        let mut c = falsifier_case(zk);
        assert_eq!(check(&c, &c.proof), Ok(()));
        c.claims[1].1 += Ext5::ONE;
        // The prover is run on the false claim too: an honest-algorithm proof of a false value.
        let mut rng = XofRng::from_seed([1; 32]);
        let (commitment, state) = commit(&c.params, &c.evals, &mut rng);
        c.commitment = commitment;
        let lying = open(&c.params, state, &c.claims, &mut transcript()).unwrap();
        assert_eq!(check(&c, &lying), Err(WhirError::FinalClaim), "zk={zk}");
        assert!(check(&c, &c.proof).is_err());
    }
}

#[test]
fn claim_at_a_different_point_is_rejected() {
    for zk in [false, true] {
        let mut c = falsifier_case(zk);
        c.claims[0].0[3] += Ext5::ONE;
        assert!(check(&c, &c.proof).is_err(), "zk={zk}");
    }
}

#[test]
fn flipped_byte_in_an_opened_leaf_is_rejected() {
    for zk in [false, true] {
        let c = falsifier_case(zk);
        let mut p = c.proof.clone();
        p.rounds[0].opening.base[5] += Fp::ONE;
        assert_eq!(check(&c, &p), Err(WhirError::Merkle { round: 0 }), "zk={zk}");
        let mut p = c.proof.clone();
        p.rounds[1].opening.ext[0].0[2] += Fp::ONE;
        assert_eq!(check(&c, &p), Err(WhirError::Merkle { round: 1 }), "zk={zk}");
        if zk {
            let mut p = c.proof.clone();
            p.rounds[0].opening.salts[0][31] ^= 1;
            assert_eq!(check(&c, &p), Err(WhirError::Merkle { round: 0 }));
            let mut p = c.proof.clone();
            p.rounds[0].opening.ext[0].0[0] += Fp::ONE;
            assert_eq!(check(&c, &p), Err(WhirError::Merkle { round: 0 }));
        }
    }
}

#[test]
fn flipped_or_dropped_merkle_sibling_is_rejected() {
    for zk in [false, true] {
        let c = falsifier_case(zk);
        let mut p = c.proof.clone();
        p.rounds[0].opening.siblings[0][10] ^= 0x40;
        assert_eq!(check(&c, &p), Err(WhirError::Merkle { round: 0 }), "zk={zk}");
        let mut p = c.proof.clone();
        p.rounds[1].opening.siblings.pop();
        assert_eq!(check(&c, &p), Err(WhirError::Merkle { round: 1 }), "zk={zk}");
    }
}

#[test]
fn tampered_ood_answer_is_rejected() {
    for zk in [false, true] {
        let c = falsifier_case(zk);
        let mut p = c.proof.clone();
        if p.ood.is_empty() {
            // Unique decoding without zero knowledge has no initial OOD sample: tamper the
            // first later one if any, else check there is nothing to tamper.
            assert_eq!(c.params.schedule.ood0, 0);
            let r = p.rounds.iter_mut().find(|r| !r.next_ood.is_empty());
            let r = r.unwrap_or_else(|| panic!("zk={zk}: the falsifiers size must have an out-of-domain sample to tamper"));
            r.next_ood[0] += Ext5::ONE;
        } else {
            p.ood[0] += Ext5::ONE;
        }
        assert!(check(&c, &p).is_err(), "zk={zk}");
    }
}

#[test]
fn tampered_sumcheck_coefficient_is_rejected() {
    for zk in [false, true] {
        let c = falsifier_case(zk);
        for round in [0, 1] {
            for slot in [0, 1] {
                let mut p = c.proof.clone();
                p.rounds[round].sumcheck[1][slot] += Ext5::ONE;
                assert!(check(&c, &p).is_err(), "zk={zk} round={round} slot={slot}");
            }
        }
        if zk {
            let mut p = c.proof.clone();
            p.rounds[0].mask_claim = p.rounds[0].mask_claim.map(|m| m + Ext5::ONE);
            assert!(check(&c, &p).is_err());
        }
    }
}

#[test]
fn tampered_final_polynomial_is_rejected() {
    for zk in [false, true] {
        let c = falsifier_case(zk);
        let mut p = c.proof.clone();
        p.final_poly[0] += Ext5::ONE;
        assert!(check(&c, &p).is_err(), "zk={zk}");
    }
}

#[test]
fn trailing_or_missing_byte_is_rejected() {
    let c = falsifier_case(true);
    let mut bytes = c.proof.to_bytes();
    bytes.push(0);
    assert_eq!(WhirProof::from_bytes(&bytes), Err(WhirError::Encoding));
    bytes.truncate(bytes.len() - 2);
    assert_eq!(WhirProof::from_bytes(&bytes), Err(WhirError::Encoding));
    let mut commitment = c.commitment.to_bytes();
    commitment.push(0);
    assert_eq!(Commitment::from_bytes(&commitment), Err(WhirError::Encoding));
}

#[test]
fn non_canonical_field_encoding_is_rejected() {
    let c = falsifier_case(false);
    let bytes = c.proof.to_bytes();
    // The first OOD-free proof starts with `u32 0` (no OOD) then the round count, then the
    // first sumcheck count, then its first coefficient: rewrite its first limb to `p`.
    let p = (1u64 << 61) - (1u64 << 54) + 1;
    let ood = c.proof.ood.len();
    let at = 4 + 40 * ood + 4 + 4;
    let mut bad = bytes.clone();
    bad[at..at + 8].copy_from_slice(&p.to_le_bytes());
    assert_eq!(WhirProof::from_bytes(&bad), Err(WhirError::Encoding));
    // A base-field leaf value: locate its 8 bytes by diffing two encodings, write `p` there.
    let mut proof = c.proof.clone();
    proof.rounds[0].opening.base[0] = Fp::ZERO;
    let zero = proof.to_bytes();
    proof.rounds[0].opening.base[0] = Fp::ONE;
    let pos = zero.iter().zip(proof.to_bytes()).position(|(a, b)| *a != b).expect("leaf value bytes");
    let mut bad = zero;
    bad[pos..pos + 8].copy_from_slice(&p.to_le_bytes());
    assert_eq!(WhirProof::from_bytes(&bad), Err(WhirError::Encoding));
    bad[pos..pos + 8].copy_from_slice(&(p - 1).to_le_bytes());
    assert!(WhirProof::from_bytes(&bad).is_ok());
    // An option flag other than 0/1.
    let mut flagged = bytes;
    let flag_at = at + 80 * c.params.schedule.rounds[0].fold_vars;
    assert!(flagged[flag_at] <= 1);
    flagged[flag_at] = 2;
    assert_eq!(WhirProof::from_bytes(&flagged), Err(WhirError::Encoding));
}

#[test]
fn proof_replayed_against_another_commitment_is_rejected() {
    for zk in [false, true] {
        let c = falsifier_case(zk);
        // Another table that satisfies the same claims except in one unrelated cell: without
        // zero knowledge the commitment is deterministic, so the witness must differ.
        let mut rng = XofRng::from_seed([99; 32]);
        let mut evals = c.evals.clone();
        evals[7] += Fp::ONE;
        let (other, _) = commit(&c.params, &evals, &mut rng);
        assert_ne!(other, c.commitment);
        let got = verify(&c.params, &other, &c.claims, &c.proof, &mut transcript());
        assert!(got.is_err(), "zk={zk}");
        let mut t = Transcript::new(b"dsig-whir/test");
        t.absorb(b"context", b"another context");
        assert!(verify(&c.params, &c.commitment, &c.claims, &c.proof, &mut t).is_err());
    }
}

#[test]
fn mismatched_shapes_are_rejected() {
    let c = falsifier_case(true);
    let mut p = c.proof.clone();
    p.rounds[0].mask_claim = None;
    assert_eq!(check(&c, &p), Err(WhirError::Shape));
    let mut p = c.proof.clone();
    p.final_poly.push(Ext5::ZERO);
    assert_eq!(check(&c, &p), Err(WhirError::Shape));
    let plain = WhirParams::new(12, false).unwrap();
    assert!(verify(&plain, &c.commitment, &c.claims, &c.proof, &mut transcript()).is_err());
    assert_eq!(verify(&c.params, &c.commitment, &[], &c.proof, &mut transcript()), Err(WhirError::Claims));
}
