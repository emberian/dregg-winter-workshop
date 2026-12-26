// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;

#[test]
fn rank_three_request_and_seat() {
    let setup = ToprfCommitteeSetup::deal_deterministic(7, 2, 3, &[42; 32]).unwrap();
    let p = &setup.public;
    let issuer = RateIssuer::new([4; 32]);
    let quorum = [0, 1];
    let mut admission = RateTokenAdmission::new(7, issuer.issuer_pin());
    let ticket = issuer.issue(7, &quorum, [7; 32]).unwrap();
    let (req, state) = ToprfClient::blind_deterministic(p, b"GLOBAL", b"alice", ticket, &[3; 32]).unwrap();
    let mut wire = req.to_bytes();
    assert_eq!(wire.len(), MAX_REQUEST_BYTES - 8 * 2420);
    assert_eq!(req.rate_token.seats(), quorum);
    assert!(ToprfBlindRequest::from_bytes(&wire[..wire.len() - 1]).is_none());
    wire[7] = b'2';
    assert!(ToprfBlindRequest::from_bytes(&wire).is_none());
    wire[7] = b'3';
    let mut req = ToprfBlindRequest::from_bytes(&wire).unwrap();
    let seat = &setup.seats[0];
    let mut fenced = RateTokenAdmission::new(7, issuer.issuer_pin());
    let failure = ToprfError::RateLimitRejected("no durable log");
    assert_eq!(
        seat.evaluate_metered(p, &req, &quorum, &mut fenced, |_| Err(failure.clone())),
        Err(failure)
    );
    assert!(fenced.restore(&req.rate_token, 0, &quorum).is_err());
    for scale in [1 << 20, 1 << 40] {
        let original = req.b[0].clone();
        req.b[0] = original.scale_signed(scale);
        assert!(matches!(
            seat.evaluate_blind(p, &req, &quorum, &mut admission),
            Err(ToprfError::InvalidBlindRequest(_))
        ));
        req.b[0] = original;
    }
    let original = req.proof.responses[0][0];
    req.proof.responses[0][0] = i64::MIN;
    assert!(matches!(
        seat.evaluate_blind(p, &req, &quorum, &mut admission),
        Err(ToprfError::InvalidBlindRequest(_))
    ));
    req.proof.responses[0][0] = original;

    // A fresh valid delegation for a damaged circuit proof must still fail
    // before evaluation. The credential pays for the failed verification.
    req.exact[0] ^= 1;
    let altered = digest(&proof_digest(&statement(p, &req.b), &req.proof), &req.exact);
    let other = issuer.issue(7, &quorum, [8; 32]).unwrap().bind(7, altered).unwrap();
    let token = std::mem::replace(&mut req.rate_token, other);
    assert!(matches!(
        seat.evaluate_blind(p, &req, &quorum, &mut admission),
        Err(ToprfError::InvalidBlindRequest(_))
    ));
    assert!(admission.restore(&req.rate_token, 0, &quorum).is_err());
    req.rate_token = token;
    req.exact[0] ^= 1;
    let mut shares = Vec::new();
    for seat in &setup.seats[..2] {
        let seat = ToprfSeat::from_private(p, &seat.export_private()).unwrap();
        let s = seat.evaluate_blind(p, &req, &quorum, &mut admission).unwrap();
        assert_eq!(s.proof.challenge.iter().filter(|&&x| x != 0).count(), 23);
        shares.push(s);
    }
    assert!(matches!(
        seat.evaluate_blind(p, &req, &quorum, &mut admission),
        Err(ToprfError::RateLimitRejected(_))
    ));
    // Independent seat instances see byte-identical public inputs and
    // credentials. A fresh local draw must change the response and proof.
    let mut independent = RateTokenAdmission::new(7, issuer.issuer_pin());
    let other = seat.evaluate_blind(p, &req, &quorum, &mut independent).unwrap();
    assert_ne!(shares[0].y_i, other.y_i);
    assert_ne!(shares[0].proof, other.proof);
    ToprfClient::verify_seat_share(p, &state, 3, &other).unwrap();
    let result = ToprfClient::unblind(p, &state, &quorum, &shares).unwrap();
    assert_ne!(result.rounded_z4_packed, [0; 64]);
    shares[1].proof.responses[9][3] = i64::MIN;
    assert!(matches!(
        ToprfClient::unblind(p, &state, &quorum, &shares),
        Err(ToprfError::CorruptSeatShare { seat_id: 1, .. })
    ));
    assert!(ToprfClient::unblind(p, &state, &quorum, &[shares[0].clone(), shares[0].clone()]).is_err());

    // New blind, overlapping quorum and PayWord instead of a delegation.
    let seed = [9; 32];
    let id = RateToken::payword_id(&seed);
    let preimage = [18; 32];
    admission.enroll_payword_chain(id, hash_payword_steps(preimage, &id, 1), 1);
    let pw = RateToken::payword(7, &[1, 2], seed, 1, preimage).unwrap();
    let (again, other) = ToprfClient::blind_deterministic(p, b"GLOBAL", b"alice", pw, &[4; 32]).unwrap();
    assert_ne!(req.b, again.b);
    let replies: Vec<_> = setup.seats[1..]
        .iter()
        .map(|s| s.evaluate_blind(p, &again, &[1, 2], &mut admission).unwrap())
        .collect();
    let restored = ToprfClient::unblind(p, &other, &[1, 2], &replies).unwrap();
    assert_eq!(result.name_key, restored.name_key);
    assert_eq!(*result.k_enc, *restored.k_enc);
}

#[test]
fn signed_credentials_bind_each_seat_epoch_and_request() {
    let issuer = RateIssuer::new([21; 32]);
    let mut admission = RateTokenAdmission::new(5, issuer.issuer_pin());
    let grant = issuer.issue(5, &[1, 3], [2; 32]).unwrap();
    let grant = RateToken::from_bytes(&grant.to_bytes()).unwrap();
    let token = grant.bind(5, [11; 32]).unwrap();
    let bytes = token.to_bytes();
    let token = BoundRateToken::from_bytes(&bytes).unwrap();
    assert!(admission.spend(&token, 1, 10, [12; 32]).is_err());
    assert!(admission.spend(&token, 0, 10, [11; 32]).is_err());
    assert!(admission.spend(&token, 1, 6, [11; 32]).is_err());
    assert!(RateTokenAdmission::new(6, issuer.issuer_pin())
        .restore(&token, 1, &[1, 3])
        .is_err());
    assert!(RateTokenAdmission::new(5, [0; 32]).restore(&token, 1, &[1, 3]).is_err());
    // Verify the binding itself, even when the stored and supplied digest
    // agree. Both the relabelled request and a signature for another seat fail.
    let body = bytes.len() - 2 * 2420;
    let mut relabelled = bytes.clone();
    relabelled[body - 32..body].fill(12);
    assert!(admission
        .spend(&BoundRateToken::from_bytes(&relabelled).unwrap(), 1, 10, [12; 32])
        .is_err());
    let mut swapped = bytes.clone();
    swapped[body..].rotate_left(2420);
    assert!(admission
        .restore(&BoundRateToken::from_bytes(&swapped).unwrap(), 3, &[1, 3])
        .is_err());
    let all: [u16; 10] = std::array::from_fn(|i| i as u16);
    let max = issuer
        .issue(5, &all, [3; 32])
        .unwrap()
        .bind(5, [6; 32])
        .unwrap()
        .to_bytes();
    assert_eq!(max.len(), BoundRateToken::MAX_BYTES);
    assert!(BoundRateToken::from_bytes(&max).is_some());
    let mut damaged = bytes;
    *damaged.last_mut().unwrap() ^= 1;
    assert!(admission
        .restore(&BoundRateToken::from_bytes(&damaged).unwrap(), 3, &[1, 3])
        .is_err());
    admission.spend(&token, 1, 10, [11; 32]).unwrap();
    admission.restore(&token, 3, &[1, 3]).unwrap();
    assert!(admission.spend(&token, 3, 10, [11; 32]).is_err());
}

#[test]
fn rank_three_pin_and_margin() {
    let setup = ToprfCommitteeSetup::deal_deterministic(9, 6, 10, &[2; 32]).unwrap();
    let mut p = setup.public;
    assert_eq!(p.crs.len(), 18);
    assert_eq!(p.subshare_vks.len(), 252);
    let b = p.to_bytes();
    assert_eq!(
        ToprfPublicParams::from_pinned_bytes(&b, &p.toprf_key_commit).unwrap(),
        p
    );
    assert!(ToprfPublicParams::from_pinned_bytes(&b, &[0; 50]).is_none());
    p.crs[17].coeffs[0] ^= 1;
    assert!(p.validate().is_err());
    p.crs[17].coeffs[0] ^= 1;
    p.threshold = 0;
    assert!(p.validate().is_err());
    let mut y = RingPoly256::zero();
    assert_eq!(guarded_round(&y, 252, 10).unwrap(), [0; 64]);
    // At the maximum honest radius both signs still round to zero,
    // including the negative side represented just below the modulus.
    for d in [-428_032, 428_032] {
        let edge = RingPoly256::from_signed(&[d; 256]);
        assert_eq!(guarded_round(&edge, 252, 10).unwrap(), [0; 64]);
    }
    y.coeffs[255] = TOPRF_Q - 1;
    assert_eq!(guarded_round(&y, 252, 10).unwrap(), [0; 64]);
    y.coeffs[13] = TOPRF_Q / (8 * GAIN as u64);
    assert_eq!(guarded_round(&y, 252, 10), Err(ToprfError::AmbiguousRounding));
    let x = request::encode(&[0; 32], b"alice");
    let h = request::hash(&x);
    let other = request::hash(&request::encode(&[0; 32], b"bob"));
    assert_ne!(h, other);
    for a in h.iter() {
        let poly = RingPoly256::from_signed(a);
        assert_eq!(poly.inf_norm_centered(), H_BOUND as u64);
        assert_eq!(poly.mul_monomial(253, true).inv_mul_monomial(253, true), poly);
    }
}

#[test]
fn seat_masks_cover_every_ten_member_threshold() {
    for t in 1..=10 {
        let setup = ToprfCommitteeSetup::deal_deterministic(9, t, 10, &[3; 32]).unwrap();
        let p = &setup.public;
        let n = setup.seats[0].subshares.len() as i64;
        let mut w = vec![[n; 256]; 9];
        w.push([SMUDGE_BOUND; 256]);
        let b = p.blind_product(&p.master_pk[..]);
        let relation = Relation::Seat(&b);
        let first = relation.prove(p, &[9; 32], &w, &[t as u8; 32]).unwrap();
        let second = relation.prove(p, &[9; 32], &w, &[10 + t as u8; 32]).unwrap();
        assert_ne!(first, second);
    }
}

#[test]
fn valid_linear_proof_alone_does_not_authorize_evaluation() {
    let setup = ToprfCommitteeSetup::deal_deterministic(1, 1, 1, &[42; 32]).unwrap();
    let p = &setup.public;
    let issuer = RateIssuer::new([5; 32]);
    let mut admission = RateTokenAdmission::new(1, issuer.issuer_pin());
    // A short representation with six zero messages. No signed rotation of
    // the encoded input has these coefficients. Recompute both transcripts
    // and the seat signature so rejection must come from the exact check.
    let b = Box::new(std::array::from_fn(|_| RingPoly256::zero()));
    let st = statement(p, &b);
    let proof = Relation::Client.prove(p, &st, &[[0; 256]; 15], &[7; 32]).unwrap();
    assert!(Relation::Client.verify(p, &st, &b[..], &proof));
    let linear = proof_digest(&st, &proof);
    let trace = request::witness(&[[0; 256]; 9], 0, false, &request::encode(&[2; 32], b"bob"));
    let exact = request::prove(p, &b, &linear, &[9; 32], &trace);
    let hash = digest(&linear, &exact);
    let rate_token = issuer.issue(1, &[0], [9; 32]).unwrap().bind(1, hash).unwrap();
    let req = ToprfBlindRequest {
        epoch: 1,
        b,
        proof,
        exact,
        rate_token,
    };
    assert!(matches!(
        setup.seats[0].evaluate_blind(p, &req, &[0], &mut admission),
        Err(ToprfError::InvalidBlindRequest("invalid request proof"))
    ));
    assert!(admission.spend(&req.rate_token, 0, 1, hash).is_err());
}
