// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;

#[test]
fn a_lookup_spends_one_ticket_at_each_seat_before_the_proof_is_read() {
    let setup = ToprfCommitteeSetup::deal_deterministic(7, 2, 3, &[42; 32]).unwrap();
    let p = &setup.public;
    let issuer = RateIssuer::new([4; 32]);
    let quorum = [0, 1];
    let mut admission = RateTokenAdmission::new(7, issuer.issuer_pin());
    let ticket = issuer.issue(7, &quorum, [7; 32]).unwrap();
    let (req, state) = ToprfClient::blind_deterministic(p, b"GLOBAL", b"alice", ticket, &[3; 32]).unwrap();
    let mut wire = req.to_bytes();
    let proof_bytes = req.request.proof.len();
    assert!(proof_bytes <= MAX_PROOF_BYTES);
    assert_eq!(wire.len(), MAX_REQUEST_BYTES - (MAX_PROOF_BYTES - proof_bytes) - 8 * 2420);
    assert_eq!(req.rate_token.seats(), quorum);
    assert!(ToprfBlindRequest::from_bytes(&wire[..wire.len() - 1]).is_none());
    wire[7] = b'3';
    assert!(ToprfBlindRequest::from_bytes(&wire).is_none());
    wire[7] = b'4';
    let mut req = ToprfBlindRequest::from_bytes(&wire).unwrap();
    let seat = &setup.seats[0];

    // A seat whose log cannot be written answers nothing, and the ticket is gone.
    let mut fenced = RateTokenAdmission::new(7, issuer.issuer_pin());
    let failure = ToprfError::RateLimitRejected("no durable log");
    assert_eq!(
        seat.evaluate_metered(p, &req, &quorum, &mut fenced, |_| Err(failure.clone())),
        Err(failure)
    );
    assert!(fenced.restore(&req.rate_token, 0, &quorum).is_err());
    assert_eq!(fenced.served(0), 1);

    // A ticket is for one request: on another request, commitment or proof it
    // is refused, unspent.
    let original = req.request.clone();
    req.request.b[0][0] = original.b[0][0].wrapping_add(1 << 40);
    let refused = Err(ToprfError::RateLimitRejected("invalid or spent credential"));
    assert_eq!(seat.evaluate_blind(p, &req, &quorum, &mut admission), refused);
    req.request = original.clone();
    req.request.c[0] ^= 1;
    assert_eq!(seat.evaluate_blind(p, &req, &quorum, &mut admission), refused);
    req.request = original.clone();
    req.request.proof[proof_bytes / 2] ^= 1;
    assert_eq!(seat.evaluate_blind(p, &req, &quorum, &mut admission), refused);
    assert_eq!(admission.served(0), 0);

    // A ticket bound to a request whose proof does not verify is spent, and
    // nothing is evaluated: the credential pays for the failed verification.
    let altered = request_digest(&p.statement(&req.request.b[..]), &req.request);
    let other = issuer.issue(7, &quorum, [8; 32]).unwrap().bind(7, altered).unwrap();
    let token = std::mem::replace(&mut req.rate_token, other);
    assert_eq!(
        seat.evaluate_blind(p, &req, &quorum, &mut admission),
        Err(ToprfError::InvalidBlindRequest("invalid request proof"))
    );
    assert!(admission.restore(&req.rate_token, 0, &quorum).is_err());
    assert_eq!(admission.served(0), 1);
    req.rate_token = token;
    req.request = original;

    let mut shares = Vec::new();
    for seat in &setup.seats[..2] {
        let seat = ToprfSeat::from_private(p, &seat.export_private()).unwrap();
        shares.push(seat.evaluate_blind(p, &req, &quorum, &mut admission).unwrap());
    }
    assert_eq!(seat.evaluate_blind(p, &req, &quorum, &mut admission), refused);
    assert_eq!((admission.served(0), admission.served(1), admission.served(2)), (2, 1, 0));
    let wire = shares.iter().flat_map(ToprfSeatShare::to_bytes).collect::<Vec<u8>>();
    assert_eq!(ToprfSeatShare::read_shares(&wire).unwrap(), shares);
    assert!(ToprfSeatShare::read_shares(&wire[1..]).is_none());
    // Independent seat instances see byte-identical public inputs and
    // credentials. A fresh local draw must change the response and proof.
    let mut independent = RateTokenAdmission::new(7, issuer.issuer_pin());
    let other = seat.evaluate_blind(p, &req, &quorum, &mut independent).unwrap();
    assert_ne!(shares[0].y, other.y);
    assert_ne!(shares[0].proof, other.proof);
    ToprfClient::verify_seat_share(p, &state, 3, &other).unwrap();
    let mut result = ToprfClient::unblind(p, &state, &quorum, &shares).unwrap();
    let auth = result.global.as_mut().unwrap();
    assert!(auth.authorize(&[1;50]).is_err());
    let mut issue = auth.prove_issuance(p,&state,b"alice",&shares,&[34;32]).unwrap();
    println!(
        "toprf v4 issuance frame, 2 of 3: {} bytes with shares of {} and {} bytes (largest frame read: {MAX_ISSUE_BYTES})",
        issue.len(),
        shares[0].to_bytes().len(),
        shares[1].to_bytes().len()
    );
    let sigs: Vec<u8> = setup.seats[..2].iter().flat_map(|s| s.certify(p,&issue).unwrap()).collect();
    assert!(setup.seats[2].certify(p,&issue).is_err());
    issue[10] ^= 1;
    assert!(setup.seats[0].certify(p,&issue).is_err());
    auth.accept_issuance(p,&sigs).unwrap();
    let mut proof = auth.authorize(&[1;50]).unwrap();
    assert!(GlobalToken::verify(p,&result.name_key,&[1;50],&proof));
    assert!(!GlobalToken::verify(p,&[1;50],&[1;50],&proof));
    assert!(!GlobalToken::verify(p,&result.name_key,&[2;50],&proof));
    let half = proof.len() - sigs.len()/2;
    assert!(!GlobalToken::verify(p,&result.name_key,&[1;50],&proof[..half]));
    proof[half..].copy_from_slice(&sigs[..sigs.len()/2]);
    assert!(!GlobalToken::verify(p,&result.name_key,&[1;50],&proof));
    assert_ne!(result.rounded, [0; 32]);
    shares[1].y[9] = shares[1].y[9].wrapping_add(1 << 63);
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
    assert_ne!(req.request.b, again.request.b);
    println!("toprf v4 request proofs: {proof_bytes} and {} bytes", again.request.proof.len());
    let replies: Vec<_> = setup.seats[1..]
        .iter()
        .map(|s| s.evaluate_blind(p, &again, &[1, 2], &mut admission).unwrap())
        .collect();
    let restored = ToprfClient::unblind(p, &other, &[1, 2], &replies).unwrap();
    assert_eq!(result.name_key, restored.name_key);
    assert_eq!(*result.k_enc, *restored.k_enc);
    assert_eq!(result.rounded, restored.rounded);
    // Another name, another scope: other keys.
    let third = issuer.issue(7, &quorum, [9; 32]).unwrap();
    let (req, state) = ToprfClient::blind_deterministic(p, b"WEB:example.org", b"alice", third, &[5; 32]).unwrap();
    let replies: Vec<_> = setup.seats[..2]
        .iter()
        .map(|s| s.evaluate_blind(p, &req, &quorum, &mut admission).unwrap())
        .collect();
    assert_ne!(ToprfClient::unblind(p, &state, &quorum, &replies).unwrap().name_key, result.name_key);

    // A seat that has served its evaluations under the key refuses a good
    // ticket and keeps it unspent; another seat still answers.
    admission.limit = admission.served(0);
    let last = issuer.issue(7, &quorum, [10; 32]).unwrap();
    let (req, _) = ToprfClient::blind_deterministic(p, b"GLOBAL", b"bob", last, &[6; 32]).unwrap();
    assert_eq!(
        setup.seats[0].evaluate_blind(p, &req, &quorum, &mut admission),
        Err(ToprfError::RateLimitRejected("the seat has served every evaluation of this key"))
    );
    assert_eq!(admission.limit, 3);
    admission.limit = v4::MAX_EVALUATIONS;
    setup.seats[0].evaluate_blind(p, &req, &quorum, &mut admission).unwrap();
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
    // Nothing above was consumed or counted.
    assert_eq!((admission.served(1), admission.served(3)), (0, 0));
    admission.spend(&token, 1, 10, [11; 32]).unwrap();
    admission.restore(&token, 3, &[1, 3]).unwrap();
    assert!(admission.spend(&token, 3, 10, [11; 32]).is_err());
    assert_eq!((admission.served(1), admission.served(3)), (1, 1));
}
