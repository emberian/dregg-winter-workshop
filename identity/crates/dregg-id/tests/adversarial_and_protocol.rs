// SPDX-License-Identifier: AGPL-3.0-or-later
//! Adversarial falsifiers for strict Ed448, Decaf448, NodeDescriptor, EpochDirectory,
//! FraudStatement / FraudProofEnvelope, and live TCP DRGNET01 hybrid PQ transport.

use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::thread;

use dregg_id::decaf448::{CompressedDecaf448, Decaf448Point, Decaf448Scalar};
use dregg_id::ed448::{
    verify_batch_ctx_strict, Ed448Signature, Ed448SigningKey, Ed448VerifyingKey,
};
use dregg_id::mlkem768::MlKem768DecapsKey;
use dregg_id::node::{
    DirectoryEntry, EpochDirectory, ExecutionDomain, NodeDescriptor, OperatorId, TeeVendorTag,
    ROLE_DROPLET_STRIP, ROLE_FOUNTAIN_HOLDER, ROLE_ONION_RELAY, ROLE_STREAM_WORKER,
};
use dregg_id::slash::{
    verify_accused_signed_statement, verify_equivocation, verify_signed_statement, FraudKind,
    FraudProofEnvelope, FraudStatement,
};
use dregg_id::transport::{
    accept_server, connect_directory, connect_pinned, ClientAuth, ClientVerifyPolicy,
};
use dregg_id::x448::X448Secret;
use dregg_id::IdError;

/// Exact 57-byte little-endian encodings of all four 4-torsion points on Ed448:
/// `(0, 1)`, `(0, p - 1)`, `(1, 0)`, `(p - 1, 0)`.
fn four_torsion_points() -> [[u8; 57]; 4] {
    // (0, 1): y = 1, x = 0 (sign = 0)
    let mut t0 = [0u8; 57];
    t0[0] = 1;

    // (0, p - 1): y = p - 1, x = 0 (sign = 0)
    let mut t1 = [0xffu8; 57];
    t1[0] = 0xfe;
    t1[28] = 0xfe;
    t1[56] = 0x00;

    // (1, 0): y = 0, x = 1 (odd -> sign = 1)
    let mut t2 = [0u8; 57];
    t2[56] = 0x80;

    // (-1, 0) = (p - 1, 0): y = 0, x = p - 1 (even -> sign = 0)
    let t3 = [0u8; 57];

    [t0, t1, t2, t3]
}

#[test]
fn ed448_adversarial_falsifiers() {
    let sk = Ed448SigningKey::from_seed([0x11u8; 57]);
    let vk = sk.verifying_key();
    let msg = b"adversarial ed448 check";
    let valid_sig = sk.sign_ctx(b"CTX1", msg).expect("sign");

    // 1. Non-canonical S >= L (S = L, S = L + 1, and non-zero sig[113])
    let l_bytes_56: [u8; 56] = [
        0xf3, 0x44, 0x58, 0xab, 0x92, 0xc2, 0x78, 0x23, 0x55, 0x8f, 0xc5, 0x8d, 0x72, 0xc2, 0x6c,
        0x21, 0x90, 0x36, 0xd6, 0xae, 0x49, 0xdb, 0x4e, 0xc4, 0xe9, 0x23, 0xca, 0x7c, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x3f,
    ];
    let mut sig_s_eq_l = valid_sig.to_bytes();
    sig_s_eq_l[57..113].copy_from_slice(&l_bytes_56);
    sig_s_eq_l[113] = 0;
    assert_eq!(
        vk.verify_ctx_strict(b"CTX1", msg, &Ed448Signature(sig_s_eq_l)),
        Err(IdError::NonCanonicalScalar)
    );

    // S + L (malleated valid signature) must also be rejected!
    let mut sig_s_plus_l = valid_sig.to_bytes();
    let mut carry: u16 = 0;
    for i in 0..56 {
        let sum = (sig_s_plus_l[57 + i] as u16) + (l_bytes_56[i] as u16) + carry;
        sig_s_plus_l[57 + i] = sum as u8;
        carry = sum >> 8;
    }
    sig_s_plus_l[113] = carry as u8;
    assert_eq!(
        vk.verify_ctx_strict(b"CTX1", msg, &Ed448Signature(sig_s_plus_l)),
        Err(IdError::NonCanonicalScalar)
    );

    let mut sig_nonzero_top = valid_sig.to_bytes();
    sig_nonzero_top[113] = 0x01;
    assert_eq!(
        vk.verify_ctx_strict(b"CTX1", msg, &Ed448Signature(sig_nonzero_top)),
        Err(IdError::NonCanonicalScalar)
    );

    // 2. Non-canonical y >= p (y = p and y = p + 1)
    let mut y_eq_p = [0xffu8; 57];
    y_eq_p[28] = 0xfe;
    y_eq_p[56] = 0x00;
    assert_eq!(
        Ed448VerifyingKey::from_bytes(y_eq_p),
        Err(IdError::NonCanonicalFieldElement)
    );
    assert_eq!(
        Ed448VerifyingKey(y_eq_p).verify_ctx_strict(b"CTX1", msg, &valid_sig),
        Err(IdError::NonCanonicalFieldElement)
    );
    let mut sig_r_noncanon = valid_sig.to_bytes();
    sig_r_noncanon[..57].copy_from_slice(&y_eq_p);
    assert_eq!(
        vk.verify_ctx_strict(b"CTX1", msg, &Ed448Signature(sig_r_noncanon)),
        Err(IdError::NonCanonicalFieldElement)
    );

    // 3. Non-canonical x == 0 && sign_bit == 1 (y = 1, sign = 1 and y = p - 1, sign = 1)
    let mut zero_x_neg_sign = [0u8; 57];
    zero_x_neg_sign[0] = 1;
    zero_x_neg_sign[56] = 0x80;
    assert_eq!(
        Ed448VerifyingKey::from_bytes(zero_x_neg_sign),
        Err(IdError::InvalidEncoding)
    );
    let mut zero_x_neg_sign_2 = [0xffu8; 57];
    zero_x_neg_sign_2[0] = 0xfe;
    zero_x_neg_sign_2[28] = 0xfe;
    zero_x_neg_sign_2[56] = 0x80;
    assert_eq!(
        Ed448VerifyingKey::from_bytes(zero_x_neg_sign_2),
        Err(IdError::InvalidEncoding)
    );

    // Non-zero unused bits in byte 56
    let mut bad_top_bits = *vk.as_bytes();
    bad_top_bits[56] |= 0x01;
    assert_eq!(
        Ed448VerifyingKey::from_bytes(bad_top_bits),
        Err(IdError::InvalidEncoding)
    );

    // 4. All four 4-torsion (small-order) points rejected both as public key A and as commitment R
    for torsion in four_torsion_points() {
        assert_eq!(
            Ed448VerifyingKey::from_bytes(torsion),
            Err(IdError::SmallOrderPoint)
        );
        // Even with S = 0, [4]0*B == [4]torsion + [4k]torsion holds algebraically, so strict
        // verification MUST reject small-order A and R!
        let mut forged = [0u8; 114];
        forged[..57].copy_from_slice(&torsion);
        assert_eq!(
            Ed448VerifyingKey(torsion).verify_strict(msg, &Ed448Signature(forged)),
            Err(IdError::SmallOrderPoint)
        );
        assert_eq!(
            vk.verify_strict(msg, &Ed448Signature(forged)),
            Err(IdError::SmallOrderPoint)
        );
    }

    // 5. Context > 255 bytes rejected
    let long_ctx = [0x41u8; 256];
    assert_eq!(sk.sign_ctx(&long_ctx, msg), Err(IdError::ContextTooLong));
    assert_eq!(
        vk.verify_ctx_strict(&long_ctx, msg, &valid_sig),
        Err(IdError::ContextTooLong)
    );

    // 6. Batch strict verification (valid batch passes; single bad sig or small-order fails)
    let sk2 = Ed448SigningKey::from_seed([0x22u8; 57]);
    let vk2 = sk2.verifying_key();
    let sig2 = sk2.sign_ctx(b"CTX2", b"second message").expect("sign2");
    let sk3 = Ed448SigningKey::from_seed([0x33u8; 57]);
    let vk3 = sk3.verifying_key();
    let sig3 = sk3.sign(b"third message");

    verify_batch_ctx_strict(&[
        (&vk, b"CTX1", msg, &valid_sig),
        (&vk2, b"CTX2", b"second message", &sig2),
        (&vk3, b"", b"third message", &sig3),
    ])
    .expect("valid batch");

    let mut bad_sig2 = sig2.to_bytes();
    bad_sig2[60] ^= 0x01;
    let bad_sig2 = Ed448Signature(bad_sig2);
    assert_eq!(
        verify_batch_ctx_strict(&[
            (&vk, b"CTX1", msg, &valid_sig),
            (&vk2, b"CTX2", b"second message", &bad_sig2),
            (&vk3, b"", b"third message", &sig3),
        ]),
        Err(IdError::InvalidSignature)
    );

    // 7. Decaf448 canonicality & identity checks
    assert!(Decaf448Point::IDENTITY.is_identity());
    assert_eq!(
        Decaf448Point::IDENTITY.compress(),
        CompressedDecaf448::IDENTITY
    );
    assert_eq!(
        CompressedDecaf448::IDENTITY.decompress(),
        Some(Decaf448Point::IDENTITY)
    );
    assert!(Decaf448Scalar::ZERO.invert().is_none());
    // Odd (negative) compressed decaf bytes must fail decompression
    let mut odd_decaf = Decaf448Point::BASEPOINT.compress().0;
    odd_decaf[0] |= 1;
    assert!(CompressedDecaf448(odd_decaf).decompress().is_none());
    // Non-canonical s >= p must fail decompression
    let mut noncanon_decaf = [0xffu8; 56];
    noncanon_decaf[28] = 0xfe;
    assert!(CompressedDecaf448(noncanon_decaf).decompress().is_none());
}

fn make_node(
    seed_byte: u8,
    domain: ExecutionDomain,
    roles_mask: u16,
    epoch: u64,
    bonded_dregg: u64,
) -> (Ed448SigningKey, DirectoryEntry) {
    let sk = Ed448SigningKey::from_seed([seed_byte; 57]);
    let x_pk = X448Secret::from_bytes([seed_byte.wrapping_add(1); 56]).public_key();
    let kem = MlKem768DecapsKey::keygen_from_seed(
        &[seed_byte.wrapping_add(2); 32],
        &[seed_byte.wrapping_add(3); 32],
    );
    let pq_root = [seed_byte.wrapping_add(4); 32];
    let desc = NodeDescriptor::sign_descriptor(
        &sk,
        x_pk,
        kem.encapsulation_key_hash(),
        pq_root,
        domain,
        roles_mask,
        epoch,
    );
    let entry = DirectoryEntry {
        descriptor: desc,
        bonded_dregg,
        mlkem768_ek: Some(kem.encapsulation_key().to_vec()),
    };
    (sk, entry)
}

#[test]
fn node_descriptor_and_epoch_directory_adversarial_tests() {
    let epoch = 42u64;
    let (_, e1) = make_node(
        1,
        ExecutionDomain::BareMetal {
            asn: 64512,
            operator_tag: *b"op-alpha-0000001",
        },
        ROLE_STREAM_WORKER | ROLE_ONION_RELAY,
        epoch,
        100_000,
    );
    let (_, e2) = make_node(
        2,
        ExecutionDomain::BareMetal {
            asn: 64513,
            operator_tag: *b"op-beta-00000002",
        },
        ROLE_STREAM_WORKER | ROLE_FOUNTAIN_HOLDER,
        epoch,
        250_000,
    );
    let (_, e3) = make_node(
        3,
        ExecutionDomain::Enclave {
            vendor: TeeVendorTag::AmdSevSnp,
            measurement: [0xAA; 48],
            quote_digest: [0xBB; 32],
        },
        ROLE_STREAM_WORKER | ROLE_DROPLET_STRIP,
        epoch,
        300_000,
    );
    let (_, e4) = make_node(
        4,
        ExecutionDomain::Enclave {
            vendor: TeeVendorTag::IntelTdx,
            measurement: [0xCC; 48],
            quote_digest: [0xDD; 32],
        },
        ROLE_STREAM_WORKER,
        epoch,
        400_000,
    );
    // Same ASN (64512) and same operator_tag as e1 -> tests ASN and operator caps!
    let (_, e5_same_asn_same_op) = make_node(
        5,
        ExecutionDomain::BareMetal {
            asn: 64512,
            operator_tag: *b"op-alpha-0000001",
        },
        ROLE_STREAM_WORKER,
        epoch,
        150_000,
    );
    // Same ASN (64512), DIFFERENT operator_tag -> isolates ASN cap breach!
    let (_, e6_same_asn_diff_op) = make_node(
        6,
        ExecutionDomain::BareMetal {
            asn: 64512,
            operator_tag: *b"op-gamma-0000006",
        },
        ROLE_STREAM_WORKER,
        epoch,
        150_000,
    );
    // Same Enclave vendor (AmdSevSnp) as e3 -> isolates Enclave vendor cap breach!
    let (_, e7_same_tee) = make_node(
        7,
        ExecutionDomain::Enclave {
            vendor: TeeVendorTag::AmdSevSnp,
            measurement: [0xEE; 48],
            quote_digest: [0xFF; 32],
        },
        ROLE_STREAM_WORKER,
        epoch,
        200_000,
    );
    // Unbonded node (bonded_dregg == 0)
    let (_, e8_unbonded) = make_node(
        8,
        ExecutionDomain::Enclave {
            vendor: TeeVendorTag::AwsNitro,
            measurement: [0x12; 48],
            quote_digest: [0x34; 32],
        },
        ROLE_STREAM_WORKER,
        epoch,
        0,
    );

    // 1. NodeDescriptor wire roundtrip & spoofing rejection
    for desc in [&e1.descriptor, &e3.descriptor] {
        let raw = desc.to_bytes();
        assert_eq!(raw.len(), NodeDescriptor::WIRE_LEN);
        let decoded = NodeDescriptor::from_bytes(&raw).expect("decode");
        assert_eq!(&decoded, desc);
        decoded.verify_descriptor().expect("verify");

        // OperatorId spoofing rejected
        let mut spoofed = *desc;
        spoofed.operator_id.0[0] ^= 0x01;
        assert_eq!(spoofed.verify_descriptor(), Err(IdError::OperatorIdMismatch));

        // Tampered role mask fails signature verification
        let mut tampered = *desc;
        tampered.roles_mask ^= 0x0080;
        assert_eq!(tampered.verify_descriptor(), Err(IdError::InvalidSignature));

        // Bad magic rejected
        let mut bad_magic = raw;
        bad_magic[0] ^= 0xff;
        assert_eq!(NodeDescriptor::from_bytes(&bad_magic), Err(IdError::InvalidMagic));
    }

    // Non-zero BareMetal padding bytes rejected
    let mut bad_pad = e1.descriptor.to_bytes();
    // domain starts at offset 8 + 32 + 57 + 56 + 32 + 32 = 217; BareMetal padding starts at +21 = 238
    bad_pad[238] = 0x01;
    assert_eq!(
        NodeDescriptor::from_bytes(&bad_pad),
        Err(IdError::InvalidEncoding)
    );

    // 2. Build EpochDirectory (non-power-of-two sizes too!) and verify Merkle proofs
    let all_entries = vec![
        e1.clone(),
        e2.clone(),
        e3.clone(),
        e4.clone(),
        e5_same_asn_same_op.clone(),
        e6_same_asn_diff_op.clone(),
        e7_same_tee.clone(),
        e8_unbonded.clone(),
    ];
    for count in [1usize, 2, 3, 5, 7, 8] {
        let dir = EpochDirectory::new(epoch, all_entries[..count].to_vec()).expect("build dir");
        let root = dir.root();
        for entry in dir.entries() {
            let proof = dir.prove(&entry.descriptor.operator_id).expect("proof");
            proof.verify(entry, &root).expect("merkle verify");

            // Tampered root rejected
            let mut bad_root = root;
            bad_root[0] ^= 0x01;
            assert_eq!(proof.verify(entry, &bad_root), Err(IdError::InvalidMerkleProof));

            // Tampered bonded_dregg rejected
            let mut bad_entry = entry.clone();
            bad_entry.bonded_dregg = bad_entry.bonded_dregg.wrapping_add(1);
            assert_eq!(proof.verify(&bad_entry, &root), Err(IdError::InvalidMerkleProof));
        }
    }

    // Duplicate operator rejected by EpochDirectory::new
    assert_eq!(
        EpochDirectory::new(epoch, vec![e1.clone(), e1.clone()]),
        Err(IdError::DuplicateOperator)
    );

    // 3. Cohort diversity checks
    let dir = EpochDirectory::new(epoch, all_entries).expect("full dir");
    let id1 = e1.descriptor.operator_id;
    let id2 = e2.descriptor.operator_id;
    let id3 = e3.descriptor.operator_id;
    let id4 = e4.descriptor.operator_id;
    let id5 = e5_same_asn_same_op.descriptor.operator_id;
    let id6 = e6_same_asn_diff_op.descriptor.operator_id;
    let id7 = e7_same_tee.descriptor.operator_id;
    let id8 = e8_unbonded.descriptor.operator_id;

    // Valid diverse cohort: 4 nodes across 2 distinct ASNs and 2 distinct TEE vendors
    let total = dir
        .verify_cohort_diversity(&[id1, id2, id3, id4], ROLE_STREAM_WORKER, 4, 1, 1)
        .expect("diverse cohort");
    assert_eq!(total, 100_000 + 250_000 + 300_000 + 400_000);

    for (second, expected) in [(1, Ok(u64::MAX)), (2, Err(IdError::BondOverflow))] {
        let mut pair = vec![e1.clone(), e2.clone()];
        pair[0].bonded_dregg = u64::MAX - 1;
        pair[1].bonded_dregg = second;
        let large = EpochDirectory::new(epoch, pair).unwrap();
        assert_eq!(large.verify_cohort_diversity(&[id1, id2], ROLE_STREAM_WORKER, 2, 1, 1), expected);
    }

    // Duplicate OperatorId rejected
    assert_eq!(
        dir.verify_cohort_diversity(&[id1, id1, id2, id3], ROLE_STREAM_WORKER, 4, 2, 2),
        Err(IdError::DuplicateOperator)
    );

    // Unbonded node rejected
    assert_eq!(
        dir.verify_cohort_diversity(&[id1, id2, id3, id8], ROLE_STREAM_WORKER, 4, 2, 2),
        Err(IdError::UnbondedOperator)
    );

    // Missing required role rejected
    assert_eq!(
        dir.verify_cohort_diversity(&[id1, id2, id3, id4], ROLE_ONION_RELAY, 4, 2, 2),
        Err(IdError::MissingRequiredRole)
    );

    // Too small cohort rejected
    assert_eq!(
        dir.verify_cohort_diversity(&[id1, id2], ROLE_STREAM_WORKER, 3, 2, 2),
        Err(IdError::InsufficientCohortSize)
    );

    // BareMetal operator_tag concentration breach (id1 + id5 share operator_tag)
    assert_eq!(
        dir.verify_cohort_diversity(&[id1, id5, id2, id3], ROLE_STREAM_WORKER, 4, 1, 2),
        Err(IdError::OperatorConcentrationExceeded)
    );

    // BareMetal ASN concentration breach (id1 + id6 share ASN 64512 with different operator_tags)
    assert_eq!(
        dir.verify_cohort_diversity(&[id1, id6, id2, id3], ROLE_STREAM_WORKER, 4, 1, 1),
        Err(IdError::DomainConcentrationExceeded)
    );

    // Enclave TEE vendor concentration breach (id3 + id7 both AmdSevSnp)
    assert_eq!(
        dir.verify_cohort_diversity(&[id1, id2, id3, id7], ROLE_STREAM_WORKER, 4, 1, 1),
        Err(IdError::DomainConcentrationExceeded)
    );
}

#[test]
fn fraud_statement_and_envelope_adversarial_tests() {
    let sk = Ed448SigningKey::from_seed([0x77u8; 57]);
    let vk = sk.verifying_key();
    let pq_root = [0x88u8; 32];
    let accused = OperatorId::derive(&vk, &pq_root);
    struct TestPq(bool);
    impl dregg_id::slash::FraudStatementPqAttestation for TestPq {
        fn verify_fraud_statement(&self, _stmt: &FraudStatement) -> bool {
            self.0
        }
    }

    // All 7 FraudKind variants roundtrip & verify
    for kind in [
        FraudKind::OffCodewordShare,
        FraudKind::Equivocation,
        FraudKind::ForgedKingRoot,
        FraudKind::FalseAccusation,
        FraudKind::CorruptDropletStrip,
        FraudKind::CorruptStreamColumn,
        FraudKind::CorruptQuorumShard,
    ] {
        let stmt = FraudStatement {
            kind,
            epoch: 99,
            session_id: [0x12; 32],
            round_or_step: 7,
            accused_operator: accused,
            payload_digest: [kind as u8; 32],
        };
        let raw = stmt.to_bytes();
        assert_eq!(raw.len(), FraudStatement::WIRE_LEN);
        assert_eq!(FraudStatement::from_bytes(&raw).expect("decode"), stmt);
        let sig = stmt.sign(&sk);
        verify_signed_statement(&vk, &stmt, &sig).expect("verify_signed_statement");
        verify_accused_signed_statement(&vk, &pq_root, &stmt, &sig, &TestPq(true))
            .expect("accused verify");
        assert_eq!(
            verify_accused_signed_statement(&vk, &pq_root, &stmt, &sig, &TestPq(false)),
            Err(IdError::InvalidSignature)
        );
    }

    // Valid equivocation pair
    let stmt_a = FraudStatement {
        kind: FraudKind::Equivocation,
        epoch: 10,
        session_id: [0xAA; 32],
        round_or_step: 3,
        accused_operator: accused,
        payload_digest: [0x01; 32],
    };
    let stmt_b = FraudStatement {
        payload_digest: [0x02; 32],
        ..stmt_a
    };
    let sig_a = stmt_a.sign(&sk);
    let sig_b = stmt_b.sign(&sk);
    verify_equivocation(&vk, &pq_root, &stmt_a, &sig_a, &stmt_b, &sig_b)
        .expect("valid equivocation");

    // Stranger key signing statements that accuse `accused` rejected!
    let stranger_sk = Ed448SigningKey::from_seed([0xEE; 57]);
    let stranger_vk = stranger_sk.verifying_key();
    let stranger_sig_a = stmt_a.sign(&stranger_sk);
    let stranger_sig_b = stmt_b.sign(&stranger_sk);
    assert_eq!(
        verify_equivocation(
            &stranger_vk,
            &pq_root,
            &stmt_a,
            &stranger_sig_a,
            &stmt_b,
            &stranger_sig_b,
        ),
        Err(IdError::OperatorIdMismatch)
    );

    // Identical-digest self-frame rejected!
    assert_eq!(
        verify_equivocation(&vk, &pq_root, &stmt_a, &sig_a, &stmt_a, &sig_a),
        Err(IdError::EquivocationSameDigest)
    );

    // Mismatched round/epoch/session rejected!
    let stmt_wrong_round = FraudStatement {
        round_or_step: 4,
        ..stmt_b
    };
    let sig_wrong_round = stmt_wrong_round.sign(&sk);
    assert_eq!(
        verify_equivocation(
            &vk,
            &pq_root,
            &stmt_a,
            &sig_a,
            &stmt_wrong_round,
            &sig_wrong_round,
        ),
        Err(IdError::EquivocationContextMismatch)
    );

    // FraudProofEnvelope roundtrip + verification
    let env = FraudProofEnvelope {
        accused_pk: vk,
        pq_root,
        stmt_a,
        sig_a,
        equivocation_b: Some((stmt_b, sig_b)),
        aux_evidence: b"merkle-branch-evidence".to_vec(),
    };
    let enc = env.to_bytes();
    let dec = FraudProofEnvelope::from_bytes(&enc).expect("decode env");
    assert_eq!(dec, env);
    dec.verify().expect("verify env");

    // Trailing garbage rejected
    let mut with_junk = enc.clone();
    with_junk.push(0x00);
    assert_eq!(
        FraudProofEnvelope::from_bytes(&with_junk),
        Err(IdError::InvalidLength)
    );

    // FraudKind::Equivocation without stmt_b rejected
    let mut missing_b = env.clone();
    missing_b.equivocation_b = None;
    assert_eq!(
        missing_b.verify(),
        Err(IdError::EquivocationContextMismatch)
    );

    // Wrong pq_root (spoofed OperatorId binding) rejected
    let mut spoofed_env = env;
    spoofed_env.pq_root[0] ^= 0xff;
    assert_eq!(spoofed_env.verify(), Err(IdError::OperatorIdMismatch));
}

#[test]
fn drgnet01_live_tcp_happy_path_mutual_auth_and_adversarial_mitm() {
    let epoch = 7u64;
    let (srv_sk, srv_entry) = make_node(
        10,
        ExecutionDomain::Enclave {
            vendor: TeeVendorTag::AmdSevSnp,
            measurement: [0x10; 48],
            quote_digest: [0x20; 32],
        },
        ROLE_STREAM_WORKER,
        epoch,
        500_000,
    );
    let (cli_sk, cli_entry) = make_node(
        20,
        ExecutionDomain::BareMetal {
            asn: 65001,
            operator_tag: *b"client-operator1",
        },
        ROLE_FOUNTAIN_HOLDER,
        epoch,
        200_000,
    );
    let (_, other_entry) = make_node(
        30,
        ExecutionDomain::BareMetal {
            asn: 65002,
            operator_tag: *b"other-operator02",
        },
        ROLE_STREAM_WORKER,
        epoch,
        100_000,
    );

    let dir = EpochDirectory::new(epoch, vec![srv_entry.clone(), cli_entry.clone()]).expect("dir");

    // ---- 1. ServerAuth pinned handshake + multi-frame bidirectional exchange over live TCP ----
    {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind");
        let addr = listener.local_addr().expect("addr");
        let srv_desc = srv_entry.descriptor;
        let srv_seed = *srv_sk.as_seed();

        let srv_thread = thread::spawn(move || {
            let (stream, _) = listener.accept().expect("accept");
            let sk = Ed448SigningKey::from_seed(srv_seed);
            let mut ch =
                accept_server(stream, &sk, &srv_desc, ClientVerifyPolicy::ServerAuthOnly)
                    .expect("server handshake");
            let (tag, payload) = ch.recv_frame().expect("recv 1");
            assert_eq!(tag, 0x01);
            assert_eq!(payload, b"hello pq world");
            ch.send_frame(0x02, b"ack from server").expect("send 1");
            assert_eq!(ch.recv_seq(), 1);
            assert_eq!(ch.send_seq(), 1);
        });

        let stream = TcpStream::connect(addr).expect("connect");
        let mut ch = connect_pinned(
            stream,
            srv_entry.descriptor.operator_id,
            Some(srv_entry.descriptor.ed448_pk),
            None,
        )
        .expect("client handshake");
        assert_eq!(ch.peer_operator_id(), Some(srv_entry.descriptor.operator_id));
        ch.send_frame(0x01, b"hello pq world").expect("send");
        let (tag, payload) = ch.recv_frame().expect("recv");
        assert_eq!(tag, 0x02);
        assert_eq!(payload, b"ack from server");
        srv_thread.join().expect("join");
    }

    // ---- 2. MutualAuth with EpochDirectory on both sides ----
    {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind");
        let addr = listener.local_addr().expect("addr");
        let srv_desc = srv_entry.descriptor;
        let srv_seed = *srv_sk.as_seed();
        let dir_srv = dir.clone();

        let srv_thread = thread::spawn(move || {
            let (stream, _) = listener.accept().expect("accept");
            let sk = Ed448SigningKey::from_seed(srv_seed);
            let mut ch = accept_server(
                stream,
                &sk,
                &srv_desc,
                ClientVerifyPolicy::Directory(&dir_srv),
            )
            .expect("mutual server handshake");
            assert_eq!(ch.peer_operator_id(), Some(cli_entry.descriptor.operator_id));
            let (t, p) = ch.recv_frame().expect("recv");
            assert_eq!((t, p.as_slice()), (0x7f, b"mutual-payload".as_slice()));
        });

        let stream = TcpStream::connect(addr).expect("connect");
        let mut ch = connect_directory(
            stream,
            &dir,
            Some(srv_entry.descriptor.operator_id),
            Some(ClientAuth {
                signing_key: &cli_sk,
                descriptor: &cli_entry.descriptor,
            }),
        )
        .expect("mutual client handshake");
        ch.send_frame(0x7f, b"mutual-payload").expect("send");
        srv_thread.join().expect("join");
    }

    // ---- 3. Wrong pinned OperatorId rejected ----
    {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind");
        let addr = listener.local_addr().expect("addr");
        let srv_desc = srv_entry.descriptor;
        let srv_seed = *srv_sk.as_seed();

        let srv_thread = thread::spawn(move || {
            let (stream, _) = listener.accept().expect("accept");
            let sk = Ed448SigningKey::from_seed(srv_seed);
            let _ = accept_server(stream, &sk, &srv_desc, ClientVerifyPolicy::ServerAuthOnly);
        });

        let stream = TcpStream::connect(addr).expect("connect");
        let res = connect_pinned(stream, other_entry.descriptor.operator_id, None, None);
        assert_eq!(res.err(), Some(IdError::PeerMismatch));
        srv_thread.join().expect("join");
    }

    // ---- 4. Active MITM flipping a byte in SERVER_HELLO over live TCP ----
    {
        let real_srv = TcpListener::bind("127.0.0.1:0").expect("bind srv");
        let real_srv_addr = real_srv.local_addr().expect("srv addr");
        let mitm_listener = TcpListener::bind("127.0.0.1:0").expect("bind mitm");
        let mitm_addr = mitm_listener.local_addr().expect("mitm addr");

        let srv_desc = srv_entry.descriptor;
        let srv_seed = *srv_sk.as_seed();
        let srv_thread = thread::spawn(move || {
            let (stream, _) = real_srv.accept().expect("srv accept");
            let sk = Ed448SigningKey::from_seed(srv_seed);
            let _ = accept_server(stream, &sk, &srv_desc, ClientVerifyPolicy::ServerAuthOnly);
        });

        // MITM forwards CLIENT_HELLO intact, flips 1 byte in SERVER_HELLO (inside mlkem_ct)
        let mitm_thread = thread::spawn(move || {
            let (mut cli_conn, _) = mitm_listener.accept().expect("mitm accept");
            let mut srv_conn = TcpStream::connect(real_srv_addr).expect("mitm connect");

            let mut ch = vec![0u8; 8 + 56 + 1184 + 32 + 1];
            cli_conn.read_exact(&mut ch).expect("mitm read ch");
            srv_conn.write_all(&ch).expect("mitm fwd ch");
            srv_conn.flush().expect("flush");

            let mut sh = vec![0u8; NodeDescriptor::WIRE_LEN + 56 + 1088 + 32 + 114];
            srv_conn.read_exact(&mut sh).expect("mitm read sh");
            // Tamper with ML-KEM ciphertext byte
            sh[NodeDescriptor::WIRE_LEN + 56 + 17] ^= 0x01;
            cli_conn.write_all(&sh).expect("mitm fwd tampered sh");
            cli_conn.flush().expect("flush");
        });

        let stream = TcpStream::connect(mitm_addr).expect("cli connect mitm");
        let res = connect_pinned(stream, srv_entry.descriptor.operator_id, None, None);
        assert_eq!(res.err(), Some(IdError::InvalidSignature));
        mitm_thread.join().expect("mitm join");
        srv_thread.join().expect("srv join");
    }

    // ---- 5. Frame replay & oversized frame DoS cap over live TCP ----
    {
        let real_srv = TcpListener::bind("127.0.0.1:0").expect("bind srv");
        let real_srv_addr = real_srv.local_addr().expect("srv addr");
        let proxy_listener = TcpListener::bind("127.0.0.1:0").expect("bind proxy");
        let proxy_addr = proxy_listener.local_addr().expect("proxy addr");

        let srv_desc = srv_entry.descriptor;
        let srv_seed = *srv_sk.as_seed();
        let srv_thread = thread::spawn(move || {
            let (stream, _) = real_srv.accept().expect("srv accept");
            let sk = Ed448SigningKey::from_seed(srv_seed);
            let mut ch =
                accept_server(stream, &sk, &srv_desc, ClientVerifyPolicy::ServerAuthOnly)
                    .expect("srv hs");
            // First frame authenticates cleanly
            let (tag, body) = ch.recv_frame().expect("frame 0");
            assert_eq!((tag, body.as_slice()), (0x10, b"first".as_slice()));
            // Second read receives replayed frame 0 -> MUST fail AEAD!
            assert_eq!(ch.recv_frame(), Err(IdError::AuthenticationFailed));
        });

        let proxy_thread = thread::spawn(move || {
            let (mut cli_conn, _) = proxy_listener.accept().expect("proxy accept");
            let mut srv_conn = TcpStream::connect(real_srv_addr).expect("proxy connect");

            // Transparent handshake forwarding
            let mut ch = vec![0u8; 8 + 56 + 1184 + 32 + 1];
            cli_conn.read_exact(&mut ch).expect("ch");
            srv_conn.write_all(&ch).expect("fwd ch");
            let mut sh = vec![0u8; NodeDescriptor::WIRE_LEN + 56 + 1088 + 32 + 114];
            srv_conn.read_exact(&mut sh).expect("sh");
            cli_conn.write_all(&sh).expect("fwd sh");
            let mut cfm = [0u8; 32];
            cli_conn.read_exact(&mut cfm).expect("cfm");
            srv_conn.write_all(&cfm).expect("fwd cfm");

            // Capture frame 0 (4 B len + 1 B tag + 5 B payload + 16 B poly1305 = 26 B) and replay it twice!
            let mut frame0 = [0u8; 4 + 1 + 5 + 16];
            cli_conn.read_exact(&mut frame0).expect("read frame0");
            srv_conn.write_all(&frame0).expect("fwd frame0");
            srv_conn.write_all(&frame0).expect("replay frame0");
            srv_conn.flush().expect("flush");
        });

        let stream = TcpStream::connect(proxy_addr).expect("cli connect");
        let mut ch = connect_pinned(stream, srv_entry.descriptor.operator_id, None, None)
            .expect("cli hs");
        ch.send_frame(0x10, b"first").expect("send first");
        proxy_thread.join().expect("proxy join");
        srv_thread.join().expect("srv join");
    }

    // ---- 6. Oversized frame DoS cap enforced both on send and recv before allocation ----
    {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind");
        let addr = listener.local_addr().expect("addr");
        let srv_desc = srv_entry.descriptor;
        let srv_seed = *srv_sk.as_seed();

        let srv_thread = thread::spawn(move || {
            let (stream, _) = listener.accept().expect("accept");
            let sk = Ed448SigningKey::from_seed(srv_seed);
            let mut ch =
                accept_server(stream, &sk, &srv_desc, ClientVerifyPolicy::ServerAuthOnly)
                    .expect("hs");
            ch.set_max_frame_bytes(64);
            assert_eq!(ch.recv_frame(), Err(IdError::FrameTooLarge));
        });

        let stream = TcpStream::connect(addr).expect("connect");
        let mut ch = connect_pinned(stream, srv_entry.descriptor.operator_id, None, None)
            .expect("cli hs");
        // Client sends 128-byte payload (allowed by client's default 16 MiB cap, rejected by server's 64 B cap)
        ch.send_frame(0x01, &[0xAB; 128]).expect("send 128");
        // Client also enforces its own local cap on send
        ch.set_max_frame_bytes(32);
        assert_eq!(ch.send_frame(0x01, &[0xCD; 33]), Err(IdError::FrameTooLarge));
        srv_thread.join().expect("join");
    }
}
