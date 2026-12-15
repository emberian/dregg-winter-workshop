// SPDX-License-Identifier: Apache-2.0 OR MIT
//! End-to-end integration and adversarial tamper suite for the zero-correlation privacy rail:
//! 1. `dregg-onion` (`ML-KEM-768 + Decaf448`) 3-hop Sphinx/HORNET forward packet + `180 B`
//!    `AffineSurbEnvelope` blind relayer ingress (`0` IP-to-nullifier correlation) for gasless
//!    `Pool5JoinSplit`s and `ShieldedCoReceipt` swaps.
//! 2. Non-custodial Private Fiat / Web2 HTTPS -> Shielded `USDC` `CoReceipt` atomic settlement
//!    gated by `SemBusPredicateKind::PqTlsnFact` over `DRGLINK/BUS/v1` (`commit48`), proving a
//!    redacted post-quantum TLS 1.3 (`GROUP_MLKEM1024`) banking confirmation JSON
//!    `{"status":"COMPLETED","recipient_iban_hash":"...","amount_cents":150000}` while hiding the
//!    sender's private account number and balance in zero knowledge.
//! 3. Negative tamper refuters: wrong recipient IBAN hash, underpaid cents, forged notary key,
//!    replayed TLS session, classical TLS 1.3 downgrade (`secp256r1`), mid-path onion forward/SURB
//!    active-tagging tampering, and same-tick onion packet replay.

use core::ops::Range;

use dregg_onion::hornet::{
    AffineBackwardPacket, AffineSurbMode, CompactForwardPacket, AFFINE_SURB_LEN_1MAC,
};
use dreggference_sdk::dreggfi_router::{
    audit_discovery_envelopes_privacy, draw_os_bytes, open_onion_blind_reply,
    seal_dreggfi_discovery_memo, seal_onion_blind_submission, verify_redacted_fiat_payment_response,
    ChainDomain, ChainShieldedPool, DreggFiClientWallet, DreggFiRouterError,
    GaslessInterchainRelayer, OnionBlindRelayerIngress, OnionBlindRouteKind, PqTlsnFiatPaymentSpec,
    PqTlsnFiatSessionReplayGuard, ONION_DEFAULT_REPLY_PAYLOAD_LEN, ONION_SURB_BYTES_1MAC,
};
use dreggference_wire::coreceipt_flash::{
    coreceipt_fill_key, PartialFillCoReceipt, ShieldedCoReceiptTerms, SCHEMA_PQTLSN_ORACLE_V1,
};
use dreggference_wire::pool5::{pool5_nullifier, DrgPool5Note};
use dsig_binfield::BinZkProfile;
use dsig_field::keccak::{digest50_framed as digest50, sha3_256};
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::{hmac_sha256, sha256};
use dsig_slab::blinded_port::sample_port_salt;
use dsig_slab::zk::ZkPcsMode;
use dsig_solana_wire::pcs::SolanaSecurityTier;
use panzk_passkey::prf_custody::NoteDiscoveryEnvelope;
use panzk_zktls::aead::chacha20_poly1305_encrypt;
use panzk_zktls::json::JsonPathSegment;
use panzk_zktls::key_schedule::{
    application_traffic_secret, hkdf_expand_label, open_server_handshake_flight, record_nonce,
    server_handshake_traffic_secret, test_server, traffic_key_and_iv, Tls13Direction, WireRecord,
    TLS13_CHACHA20_POLY1305_SHA256,
};
use panzk_zktls::pqtlsn_bridge::{
    pqtlsn_merkle_records_commitment, pqtlsn_sats_commitment, pqtlsn_seat_keys_digest,
    pqtlsn_server_id, pqtlsn_share_root, pqtlsn_transcript_id, pqtlsn_wire_record_bytes,
    prove_pqtlsn_session_exchange, JortsEv80SigningKey, PqGroupPolicy, PqSeatPin, PqSeatScheme,
    PqTlsnCommittee, PqTlsnNotarySeat, PqTlsnQuorumAttestation, PqTlsnReleaseBinding,
    PqTlsnSeatEndorsement, PqTlsnSessionExchangeReceipt, PqTlsnSessionPolicy, PqTlsnWireRelease,
    PqTlsnWireStatement, GROUP_MLKEM1024, GROUP_SECP256R1, PQTLSN_ENGINE_AUTHENTICATED,
    PQTLSN_REQUEST_RECORDS_DOMAIN, PQTLSN_RESPONSE_RECORDS_DOMAIN,
};
use panzk_zktls::session::{
    hideable_response_header_values, SessionRequestOpening, SessionResponseOpening,
};
use panzk_zktls::threshold_notary::{ExchangeWire, NotaryObservation};
use panzk_zktls::tls13_record_aad;
use panzk_zkvm::bushel_host::{
    table_digest, AnchorView, BushelHost, BushelId, Digest50, FloorChecker, MacKeyring, MetaState,
    OrderingDomain,
};
use panzk_zkvm::co_receipt::{
    assemble_co_receipt_turn, create_co_receipt_with_sem_bus, fill_co_receipt_with_sem_bus,
    pqtlsn_statement_commit48, AssembledCoReceipt, HolePredicate, SemBusDischargePayload,
    SemBusPredicateDischarge, SemBusPredicateKind, SemBusPredicatePin,
};
use panzk_zkvm::layerless_spine::{TurnEnvelope, TurnProof};
use panzk_zkvm::residual_membrane::{
    capture_membrane, BushelMembraneSpec, MembraneExpr, WordLcnfBinOp, WordLcnfShiftOp,
};

const BANK_SNI: &[u8] = b"api.oracle.example";
const NOW_UNIX_S: u64 = 1_797_300_000;
const SENDER_SECRET_ACCOUNT: &str = "DE89-3704-0044-0532-0130-00-PRIVATE";
const SENDER_SECRET_BALANCE: &str = "98421050_PRIVATE_CENTS";
const AUTH_BEARER_SECRET: &[u8] = b"Bearer bank_live_secret_token_9f3c7a";
const SET_COOKIE_SECRET: &str = "bank_sid=private_cookie_7741a8e; HttpOnly";

#[derive(Clone, Copy)]
struct AcceptFloor;
impl FloorChecker for AcceptFloor {
    fn check(&self, _vk: &Digest50, floor: &Digest50, cert: &[u8]) -> bool {
        cert == floor
    }
}

fn make_bushel_host(profile: BinZkProfile) -> BushelHost<MacKeyring, AcceptFloor> {
    let meta = MetaState {
        vk: table_digest(&[]),
        floor_spec: [0u8; 50],
        controller: 101,
        default_domain: Some(OrderingDomain::LocalPeer),
        min_conservation_grade: panzk_zkvm::bushel_host::CertGrade::ImmediateZk,
        transfer_hook: None,
        method_table: Vec::new(),
        layout: [1u8; 50],
        layout_epoch: 0,
        ratchet_min_drop: None,
        current_measure: 0,
    };
    BushelHost::new(
        MacKeyring::new(),
        AcceptFloor,
        meta,
        AnchorView {
            root_era: 1,
            now_era: 1,
        },
    )
    .with_zk_profile(profile)
}

fn vault_caveat_spec() -> (Vec<Vec<u64>>, BushelMembraneSpec) {
    let tables = vec![vec![5, 10, 25, 50], vec![1, 2, 3, 5]];
    let masked_tier = MembraneExpr::bin_op(
        WordLcnfBinOp::And64,
        MembraneExpr::HiddenState(1),
        MembraneExpr::PubStatic(1),
    );
    let mult = MembraneExpr::lut_lookup(1, masked_tier);
    let dyn_fee = MembraneExpr::gamma(
        MembraneExpr::Hole(1),
        MembraneExpr::lut_lookup(0, MembraneExpr::Hole(2)),
        MembraneExpr::Const64(0),
    );
    let scaled_req = MembraneExpr::bin_op(WordLcnfBinOp::Mul64, MembraneExpr::Hole(0), mult);
    let debit = MembraneExpr::bin_op(WordLcnfBinOp::Add64, scaled_req, dyn_fee);
    let half_floor = MembraneExpr::shift_op(WordLcnfShiftOp::Lsr64, MembraneExpr::PubStatic(2), 1);
    let avail = MembraneExpr::bin_op(WordLcnfBinOp::Sub64, MembraneExpr::HiddenState(0), half_floor);
    let ok = MembraneExpr::bin_op(WordLcnfBinOp::Ltu64, debit.clone(), avail);
    let dead_arm = MembraneExpr::bin_op(
        WordLcnfBinOp::Xor64,
        MembraneExpr::lut_lookup(0, MembraneExpr::Const64(999)),
        MembraneExpr::HiddenState(0),
    );
    let policy_out = MembraneExpr::gamma(MembraneExpr::PubStatic(0), dead_arm, ok);
    let spec = BushelMembraneSpec {
        num_pub_static: 3,
        num_hidden_state: 2,
        num_holes: 3,
        outputs: vec![policy_out, debit],
    };
    (tables, spec)
}

fn hex_lower(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        use std::fmt::Write as _;
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

fn hs_msg(ty: u8, body: &[u8]) -> Vec<u8> {
    let mut m = vec![
        ty,
        (body.len() >> 16) as u8,
        (body.len() >> 8) as u8,
        body.len() as u8,
    ];
    m.extend_from_slice(body);
    m
}

fn build_client_hello(sni: &[u8], named_group: u16) -> Vec<u8> {
    let mut name = vec![0u8];
    name.extend_from_slice(&(sni.len() as u16).to_be_bytes());
    name.extend_from_slice(sni);
    let mut sni_body = (name.len() as u16).to_be_bytes().to_vec();
    sni_body.extend_from_slice(&name);

    let mut ext = Vec::new();
    let push_ext = |out: &mut Vec<u8>, ty: u16, body: &[u8]| {
        out.extend_from_slice(&ty.to_be_bytes());
        out.extend_from_slice(&(body.len() as u16).to_be_bytes());
        out.extend_from_slice(body);
    };
    push_ext(&mut ext, 0, &sni_body);
    push_ext(&mut ext, 43, &[2, 3, 4]);
    push_ext(
        &mut ext,
        10,
        &[0, 2, (named_group >> 8) as u8, named_group as u8],
    );

    let mut ch = vec![3, 3];
    ch.extend_from_slice(&[0x11; 32]);
    ch.extend_from_slice(&[0, 0, 2, 0x13, 0x03, 1, 0]);
    ch.extend_from_slice(&(ext.len() as u16).to_be_bytes());
    ch.extend_from_slice(&ext);
    hs_msg(1, &ch)
}

fn build_server_hello(named_group: u16) -> Vec<u8> {
    let mut ext = Vec::new();
    // supported_versions (43) = TLS 1.3 (0x0304)
    ext.extend_from_slice(&43u16.to_be_bytes());
    ext.extend_from_slice(&2u16.to_be_bytes());
    ext.extend_from_slice(&[0x03, 0x04]);
    // key_share (51) = named_group || 32-byte key_exchange
    let mut ks = Vec::new();
    ks.extend_from_slice(&named_group.to_be_bytes());
    ks.extend_from_slice(&32u16.to_be_bytes());
    ks.extend_from_slice(&[0xAB; 32]);
    ext.extend_from_slice(&51u16.to_be_bytes());
    ext.extend_from_slice(&(ks.len() as u16).to_be_bytes());
    ext.extend_from_slice(&ks);

    let mut sh = vec![3, 3];
    sh.extend_from_slice(&[0x22; 32]);
    sh.push(0); // legacy_session_id_echo
    sh.extend_from_slice(&TLS13_CHACHA20_POLY1305_SHA256.to_be_bytes());
    sh.push(0); // compression
    sh.extend_from_slice(&(ext.len() as u16).to_be_bytes());
    sh.extend_from_slice(&ext);
    hs_msg(2, &sh)
}

fn seal_tls_record(secret: &[u8; 32], seq: u64, inner: &[u8]) -> WireRecord {
    let (key, iv) = traffic_key_and_iv(secret);
    let aad = tls13_record_aad(inner.len()).unwrap();
    let (ciphertext, tag) = chacha20_poly1305_encrypt(&key, &record_nonce(&iv, seq), &aad, inner);
    WireRecord { ciphertext, tag }
}

struct FiatTlsFixture {
    wire: ExchangeWire,
    receipt: PqTlsnSessionExchangeReceipt,
    wire_stmt: PqTlsnWireStatement,
    stmt_endorsements: Vec<PqTlsnSeatEndorsement>,
    leaf_spki_hash: [u8; 32],
}

/// Build a complete post-quantum TLS 1.3 (`GROUP_MLKEM1024`) banking confirmation session,
/// endorse it with `(2, 3)` post-quantum `JortsEv80` notary seats, redact the sender's private
/// account number & balance strings + HTTP credentials, and prove it on `panzk-zktls`'s word spine.
#[allow(clippy::too_many_arguments)]
fn prove_fiat_bank_tls_session(
    committee: &PqTlsnCommittee,
    signers: &[JortsEv80SigningKey],
    scheme: PqSeatScheme,
    leaf_idx_for_sig: u32,
    named_group: u16,
    sid: [u8; 32],
    context: [u8; 32],
    template_digest: [u8; 32],
    status: &str,
    recipient_iban_hash: &str,
    amount_cents: u64,
    profile: BinZkProfile,
) -> Result<FiatTlsFixture, String> {
    let handshake_secret = draw_os_bytes::<32>().map_err(|e| format!("{e:?}"))?;
    let client_hello = build_client_hello(BANK_SNI, named_group);
    let server_hello = build_server_hello(named_group);
    let hello_hash = sha256(&[client_hello.as_slice(), server_hello.as_slice()].concat());
    let opened_shts = server_handshake_traffic_secret(&handshake_secret, &hello_hash);

    let mut flight_plain = hs_msg(8, &[0, 0]);
    let before_cert = [
        client_hello.as_slice(),
        server_hello.as_slice(),
        flight_plain.as_slice(),
    ]
    .concat();
    flight_plain.extend_from_slice(&test_server::certificate_messages(&before_cert));
    let mut transcript_bytes = [client_hello.as_slice(), server_hello.as_slice()].concat();
    transcript_bytes.extend_from_slice(&flight_plain);
    let finished_key = hkdf_expand_label(&opened_shts, b"finished", b"", 32);
    let finished = hs_msg(20, &hmac_sha256(&finished_key, &sha256(&transcript_bytes)));
    flight_plain.extend_from_slice(&finished);
    transcript_bytes.extend_from_slice(&finished);
    let handshake_hash = sha256(&transcript_bytes);
    flight_plain.push(0x16);

    let cats_0 =
        application_traffic_secret(&handshake_secret, Tls13Direction::Client, &handshake_hash);
    let sats_0 =
        application_traffic_secret(&handshake_secret, Tls13Direction::Server, &handshake_hash);

    let mut request_pt = Vec::new();
    request_pt.extend_from_slice(b"GET /v1/payments/sepa_9f2a HTTP/1.1\r\nHost: ");
    request_pt.extend_from_slice(BANK_SNI);
    request_pt.extend_from_slice(b"\r\nAuthorization: ");
    let auth_start = request_pt.len();
    request_pt.extend_from_slice(AUTH_BEARER_SECRET);
    let auth_end = request_pt.len();
    request_pt.extend_from_slice(b"\r\nContent-Length: 0\r\n\r\n");
    request_pt.push(0x17);

    let json_body = format!(
        "{{\"sender_account\":\"{SENDER_SECRET_ACCOUNT}\",\"sender_balance_cents\":\"{SENDER_SECRET_BALANCE}\",\"status\":\"{status}\",\"recipient_iban_hash\":\"{recipient_iban_hash}\",\"amount_cents\":{amount_cents}}}"
    );
    let mut response_pt = format!(
        "HTTP/1.1 200 OK\r\nSet-Cookie: {SET_COOKIE_SECRET}\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{}",
        json_body.len(),
        json_body
    )
    .into_bytes();
    response_pt.push(0x17);

    let acct_pos = response_pt
        .windows(SENDER_SECRET_ACCOUNT.len())
        .position(|w| w == SENDER_SECRET_ACCOUNT.as_bytes())
        .ok_or("missing sender_account in response")?;
    let bal_pos = response_pt
        .windows(SENDER_SECRET_BALANCE.len())
        .position(|w| w == SENDER_SECRET_BALANCE.as_bytes())
        .ok_or("missing sender_balance_cents in response")?;
    let response_hidden_headers =
        hideable_response_header_values(&response_pt).map_err(|e| format!("{e:?}"))?;
    let response_hidden_json: Vec<Range<usize>> = vec![
        acct_pos..acct_pos + SENDER_SECRET_ACCOUNT.len(),
        bal_pos..bal_pos + SENDER_SECRET_BALANCE.len(),
    ];

    let wire = ExchangeWire {
        request_seq: 0,
        request: seal_tls_record(&cats_0, 0, &request_pt),
        response_seq: 0,
        response: seal_tls_record(&sats_0, 0, &response_pt),
    };
    let req_wire = pqtlsn_wire_record_bytes(&wire.request).map_err(|e| format!("{e:?}"))?;
    let resp_wire = pqtlsn_wire_record_bytes(&wire.response).map_err(|e| format!("{e:?}"))?;
    let req_commit =
        pqtlsn_merkle_records_commitment(PQTLSN_REQUEST_RECORDS_DOMAIN, &sid, &[&req_wire])
            .map_err(|e| format!("{e:?}"))?;
    let resp_commit =
        pqtlsn_merkle_records_commitment(PQTLSN_RESPONSE_RECORDS_DOMAIN, &sid, &[&resp_wire])
            .map_err(|e| format!("{e:?}"))?;
    let sats_commit = pqtlsn_sats_commitment(&sats_0);
    let release_binding = PqTlsnReleaseBinding::Relayed {
        sats_commit,
        resp_merkle_commit: resp_commit,
    };

    let observation = NotaryObservation {
        client_hello,
        server_hello,
        flight: vec![seal_tls_record(&opened_shts, 0, &flight_plain)],
        wire: wire.clone(),
    };
    let share_commitments = vec![
        digest50(b"fiat.share", &[&[0u8][..], &sid[..]]),
        digest50(b"fiat.share", &[&[1u8][..], &sid[..]]),
        digest50(b"fiat.share", &[&[2u8][..], &sid[..]]),
    ];
    let cert_policy = test_server::pin_policy();
    let group_policy = PqGroupPolicy::RequirePostQuantum;

    // 2 of 3 post-quantum notary seats natively open the TLS 1.3 handshake flight, refuse
    // classical downgrades, verify the WebPKI cert chain, and endorse the deferred transcript.
    let mut transcript_opt = None;
    let mut transcript_endorsements = Vec::new();
    for seat_idx in [0usize, 2usize] {
        let pk = signers[seat_idx].public_key().to_vec();
        let mut seat =
            PqTlsnNotarySeat::new(seat_idx, scheme, pk).map_err(|e| format!("{e:?}"))?;
        let salt = draw_os_bytes::<20>().map_err(|e| format!("{e:?}"))?;
        let endorsement = seat
            .endorse_exchange(
                committee,
                &group_policy,
                &share_commitments,
                sid,
                context,
                PQTLSN_ENGINE_AUTHENTICATED,
                release_binding,
                &observation,
                &opened_shts,
                NOW_UNIX_S,
                NOW_UNIX_S,
                60,
                &cert_policy,
                |digest_bytes, _dom| {
                    let d: &[u8; 32] = digest_bytes.try_into().ok()?;
                    signers[seat_idx].sign(leaf_idx_for_sig, d, &salt)
                },
            )
            .map_err(|e| format!("seat {seat_idx} endorse_exchange: {e:?}"))?;
        transcript_opt = seat.endorsed_transcript().cloned();
        transcript_endorsements.push(endorsement);
    }
    let transcript = transcript_opt.ok_or("missing endorsed transcript")?;
    let attestation = PqTlsnQuorumAttestation::assemble(transcript.clone(), transcript_endorsements);

    let mut prover_rng = XofRng::from_seed(draw_os_bytes::<32>().map_err(|e| format!("{e:?}"))?);
    let receipt = prove_pqtlsn_session_exchange(
        &handshake_secret,
        committee,
        &group_policy,
        &wire,
        &attestation,
        &SessionRequestOpening {
            inner_plaintext: &request_pt,
            hidden_header_values: &[auth_start..auth_end],
            body_reveal: None,
        },
        &SessionResponseOpening {
            inner_plaintext: &response_pt,
            hidden_header_values: &response_hidden_headers,
            hidden_json_strings: &response_hidden_json,
        },
        Some(&[JsonPathSegment::Key(b"status")]),
        profile,
        &mut prover_rng,
    )
    .map_err(|e| format!("prove_pqtlsn_session_exchange: {e:?}"))?;

    // Derive the exact 355-byte `pqtlsn/statement` v1 bound to the same handshake & records!
    let opening = open_server_handshake_flight(
        &observation.client_hello,
        &observation.server_hello,
        &observation.flight,
        &opened_shts,
    )
    .map_err(|e| format!("{e:?}"))?;
    let leaf_spki_hash = sha256(&test_server::leaf_der());
    let server_id = pqtlsn_server_id(BANK_SNI, &leaf_spki_hash).ok_or("bad server_id")?;
    let pk0 = signers[0].public_key();
    let pk1 = signers[1].public_key();
    let pk2 = signers[2].public_key();
    let wire_stmt = PqTlsnWireStatement {
        sid,
        context,
        time_unix: NOW_UNIX_S,
        group: named_group,
        suite: TLS13_CHACHA20_POLY1305_SHA256,
        server_id,
        template: template_digest,
        req_commit,
        sats_commit,
        seat_keys: pqtlsn_seat_keys_digest(&[&pk0, &pk1, &pk2]),
        share_root: pqtlsn_share_root(&[[0x41; 32], [0x42; 32], [0x43; 32]]),
        engine: PQTLSN_ENGINE_AUTHENTICATED,
        binding: 2,
        split: 1,
        seats: 3,
        threshold: 2,
        transcript_id: pqtlsn_transcript_id(
            &opening.hello_hash,
            &opening.handshake_hash,
            &opened_shts,
        ),
        release: PqTlsnWireRelease::Relayed { resp_commit },
    };
    transcript
        .check_against_wire_statement(&wire_stmt, &leaf_spki_hash, &wire)
        .map_err(|e| format!("check_against_wire_statement: {e:?}"))?;

    let stmt_digest = wire_stmt.digest();
    let mut stmt_endorsements = Vec::new();
    for seat_idx in [0usize, 2usize] {
        let salt = draw_os_bytes::<20>().map_err(|e| format!("{e:?}"))?;
        let sig = signers[seat_idx]
            .sign(leaf_idx_for_sig + 1, &stmt_digest, &salt)
            .ok_or("jorts wire_stmt sign failed")?;
        stmt_endorsements.push(PqTlsnSeatEndorsement {
            seat: seat_idx,
            scheme,
            public_key: signers[seat_idx].public_key().to_vec(),
            signature: sig,
        });
    }

    Ok(FiatTlsFixture {
        wire,
        receipt,
        wire_stmt,
        stmt_endorsements,
        leaf_spki_hash,
    })
}

fn build_notary_committee(height: u8) -> (PqTlsnCommittee, Vec<JortsEv80SigningKey>, PqSeatScheme) {
    let scheme = PqSeatScheme::JortsEv80 { height };
    let mut signers = Vec::new();
    let mut pins = Vec::new();
    for _ in 0..3 {
        let sk_seed = draw_os_bytes::<32>().unwrap();
        let pk_seed = draw_os_bytes::<20>().unwrap();
        let kp = JortsEv80SigningKey::generate(sk_seed, pk_seed, usize::from(height));
        pins.push(PqSeatPin::from_public_key(scheme, &kp.public_key()).unwrap());
        signers.push(kp);
    }
    let committee = PqTlsnCommittee::new(2, pins).unwrap();
    (committee, signers, scheme)
}

#[test]
fn e2e_pqtlsn_fiat_https_to_shielded_usdc_coreceipt_via_180b_onion_surb() {
    let profile = BinZkProfile::Everyday80;
    let mode = ZkPcsMode::Uniform;

    // 1. Setup post-quantum `(2, 3)` notary committee, Maker & Taker wallets, DRGPOOL5 shielded
    //    USDC pool, BushelHost, and 3-hop `dregg-onion` (`ML-KEM-768 + Decaf448`) blind ingress!
    let (committee, signers, scheme) = build_notary_committee(4);
    let leaf_spki_hash = sha256(&test_server::leaf_der());
    let server_id = pqtlsn_server_id(BANK_SNI, &leaf_spki_hash).unwrap();

    let maker_iban_hash = hex_lower(&sha3_256(b"DE44500105175407324931|MAKER-USDC-ESCROW"));
    let fiat_spec = PqTlsnFiatPaymentSpec {
        expected_status: "COMPLETED".to_string(),
        expected_recipient_iban_hash: maker_iban_hash.clone(),
        min_amount_cents: 150_000,         // $1,500.00 fiat payment required
        escrow_usdc_amount: 1_500_000_000, // 1,500.00 USDC shielded escrow
    };
    let template_digest = fiat_spec.template_digest();

    let usdc_asset = [0xAA; 32];
    let fiat_receipt_asset = [0xF1; 32]; // virtual accounting unit for fiat proof discharge
    let sol_chain = ChainDomain::Solana {
        cluster_genesis: [0x10; 32],
        program_id: [0x11; 32],
        pool_id: [0x12; 32],
    };
    let mut usdc_pool = ChainShieldedPool::new(sol_chain, 2).unwrap();

    let maker = DreggFiClientWallet::from_os_prf(None).unwrap();
    let taker = DreggFiClientWallet::from_os_prf(None).unwrap();
    let relayer_pubkey = [0x90; 32];
    let mut relayer =
        GaslessInterchainRelayer::new(relayer_pubkey, SolanaSecurityTier::Everyday80).unwrap();
    relayer.set_min_fee(usdc_asset, 100_000);

    // 2. Maker deposits shielded USDC into DRGPOOL5 and escrows 1,500.00 USDC into a typed
    //    ShieldedCoReceipt order + a BushelHost CoReceipt gated by `SemBusPredicateKind::PqTlsnFact`!
    let maker_dep = DrgPool5Note::standard(
        usdc_asset,
        1_600_000_000,
        maker.owner_root(),
        draw_os_bytes::<24>().unwrap(),
    );
    let (maker_dep_idx, _) = usdc_pool.deposit_note(maker_dep).unwrap();

    let sem_bus_pin = SemBusPredicatePin {
        bus_schema: SCHEMA_PQTLSN_ORACLE_V1,
        required_commit48: None,
        kind: SemBusPredicateKind::PqTlsnFact {
            committee: committee.clone(),
            expected_server_id: server_id,
            expected_template: Some(template_digest),
            min_timestamp: NOW_UNIX_S - 300,
            max_timestamp: NOW_UNIX_S + 300,
        },
    };
    let pin_digest50 = sem_bus_pin.digest();
    let mut linked_ctx32 = [0u8; 32];
    linked_ctx32.copy_from_slice(&pin_digest50[..32]);

    let (maker_fill_secret, maker_nonce) = maker.derive_unlinkable_order_secrets(1).unwrap();
    let maker_terms = ShieldedCoReceiptTerms {
        sell_mint: usdc_asset,
        buy_mint: fiat_receipt_asset,
        total_sell: fiat_spec.escrow_usdc_amount,
        start_min_buy: fiat_spec.min_amount_cents,
        end_min_buy: fiat_spec.min_amount_cents,
        auction_start_slot: 100,
        auction_end_slot: 200,
        expiry_slot: 1_000,
        min_lot: fiat_spec.escrow_usdc_amount,
        receive_precommit: maker.owner_root(),
        owner_root: maker.owner_root(),
        predicate_vk_digest: template_digest,
        linked_context_digest: linked_ctx32,
        nonce: maker_nonce,
    };
    let (maker_sub, maker_change) = maker
        .build_gasless_coreceipt_submission(
            &usdc_pool,
            sol_chain,
            maker_dep,
            maker_dep_idx,
            maker_terms,
            maker_fill_secret,
            maker.descriptor(),
            relayer_pubkey,
            100_000,
            SolanaSecurityTier::Everyday80,
        )
        .unwrap();
    assert_eq!(maker_change.amount, 99_900_000);
    let escrow_order = relayer
        .accept_and_submit_order(&mut usdc_pool, &maker_sub)
        .unwrap();

    // Build Maker's `BushelHost` `CoReceipt` pinned to `SemBusPredicateKind::PqTlsnFact`!
    let bushel_asset: BushelId = 0xA55E_00F1;
    let (tables, caveat_spec) = vault_caveat_spec();
    let cap_membrane =
        capture_membrane(&tables, &caveat_spec, &[0, 0x3, 100], &[2_000, 2], [3, 5, 7, 11])
            .expect("capture residual membrane");
    let mut salt_rng = XofRng::from_seed(draw_os_bytes::<32>().unwrap());
    let r_port = sample_port_salt(&mut salt_rng);
    let maker_co_receipt = create_co_receipt_with_sem_bus(
        101,
        7,
        1,
        digest50(b"fiat.maker.pre", &[&escrow_order.order_id]),
        digest50(b"fiat.maker.post", &[&escrow_order.order_id]),
        50_000,
        bushel_asset,
        100,
        200,
        &r_port,
        cap_membrane.vk_residual.clone(),
        Some(cap_membrane.c_membrane),
        HolePredicate::default(),
        Some(10),
        sem_bus_pin.clone(),
        profile,
        mode,
        draw_os_bytes::<32>().unwrap(),
    )
    .expect("Maker creates CoReceipt gated by SemBusPredicateKind::PqTlsnFact");

    // 3. Taker pays Maker $1,500.00 off-chain, proves the post-quantum TLS 1.3 confirmation JSON
    //    (redacting sender's private account number & balance!), and discharges `PqTlsnFact` over
    //    `DRGLINK/BUS/v1` (`commit48`).
    let order_ctx = fiat_spec.context_digest(&escrow_order.order_id, &usdc_asset);
    let tls_sid = draw_os_bytes::<32>().unwrap();
    let tls_fix = prove_fiat_bank_tls_session(
        &committee,
        &signers,
        scheme,
        0,
        GROUP_MLKEM1024,
        tls_sid,
        order_ctx,
        template_digest,
        "COMPLETED",
        &maker_iban_hash,
        150_000,
        profile,
    )
    .expect("Taker proves post-quantum TLS 1.3 fiat payment confirmation");

    // Privacy invariant: sender's private account number, private balance, auth header, and
    // Set-Cookie MUST NOT appear anywhere in the redacted TLS templates!
    assert!(
        !tls_fix
            .receipt
            .response_template
            .windows(SENDER_SECRET_ACCOUNT.len())
            .any(|w| w == SENDER_SECRET_ACCOUNT.as_bytes()),
        "sender private account number must be redacted from response_template"
    );
    assert!(
        !tls_fix
            .receipt
            .response_template
            .windows(SENDER_SECRET_BALANCE.len())
            .any(|w| w == SENDER_SECRET_BALANCE.as_bytes()),
        "sender private balance must be redacted from response_template"
    );
    assert!(
        !tls_fix
            .receipt
            .request_header_template
            .windows(AUTH_BEARER_SECRET.len())
            .any(|w| w == AUTH_BEARER_SECRET),
        "request Authorization credential must be redacted"
    );

    let commit48 = pqtlsn_statement_commit48(SCHEMA_PQTLSN_ORACLE_V1, &tls_fix.wire_stmt);
    let discharge = SemBusPredicateDischarge {
        commit48,
        payload: SemBusDischargePayload::PqTlsnFact {
            wire_statement: tls_fix.wire_stmt,
            endorsements: tls_fix.stmt_endorsements.clone(),
        },
    };
    let taker_fill = fill_co_receipt_with_sem_bus(
        &maker_co_receipt,
        202,
        digest50(b"fiat.taker.pre", &[&escrow_order.order_id]),
        digest50(b"fiat.taker.post", &[&escrow_order.order_id]),
        120_000,
        bushel_asset,
        100,
        200,
        &r_port,
        &cap_membrane,
        &[100, 1, 2],
        discharge,
        draw_os_bytes::<32>().unwrap(),
        draw_os_bytes::<32>().unwrap(),
    )
    .expect("Taker fills PqTlsnFact CoReceipt with verified commit48 discharge");

    let turn_env: TurnEnvelope = assemble_co_receipt_turn(
        maker_co_receipt.clone(),
        taker_fill,
        [0xAB; 50],
        1,
        1,
        10,
        50,
        draw_os_bytes::<32>().unwrap(),
    )
    .expect("assemble PqTlsnFact CoReceipt turn");
    let TurnProof::CoReceipt(assembled) = &turn_env.proof else {
        panic!("expected TurnProof::CoReceipt");
    };
    let assembled_wire = assembled.to_wire_bytes();

    // 4. Taker submits the settlement bundle blindly through a 3-hop `dregg-onion`
    //    (`ML-KEM-768 + Decaf448`) circuit with an embedded `180 B` `AffineSurbEnvelope`!
    let mut onion_ingress = OnionBlindRelayerIngress::new(777);
    let cohort_id = 42u32;
    let tick_id = 10u64;
    let taker_circuit = onion_ingress
        .setup_client_circuit(cohort_id, 1, 256)
        .expect("3-hop ML-KEM-768 + Decaf448 onion setup");

    // Pack the blind settlement payload (AssembledCoReceipt wire bytes + Taker receive descriptor).
    let taker_desc = taker.descriptor();
    let mut blind_req = Vec::new();
    blind_req.extend_from_slice(&(assembled_wire.len() as u32).to_le_bytes());
    blind_req.extend_from_slice(&assembled_wire);
    blind_req.extend_from_slice(&taker_desc.owner_root);
    blind_req.extend_from_slice(&taker_desc.dir_id);
    blind_req.extend_from_slice(&taker_desc.ek_1024);

    let blind_env = seal_onion_blind_submission(
        &taker_circuit,
        onion_ingress.worker_public_key(),
        tick_id,
        OnionBlindRouteKind::PqTlsnFiatCoReceipt,
        ONION_DEFAULT_REPLY_PAYLOAD_LEN,
        &blind_req,
    )
    .expect("seal 3-hop onion submission + 180 B SURB");

    assert_eq!(
        blind_env.surb_wire_len, ONION_SURB_BYTES_1MAC,
        "AffineSurbEnvelope must be exact 180 B"
    );
    assert_eq!(ONION_SURB_BYTES_1MAC, 180);

    // Zero correlation check: neither taker's owner_root nor order_id nor commit48 appear on the
    // 3-hop forward wire packet!
    let fwd_wire = blind_env.packet.to_wire();
    assert!(!fwd_wire.windows(32).any(|w| w == taker_desc.owner_root));
    assert!(!fwd_wire.windows(32).any(|w| w == escrow_order.order_id));
    assert!(!fwd_wire.windows(48).any(|w| w == commit48));

    // 5. Blind Relayer / Settlement Host unwraps `R1 -> R2 -> R3` + hybrid worker payload with ZERO
    //    client IP, verifies the redacted TLS 1.3 payment confirmation + `DRGLINK/BUS/v1` `commit48`
    //    + TLS session replay guard + `BushelHost::accept_co_receipt`, and atomically releases the
    //    shielded `USDC` `BuyProceedsNote` into `usdc_pool`, returning the receipt over the `180 B` SURB!
    let session_policy = PqTlsnSessionPolicy {
        committee: committee.clone(),
        group_policy: PqGroupPolicy::RequirePostQuantum,
        sni_hostname: BANK_SNI.to_vec(),
        min_timestamp: NOW_UNIX_S - 300,
        max_timestamp: NOW_UNIX_S + 300,
        expected_request_commitment: None,
        require_peek_resistant: true,
    };
    let mut bushel_host = make_bushel_host(profile);
    let mut replay_guard = PqTlsnFiatSessionReplayGuard::new();

    let bwd_pkt = onion_ingress
        .process_blind_3hop(
            CompactForwardPacket::from_wire(&fwd_wire).unwrap(),
            |route, decrypted_req| {
                assert_eq!(route, OnionBlindRouteKind::PqTlsnFiatCoReceipt);
                let aw_len =
                    u32::from_le_bytes(decrypted_req[0..4].try_into().unwrap()) as usize;
                let decoded_co = AssembledCoReceipt::from_wire_bytes(&decrypted_req[4..4 + aw_len])
                    .map_err(|e| DreggFiRouterError::RelayerRejected(format!("wire decode: {e:?}")))?;
                let tail = &decrypted_req[4 + aw_len..];
                let recip_owner: [u8; 32] = tail[0..32].try_into().unwrap();
                let recip_dir: [u8; 32] = tail[32..64].try_into().unwrap();
                let recip_ek: [u8; 1568] = tail[64..64 + 1568].try_into().unwrap();

                // (a) Verify redacted post-quantum TLS 1.3 banking JSON proof!
                let verified_fiat = verify_redacted_fiat_payment_response(
                    &session_policy,
                    &tls_fix.wire,
                    &tls_fix.receipt,
                    &fiat_spec,
                    &escrow_order.order_id,
                    &usdc_asset,
                    profile,
                )?;
                assert_eq!(verified_fiat.status, "COMPLETED");
                assert_eq!(verified_fiat.recipient_iban_hash, maker_iban_hash);
                assert_eq!(verified_fiat.amount_cents, 150_000);

                // (b) Bind the TLS 1.3 transcript to the discharged `PqTlsnWireStatement` + `commit48`!
                let dis = decoded_co
                    .fill
                    .sem_bus_discharge
                    .as_ref()
                    .ok_or_else(|| DreggFiRouterError::ZkTls("missing PqTlsnFact discharge".into()))?;
                let SemBusDischargePayload::PqTlsnFact { wire_statement, .. } = &dis.payload else {
                    return Err(DreggFiRouterError::ZkTls("wrong discharge kind".into()));
                };
                if wire_statement.context != order_ctx {
                    return Err(DreggFiRouterError::ZkTls("order context mismatch".into()));
                }
                tls_fix
                    .receipt
                    .attestation
                    .transcript
                    .check_against_wire_statement(wire_statement, &tls_fix.leaf_spki_hash, &tls_fix.wire)
                    .map_err(|e| DreggFiRouterError::ZkTls(format!("{e:?}")))?;

                // (c) Verify TLS session freshness BEFORE mutating any ledger (`#32`: consume ONLY
                //     after BushelHost + pool settlement succeed, so failed validation never burns a session!).
                replay_guard.check_fresh(&wire_statement.sid, &wire_statement.transcript_id)?;

                // (d) Commit `AssembledCoReceipt` onto `BushelHost` (verifying `SemBusPredicateKind::PqTlsnFact`)!
                let sub = bushel_host
                    .accept_co_receipt(&decoded_co)
                    .map_err(|e| DreggFiRouterError::RelayerRejected(format!("BushelHost: {e:?}")))?;
                if sub.accepted().is_none() {
                    return Err(DreggFiRouterError::RelayerRejected(
                        "BushelHost did not accept CoReceipt".into(),
                    ));
                }

                // (e) Atomically consume Maker's escrowed DRGPOOL5 USDC CoReceipt note and mint
                //     Taker's shielded `BuyProceedsNote` (`1,500.00 USDC`) + `2,126 B` `DRGDISC2` memo!
                let fk = coreceipt_fill_key(&escrow_order.terms.app_tag(), &escrow_order.fill_secret);
                let escrow_nf = pool5_nullifier(
                    &fk,
                    &escrow_order.active_note.commitment(),
                    u64::from(escrow_order.active_leaf_idx),
                    &usdc_pool.pool_scope(),
                );
                let step = PartialFillCoReceipt::evaluate_step(
                    &escrow_order.terms,
                    &escrow_order.fill_secret,
                    escrow_order.active_note.amount,
                    fiat_spec.escrow_usdc_amount,
                    verified_fiat.amount_cents,
                    150,
                    &escrow_nf,
                )?;
                assert!(step.remainder_note.is_none());

                let cur_root = usdc_pool.current_root();
                let usdc_scope = usdc_pool.pool_scope();
                let taker_usdc_note = DrgPool5Note::standard(
                    usdc_asset,
                    fiat_spec.escrow_usdc_amount,
                    recip_owner,
                    draw_os_bytes::<24>()?,
                );
                let expected_leaf_idx = u64::from(usdc_pool.tree().len());
                let memo = seal_dreggfi_discovery_memo(
                    &recip_ek,
                    &recip_dir,
                    &usdc_scope,
                    &taker_usdc_note,
                    expected_leaf_idx,
                    b"pqtlsn-fiat-usdc",
                )?;
                let pool_snap = usdc_pool.clone();
                let commit_res = (|| -> Result<(u32, DrgPool5Note), DreggFiRouterError> {
                    usdc_pool.consume_coreceipt_note(
                        &cur_root,
                        escrow_nf,
                        &usdc_asset,
                        fiat_spec.escrow_usdc_amount,
                        None,
                    )?;
                    let settled = usdc_pool.settle_shielded_proceeds(&usdc_asset, &[taker_usdc_note])?;
                    Ok(settled[0])
                })();
                let (leaf_idx, settled_note) = match commit_res {
                    Ok(v) => v,
                    Err(e) => {
                        usdc_pool = pool_snap;
                        return Err(e);
                    }
                };
                usdc_pool.publish_memo(memo);
                // Atomically commit TLS session replay consumption AFTER all ledger mutations succeeded!
                replay_guard.consume(wire_statement.sid, wire_statement.transcript_id)?;

                // Return settled receipt bytes to be sealed into Taker's `180 B` `AffineSurbEnvelope`!
                let mut receipt_out = Vec::with_capacity(4 + 32 + 48);
                receipt_out.extend_from_slice(&leaf_idx.to_le_bytes());
                receipt_out.extend_from_slice(&settled_note.commitment());
                receipt_out.extend_from_slice(&dis.commit48);
                Ok(receipt_out)
            },
        )
        .expect("3-hop onion unwrap + PqTlsnFiat settlement + 180 B SURB reply seal");

    // 6. Taker opens the `AffineBackwardPacket` over his `180 B` SURB state and syncs his new
    //    shielded `1,500.00 USDC` `BuyProceedsNote` via `DRGDISC2` FMD!
    let bwd_wire = bwd_pkt.to_wire();
    let bwd_decoded = AffineBackwardPacket::from_wire(AffineSurbMode::SingleMac, &bwd_wire).unwrap();
    let reply_bytes =
        open_onion_blind_reply(&taker_circuit, &blind_env.surb_state, &bwd_decoded)
            .expect("Taker opens 180 B SURB reply");
    assert_eq!(reply_bytes.len(), 4 + 32 + 48);
    let settled_leaf_idx = u32::from_le_bytes(reply_bytes[0..4].try_into().unwrap());
    let settled_cm: [u8; 32] = reply_bytes[4..36].try_into().unwrap();
    let echoed_commit48: [u8; 48] = reply_bytes[36..84].try_into().unwrap();
    assert_eq!(echoed_commit48, commit48);
    assert!(bushel_host.verify_log());

    let memo_refs: Vec<&[u8]> = usdc_pool
        .published_memos()
        .iter()
        .map(Vec::as_slice)
        .collect();
    let (all_2126, zero_dir_leak) =
        audit_discovery_envelopes_privacy(&taker.dir_id(), &memo_refs);
    assert!(all_2126);
    assert!(zero_dir_leak);
    assert_eq!(
        usdc_pool.published_memos()[0].len(),
        NoteDiscoveryEnvelope::STANDARD_BUCKET_WIRE_BYTES
    );

    let taker_sync = taker.scan_chain_memos_fmd(&usdc_pool, &memo_refs);
    assert_eq!(taker_sync.discovered_notes.len(), 1);
    assert_eq!(taker_sync.discovered_notes[0].note.amount, 1_500_000_000);
    assert_eq!(taker_sync.discovered_notes[0].note.asset_id, usdc_asset);
    assert_eq!(taker_sync.discovered_notes[0].commitment, settled_cm);
    assert_eq!(
        taker_sync.discovered_notes[0].leaf_idx,
        u64::from(settled_leaf_idx)
    );

    // 7. Replayed TLS session MUST be rejected on a second escrow attempt!
    assert!(
        matches!(
            replay_guard.consume(tls_fix.wire_stmt.sid, tls_fix.wire_stmt.transcript_id),
            Err(DreggFiRouterError::TamperDetected(_))
        ),
        "replayed TLS 1.3 session MUST be rejected"
    );
}

#[test]
fn pqtlsn_fiat_negative_refuters_wrong_recipient_underpaid_forged_notary_downgrade_and_replay() {
    let profile = BinZkProfile::Everyday80;
    let mode = ZkPcsMode::Uniform;

    let (committee, signers, scheme) = build_notary_committee(4);
    let leaf_spki_hash = sha256(&test_server::leaf_der());
    let server_id = pqtlsn_server_id(BANK_SNI, &leaf_spki_hash).unwrap();

    let expected_iban = hex_lower(&sha3_256(b"DE44500105175407324931|MAKER-REAL"));
    let attacker_iban = hex_lower(&sha3_256(b"DE00999999999999999999|ATTACKER-WRONG"));
    let spec = PqTlsnFiatPaymentSpec {
        expected_status: "COMPLETED".to_string(),
        expected_recipient_iban_hash: expected_iban.clone(),
        min_amount_cents: 150_000,
        escrow_usdc_amount: 1_500_000_000,
    };
    let tmpl = spec.template_digest();
    let order_ctx = spec.context_digest(&[0x77; 32], &[0xAA; 32]);
    let policy = PqTlsnSessionPolicy {
        committee: committee.clone(),
        group_policy: PqGroupPolicy::RequirePostQuantum,
        sni_hostname: BANK_SNI.to_vec(),
        min_timestamp: NOW_UNIX_S - 300,
        max_timestamp: NOW_UNIX_S + 300,
        expected_request_commitment: None,
        require_peek_resistant: true,
    };

    // Negative Refuter 1: WRONG RECIPIENT (`recipient_iban_hash` mismatch) -> REJECTED!
    let wrong_recip_fix = prove_fiat_bank_tls_session(
        &committee,
        &signers,
        scheme,
        0,
        GROUP_MLKEM1024,
        draw_os_bytes::<32>().unwrap(),
        order_ctx,
        tmpl,
        "COMPLETED",
        &attacker_iban,
        150_000,
        profile,
    )
    .expect("TLS proof for wrong recipient builds honestly");
    let err_recip = verify_redacted_fiat_payment_response(
        &policy,
        &wrong_recip_fix.wire,
        &wrong_recip_fix.receipt,
        &spec,
        &[0x77; 32],
        &[0xAA; 32],
        profile,
    )
    .unwrap_err();
    assert!(
        matches!(err_recip, DreggFiRouterError::ZkTls(ref msg) if msg.contains("recipient_iban_hash")),
        "wrong recipient IBAN hash must be rejected, got {err_recip:?}"
    );

    // Negative Refuter 2: UNDERPAID CENTS (`149_999 < 150_000`) -> REJECTED!
    let underpaid_fix = prove_fiat_bank_tls_session(
        &committee,
        &signers,
        scheme,
        2,
        GROUP_MLKEM1024,
        draw_os_bytes::<32>().unwrap(),
        order_ctx,
        tmpl,
        "COMPLETED",
        &expected_iban,
        149_999,
        profile,
    )
    .expect("TLS proof for underpaid payment builds honestly");
    let err_cents = verify_redacted_fiat_payment_response(
        &policy,
        &underpaid_fix.wire,
        &underpaid_fix.receipt,
        &spec,
        &[0x77; 32],
        &[0xAA; 32],
        profile,
    )
    .unwrap_err();
    assert!(
        matches!(err_cents, DreggFiRouterError::ZkTls(ref msg) if msg.contains("underpaid")),
        "underpaid amount_cents must be rejected, got {err_cents:?}"
    );

    // Negative Refuter 3: FORGED NOTARY KEY (unpinned rogue seat signer) -> REJECTED!
    let honest_fix = prove_fiat_bank_tls_session(
        &committee,
        &signers,
        scheme,
        4,
        GROUP_MLKEM1024,
        draw_os_bytes::<32>().unwrap(),
        order_ctx,
        tmpl,
        "COMPLETED",
        &expected_iban,
        150_000,
        profile,
    )
    .unwrap();
    // Hold the signed session and disclosed fields fixed. The local escrow
    // independently pins the order, asset, and amount.
    let mut different_amount = spec.clone();
    different_amount.escrow_usdc_amount += 1;
    for (expected, order, asset) in [
        (&spec, [0x78; 32], [0xAA; 32]),
        (&spec, [0x77; 32], [0xAB; 32]),
        (&different_amount, [0x77; 32], [0xAA; 32]),
    ] {
        assert!(matches!(
            verify_redacted_fiat_payment_response(
                &policy, &honest_fix.wire, &honest_fix.receipt, expected, &order, &asset, profile
            ),
            Err(DreggFiRouterError::ZkTls(msg)) if msg.contains("escrow context")
        ));
    }
    let mut reversed = honest_fix.receipt.clone();
    let range = &mut reversed.response_hidden_json_strings[0];
    assert!(range.start < range.end);
    std::mem::swap(&mut range.start, &mut range.end);
    assert!(matches!(
        verify_redacted_fiat_payment_response(
            &policy, &honest_fix.wire, &reversed, &spec, &[0x77; 32], &[0xAA; 32], profile
        ),
        Err(DreggFiRouterError::ZkTls(msg)) if msg.contains("hidden JSON string range")
    ));

    let rogue_key = JortsEv80SigningKey::generate(
        draw_os_bytes::<32>().unwrap(),
        draw_os_bytes::<20>().unwrap(),
        4,
    );
    let rogue_salt = draw_os_bytes::<20>().unwrap();

    // (3a) Forged notary key on `PqTlsnSessionExchangeReceipt` attestation:
    let mut forged_receipt = honest_fix.receipt.clone();
    let forged_tr_sig = rogue_key
        .sign(
            0,
            &forged_receipt.attestation.transcript.endorsement_digest(),
            &rogue_salt,
        )
        .unwrap();
    forged_receipt.attestation.endorsements[0].public_key = rogue_key.public_key().to_vec();
    forged_receipt.attestation.endorsements[0].signature = forged_tr_sig;
    assert!(
        verify_redacted_fiat_payment_response(
            &policy,
            &honest_fix.wire,
            &forged_receipt,
            &spec,
            &[0x77; 32],
            &[0xAA; 32],
            profile
        )
        .is_err(),
        "forged notary key on TLS session attestation MUST be rejected"
    );

    // (3b) Forged notary key on `SemBusPredicateDischarge` (`PqTlsnFact` over `DRGLINK/BUS/v1`):
    let pin = SemBusPredicatePin {
        bus_schema: SCHEMA_PQTLSN_ORACLE_V1,
        required_commit48: None,
        kind: SemBusPredicateKind::PqTlsnFact {
            committee: committee.clone(),
            expected_server_id: server_id,
            expected_template: Some(tmpl),
            min_timestamp: NOW_UNIX_S - 300,
            max_timestamp: NOW_UNIX_S + 300,
        },
    };
    let mut forged_endorsements = honest_fix.stmt_endorsements.clone();
    forged_endorsements[0].public_key = rogue_key.public_key().to_vec();
    forged_endorsements[0].signature = rogue_key
        .sign(1, &honest_fix.wire_stmt.digest(), &rogue_salt)
        .unwrap();
    let forged_discharge = SemBusPredicateDischarge {
        commit48: pqtlsn_statement_commit48(SCHEMA_PQTLSN_ORACLE_V1, &honest_fix.wire_stmt),
        payload: SemBusDischargePayload::PqTlsnFact {
            wire_statement: honest_fix.wire_stmt,
            endorsements: forged_endorsements,
        },
    };
    assert!(
        forged_discharge.verify(&pin, 100, profile, mode).is_err(),
        "forged notary key on SemBusPredicateDischarge MUST be rejected"
    );

    // Negative Refuter 4: REPLAYED TLS SESSION (same `sid` or same `transcript_id`) -> REJECTED!
    let mut replay_guard = PqTlsnFiatSessionReplayGuard::new();
    replay_guard
        .consume(honest_fix.wire_stmt.sid, honest_fix.wire_stmt.transcript_id)
        .unwrap();
    assert!(
        matches!(
            replay_guard.consume(honest_fix.wire_stmt.sid, [0x99; 32]),
            Err(DreggFiRouterError::TamperDetected(_))
        ),
        "replayed TLS session sid MUST be rejected"
    );
    assert!(
        matches!(
            replay_guard.consume([0x88; 32], honest_fix.wire_stmt.transcript_id),
            Err(DreggFiRouterError::TamperDetected(_))
        ),
        "replayed TLS transcript_id MUST be rejected"
    );

    // Negative Refuter 5: CLASSICAL TLS 1.3 DOWNGRADE (`secp256r1 = 0x0017`) -> REJECTED!
    let downgrade_res = prove_fiat_bank_tls_session(
        &committee,
        &signers,
        scheme,
        6,
        GROUP_SECP256R1,
        draw_os_bytes::<32>().unwrap(),
        order_ctx,
        tmpl,
        "COMPLETED",
        &expected_iban,
        150_000,
        profile,
    );
    assert!(
        downgrade_res.is_err(),
        "classical secp256r1 TLS 1.3 downgrade MUST be refused by PQ notary seats"
    );
}

#[test]
fn dregg_onion_180b_surb_blind_relayer_ingress_joinsplit_swap_and_tamper_refuters() {
    let mut ingress = OnionBlindRelayerIngress::new(777);
    let circuit = ingress.setup_client_circuit(7, 1, 256).unwrap();

    // 1. Blind JoinSplit submission through 3-hop onion + 180 B SURB reply!
    let js_req = br#"{"route":"joinsplit","settlement_mode":"layerless_spine","nf0":"aa"}"#;
    let js_env = seal_onion_blind_submission(
        &circuit,
        ingress.worker_public_key(),
        1,
        OnionBlindRouteKind::JoinSplit,
        ONION_DEFAULT_REPLY_PAYLOAD_LEN,
        js_req,
    )
    .unwrap();
    assert_eq!(js_env.surb_wire_len, AFFINE_SURB_LEN_1MAC);
    assert_eq!(js_env.surb_wire_len, 180);

    // Clone packet BEFORE submitting to test same-tick replay rejection!
    let replay_pkt = js_env.packet.clone();

    let bwd = ingress
        .process_blind_3hop(js_env.packet, |route, body| {
            assert_eq!(route, OnionBlindRouteKind::JoinSplit);
            assert_eq!(body, js_req);
            Ok(br#"{"tx_signature":"5fakeSigOk","poi_verified":true}"#.to_vec())
        })
        .unwrap();
    let reply = open_onion_blind_reply(&circuit, &js_env.surb_state, &bwd).unwrap();
    assert_eq!(
        reply,
        br#"{"tx_signature":"5fakeSigOk","poi_verified":true}"#
    );

    // 2. Same-tick forward packet replay MUST be rejected (DuplicateSlotInTick)!
    let replay_err = ingress.process_blind_3hop(replay_pkt, |_r, _b| Ok(Vec::new()));
    assert!(
        replay_err.is_err(),
        "replayed onion forward packet in the same tick MUST be rejected"
    );

    // 3. Mid-path forward packet active-tagging tamper MUST be rejected at hop 0!
    let swap_req = br#"{"route":"swap","sell_asset":"usdc","buy_asset":"wsol"}"#;
    let mut tampered_env = seal_onion_blind_submission(
        &circuit,
        ingress.worker_public_key(),
        2,
        OnionBlindRouteKind::CoReceiptSwap,
        ONION_DEFAULT_REPLY_PAYLOAD_LEN,
        swap_req,
    )
    .unwrap();
    tampered_env.packet.payload[17] ^= 0x80;
    assert!(
        ingress
            .process_blind_3hop(tampered_env.packet, |_r, _b| Ok(Vec::new()))
            .is_err(),
        "tampered 3-hop onion forward packet MUST be rejected by Poly1305 active-tagging check"
    );

    // 4. Honest CoReceipt swap on tick 3 succeeds; tampering backward 180 B SURB reply MUST fail!
    let honest_swap = seal_onion_blind_submission(
        &circuit,
        ingress.worker_public_key(),
        3,
        OnionBlindRouteKind::CoReceiptSwap,
        ONION_DEFAULT_REPLY_PAYLOAD_LEN,
        swap_req,
    )
    .unwrap();
    let mut bwd_swap = ingress
        .process_blind_3hop(honest_swap.packet, |route, body| {
            assert_eq!(route, OnionBlindRouteKind::CoReceiptSwap);
            assert_eq!(body, swap_req);
            Ok(br#"{"tx_signature":"5swapOk","buy_delivered":"80000000"}"#.to_vec())
        })
        .unwrap();
    let ok_swap_reply =
        open_onion_blind_reply(&circuit, &honest_swap.surb_state, &bwd_swap).unwrap();
    assert_eq!(
        ok_swap_reply,
        br#"{"tx_signature":"5swapOk","buy_delivered":"80000000"}"#
    );

    // Flipping 1 bit in the returned 180 B SURB ciphertext MUST fail SIV-AEAD authentication!
    bwd_swap.payload[0] ^= 0x01;
    assert!(
        open_onion_blind_reply(&circuit, &honest_swap.surb_state, &bwd_swap).is_err(),
        "tampered 180 B SURB reply payload MUST fail SIV-AEAD verification"
    );

    // 5. Tick-alternation replay attack `A(t1) -> B(t2) -> A(t1)` MUST be rejected (`#6`)
    //    AND handler MUST NOT be invoked on the replayed packet!
    let pkt_a = seal_onion_blind_submission(
        &circuit,
        ingress.worker_public_key(),
        10,
        OnionBlindRouteKind::JoinSplit,
        ONION_DEFAULT_REPLY_PAYLOAD_LEN,
        b"packet-A-tick-10",
    )
    .unwrap();
    let pkt_a_replay = pkt_a.packet.clone();
    let pkt_b = seal_onion_blind_submission(
        &circuit,
        ingress.worker_public_key(),
        11,
        OnionBlindRouteKind::JoinSplit,
        ONION_DEFAULT_REPLY_PAYLOAD_LEN,
        b"packet-B-tick-11",
    )
    .unwrap();
    ingress
        .process_blind_3hop(pkt_a.packet, |_r, _b| Ok(b"ok-A".to_vec()))
        .unwrap();
    ingress
        .process_blind_3hop(pkt_b.packet, |_r, _b| Ok(b"ok-B".to_vec()))
        .unwrap();
    let mut replay_handler_called = false;
    let alt_replay_err = ingress.process_blind_3hop(pkt_a_replay, |_r, _b| {
        replay_handler_called = true;
        Ok(b"should-not-run".to_vec())
    });
    assert!(
        alt_replay_err.is_err() && !replay_handler_called,
        "A(t1) -> B(t2) -> A(t1) tick-alternation replay MUST be rejected without invoking handler"
    );

    // 6. Direct `worker_sealed` duplicate replay (`#6`) MUST be rejected, including after tick alternation!
    let (surb_ws, _) =
        circuit.build_affine_surb_envelope(AffineSurbMode::SingleMac, 20, ONION_DEFAULT_REPLY_PAYLOAD_LEN);
    let surb_ws_bytes = surb_ws.to_bytes();
    let mut ws_inner = Vec::new();
    ws_inner.extend_from_slice(dreggference_sdk::dreggfi_router::ONION_BLIND_MAGIC);
    ws_inner.push(OnionBlindRouteKind::CoReceiptSwap as u8);
    ws_inner.push(AffineSurbMode::SingleMac as u8);
    ws_inner.extend_from_slice(&(ONION_DEFAULT_REPLY_PAYLOAD_LEN as u32).to_le_bytes());
    ws_inner.extend_from_slice(&surb_ws_bytes);
    ws_inner.extend_from_slice(&(4u32).to_le_bytes());
    ws_inner.extend_from_slice(b"ws20");
    let ws_ct = dregg_onion::hornet::seal_worker_payload_anonymous(
        ingress.worker_public_key(),
        20,
        circuit.cohort_id,
        &ws_inner,
    )
    .unwrap();
    assert!(ingress.unwrap_worker_sealed(20, circuit.cohort_id, &ws_ct).is_ok());
    assert!(
        ingress.unwrap_worker_sealed(20, circuit.cohort_id, &ws_ct).is_err(),
        "duplicate worker_sealed packet MUST be rejected by sliding replay ring"
    );

    // 7. Oversized `reply_payload_len = u32::MAX` (`#7`) MUST be rejected during decode BEFORE allocation!
    let mut huge_inner = ws_inner.clone();
    huge_inner[10..14].copy_from_slice(&u32::MAX.to_le_bytes());
    let huge_ct = dregg_onion::hornet::seal_worker_payload_anonymous(
        ingress.worker_public_key(),
        21,
        circuit.cohort_id,
        &huge_inner,
    )
    .unwrap();
    assert!(
        ingress.unwrap_worker_sealed(21, circuit.cohort_id, &huge_ct).is_err(),
        "reply_payload_len = u32::MAX MUST be rejected before allocation or handler execution"
    );
}
