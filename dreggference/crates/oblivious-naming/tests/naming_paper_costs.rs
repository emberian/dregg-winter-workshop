// SPDX-License-Identifier: AGPL-3.0-or-later
//! Sizes and times of the naming protocol's objects, printed for its paper. Ignored: ask by name, with `--nocapture`.
#![cfg(feature = "silent-preonboard")]

use std::time::Instant;

use dsig_field::rng::XofRng;
use dsig_realcrypto::{mldsa65, mlkem1024::MlKem1024DecapsKey, sha256::sha256};
use ml_dsa::{ExpandedSigningKey, MlDsa65, Seed, B32};
use oblivious_naming::living::{LivingPrincipalRecord, NameLocator, RoutedCapSlot};
use oblivious_naming::remote::active::{RecordServer, Records};
use oblivious_naming::silent_preonboard::*;
use oblivious_naming::vpir::{EpochContext, ShortReader, VpirSnapshot, seal_living_record, COMPACT_RECORD_ROW_BYTES};
use pqtr_core::Slot;
use pqtr_sched::{Kind, Master, Tag};
use zeroize::Zeroizing;

const GATE: [u8; 32] = [9; 32];

fn say(name: &str, value: impl std::fmt::Display, unit: &str) {
    println!("COST {name} = {value} {unit}");
}

fn timed<T>(name: &str, f: impl FnOnce() -> T) -> T {
    let t = Instant::now();
    let out = f();
    say(name, format_args!("{:.3}", t.elapsed().as_secs_f64() * 1e3), "ms");
    out
}

fn build() {
    assert!(!cfg!(debug_assertions), "run with --profile measure or --release");
    let threads = std::thread::available_parallelism().map_or(0, |n| n.get());
    let rayon = std::env::var("RAYON_NUM_THREADS").unwrap_or_else(|_| "unset".into());
    println!("COST threads: available {threads}, RAYON_NUM_THREADS {rayon}, debug assertions {}", cfg!(debug_assertions));
}

fn key(seed: u8) -> ExpandedSigningKey<MlDsa65> {
    ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from([seed; 32]))
}

fn sign(sk: &ExpandedSigningKey<MlDsa65>, ctx: &[u8], digest: &[u8]) -> Vec<u8> {
    let m = mldsa65::format_message(digest, ctx).unwrap();
    sk.sign_internal(&[&m], &B32::from([0x56; 32])).encode().to_vec()
}

/// Send to a name, claim it, and have two of three seats release: every object that crosses a wire.
#[test]
#[ignore = "prints the paper's costs"]
fn claim_send_and_release() {
    build();
    let tmp = tempfile::tempdir().unwrap();
    let tag = Tag::new(Kind::OwnChain, Slot { chain_id: 42, epoch: 7, round: 0, outcome: 0 });
    let (ledger, notary) = (key(0x61), key(0x62));
    let pk = |sk: &ExpandedSigningKey<MlDsa65>| sk.verifying_key().encode().to_vec();
    let mut seats: Vec<_> = (0..3u8)
        .map(|i| {
            let master = Master::from_secret(Zeroizing::new([0x10 + i; 32]));
            let dir = tmp.path();
            SilentPreOnboardSeat::provision(i.into(), master, &[tag], [0x40 + i; 32], dir, [0x80 + i; 32], pk(&ledger))
                .unwrap()
        })
        .collect();
    let policy = SilentPreOnboardPolicy::new(WebOrigin::Domain("example.org".into()), "alice", [0x55; 32]).unwrap();
    let published: Vec<_> = seats.iter().map(|s| (s.commitment(), s.publish_slot_key(tag).unwrap())).collect();
    let escrow = SilentPreOnboardEscrow::new(tag, 2, policy.claim_policy_commit(), published).unwrap();
    let seed = [0xA7; 32];
    let (anchor, ciphertext) = timed("send.seal_time", || escrow.seal_note_seed(&seed, 50_000_000).unwrap());
    say("send.ciphertext_3_seats", ciphertext.len(), "bytes");
    say("send.anchor", anchor.to_l1_anchor_64().len(), "bytes");
    // What a ledger that keeps the anchor's fields themselves holds.
    let fields = tag.encode().len() + anchor.claim_policy_commit.len() + 32 + 32 + 8;
    say("send.anchor_fields_unpacked", fields, "bytes");

    let reply = MlKem1024DecapsKey::keygen_from_seed(&[2; 32], &[3; 32]);
    let ek = *reply.encapsulation_key();
    let prove = || ModeEClaimRequest::build(GATE, 0, &anchor, &policy, ek, [0x45; 32]).unwrap();
    timed("claim.prove_first_with_circuit_load", prove);
    let mut req = timed("claim.prove", prove);
    timed("claim.verify", || req.verify_policy_proof().unwrap());
    timed("claim.verify_again", || req.verify_policy_proof().unwrap());
    req.zk_witness.notary_signature = sign(&notary, PREONBOARD_FACT_TAG, &req.zk_witness.notary_fact_digest);
    let w = &req.zk_witness;
    say("claim.proof", w.proof_bytes.len(), "bytes");
    say("claim.notary_signature", w.notary_signature.len(), "bytes");
    // The crate has no encoder of the request: the sum of its fields, each at its fixed width, without framing.
    let request = req.gate_key.len()
        + 8
        + tag.encode().len()
        + req.claim_policy_commit.len()
        + req.ct_da_digest.len()
        + req.note_cm.len()
        + req.ek_r.len()
        + req.new_principal_pin.len()
        + req.claim_nullifier.len()
        + w.notary_fact_digest.len()
        + w.notary_signature.len()
        + w.proof_bytes.len();
    say("claim.request_sum_of_fields", request, "bytes");

    let verifier = NotaryFactVerifier::new(pk(&notary)).unwrap();
    let mut board = PreOnboardIncarnationBoard::default();
    board.lock_escrow(GATE, 0, anchor, Some(RefundTerms { sender: [0x8f; 32], expires_at: 100 })).unwrap();
    board.approve_claim(req.clone(), &verifier).unwrap();
    let approval = sign(&ledger, APPROVAL_CTX, &board.approval_digest(&req.claim_nullifier).unwrap());
    let certificate = board.approved_certificate(&req.claim_nullifier, &approval).unwrap();
    let mut rng = XofRng::from_seed([0x77; 32]);
    let shares: Vec<_> = [0, 2].map(|i: usize| seats[i].seal_mode_e_release(&certificate, &verifier, &mut rng).unwrap()).into();
    let s = &shares[0];
    say("release.sealed_body", s.body.len(), "bytes");
    // Everything in the packet, and the part of it that the claimant does not have from its own request.
    let fresh = 4 + s.commitment_56.len() + 32 + s.kem_ct.len() + s.siv.len() + s.body.len() + s.signature.len();
    let known = tag.encode().len() + s.claim_policy_commit.len() + s.claim_nullifier.len() + s.ek_r.len();
    say("release.packet_without_request_fields", fresh, "bytes");
    say("release.packet_sum_of_fields", fresh + known, "bytes");
    let directory: Vec<_> = seats.iter().map(|s| (s.commitment(), s.auth_pk_bytes())).collect();
    let out = GraduatedClaimOutput::claim_and_graduate(
        &escrow, &anchor, &ciphertext, &req, &reply, &policy, &directory, &shares,
    )
    .unwrap();
    assert_eq!(*out.drgpool5_note_seed, seed);
}

/// One private lookup in a directory of `names` records of one payment slot each, over the wire's own bytes.
fn lookup(names: usize) {
    build();
    let scope = [52; 32];
    let locator = |i: usize| {
        let mut salt256 = [1; 32];
        salt256[..8].copy_from_slice(&(i as u64).to_le_bytes());
        NameLocator::ScopedSecret { salt256, path: "desk".into() }.derive_zero_committee_keys().unwrap()
    };
    let record = LivingPrincipalRecord {
        record_seq: 1,
        principal_pin: [3; 32],
        edge_label: None,
        slots: vec![RoutedCapSlot::ShieldedPay {
            address: Box::new(oblivious_naming::PaymentAddress([1; 1_584])),
            fmd_detect_tag: [5; 32],
            pool_home: [8; 32],
        }],
    };
    let records: Vec<Vec<u8>> = (0..names)
        .map(|i| {
            let (name, k) = locator(i);
            let mut nonce = [0; 24];
            nonce[..8].copy_from_slice(&(i as u64).to_le_bytes());
            seal_living_record(&k, &scope, &name, 0, i as u64, 7, &record, nonce).unwrap()
        })
        .collect();
    say("lookup.names", names, "records");
    say("lookup.record_header", COMPACT_RECORD_ROW_BYTES, "bytes");
    say("lookup.record_sidecar", records[0].len() - COMPACT_RECORD_ROW_BYTES, "bytes");
    let context = EpochContext { queue_head: [0; 50], toprf_key_commit: [0; 50], batch_seq: 0 };
    let snapshot = VpirSnapshot::living(scope, 1, context, records.clone()).unwrap();
    let root = snapshot.root;
    // Both pins come from the account. Indexing and proving are publisher work.
    let state = snapshot.dir_state_commit().unwrap();
    let served = snapshot.into_openings().unwrap();
    say("short.account", served.preimage().len(), "bytes");
    say("short.root", root.to_bytes().len(), "bytes");
    for (i, outcome) in [(names / 2, "hit"), (names + 1, "miss")] {
        let (name, _) = locator(i);
        let answer = served.answer(&name).unwrap();
        say(&format!("short.{outcome}_opening"), answer.len(), "bytes");
        let row = timed(&format!("short.{outcome}_authenticate"), || {
            ShortReader::new(served.preimage(), &state, &root).unwrap().verify(&name, &answer).unwrap()
        });
        assert_eq!(row, records.get(i).map(Vec::as_slice));
    }
    drop(served);
    let server = timed("lookup.mirror_build", || RecordServer::new(scope, 1, None, &records).unwrap());
    say("lookup.descriptor", server.descriptor.len(), "bytes");
    let pin = sha256(&server.descriptor);
    // One name that is there and one that is not: the frames have the same lengths.
    let read = timed("lookup.reader_reads_descriptor", || Records::read(&server.descriptor, &pin, &scope).unwrap());
    let (upload, mut reader) = timed("lookup.reader_setup", || read.session(&[12; 32]).unwrap());
    say("lookup.registration", upload.len(), "bytes");
    let mut registered = timed("lookup.mirror_stage", || server.register(&upload).unwrap());
    let mut sizes = None;
    for i in [names / 2, names + 1] {
        let (name, _) = locator(i);
        let (request, asked) = timed("lookup.reader_query", || reader.ask(&name).unwrap());
        let reply = timed("lookup.mirror_answer", || registered.answer(&request).unwrap());
        let (found, next) = timed("lookup.reader_finish", || asked.finish_next(&reply).unwrap());
        reader = next;
        assert_eq!(found.as_ref(), records.get(i));
        let now = (request.len(), reply.len());
        assert_eq!(*sizes.get_or_insert(now), now);
    }
    let (request, reply) = sizes.unwrap();
    say("lookup.request", request, "bytes");
    assert_eq!(upload.len(), oblivious_naming::remote::KEY_BYTES);
    assert_eq!(request, if names == 1_000 { 26_021 } else { 2_417_666 });
    say("lookup.reply", reply, "bytes");
}

/// One evaluation of the directory function by two of three seats, three times: every object that crosses a wire.
#[test]
#[ignore = "prints the paper's costs"]
fn directory_function_lookup() {
    use oblivious_naming::toprf::*;
    build();
    let setup = timed("toprf.deal_2_of_3", || ToprfCommitteeSetup::deal_deterministic(7, 2, 3, &[0x31; 32]).unwrap());
    let p = &setup.public;
    say("toprf.params", p.to_bytes().len(), "bytes");
    let issuer = RateIssuer::new([0x32; 32]);
    let mut meter = RateTokenAdmission::new(7, issuer.issuer_pin());
    let quorum = [0u16, 1];
    for n in 0..3u8 {
        let ticket = issuer.issue(7, &quorum, [0x40 + n; 32]).unwrap();
        let (req, state) = timed("toprf.blind_and_prove", || {
            ToprfClient::blind_deterministic(p, b"GLOBAL", b"alice", ticket, &[0x50 + n; 32]).unwrap()
        });
        say("toprf.request_proof", req.request.proof.len(), "bytes");
        say("toprf.ticket", req.rate_token.to_bytes().len(), "bytes");
        let wire = req.to_bytes();
        say("toprf.request", wire.len(), "bytes");
        let req = ToprfBlindRequest::from_bytes(&wire).unwrap();
        let shares: Vec<_> = setup.seats[..2]
            .iter()
            .map(|seat| timed("toprf.seat_evaluate", || seat.evaluate_blind(p, &req, &quorum, &mut meter).unwrap()))
            .collect();
        say("toprf.share", shares[0].to_bytes().len(), "bytes");
        let keys = timed("toprf.unblind", || ToprfClient::unblind(p, &state, &quorum, &shares).unwrap());
        say("toprf.name_key", keys.name_key.len(), "bytes");
    }
}

#[test]
#[ignore = "prints the paper's costs"]
fn lookup_among_1000() {
    lookup(1_000);
}

#[test]
#[ignore = "prints the paper's costs; 100,000 records at the production parameters"]
fn lookup_among_100000() {
    lookup(100_000);
}
