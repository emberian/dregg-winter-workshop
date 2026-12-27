// SPDX-License-Identifier: AGPL-3.0-or-later
//! Submit through a draft, compare independent member replay, then read the
//! restored state through the same binary responders used by the HTTP desk.
use super::*;

#[path = "shared_vault.rs"]
mod shared_vault;
use crate::names::v2::{Approval, Lock, Op, Schedule, Setup, registration_message};
use crate::names_desk::v2::{Local, Share};
use ed25519_dalek::SigningKey;
use oblivious_naming::living::{LivingPrincipalRecord, RoutedCapSlot};
use oblivious_naming::remote::{active::Records, compact};
use oblivious_naming::silent_preonboard::*;
use oblivious_naming::toprf::*;
use oblivious_naming::vpir::*;
use panzk_zkvm::solana_squared::oblivious_directory_account as od;
use pqtr_sched::{Commitment, Master};

fn sig(sk: &SigningKey, msg: &[u8]) -> String { hex::encode(sk.sign(msg).to_bytes()) }
fn pk(sk: &SigningKey) -> Hash { sk.verifying_key().to_bytes() }
type Owner = ml_dsa::ExpandedSigningKey<ml_dsa::MlDsa44>;
fn principal(n: u8) -> Owner { Owner::from_seed(&ml_dsa::Seed::from([n; 32])) }
fn owner_pin(sk: &Owner) -> Hash { oblivious_naming::principal_pin(sk.verifying_key().encode().as_slice()) }
fn owner_sig(sk: &Owner, msg: &[u8], ctx: &[u8]) -> String {
    let mut bytes = sk.verifying_key().encode().as_slice().to_vec();
    bytes.extend_from_slice(sk.sign_deterministic(msg, ctx).unwrap().encode().as_slice());
    hex::encode(bytes)
}

fn item(op: Op) -> MempoolAction {
    let tx_hex = hex::encode(op.encode());
    match op {
        Op::Configure { .. } | Op::Register { .. } => MempoolAction::Name { tx_hex },
        _ => MempoolAction::NameV2 { tx_hex },
    }
}
fn one(t: &mut Two, op: Op) {
    t.batch(&[], vec![item(op)], &[]).results[0].as_ref().unwrap();
}

fn signing_key(seed: u8) -> ml_dsa::ExpandedSigningKey<ml_dsa::MlDsa65> {
    ml_dsa::ExpandedSigningKey::from_seed(&ml_dsa::Seed::from([seed; 32]))
}

fn attest(seed: u8, ctx: &[u8], value: &[u8]) -> Vec<u8> {
    let framed = dsig_realcrypto::mldsa65::format_message(value, ctx).unwrap();
    signing_key(seed).sign_internal(&[&framed], &ml_dsa::B32::from([7; 32])).encode().to_vec()
}

fn cluster(dir: &Path, committee: Option<&ToprfPublicParams>, schedules: Vec<Schedule>) -> (Two, Hash, SigningKey) {
    let options = KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.join("net")) };
    let m = generate_cluster_configs(&options).unwrap().manifest;
    let env = |i: u8| Env::new(&m, None, &dir.join(i.to_string())).unwrap();
    let mut t = Two::new(env(1), env(2), DeskState::genesis(&env(3), &m).unwrap());
    let deposits: Vec<_> = m.genesis_pool.as_ref().unwrap().deposits().unwrap().iter().map(|(k, n)| (k[..32].try_into().unwrap(), *n)).collect();
    let scope = t.state.names.dir.directory_scope();
    let auth = load_ed25519_signing_key(dir.join("net/keys/authority.key")).unwrap();
    let notary = SigningKey::from_bytes(&[83; 32]);
    let setup = Setup {
        web_notaries: Some(names::v2::WebNotaries { threshold: 2, keys: [83, 86, 87].map(|i| pk(&SigningKey::from_bytes(&[i; 32]))).to_vec() }),
        authority: pk(&auth), notary: pk(&notary), fact_notary: hex::encode(signing_key(84).verifying_key().encode()), threshold: schedules.len(), schedules,
        toprf_key_commit: hex::encode(committee.map_or([0; 50], |p| *p.key_commit())),
        params: committee.map_or_else(String::new, |p| hex::encode(p.to_bytes())),
    };
    let signature = sig(&auth, &setup.message(&scope));
    t.batch(&deposits, vec![item(Op::Configure { setup, signature })], &[]).results[0].as_ref().unwrap();
    (t, scope, notary)
}

fn pack(scope: &Hash, mode: u8, key: Digest, encryption: &Hash, record: &LivingPrincipalRecord) -> Vec<u8> {
    seal_living_record(encryption, scope, &key, mode, 0, 0, record, [8; 24]).unwrap()
}

fn register(scope: &Hash, owner: &Owner, notary: &SigningKey, key: Digest, slots: Vec<RoutedCapSlot>) -> Op {
    let record = LivingPrincipalRecord { record_seq: 1, principal_pin: owner_pin(owner), edge_label: None, slots };
    let raw = pack(scope, 0, key, &[6; 32], &record);
    Op::Register { record: hex::encode(&raw), signature: owner_sig(owner, &registration_message(scope, &raw, None), names::v2::OWNER_CONTEXT),
        attestation: Some(sig(notary, &names::v2::locator_message(scope, &[0; 50], &raw).unwrap())) }
}

fn signed_update(scope: &Hash, signer: &Owner, raw: &[u8]) -> Op {
    let msg = names::v2::update(scope, raw).unwrap().digest(&names::v2::home(scope));
    Op::Register { record: hex::encode(raw), signature: owner_sig(signer, &msg, od::UPDATE_CONTEXT), attestation: None }
}

fn web_votes(msg: &Digest) -> String {
    [("00", 83), ("02", 87)].map(|(seat, seed)| format!("{seat}{}", sig(&SigningKey::from_bytes(&[seed; 32]), msg))).concat()
}

#[test]
fn web_locator_requires_distinct_notaries_on_the_same_statement() {
    let dir = tempfile::tempdir().unwrap();
    let c = ToprfCommitteeSetup::deal_deterministic(17, 1, 1, &[31; 32]).unwrap();
    let (mut t, scope, notary) = cluster(dir.path(), Some(&c.public), vec![]);
    let owner = principal(7);
    let record = LivingPrincipalRecord { record_seq: 1, principal_pin: owner_pin(&owner), edge_label: None, slots: vec![] };
    let key = [17; 50];
    let raw = pack(&scope, 3, key, &[6; 32], &record);
    let msg = names::v2::locator_message(&scope, c.public.key_commit(), &raw).unwrap();
    let votes = web_votes(&msg);
    let op = |proof| Op::Register { record: hex::encode(&raw),
        signature: owner_sig(&owner, &registration_message(&scope, &raw, None), names::v2::OWNER_CONTEXT),
        attestation: Some(proof) };
    let mut web = t.state.names.v2.setup.as_ref().unwrap().web_notaries.clone().unwrap();
    for bad in [sig(&notary, &msg), votes[..130].to_owned(), votes[..130].repeat(2),
                format!("{}03{}", &votes[..130], &votes[132..]), web_votes(&[0; 50])] {
        assert!(t.batch(&[], vec![item(op(bad))], &[]).results[0].is_err());
        assert!(t.state.names.v2.machine.entry(&key).is_none());
    }
    web.threshold = 1;
    assert!(web.verify(&msg, &votes).is_err());
    web.threshold = 2;
    web.keys[1] = web.keys[0];
    assert!(web.verify(&msg, &votes).is_err());
    one(&mut t, op(votes));
    let restored = DeskState::from_bytes(&t.member, &t.state.to_bytes()).unwrap();
    assert_eq!(restored.names.v2.machine.entry(&key).unwrap().mode, od::Mode::WebAttested);
    let replacement = LivingPrincipalRecord { record_seq: 2, principal_pin: owner_pin(&principal(8)), ..record };
    let raw = pack(&scope, 3, key, &[6; 32], &replacement);
    let mut rotate = signed_update(&scope, &owner, &raw);
    assert!(t.batch(&[], vec![item(rotate.clone())], &[]).results[0].is_err());
    let Op::Register { attestation, .. } = &mut rotate else { unreachable!() };
    *attestation = Some(web_votes(&names::v2::locator_message(&scope, c.public.key_commit(), &raw).unwrap()));
    one(&mut t, rotate);
    assert_eq!(t.state.names.v2.machine.entry(&key).unwrap().owner_pin, replacement.principal_pin);
}

#[test]
fn only_the_current_owner_can_rotate_or_update_a_name() {
    let dir = tempfile::tempdir().unwrap();
    let (mut t, scope, notary) = cluster(dir.path(), None, vec![]);
    let (first, second) = (principal(7), principal(8));
    let key = [17; 50];
    one(&mut t, register(&scope, &first, &notary, key, vec![]));

    let pin = owner_pin(&second);
    let replacement = |record_seq, nonce| {
        let record = LivingPrincipalRecord { record_seq, principal_pin: pin, edge_label: None, slots: vec![] };
        seal_living_record(&[6; 32], &scope, &key, 0, 0, 0, &record, [nonce; 24]).unwrap()
    };
    let rotate = replacement(2, 9);
    let refused = t.batch(&[], vec![item(signed_update(&scope, &second, &rotate))], &[]);
    assert_eq!(refused.results[0], Err(names::v2::err(od::No::NotTheOwners)));
    one(&mut t, signed_update(&scope, &first, &rotate));
    let entry = t.state.names.v2.machine.entry(&key).unwrap();
    assert_eq!((entry.seq, entry.owner_pin), (2, pin));

    // The same sequence-three record succeeds only under the new key.
    let next = replacement(3, 10);
    let refused = t.batch(&[], vec![item(signed_update(&scope, &first, &next))], &[]);
    assert_eq!(refused.results[0], Err(names::v2::err(od::No::NotTheOwners)));
    assert_eq!(t.state.names.v2.records, [rotate]);
    one(&mut t, signed_update(&scope, &second, &next));
    let entry = t.state.names.v2.machine.entry(&key).unwrap();
    assert_eq!((entry.seq, entry.owner_pin), (3, pin));
    assert_eq!(t.state.names.v2.records, [next]);
}

#[test]
fn forced_registration_and_both_active_readers_use_the_sealed_root() {
    let dir = tempfile::tempdir().unwrap();
    let (mut t, scope, notary) = cluster(dir.path(), None, vec![]);
    let owner = principal(7);
    let key = [17; 50];
    let slots = vec![RoutedCapSlot::ShieldedPay { mlkem1024_ek_digest: [4; 32], fmd_detect_tag: [5; 32], pool_home: [6; 32] }];
    let op = register(&scope, &owner, &notary, key, slots.clone());
    crate::inclusion::listed(&item(op.clone())).unwrap();
    let (id, parts) = oblivious_naming::forced::upload(&op.encode()).unwrap();
    let mut entries: Vec<Entry> = parts.into_iter().map(|brings| {
        let what = dsig_solana_wire::claim_run::dg(&HostKeccak256.keccak256_slices(&[b"SSQPLD01", &brings]));
        Entry { of: Deposit { asset: NATIVE, amount: 0, to: solana_key(&[8; 32]), kind: KIND_SEAL, back: [8; 32], what }, brings }
    }).collect();
    let repeated = entries.clone();
    let began = t.state.ledger.slot;
    let last = entries.pop().unwrap();
    t.take(entries, vec![], &[]);
    t.state = DeskState::from_bytes(&t.member, &t.state.to_bytes()).unwrap();
    let result = t.take(vec![last], vec![item(op.clone())], &[]);
    assert!(result.results[0].is_err());
    let published = names_of(&result.data).unwrap();
    assert_eq!(published.ordered, [(id, names::Outcome::Done)]);
    assert_eq!(published.v2_ops, [op.encode()]);
    assert!(t.state.ledger.slot - began <= 16);
    let state = &t.state.names.v2;
    assert_eq!(state.machine.queue().count(), 0);
    assert_eq!(state.machine.entry(&key).unwrap().owner_pin, owner_pin(&owner));
    let meta = t.state.names.v2_metadata(true).unwrap();
    assert_eq!((meta["gapBytes"].as_u64(), meta["headerBytes"].as_u64()), (Some(108), Some(340)));
    let local = Local::new(dir.path(), None);
    let pins = names::v2::Pins::read(&meta, &scope, &t.state.names.mail().0).unwrap();
    let mut wrong = meta.clone();
    wrong["snapshot"] = json!(hex::encode([90; 32]));
    assert!(names::v2::Pins::read(&wrong, &scope, &t.state.names.mail().0).is_err());
    let pin = pins.descriptor;
    let descriptor = local.serve(&meta, "tables", &[]).unwrap();
    let records = compact::read(&descriptor, &pin, &pins.root, &state.machine.commitment()).unwrap();
    assert!(compact::read(&descriptor, &pin, &pins.root, &[0; 50]).is_none());
    let path = format!("query/{}", hex::encode(pin));
    let (q, pending) = records.ask(&key, &[31; 32]).unwrap();
    let reply = local.serve(&meta, &path, &q).unwrap();
    let raw = pending.finish(&reply).unwrap().unwrap();
    let (header, blob) = raw.split_at(COMPACT_RECORD_ROW_BYTES);
    let header = CompactRecordHeaderRow::from_bytes(header).unwrap();
    assert!(!blob.is_empty());
    assert_eq!(header.open_living(blob, &[6; 32], &scope).unwrap().slots, slots);

    // The same endpoint answers an absent name with the same message sizes.
    let records = compact::read(&descriptor, &pin, &pins.root, &pins.directory).unwrap();
    let (miss, pending) = records.ask(&[18; 50], &[32; 32]).unwrap();
    let absent = local.serve(&meta, &path, &miss).unwrap();
    assert_eq!((q.len(), reply.len()), (miss.len(), absent.len()));
    assert!(pending.finish(&absent).unwrap().is_none());
    let snapshot = local.serve(&meta, "snapshot", &[]).unwrap();
    let (q, pending) = Records::read(&snapshot, &pin, &scope).unwrap().ask(&key, &[33; 32]).unwrap();
    let answer = local.serve(&meta, &format!("ask/{}", hex::encode(pin)), &q).unwrap();
    assert_eq!(pending.finish(&answer).unwrap().unwrap(), state.records[0]);
    assert!(local.serve(&meta, &format!("ask/{}", hex::encode([0; 32])), &q).is_err());

    let record = LivingPrincipalRecord { record_seq: 2, principal_pin: owner_pin(&owner), edge_label: None, slots: vec![] };
    let raw = seal_living_record(&[6; 32], &scope, &key, 0, 0, 0, &record, [9; 24]).unwrap();
    assert!(t.batch(&[], vec![item(signed_update(&scope, &principal(99), &raw))], &[]).results[0].is_err());
    one(&mut t, signed_update(&scope, &owner, &raw));
    assert_eq!(t.state.names.v2.machine.entry(&key).unwrap().seq, 2);
    let result = t.take(repeated, vec![], &[]);
    assert_eq!(names_of(&result.data).unwrap().ordered, [(id, names::Outcome::Refused)]);
    let restored = DeskState::from_bytes(&t.member, &t.state.to_bytes()).unwrap();
    assert_eq!(restored.names.v2.machine.receipts().len(), 1);
    assert_eq!(restored.names.v2.machine.entry(&key).unwrap().seq, 2);
    assert_eq!(restored.names.v2.machine.queue().count(), 0);
}

/// The owner of a name that goes by L1's queue seals its record before the names of the batches in between are known. Sealed some slots ahead, it is registered though another name
/// was first. A batch's own registration is for the next slot and no other, one by L1 is not behind it nor further ahead than any may be, and whoever restores the state goes on
/// from the same.
#[test]
fn a_registration_by_l1_outlasts_the_names_that_register_first() {
    let dir = tempfile::tempdir().unwrap();
    let (mut t, scope, notary) = cluster(dir.path(), None, vec![]);
    let sealed = |owner: u8, key: Digest, slot: u64| {
        let owner = principal(owner);
        let record = LivingPrincipalRecord { record_seq: 1, principal_pin: owner_pin(&owner), edge_label: None, slots: vec![] };
        let raw = seal_living_record(&[6; 32], &scope, &key, 0, slot, 0, &record, [8; 24]).unwrap();
        Op::Register { record: hex::encode(&raw), signature: owner_sig(&owner, &registration_message(&scope, &raw, None), names::v2::OWNER_CONTEXT),
            attestation: Some(sig(&notary, &names::v2::locator_message(&scope, &[0; 50], &raw).unwrap())) }
    };
    let by_l1 = |op: &Op| {
        let (id, parts) = oblivious_naming::forced::upload(&op.encode()).unwrap();
        let entries: Vec<Entry> = parts.into_iter().map(|brings| {
            let what = dsig_solana_wire::claim_run::dg(&HostKeccak256.keccak256_slices(&[b"SSQPLD01", &brings]));
            Entry { of: Deposit { asset: NATIVE, amount: 0, to: solana_key(&[8; 32]), kind: KIND_SEAL, back: [8; 32], what }, brings }
        }).collect();
        (id, entries)
    };
    // Alice seals for five slots ahead and sends all but the last part. Bob's name is in a batch before the one that takes that part in.
    let (alice, bob) = ([17; 50], [18; 50]);
    let (id, mut entries) = by_l1(&sealed(7, alice, 5));
    let last = entries.pop().unwrap();
    t.take(entries, vec![], &[]);
    one(&mut t, sealed(8, bob, 0));
    let told = names_of(&t.take(vec![last], vec![], &[]).data).unwrap();
    assert_eq!(told.ordered, [(id, names::Outcome::Done)]);
    let state = &t.state.names.v2;
    assert_eq!((state.machine.entry(&alice).is_some(), state.machine.entry(&bob).is_some(), state.records.len()), (true, true, 2));
    let meta = t.state.names.v2_metadata(false).unwrap();
    assert_eq!(meta["nextSlot"], 6);
    // The readers' snapshot is of both, with the slots between them empty.
    names::v2::Pins::read(&meta, &scope, &t.state.names.mail().0).unwrap();

    assert!(t.batch(&[], vec![item(sealed(9, [19; 50], 9))], &[]).results[0].is_err());
    one(&mut t, sealed(9, [19; 50], 6));
    let far = 7 + names::v2::AHEAD;
    for (key, slot, what) in [([20; 50], 6, names::Outcome::Refused), ([21; 50], far + 1, names::Outcome::Refused), ([22; 50], far, names::Outcome::Done)] {
        let (id, entries) = by_l1(&sealed(key[0], key, slot));
        assert_eq!(names_of(&t.take(entries, vec![], &[]).data).unwrap().ordered, [(id, what)], "slot {slot}");
    }
    let restored = DeskState::from_bytes(&t.member, &t.state.to_bytes()).unwrap();
    assert_eq!(restored.names.v2.machine.commitment(), t.state.names.v2.machine.commitment());
    assert_eq!(restored.names.mail(), t.state.names.mail());
    assert_eq!(restored.names.v2_metadata(false).unwrap()["nextSlot"], far + 1);
}

#[test]
fn a_long_sidecar_takes_its_own_room_and_a_batch_closes_once() {
    let dir = tempfile::tempdir().unwrap();
    let (mut t, scope, notary) = cluster(dir.path(), None, vec![]);
    let (owner, other) = (principal(7), principal(8));
    let (first, second) = ([17; 50], [19; 50]);
    let pay = vec![RoutedCapSlot::ShieldedPay { mlkem1024_ek_digest: [4; 32], fmd_detect_tag: [5; 32], pool_home: [6; 32] }];
    one(&mut t, register(&scope, &owner, &notary, first, pay.clone()));

    // The first owner replaces its record with one of sixty-four routes. No notary signs an update.
    let wide: Vec<_> = (0..64).map(|chain_id| RoutedCapSlot::ExternalChainVoucher {
        chain_id, scheme_tag: 1, external_addr: [7; 32], vk_digest: [9; 32],
    }).collect();
    let record = LivingPrincipalRecord { record_seq: 2, principal_pin: owner_pin(&owner), edge_label: None, slots: wide.clone() };
    let long = seal_living_record(&[6; 32], &scope, &first, 0, 0, 0, &record, [9; 24]).unwrap();
    assert!(long.len() - COMPACT_RECORD_ROW_BYTES > 4_000);
    one(&mut t, signed_update(&scope, &owner, &long));

    // Another owner's registration is admitted after it, in the next slot.
    let record = LivingPrincipalRecord { record_seq: 1, principal_pin: owner_pin(&other), edge_label: None, slots: pay.clone() };
    let raw = seal_living_record(&[6; 32], &scope, &second, 0, 1, 0, &record, [8; 24]).unwrap();
    one(&mut t, Op::Register { record: hex::encode(&raw),
        signature: owner_sig(&other, &registration_message(&scope, &raw, None), names::v2::OWNER_CONTEXT),
        attestation: Some(sig(&notary, &names::v2::locator_message(&scope, &[0; 50], &raw).unwrap())) });
    let state = &t.state.names.v2;
    assert_eq!(state.records, [long.clone(), raw.clone()]);

    // A state closes once for a slot. Later acts of the batch and its seal read that state.
    let slot = t.state.ledger.slot + 1;
    let closed = state.closed(&scope, slot).unwrap();
    assert!(Arc::ptr_eq(&closed, &state.closed(&scope, slot).unwrap()));
    assert!(!Arc::ptr_eq(&closed, &state.closed(&scope, slot + 1).unwrap()));

    // The pins of the ledger are those of the tables a desk compiles, and
    // both records open through them with frames of one size.
    let meta = t.state.names.v2_metadata(true).unwrap();
    let pins = names::v2::Pins::read(&meta, &scope, &t.state.names.mail().0).unwrap();
    let local = Local::new(dir.path(), None);
    let descriptor = local.serve(&meta, "tables", &[]).unwrap();
    let path = format!("query/{}", hex::encode(pins.descriptor));
    let preimage = t.state.names.v2.machine.preimage();
    let light = ShortReader::new(&preimage, &pins.directory, &pins.root).unwrap();
    let records = compact::read(&descriptor, &pins.descriptor, &pins.root, &pins.directory).unwrap();
    let (key, mut client) = records.session(&[11; 32]).unwrap();
    let id = local.serve(&meta, &format!("{path}/register"), &key).unwrap();
    let stream = format!("{path}/{}", hex::encode(id));
    for (index, (key, expected)) in [(first, Some(&long)), (second, Some(&raw)), ([18; 50], None)].into_iter().enumerate() {
        let proof = local.serve(&meta, &format!("{path}/opening"), &key).unwrap();
        assert_eq!(light.verify(&key, &proof).unwrap(), expected.map(Vec::as_slice));
        let (body, pending) = client.ask(&key).unwrap();
        assert!(body.len() < oblivious_naming::remote::KEY_BYTES);
        let route = format!("{stream}/{index}");
        let reply = local.serve(&meta, &route, &body).unwrap();
        assert!(local.serve(&meta, &route, &body).is_err());
        let (row, next) = pending.finish_next(&reply).unwrap();
        assert_eq!(row.as_ref(), expected);
        client = next;
    }
    let mut sizes = None;
    for (key, expected) in [(first, Some(&long)), (second, Some(&raw)), ([18; 50], None)] {
        let records = compact::read(&descriptor, &pins.descriptor, &pins.root, &pins.directory).unwrap();
        let (q, pending) = records.ask(&key, &[31; 32]).unwrap();
        let reply = local.serve(&meta, &path, &q).unwrap();
        assert_eq!(*sizes.get_or_insert((q.len(), reply.len())), (q.len(), reply.len()));
        assert_eq!(pending.finish(&reply).unwrap().as_ref(), expected);
    }
    let (header, blob) = long.split_at(COMPACT_RECORD_ROW_BYTES);
    assert_eq!(CompactRecordHeaderRow::from_bytes(header).unwrap().open_living(blob, &[6; 32], &scope).unwrap().slots, wide);
}

#[test]
fn metered_toprf_survives_a_seat_restart() {
    let dir = tempfile::tempdir().unwrap();
    let committee = ToprfCommitteeSetup::deal_deterministic(17, 1, 1, &[31; 32]).unwrap();
    let params = &committee.public;
    let (t, scope, _) = cluster(dir.path(), Some(params), vec![]);
    let meta = t.state.names.v2_metadata(true).unwrap();
    let mint = RateIssuer::new([52u8; 32]);
    let issuer = mint.issuer_pin();
    let token = mint.issue(params.epoch(), &[0], [18; 32]).unwrap();
    let (req, client) = ToprfClient::blind_deterministic(params, &scope, b"alice", token, &[15; 32]).unwrap();
    let path = format!("toprf/{}", hex::encode(params.key_commit()));
    std::fs::write(dir.path().join("seat.bin"), committee.seats[0].export_private().as_slice()).unwrap();
    std::fs::write(dir.path().join("rate.json"), json!({"issuer":issuer,"quorum":[0]}).to_string()).unwrap();
    std::fs::write(dir.path().join("spent.bin"), []).unwrap();
    let local = Local::new(dir.path(), None);
    assert_eq!(local.serve(&meta, "toprf", &[]).unwrap(), params.to_bytes());
    assert!(local.serve(&meta, &format!("toprf/{}", hex::encode([0; 50])), &req.to_bytes()).is_err());
    let response = local.serve(&meta, &path, &req.to_bytes()).unwrap();
    ToprfClient::unblind(params, &client, &[0], &ToprfSeatShare::read_shares(&response).unwrap()).unwrap();
    drop(local);
    assert!(Local::new(dir.path(), None).serve(&meta, &path, &req.to_bytes()).is_err());
}

#[test]
fn approved_slot_releases_once_and_graduation_is_atomic() {
    settle_gift(false);
}

#[test]
fn expired_lock_returns_the_funded_note_to_the_sender_once() {
    settle_gift(true);
}

fn settle_gift(refund: bool) {
    use dsig_realcrypto::mlkem1024::MlKem1024DecapsKey;
    use pqtr_sched::{Tag, Slot, Kind};
    let dir = tempfile::tempdir().unwrap();
    let committee = ToprfCommitteeSetup::deal_deterministic(17, 1, 1, &[31; 32]).unwrap();
    let tag = Tag::new(Kind::OwnChain, Slot { chain_id: 42, epoch: 7, round: 0, outcome: 0 });
    let seat = SilentPreOnboardSeat::provision(0, Master::from_secret([23; 32].into()), &[tag], [64; 32], dir.path().join("seat"), [128; 32],
        signing_key(85).verifying_key().encode().to_vec()).unwrap();
    let pk_seat = seat.auth_pk_bytes().to_vec();
    let commit = seat.commitment();
    let schedules = vec![Schedule { commitment: hex::encode(seat.commitment_bytes_56()), auth_pk: hex::encode(&pk_seat) }];
    let (mut t, scope, notary) = cluster(dir.path(), Some(&committee.public), schedules);
    let policy = SilentPreOnboardPolicy::new(WebOrigin::BlueskyPds("bsky.network".into()), "bob-aurora", [85; 32]).unwrap();
    let published = seat.publish_slot_key(tag).unwrap();
    let published_bytes = hex::encode(published.encode().unwrap());
    let escrow = SilentPreOnboardEscrow::new(tag, 1, policy.claim_policy_commit(), vec![(commit, published)]).unwrap();
    let seed = [27; 32];
    let (anchor, ciphertext) = escrow.seal_note_seed(&seed, SOL).unwrap();
    let gift = names::v2::Gift::derive(&scope, &seed, SOL).unwrap();
    let gate = gift.gate;
    let note = gift.note.note().unwrap();
    let lock = Lock {
        gate: pk(&gate), incarnation: 0, tag: hex::encode(tag.encode()), policy: hex::encode(policy.claim_policy_commit()),
        ciphertext: hex::encode(&ciphertext), seed_commit: anchor.drgpool5_note_cm, published: vec![published_bytes],
        note: gift.note, memo: gift.memo, expires_at: Some(t.state.tip.slot + 5),
    };
    assert_eq!(lock.anchor().unwrap().ct_da_digest, anchor.ct_da_digest);
    let b = lock.invoice(&scope, t.member.pool.as_ref().unwrap().notes).unwrap();
    let mut perpetual = lock.clone();
    perpetual.expires_at = None;
    assert_ne!(perpetual.invoice(&scope, b.notes).unwrap().address(), b.address());
    assert!(!serde_json::to_string(&perpetual).unwrap().contains("expires_at"));
    let place = item(Op::Lock { signature: sig(&gate, &lock.message(&scope)), lock: lock.clone() });
    assert!(t.batch(&[], vec![place.clone()], &[]).results[0].is_err());
    t.batch(&[(address_of(&b.address()), SOL)], vec![place], &[]).results[0].as_ref().unwrap();
    let return_note = |discovery| item(Op::Refund { tag: lock.tag.clone(), discovery });
    if refund {
        let sender = Trader { sk: gift.spend, wallet: gift.wallet, nonce: 1, last: None, binding: [0; 32] };
        let original = return_note(gift.discovery.clone());
        assert_eq!(lock.refund_terms().unwrap().unwrap().sender, note.owner_root);
        assert!(t.batch(&[], vec![original.clone()], &[]).results[0].is_err());
        assert!(t.batch(&[], vec![original.clone()], &[]).results[0].is_err());
        assert_eq!(t.state.tip.slot + 1, lock.expires_at.unwrap());
        assert!(t.records.is_empty());
        assert!(t.state.names.v2.locks.contains_key(&tag));
        let other = names::v2::Gift::derive(&scope, &[99; 32], SOL).unwrap();
        let attempts = t.batch(&[], vec![return_note(other.discovery), original.clone()], &[]).results;
        assert!(attempts[0].is_err());
        attempts[1].as_ref().unwrap();
        assert!(!t.state.names.v2.locks.contains_key(&tag));
        assert_eq!(sender.notes(&t, NATIVE)[0].note, note);
        assert!(t.batch(&[], vec![original], &[]).results[0].is_err());
        assert_eq!(t.records.len(), 1);
        return;
    }
    let claimant = principal(25);
    let dk = MlKem1024DecapsKey::keygen_from_seed(&[18; 32], &[39; 32]);
    let req = ModeEClaimRequest::build(lock.gate, 0, &anchor, &policy, *dk.encapsulation_key(), owner_pin(&claimant)).unwrap();
    let key = [34; 50];
    let nf = req.claim_nullifier;
    let mut claim = Approval {
        gate: lock.gate, incarnation: 0, tag: lock.tag.clone(), policy: lock.policy.clone(),
        ek_r: hex::encode(req.ek_r), principal: owner_pin(&claimant), nf,
        ct_da_digest: anchor.ct_da_digest, note_cm: anchor.drgpool5_note_cm,
        fact_signature: hex::encode(attest(84, PREONBOARD_FACT_TAG, &req.zk_witness.notary_fact_digest)),
        fact: req.zk_witness.notary_fact_digest, proof: hex::encode(&req.zk_witness.proof_bytes),
        name_key: hex::encode(key), notary_sig: String::new(),
    };
    let msg = claim.message(&scope).unwrap();
    claim.notary_sig = sig(&notary, &msg);
    assert!(t.batch(&[], vec![item(Op::Approve { claim: claim.clone() })], &[]).results[0].is_err());
    assert!(!t.state.names.v2.approvals.contains_key(&nf));
    claim.notary_sig = web_votes(&msg);
    let local = Local::new(dir.path(), Some(seat));
    let path = format!("release/{}", hex::encode(nf));
    assert!(local.serve(&t.state.names.v2_metadata(true).unwrap(), &path, &[]).is_err());
    let approve = item(Op::Approve { claim });
    let results = t.batch(&[], vec![approve.clone(), approve], &[]).results;
    results[0].as_ref().unwrap();
    assert!(results[1].is_err());
    assert_eq!(t.state.tip.slot + 1, lock.expires_at.unwrap());
    assert!(t.batch(&[], vec![return_note(gift.discovery.clone())], &[]).results[0].is_err());
    assert!(t.state.names.v2.approvals.contains_key(&nf));
    let meta = t.state.names.v2_metadata(true).unwrap();
    let escrow_path = format!("escrow/{}", lock.tag);
    let approval_path = format!("approval/{}", hex::encode(nf));
    let served: Lock = serde_json::from_slice(&local.serve(&meta, &escrow_path, &[]).unwrap()).unwrap();
    assert_eq!(served.message(&scope), lock.message(&scope));
    let digest = local.serve(&meta, &approval_path, &[]).unwrap();
    assert_eq!(hex::encode(&digest), meta["approvalDigests"][hex::encode(nf)]);
    let ledger_sig = attest(85, APPROVAL_CTX, &digest);
    assert!(local.serve(&meta, &path, &[]).is_err());
    assert!(local.serve(&meta, &path, &attest(84, APPROVAL_CTX, &digest)).is_err());
    let mut missing = meta.clone();
    missing["locks"] = serde_json::json!([]);
    assert!(local.serve(&missing, &path, &ledger_sig).is_err());
    let sealed = local.serve(&meta, &path, &ledger_sig).unwrap();
    assert_eq!(local.serve(&meta, &path, &ledger_sig).unwrap(), sealed);
    let share = serde_json::from_slice::<Share>(&sealed).unwrap();
    let blame = format!("blame/{}", hex::encode(nf));
    let complaint = json!({"key": hex::encode([[18; 32], [39; 32]].concat()), "share": &share});
    let verdict = local.serve(&meta, &blame, &serde_json::to_vec(&complaint).unwrap()).unwrap();
    assert_eq!(serde_json::from_slice::<serde_json::Value>(&verdict).unwrap(), json!({"valid": true}));
    let share = share.open(&req).unwrap();
    let output = GraduatedClaimOutput::claim_and_graduate(&escrow, &anchor, &ciphertext, &req, &dk, &policy, &[(commit, &pk_seat)], &[share]).unwrap();
    let record = LivingPrincipalRecord { principal_pin: output.principal.principal_pin, record_seq: 1, edge_label: None, slots: vec![] };
    let raw = pack(&scope, 3, key, &[22; 32], &record);
    let msg = registration_message(&scope, &raw, Some(&nf));
    let recovered = names::v2::Gift::derive(&scope, &output.drgpool5_note_seed, output.value).unwrap();
    let gate = recovered.gate;
    let recipient = Trader { sk: recovered.spend, wallet: recovered.wallet, nonce: 1, last: None, binding: [0; 32] };
    let graduate = |discovery| item(Op::Graduate {
        nf, record: hex::encode(&raw), signature: owner_sig(&claimant, &msg, names::v2::OWNER_CONTEXT), discovery,
        gate_sig: sig(&gate, &digest50_framed(b"solana-squared.graduate/v2", &[&msg, &lock.message(&scope)])),
    });
    let mut bad = recovered.discovery.clone();
    bad.ciphertext_hex = "00".repeat(bad.ciphertext_hex.len() / 2);
    assert!(t.batch(&[], vec![graduate(bad)], &[]).results[0].is_err());
    assert!(t.state.names.v2.machine.entry(&key).is_none());
    assert!(t.state.names.v2.approvals.contains_key(&nf));
    assert!(t.records.is_empty());
    t.batch(&[], vec![graduate(recovered.discovery.clone())], &[]).results[0].as_ref().unwrap();
    assert_eq!(t.state.names.v2.machine.entry(&key).unwrap().owner_pin, owner_pin(&claimant));
    assert!(local.serve(&t.state.names.v2_metadata(true).unwrap(), &path, &ledger_sig).is_err());
    let spent = t.state.names.v2_metadata(true).unwrap();
    assert!(local.serve(&spent, &approval_path, &[]).is_err());
    assert!(local.serve(&spent, &escrow_path, &[]).is_err());
    assert_eq!(recipient.notes(&t, NATIVE)[0].note, note);
    assert!(t.batch(&[], vec![graduate(recovered.discovery.clone())], &[]).results[0].is_err());
    assert_eq!(t.records.len(), 1);
}

#[test]
fn named_wallet_honors_limits_and_anonymous_recovery_delay() {
    use custody::{Action, Devices, Opening, Request, Spec};
    use ml_dsa::{ExpandedSigningKey, MlDsa65, Seed};
    use wallet_authority::{Gate, anonymous_recovery::{Enrollment, GuardianBook, Pqtr16Proof}, recovery::clock_event};
    use panzk_zkvm::solana_squared::pq_wallet::{DeviceKeys, WALLET_CTX};
    let dir = tempfile::tempdir().unwrap();
    let (mut t, scope, notary) = cluster(dir.path(), None, vec![]);
    let signers = [30u8, 31, 32, 33].map(|i| ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from([i; 32])));
    let public = signers.each_ref().map(|sk| sk.verifying_key().encode().as_slice().to_vec());
    let ids = public.each_ref().map(|k| hex::encode(DeviceKeys::default().add(k).unwrap()));
    let devices = |i: usize| Devices { keys: vec![ids[i].clone()], need: [1; 3] };
    let blank = |member| Commitment { member, chain_id: 7, epoch: 12, count: 0, root: [0; 32] };
    let clock = Master::from_secret([101; 32].into());
    let tags: Vec<_> = (0..4).map(|lane| clock_event(&blank(101), lane)).collect();
    let epoch = clock.commit(101, &tags).unwrap();
    let owner = principal(18);
    let key = [57; 50];
    let shop = [71; 32];
    let mut spec = Spec {
        name_key: hex::encode(key), principal: owner_pin(&owner), number: 1, devices: devices(0),
        poster: ids[2].clone(), witnesses: vec![ids[3].clone()], need_witnesses: 1,
        guardian_root: String::new(),
        clocks: vec![hex::encode(encode_schedule_commitment_56(&epoch.commitment()))], need_clocks: 1,
        tick: 1, delay: 2, window: 3, freeze_for: 2, vetoes: 1,
        pinned: vec![shop], haven: [72; 32], caps: [100_000, 200_000, 800_000_000], drawdown_bps: 1000,
    };
    let inst = t.member.inst;
    let mut draft = spec.enrollment_charter(&inst).unwrap();
    let enrollment = Enrollment::new(&draft, &Gate::threshold(2, 8).unwrap()).unwrap();
    // Each guardian is sent the wallet's home and commits under it. It releases by that home.
    let invitation = enrollment.invitation();
    let guardians: [_; 8] = std::array::from_fn(|i| {
        let member = i as u32 + 10;
        let mut book = GuardianBook::new(Master::from_secret([member as u8; 32].into()), member);
        (book.enroll(&invitation).unwrap(), book.release(&invitation.home, 0).unwrap())
    });
    let tree = enrollment.finish(&mut draft, guardians.each_ref().map(|g| g.0)).unwrap();
    spec.guardian_root = hex::encode(draft.anonymous_guardians.unwrap().guardian_policy_root);
    let (charter, initial) = spec.wallet(&inst).unwrap();
    let home = charter.solana.unwrap();
    one(&mut t, register(&scope, &owner, &notary, key, vec![spec.route(&inst).unwrap()]));
    let request = |action, before| Request { spec: spec.clone(), before, action, public_keys: vec![], approvals: vec![], witnesses: vec![] };
    let submit = |r: Request| MempoolAction::WalletAuthority { turn_hex: hex::encode(serde_json::to_vec(&r).unwrap()) };
    let create = Action::Create { signature: owner_sig(&owner, &spec.creation_message(&inst), names::v2::OWNER_CONTEXT) };
    let made = t.batch(&[], vec![submit(request(create, None))], &[]);
    let mut view: Opening = serde_json::from_value(made.results[0].as_ref().unwrap()["state"].clone()).unwrap();
    t.batch(&[(home, SOL)], vec![], &[]);
    let mut take = |action: Action, ok: bool| {
        let mut r = request(action, Some(view.clone()));
        let mut before = initial.clone();
        view.apply(&mut before).unwrap();
        let msg = before.signing_digest(&charter, &r.turn().unwrap()).unwrap();
        let mut sign = |i: usize| {
            r.public_keys.push(hex::encode(&public[i]));
            (0u8, hex::encode(signers[i].sign_deterministic(&msg, WALLET_CTX).unwrap().encode().as_slice()))
        };
        match &r.action {
            Action::OpenAnonymous { .. } => r.approvals.push(sign(2)),
            Action::Finish => r.witnesses.push(sign(3)),
            Action::Hot { .. } | Action::Standard { .. } | Action::Cold { .. } => {
                r.approvals.push(sign(view.key_epoch as usize));
                if matches!(r.action, Action::Cold { .. }) { r.witnesses.push(sign(3)); }
            }
            _ => {}
        }
        let a = t.batch(&[], vec![submit(r)], &[]);
        if ok {
            view = serde_json::from_value(a.results[0].as_ref().unwrap()["state"].clone()).unwrap();
        } else { assert!(a.results[0].is_err(), "{:?}", a.results); }
        net(&t.state.ledger.get(&key_of(&home)).unwrap().holds(), NATIVE) as u64
    };
    let pay = |amount: u64| {
        let mut m = vec![1, 0, 0, 3];
        m.extend(home);
        m.extend(shop);
        m.extend([0; 32]);
        m.extend([0x5a; 32]);
        m.extend([1, 2, 2, 0, 1, 12]);
        m.extend(2u32.to_le_bytes());
        m.extend(amount.to_le_bytes());
        hex::encode(m)
    };
    assert_eq!(take(Action::Hot { message: pay(100_001) }, false), SOL);
    let balance = take(Action::Hot { message: pay(10_000) }, true);
    assert!(balance < SOL);
    take(Action::Standard { balance: balance + 1, price: SOL, message: pay(1_000_000) }, false);
    take(Action::Standard { balance, price: SOL, message: pay(200_000_000) }, false);
    take(Action::Standard { balance, price: SOL, message: pay(1_000_000) }, true);
    take(Action::Cold { message: pay(1_000_000) }, true);
    // The request and its opening are one turn of the poster. The proof is for the keys it brings.
    let releases = [0u8, 3].map(|i| (i, guardians[i as usize].1.clone()));
    let open = |from: usize, to: usize| {
        let wallet_authority::Turn::OpenAnonymous { keys, .. } =
            request(Action::OpenAnonymous { devices: devices(from), proof: String::new() }, None).turn().unwrap()
        else { unreachable!() };
        let p = Pqtr16Proof::prove(&charter, 0, 0, &keys, &tree, &releases).unwrap();
        Action::OpenAnonymous { devices: devices(to), proof: hex::encode(&p.proof) }
    };
    let mut exposed = serde_json::to_value(open(1, 1)).unwrap();
    exposed["active_mask"] = serde_json::json!(9);
    assert!(serde_json::from_value::<Action>(exposed).is_err());
    // A proof made for other keys opens nothing. The accepted one takes lane zero,
    // after which the same proof is for a lane the seat has left.
    take(open(0, 1), false);
    take(open(1, 1), true);
    take(open(1, 1), false);
    let tick = |time: u64| Action::Tick { time, releases: vec![(0, hex::encode(clock.release(&epoch, tags[time as usize]).unwrap().encode().unwrap()))] };
    take(tick(1), true);
    take(Action::Finish, false);
    take(tick(2), true);
    take(Action::Finish, true);
    // Rotation does not reset the shared outflow window. Standard
    // outflows still count against the new device's hot allowance.
    take(Action::Hot { message: pay(15_000) }, false);
    take(tick(3), true);
    take(Action::Hot { message: pay(15_000) }, true);
    assert_eq!(view.key_epoch, 1);
    assert_eq!(view.devices.keys, devices(1).keys);
    assert!(view.claim.is_none());
    // Of the three openings sent, the accepted one alone took a lane.
    assert_eq!(view.requests, 1);
}

#[test]
fn a_member_rejects_a_changed_directory_drain_word() {
    let dir = tempfile::tempdir().unwrap();
    let (mut t, scope, notary) = cluster(dir.path(), None, vec![]);
    let before = t.state.clone();
    let op = register(&scope, &principal(7), &notary, [17; 50], vec![]);
    let a = t.batch(&[], vec![item(op)], &[]);
    assert!(a.results[0].is_ok());
    let script = Script::from_bytes(&a.script.to_bytes()).unwrap();
    let accepted = |member: &mut Env| {
        again(member, &before, &script, &a.header).is_ok_and(|s| s.made == a.after.made)
    };
    assert!(accepted(&mut t.member));
    names::v2::CHANGE_DRAIN_WORD.set(true);
    assert!(!accepted(&mut t.member));
    assert!(!names::v2::CHANGE_DRAIN_WORD.get());
    assert!(accepted(&mut t.member));
    let venues = crate::core::venue_modes::venue_proofs(&t.member, &t.state);
    let row = venues.iter().find(|v| v["venue"] == "directoryV2").unwrap();
    assert_eq!(row["proofMode"], "committee_checked");
    assert_eq!(row["address"], hex::encode(address_of(&names::account())));
}
