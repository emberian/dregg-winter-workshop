// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the directory's program lets a name's owner do, and nobody else. The member runs that program on every change here, and no proof is made: the batches of
//! [`super::directory_l1_proof`] are proved and settle on the vault. The readers are the responders that the node's HTTP desk has.
use super::*;
use base64::{Engine as _, engine::general_purpose::STANDARD as B64};

use crate::names::v2::{Op, Setup, registration_message};
use crate::names_desk::v2::Local;
use oblivious_naming::living::{LivingPrincipalRecord, RoutedCapSlot};
use oblivious_naming::remote::{active::Records, compact};
use oblivious_naming::silent_preonboard::encode_schedule_commitment_56;
use oblivious_naming::toprf::*;
use oblivious_naming::vpir::*;
use panzk_zkvm::solana_squared::oblivious_directory_account as od;
use pqtr_sched::{Commitment, Master};

type Owner = ml_dsa::ExpandedSigningKey<ml_dsa::MlDsa44>;
fn principal(n: u8) -> Owner { Owner::from_seed(&ml_dsa::Seed::from([n; 32])) }
fn owner_pin(sk: &Owner) -> Hash { oblivious_naming::principal_pin(sk.verifying_key().encode().as_slice()) }
fn owner_sig(sk: &Owner, msg: &[u8], ctx: &[u8]) -> String {
    let mut bytes = sk.verifying_key().encode().as_slice().to_vec();
    bytes.extend_from_slice(sk.sign_deterministic(msg, ctx).unwrap().encode().as_slice());
    hex::encode(bytes)
}

fn item(op: Op) -> MempoolAction {
    MempoolAction::Name { tx_hex: hex::encode(op.encode()) }
}

/// An operation in the entries of L1's queue, and what the upload goes by.
fn by_l1(op: &Op) -> (Hash, Vec<Entry>) {
    let (id, parts) = oblivious_naming::forced::upload(&op.encode()).unwrap();
    let entries = parts.into_iter().map(|brings| {
        let what = dsig_solana_wire::claim_run::dg(&HostKeccak256.keccak256_slices(&[b"SSQPLD01", &brings]));
        Entry { of: Deposit { asset: NATIVE, amount: 0, to: solana_key(&[8; 32]), kind: KIND_SEAL, back: [8; 32], what }, brings }
    }).collect();
    (id, entries)
}

/// A network with the directory that `keygen` dealt, set up in its first batch.
struct Net {
    t: Two,
    scope: Hash,
    top: Digest,
    setup: Setup,
    keys: std::path::PathBuf,
}

/// With `steps`, one whose member checks the evidence of legs that no batch's proof takes in.
fn network(dir: &Path, steps: bool) -> Net {
    let options = KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, relays: Some(0), ..KeygenOptions::new(dir.join("net")) };
    let made = generate_cluster_configs(&options).unwrap();
    let m = made.manifest;
    let env = |i: u8| {
        let at = dir.join(i.to_string());
        if steps { Env::local_steps(&m, &at) } else { Env::new(&m, None, &at).unwrap() }
    };
    let t = Two::new(env(1), env(2), DeskState::genesis(&env(3), &m).unwrap());
    let auth = load_ed25519_signing_key(made.keys_dir.join("authority.key")).unwrap();
    let setup: Setup = serde_json::from_slice(&std::fs::read(made.keys_dir.join("directory/setup.json")).unwrap()).unwrap();
    let scope = *t.state.names.here();
    let mut n = Net { t, scope, top: names::v2::bytes(&setup.toprf_key_commit).unwrap(), setup: setup.clone(), keys: made.keys_dir };
    n.one(Op::Configure { signature: hex::encode(auth.sign(&setup.message(&scope)).to_bytes()), setup });
    n
}

impl Net {
    fn acts(&mut self, ops: Vec<Op>) -> Assembled {
        self.t.unproved(vec![], ops.into_iter().map(item).collect())
    }

    #[track_caller]
    fn one(&mut self, op: Op) {
        self.acts(vec![op]).results[0].as_ref().unwrap();
    }

    fn view(&self, whole: bool) -> serde_json::Value {
        self.t.state.names.view(&self.t.member.bound_names, &self.t.state.studio, whole).unwrap()
    }

    /// The directory as a reader opens it against the ledger's account.
    fn pins(&self) -> names::v2::Pins {
        names::v2::Pins::read(&self.view(false), &self.scope, &self.t.commitment(&names::account())).unwrap()
    }

    /// The registration of `raw` under the secret scope `id`: the owner signs the record, and the scope the statement that the directory's program checks.
    fn scoped(&self, owner: &Owner, id: u8, raw: &[u8]) -> Op {
        let stmt = names::v2::locator_message(&self.scope, &self.top, raw).unwrap();
        let signature = owner_sig(owner, &registration_message(&self.scope, raw), names::v2::OWNER_CONTEXT) + &hex::encode(location(id).prove(&stmt));
        Op::Register { record: hex::encode(raw), signature, attestation: None, lease_payment: None }
    }

    fn register(&self, owner: &Owner, id: u8, slots: Vec<RoutedCapSlot>) -> Op {
        self.sealed(owner, id, 0, slots)
    }

    /// A registration for the record slot `slot`.
    fn sealed(&self, owner: &Owner, id: u8, slot: u64, slots: Vec<RoutedCapSlot>) -> Op {
        let record = LivingPrincipalRecord { record_seq: 1, principal_pin: owner_pin(owner), edge_label: None, slots };
        self.scoped(owner, id, &seal_living_record(&[6; 32], &self.scope, &location(id).key(), 0, slot, 0, &record, [8; 24]).unwrap())
    }
}

/// A seat that `keygen` dealt looks at the directory that its own node shows before it answers anybody: it takes the one that the account commits to, after a batch that changed no name as well, and no
/// other. A seat that takes none lets nobody have a name.
#[test]
fn a_dealt_seat_serves_the_directory_of_its_node() {
    let dir = tempfile::tempdir().unwrap();
    let mut n = network(dir.path(), false);
    n.acts(vec![]);
    // As `core` shows an account: its commitment in 32 bytes.
    let shown = |n: &Net, commitment: &[u8]| { let mut v = n.view(false); v["account"] = json!({ "commitment_hex": hex::encode(&commitment[..32]) }); v };
    let state = n.t.commitment(&names::account());
    let mut other = state;
    other[0] ^= 1;
    for seat in 0..2 {
        let local = Local::provisioned(&n.keys.join(format!("directory/{seat}/names-v2")), n.scope, None).unwrap();
        local.check_view(&shown(&n, &state)).unwrap();
        assert!(local.check_view(&shown(&n, &other)).is_err());
        assert!(local.check_view(&n.view(false)).is_err(), "without the account");
    }
}

fn location(id: u8) -> oblivious_naming::living::ScopeOpening {
    oblivious_naming::living::NameLocator::ScopedSecret { salt256: [id; 32], path: "pay".into() }
        .scope_opening().unwrap()
}

fn signed_update(scope: &Hash, signer: &Owner, raw: &[u8]) -> Op {
    let msg = names::v2::update(scope, raw).unwrap().digest(&names::v2::home(scope));
    Op::Register { record: hex::encode(raw), signature: owner_sig(signer, &msg, od::UPDATE_CONTEXT), attestation: None, lease_payment: None }
}

/// A web origin's word is of one profile, one statement and the relays of the setup. No proof of a batch says it yet, so the directory registers nobody by it.
#[test]
fn a_web_proof_is_of_one_profile_and_registers_nobody_yet() {
    let dir = tempfile::tempdir().unwrap();
    let mut n = network(dir.path(), false);
    let key = web_name_key("api.oracle.example", "bob-aurora", &[34; 50]);
    let owner = principal(7);
    let record = LivingPrincipalRecord { record_seq: 1, principal_pin: owner_pin(&owner), edge_label: None, slots: vec![] };
    let raw = seal_living_record(&[6; 32], &n.scope, &key, 3, 0, 0, &record, [8; 24]).unwrap();
    let msg = names::v2::locator_message(&n.scope, &n.top, &raw).unwrap();
    let transcript = panzk_zkvm::zktls_oracle::tests::session::profile_get("/.well-known/dregg/bob-aurora.json", &names::v2::web_challenge(&msg));
    let evidence = names::v2::WebProof { origin: "api.oracle.example".into(), handle: "bob-aurora".into(), tag: hex::encode([34; 50]), transcript: B64.encode(transcript.to_wire_bytes()) };
    let setup = Setup {
        web: Some(names::v2::WebPolicy {
            threshold: 2, public_profile_roots: None, earliest: 1_765_151_700, latest: 1_765_152_300,
            relay_hashes: panzk_zkvm::zktls_oracle::tests::session::profile_pins().iter().map(hex::encode).collect(),
        }),
        ..n.setup.clone()
    };
    evidence.verify(&setup, &key, &msg).unwrap();
    assert!(evidence.verify(&setup, &key, &[1; 50]).is_err());
    assert!(names::v2::WebProof { handle: "alice".into(), ..evidence.clone() }.verify(&setup, &key, &msg).is_err());
    let bends: [fn(&mut names::v2::WebPolicy); 3] = [
        |w| (w.public_profile_roots, w.relay_hashes) = (Some(vec!["01".into()]), (1..=3).map(|i| hex::encode([i; 32])).collect()),
        |w| w.threshold = 1,
        |w| w.relay_hashes[1] = w.relay_hashes[0].clone(),
    ];
    for bend in bends {
        let mut wrong = setup.clone();
        bend(wrong.web.as_mut().unwrap());
        assert!(evidence.verify(&wrong, &key, &msg).is_err());
    }
    let op = Op::Register {
        record: hex::encode(&raw), signature: owner_sig(&owner, &registration_message(&n.scope, &raw), names::v2::OWNER_CONTEXT),
        attestation: Some(serde_json::to_string(&evidence).unwrap()), lease_payment: None,
    };
    let refused = n.acts(vec![op]);
    assert!(refused.results[0].as_ref().unwrap_err().contains(names::NOT_BUILT), "{:?}", refused.results);
    assert!(n.t.state.names.v2.machine.entry(&key).is_none());
}

/// The directory's account begins at one address on every ledger. Deposits to addresses that begin like it do not take its place, and a state with another directory beside its ledger does
/// not read.
#[test]
fn nothing_takes_the_directorys_place() {
    let dir = tempfile::tempdir().unwrap();
    let mut n = network(dir.path(), false);
    let like = |i: u8| {
        let mut a = [0; 32];
        a[..4].copy_from_slice(&crate::book::address_of(&names::account())[..4]);
        a[31] = i;
        a
    };
    let entries = [1, 2].map(|i| Entry { of: Deposit::value(1, solana_key(&like(i))), brings: vec![] });
    let before = n.t.state.names.clone();
    n.t.unproved(entries.into(), vec![item(n.register(&principal(7), 17, vec![]))]).results[0].as_ref().unwrap();
    for i in [1, 2] {
        assert_eq!(net(&n.t.state.ledger.get(&key_of(&like(i))).unwrap().holds(), NATIVE), 1);
    }
    n.pins();
    // A batch without a name leaves the account where it was.
    let kept = n.t.commitment(&names::account());
    n.t.unproved(vec![Entry { of: Deposit::value(7_000, solana_key(&[9; 32])), brings: vec![] }], vec![]);
    assert_eq!(n.t.commitment(&names::account()), kept);
    let mut other = n.t.state.clone();
    other.names = before;
    assert!(DeskState::from_bytes(&n.t.member, &other.to_bytes()).is_err());
}

#[test]
fn only_the_current_owner_can_rotate_or_update_a_name() {
    let dir = tempfile::tempdir().unwrap();
    let mut n = network(dir.path(), false);
    let scope = n.scope;
    let (first, second) = (principal(7), principal(8));
    let key = location(17).key();
    let op = n.register(&first, 17, vec![]);
    let mut bad = op.clone();
    let Op::Register { signature, .. } = &mut bad else { unreachable!() };
    signature.pop();
    let other = LivingPrincipalRecord { record_seq: 1, principal_pin: owner_pin(&second), edge_label: None, slots: vec![] };
    let copied = seal_living_record(&[6; 32], &scope, &key, 0, 0, 0, &other, [8; 24]).unwrap();
    // A scope that is not the name's.
    let stolen = n.scoped(&second, 18, &copied);
    let refused = n.acts(vec![bad, stolen]);
    assert!(refused.results.iter().all(Result::is_err), "{:?}", refused.results);
    n.one(op);

    let pin = owner_pin(&second);
    let replacement = |record_seq, nonce| {
        let record = LivingPrincipalRecord { record_seq, principal_pin: pin, edge_label: None, slots: vec![] };
        seal_living_record(&[6; 32], &scope, &key, 0, 0, 0, &record, [nonce; 24]).unwrap()
    };
    let rotate = replacement(2, 9);
    assert!(n.acts(vec![signed_update(&scope, &second, &rotate)]).results[0].as_ref().unwrap_err().contains("NotTheOwners"));
    n.one(signed_update(&scope, &first, &rotate));
    let entry = n.t.state.names.v2.machine.entry(&key).unwrap();
    assert_eq!((entry.seq, entry.owner_pin), (2, pin));

    // The same sequence-three record succeeds only under the new key.
    let next = replacement(3, 10);
    assert!(n.acts(vec![signed_update(&scope, &first, &next)]).results[0].as_ref().unwrap_err().contains("NotTheOwners"));
    assert_eq!(n.t.state.names.v2.records, [rotate]);
    n.one(signed_update(&scope, &second, &next));
    let entry = n.t.state.names.v2.machine.entry(&key).unwrap();
    assert_eq!((entry.seq, entry.owner_pin), (3, pin));
    assert_eq!(n.t.state.names.v2.records, [next]);
}

/// A name that L1 ordered is there before any action of the batch that takes its last part in, and whoever has the state in between goes on from it. Both readers find it under the
/// account's commitment, and the node sees the same of a name that is there and of one that is not.
#[test]
fn a_name_that_l1_ordered_comes_first_and_both_readers_find_it() {
    let dir = tempfile::tempdir().unwrap();
    let mut n = network(dir.path(), false);
    let scope = n.scope;
    let owner = principal(7);
    let key = location(17).key();
    let slots = vec![RoutedCapSlot::ShieldedPay { address: Box::new(oblivious_naming::PaymentAddress([4; 1_584])), fmd_detect_tag: [5; 32], pool_home: [6; 32] }];
    let op = n.register(&owner, 17, slots.clone());
    crate::inclusion::listed(&item(op.clone())).unwrap();
    let (id, mut entries) = by_l1(&op);
    let repeated = entries.clone();
    let last = entries.pop().unwrap();
    let before = n.t.commitment(&names::account());
    n.t.unproved(entries, vec![]);
    assert_eq!(n.t.commitment(&names::account()), before, "parts that wait move no account");
    n.t.state = DeskState::from_bytes(&n.t.member, &n.t.state.to_bytes()).unwrap();
    // Somebody else's batch asks for the same name.
    let eve = n.register(&principal(9), 17, vec![]);
    let result = n.t.unproved(vec![last], vec![item(eve)]);
    assert!(result.results[0].is_err());
    let published = names_of(&result.data).unwrap();
    assert_eq!(published.ordered, [(id, names::Outcome::Done)]);
    assert_eq!(published.v2_ops, [op.encode()]);
    assert_eq!(n.t.state.names.v2.machine.entry(&key).unwrap().owner_pin, owner_pin(&owner));

    let view = n.view(true);
    let meta = view["v2"].clone();
    let account = n.t.commitment(&names::account());
    let pins = n.pins();
    // Every number and digest of the frame that opens the account is the account's.
    for field in ["directory", "meta", "studio", "doors", "treasury", "lamports", "slots", "graceSlots", "roster", "editPin"] {
        let mut wrong = view.clone();
        let v = wrong["boundFrame"][field].as_str().unwrap().to_owned();
        // The leaf of the directory is computed, and not taken.
        let last = if v.ends_with('1') { "2" } else { "1" };
        wrong["boundFrame"][field] = json!(format!("{}{last}", &v[..v.len() - 1]));
        assert_eq!(names::v2::Pins::read(&wrong, &scope, &account).is_err(), field != "directory", "{field}");
    }
    let mut wrong = view.clone();
    let preimage = wrong["v2"]["preimage"].as_str().unwrap().to_owned();
    wrong["v2"]["preimage"] = json!(format!("{}ff", &preimage[..preimage.len() - 2]));
    assert!(names::v2::Pins::read(&wrong, &scope, &account).is_err());
    assert!(names::v2::Pins::read(&view, &[1; 32], &account).is_err());

    let local = Local::new(dir.path(), None);
    let state = &n.t.state.names.v2;
    let descriptor = local.serve(&meta, "tables", &[]).unwrap();
    let records = compact::read(&descriptor, &pins.descriptor, &pins.root, &pins.directory).unwrap();
    assert!(compact::read(&descriptor, &pins.descriptor, &pins.root, &[0; 50]).is_none());
    let path = format!("query/{}", hex::encode(pins.descriptor));
    let (q, pending) = records.ask(&key, &[31; 32]).unwrap();
    let reply = local.serve(&meta, &path, &q).unwrap();
    let raw = pending.finish(&reply).unwrap().unwrap();
    let (header, blob) = raw.split_at(COMPACT_RECORD_ROW_BYTES);
    assert_eq!(CompactRecordHeaderRow::from_bytes(header).unwrap().open_living(blob, &[6; 32], &scope).unwrap().slots, slots);
    let records = compact::read(&descriptor, &pins.descriptor, &pins.root, &pins.directory).unwrap();
    let (miss, pending) = records.ask(&[18; 50], &[32; 32]).unwrap();
    let absent = local.serve(&meta, &path, &miss).unwrap();
    assert_eq!((q.len(), reply.len()), (miss.len(), absent.len()));
    assert!(pending.finish(&absent).unwrap().is_none());
    let snapshot = local.serve(&meta, "snapshot", &[]).unwrap();
    let (q, pending) = Records::read(&snapshot, &pins.descriptor, &scope).unwrap().ask(&key, &[33; 32]).unwrap();
    let answer = local.serve(&meta, &format!("ask/{}", hex::encode(pins.descriptor)), &q).unwrap();
    assert_eq!(pending.finish(&answer).unwrap().unwrap(), state.records[0]);
    assert!(local.serve(&meta, &format!("ask/{}", hex::encode([0; 32])), &q).is_err());

    // The same upload once more is answered, and changes no record.
    let last = super::directory_l1_proof::forced::pending(&mut n.t, repeated);
    let result = n.t.unproved(vec![last], vec![]);
    assert_eq!(names_of(&result.data).unwrap().ordered, [(id, names::Outcome::Taken)]);
    let restored = DeskState::from_bytes(&n.t.member, &n.t.state.to_bytes()).unwrap();
    assert_eq!(restored.names.v2.machine.receipts().len(), 1);
    assert_eq!(restored.names.v2.machine.entry(&key).unwrap().seq, 1);
    assert_eq!(restored.names.v2.machine.queue().count(), 0);
}

/// Earlier entries need no claims to fill a proof. Size the hash budget
/// for the last part, its registration and its seal, then put one plain
/// deposit in front of it. Only the smaller draft may take the name.
#[test]
fn a_claimless_prefix_cannot_force_a_refusal() {
    let dir = tempfile::tempdir().unwrap();
    let mut n = network(dir.path(), false);
    let (id, parts) = by_l1(&n.register(&principal(7), 17, vec![]));
    let last = super::directory_l1_proof::forced::pending(&mut n.t, parts);
    let t = &mut n.t;
    let w = Draft::new(&mut t.member, &t.state, std::slice::from_ref(&last)).unwrap().w;
    assert!(!w.batch.claims().is_empty());
    let mut sealed = w.batch;
    w.book.preview_seal(&w.state.names, &w.state.studio, &mut sealed, &t.member.bound_names, w.state.seq).unwrap();
    t.member.room.as_mut().unwrap().hash_ops = sealed.tile_counts().unwrap().hash_ops;
    let first = Entry { of: Deposit::value(1, solana_key(&[8; 32])), brings: vec![] };
    let error = Draft::new(&mut t.member, &t.state, &[first.clone(), last.clone()]).err().expect("crowding must shorten the batch");
    assert!(error.contains(NO_ROOM), "{error}");
    let a = t.unproved(vec![first], vec![]);
    assert_eq!(a.deposits.len(), 1);
    assert!(a.batch.claims().is_empty());
    let b = t.unproved(vec![last], vec![]);
    assert_eq!(names_of(&b.data).unwrap().ordered, [(id, names::Outcome::Done)]);
}

/// The owner of a name that goes by L1's queue seals its record before the names of the batches in between are known. Sealed some slots ahead, it is registered though another name
/// was first. A batch's own registration is for the next slot and no other, one by L1 is not behind it nor further ahead than any may be, and whoever restores the state goes on
/// from the same.
#[test]
fn a_registration_by_l1_outlasts_the_names_that_register_first() {
    let dir = tempfile::tempdir().unwrap();
    let mut n = network(dir.path(), false);
    // Alice seals for five slots ahead and sends all but the last part. Bob's name is in a batch before the one that takes that part in.
    let (alice, bob) = (location(17).key(), location(18).key());
    let (id, mut entries) = by_l1(&n.sealed(&principal(7), 17, 5, vec![]));
    let last = entries.pop().unwrap();
    n.t.unproved(entries, vec![]);
    n.one(n.sealed(&principal(8), 18, 0, vec![]));
    let told = names_of(&n.t.unproved(vec![last], vec![]).data).unwrap();
    assert_eq!(told.ordered, [(id, names::Outcome::Done)]);
    let state = &n.t.state.names.v2;
    assert_eq!((state.machine.entry(&alice).is_some(), state.machine.entry(&bob).is_some(), state.records.len()), (true, true, 2));
    assert_eq!(n.view(false)["v2"]["nextSlot"], 6);
    // The readers' snapshot is of both, with the slots between them empty.
    n.pins();

    assert!(n.acts(vec![n.sealed(&principal(9), 19, 9, vec![])]).results[0].is_err());
    n.one(n.sealed(&principal(9), 19, 6, vec![]));
    let far = 7 + names::v2::AHEAD;
    for (who, slot, what) in [(20, 6, names::Outcome::Refused), (21, far + 1, names::Outcome::Refused), (22, far, names::Outcome::Done)] {
        let (id, entries) = by_l1(&n.sealed(&principal(who), who, slot, vec![]));
        assert_eq!(names_of(&n.t.unproved(entries, vec![]).data).unwrap().ordered, [(id, what)], "slot {slot}");
    }
    let restored = DeskState::from_bytes(&n.t.member, &n.t.state.to_bytes()).unwrap();
    assert_eq!(restored.names.v2.machine.commitment(), n.t.state.names.v2.machine.commitment());
    assert_eq!(restored.names.to_bytes(), n.t.state.names.to_bytes());
}

#[test]
fn a_long_sidecar_takes_its_own_room_and_a_batch_closes_once() {
    let dir = tempfile::tempdir().unwrap();
    let mut n = network(dir.path(), false);
    let scope = n.scope;
    let (owner, other) = (principal(7), principal(8));
    let (first, second) = (location(17).key(), location(19).key());
    let pay = vec![RoutedCapSlot::ShieldedPay { address: Box::new(oblivious_naming::PaymentAddress([4; 1_584])), fmd_detect_tag: [5; 32], pool_home: [6; 32] }];
    n.one(n.register(&owner, 17, pay.clone()));

    // The first owner replaces its record with one of sixty-four routes. No notary signs an update.
    let wide: Vec<_> = (0..64).map(|chain_id| RoutedCapSlot::ExternalChainVoucher {
        chain_id, scheme_tag: 1, external_addr: [7; 32], vk_digest: [9; 32],
    }).collect();
    let record = LivingPrincipalRecord { record_seq: 2, principal_pin: owner_pin(&owner), edge_label: None, slots: wide.clone() };
    let long = seal_living_record(&[6; 32], &scope, &first, 0, 0, 0, &record, [9; 24]).unwrap();
    assert!(long.len() - COMPACT_RECORD_ROW_BYTES > 4_000);
    n.one(signed_update(&scope, &owner, &long));

    // Another owner's registration is admitted after it, in the next slot.
    let record = LivingPrincipalRecord { record_seq: 1, principal_pin: owner_pin(&other), edge_label: None, slots: pay.clone() };
    let raw = seal_living_record(&[6; 32], &scope, &second, 0, 1, 0, &record, [8; 24]).unwrap();
    n.one(n.scoped(&other, 19, &raw));
    let t = &n.t;
    let state = &t.state.names.v2;
    assert_eq!(state.records, [long.clone(), raw.clone()]);

    // A state closes once for a slot. Later acts of the batch and its seal read that state.
    let slot = t.state.ledger.slot + 1;
    let closed = state.closed(&scope, slot).unwrap();
    assert!(Arc::ptr_eq(&closed, &state.closed(&scope, slot).unwrap()));
    assert!(!Arc::ptr_eq(&closed, &state.closed(&scope, slot + 1).unwrap()));

    // The pins of the ledger are those of the tables a desk compiles, and
    // both records open through them with frames of one size.
    let (meta, pins) = (n.view(true)["v2"].clone(), n.pins());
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

/// Run the browser codec and signer, without constructing either the
/// compact row or the signature on the node.
fn browser(n: &Net, secret: bool, seq: u64, slot: u64) -> (Digest, Op) {
    let job = oblivious_naming::job::Job {
        secret: [11; 32], random: [seq as u8; 32], scope: n.scope, guardians: [0; 32], replaces: None,
        account: [33; 32], solana: [44; 32], payment: [55; 1584], name: "alice".into(),
    };
    let mut meta = json!({"slot":slot.to_string(), "expiry":"800", "recordSeq":seq.to_string(), "toprfKeyCommit":hex::encode(n.top)});
    if secret {
        meta["mode"] = json!("scoped_secret");
        meta["salt"] = json!(hex::encode([88; 32]));
    }
    let meta = serde_json::to_vec(&meta).unwrap();
    let body = [b"DRGNV2J1".as_slice(), &(meta.len() as u32).to_le_bytes(), &meta, &job.to_bytes()].concat();
    let value: serde_json::Value = serde_json::from_slice(&solana2_names::prove(&body).unwrap()).unwrap();
    let field = |key: &str| value[key].as_str().unwrap().to_owned();
    (names::v2::bytes(&field("nameKey")).unwrap(), Op::Register {
        record: field("record"), signature: field("signature"), attestation: None, lease_payment: None,
    })
}

/// Check the node's real action immediately before releasing the replay,
/// while the preimage still has the L1 entry for any successful drain.
fn observe_insertion(instance: [u64; 4], scope: Hash, rows: Vec<Vec<u8>>) {
    use panzk_zkvm::solana_squared::step::closing::directory::{Binding, Candidate, Frame, Pins};
    names::v2::WATCH_INSERT.set(Some(Box::new(move |prior, replay| {
        let pins = Pins { authority: [1; 4], edit: [2; 4], gate: [3; 4], studio: [4; 4] };
        let at = Binding { instance, account: names::account(), nonce: 9, slot: prior.slot(), tx: [5; 4] };
        let meta = [[6; 4], [7; 4]];
        let frame = Frame { directory: Frame::directory_leaf(prior, meta[0]), studio: [8; 4], doors: [9; 4], config: pins.config() };
        let mut c = Candidate::directory(pins, at, frame, meta, replay).unwrap();
        use panzk_zkvm::solana_squared::step::StepError;
        assert!(matches!(c.prove(None, [0; 32]), Err(StepError::Shape("missing directory insertion proof"))));
        let mut proof = c.insertion().unwrap().prove([11; 32]).unwrap();
        let mut other = scope;
        other[0] ^= 1;
        assert!(c.check_insertion(other, &rows, &proof).is_err());
        assert!(c.check_insertion(scope, &rows[1..], &proof).is_err());
        let mut changed = rows.clone();
        if changed.len() >= 2 {
            changed.swap(0, 1);
            assert!(c.check_insertion(scope, &changed, &proof).is_err());
            changed.swap(0, 1);
        }
        changed[0][0] ^= 1;
        assert!(c.check_insertion(scope, &changed, &proof).is_err());
        proof.opening.commitment.root[0] ^= 1;
        assert!(c.check_insertion(scope, &rows, &proof).is_err());
        proof.opening.commitment.root[0] ^= 1;
        c.check_insertion(scope, &rows, &proof).unwrap();
        assert!(c.insertion().is_none());
        assert!(c.check_insertion(scope, &rows, &proof).is_err());
        assert!(matches!(c.prove(None, [0; 32]), Err(StepError::Shape("missing or mismatched directory receiver"))),
            "a gap proof cannot substitute for the pinned receiver");
    })));
}

#[test]
fn browser_scopes_register_and_replace_without_a_remote_signer() {
    let dir = tempfile::tempdir().unwrap();
    let mut n = network(dir.path(), false);
    let scope = n.scope;
    for (slot, secret) in [(0, false), (1, true)] {
        let (key, op) = browser(&n, secret, 1, slot);
        let mut extra = op.clone();
        let Op::Register { attestation, .. } = &mut extra else { unreachable!() };
        *attestation = Some("00".repeat(64));
        assert!(n.acts(vec![extra]).results[0].is_err());
        let snapshot = |s: &names::v2::State| account_shape(scope, &s.machine.preimage(), &s.records).unwrap().root;
        let mut rows = n.t.state.names.v2.records.clone();
        let Op::Register { record, .. } = &op else { unreachable!() };
        rows.push(hex::decode(record).unwrap());
        observe_insertion(n.t.member.inst, scope, rows);
        n.one(op);
        assert!(names::v2::WATCH_INSERT.take().is_none());
        let next = snapshot(&n.t.state.names.v2);
        let (same, update) = browser(&n, secret, 2, slot);
        assert_eq!(same, key);
        n.one(update);
        assert_eq!(snapshot(&n.t.state.names.v2).gap_state_digest, next.gap_state_digest);
        let restored = DeskState::from_bytes(&n.t.member, &n.t.state.to_bytes()).unwrap();
        assert_eq!(restored.names.v2.machine.entry(&key).unwrap().seq, 2);
    }
}

#[test]
fn metered_toprf_survives_a_seat_restart() {
    let dir = tempfile::tempdir().unwrap();
    let n = network(dir.path(), false);
    let params = n.setup.committee().unwrap().unwrap();
    let meta = n.view(true)["v2"].clone();
    let mint = RateIssuer::new(crate::config::load_secret_32(n.keys.join("directory/rate.key")).unwrap());
    let seats: Vec<u16> = (0..params.threshold()).collect();
    let token = mint.issue(params.epoch(), &seats, [18; 32]).unwrap();
    let (req, client) = ToprfClient::blind_deterministic(&params, b"GLOBAL", b"alice", token, &[15; 32]).unwrap();
    let path = format!("toprf/{}", hex::encode(params.key_commit()));
    let at = |i: u16| n.keys.join(format!("directory/{i}/names-v2"));
    let mut shares = vec![];
    for &i in &seats {
        let local = Local::new(&at(i), None);
        assert_eq!(local.serve(&meta, "toprf", &[]).unwrap(), params.to_bytes());
        assert!(local.serve(&meta, &format!("toprf/{}", hex::encode([0; 50])), &req.to_bytes()).is_err());
        let share = local.serve(&meta, &path, &req.to_bytes()).unwrap();
        // One share with its circuit proof: more than the 64 KiB a gateway once passed on, and within what it passes on now.
        assert!(share.len() > 64 << 10 && share.len() <= MAX_SHARE_BYTES, "{} bytes", share.len());
        // A share of the proof before, by its tag, is not read at all.
        let mut old = share.clone();
        old[7] = b'4';
        assert!(ToprfSeatShare::read_shares(&old).is_none());
        shares.extend(ToprfSeatShare::read_shares(&share).unwrap());
    }
    ToprfClient::unblind(&params, &client, &seats, &shares).unwrap();
    // A seat's share, moved by 2^63 in one coefficient or in all of them, is refused by its proof, and the refusal names the seat. Under the proof before this one, the share moved in
    // every coefficient was accepted and turned every bit of the key.
    for all in [false, true] {
        let mut moved = shares.iter().flat_map(|s| ToprfSeatShare::read_shares(&s.to_bytes()).unwrap()).collect::<Vec<_>>();
        let last = moved.last_mut().unwrap();
        let seat = *seats.last().unwrap();
        for y in last.y.iter_mut().take(if all { usize::MAX } else { 1 }) {
            *y = y.wrapping_add(1 << 63);
        }
        assert!(matches!(ToprfClient::unblind(&params, &client, &seats, &moved), Err(ToprfError::CorruptSeatShare { seat_id, .. }) if seat_id == seat));
    }
    assert!(Local::new(&at(0), None).serve(&meta, &path, &req.to_bytes()).is_err(), "a ticket is good once, also after a restart");
}

#[test]
fn named_wallet_honors_limits_and_anonymous_recovery_delay() {
    use custody::{Action, Devices, Opening, Request, Spec};
    use ml_dsa::{ExpandedSigningKey, MlDsa65, Seed};
    use wallet_authority::{Gate, anonymous_recovery::{Enrollment, GuardianBook, Pqtr16Proof}, recovery::clock_event};
    use panzk_zkvm::solana_squared::pq_wallet::{DeviceKeys, WALLET_CTX};
    let dir = tempfile::tempdir().unwrap();
    let mut n = network(dir.path(), true);
    let signers = [30u8, 31, 32, 33].map(|i| ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from([i; 32])));
    let public = signers.each_ref().map(|sk| sk.verifying_key().encode().as_slice().to_vec());
    let ids = public.each_ref().map(|k| hex::encode(DeviceKeys::default().add(k).unwrap()));
    let devices = |i: usize| Devices { keys: vec![ids[i].clone()], need: [1; 3] };
    let blank = |member| Commitment { member, chain_id: 7, epoch: 12, count: 0, root: [0; 32] };
    let clock = Master::from_secret([101; 32].into());
    let tags: Vec<_> = (0..4).map(|lane| clock_event(&blank(101), lane)).collect();
    let epoch = clock.commit(101, &tags).unwrap();
    let owner = principal(18);
    let key = location(57).key();
    let shop = [71; 32];
    let mut spec = Spec {
        name_key: hex::encode(key), principal: owner_pin(&owner), number: 1, devices: devices(0),
        poster: ids[2].clone(), witnesses: vec![ids[3].clone()], need_witnesses: 1,
        guardian_root: String::new(),
        clocks: vec![hex::encode(encode_schedule_commitment_56(&epoch.commitment()))], need_clocks: 1,
        tick: 1, delay: 2, window: 3, freeze_for: 2, vetoes: 1,
        pinned: vec![shop], haven: [72; 32], caps: [100_000, 200_000, 800_000_000], drawdown_bps: 1000,
    };
    let inst = n.t.member.inst;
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
    n.one(n.register(&owner, 57, vec![spec.route(&inst).unwrap()]));
    let t = &mut n.t;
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

/// The member runs the directory's program on what a change claims to have seen: a word that the directory does not have registers nobody.
#[test]
fn a_member_rejects_a_changed_directory_drain_word() {
    let dir = tempfile::tempdir().unwrap();
    let mut n = network(dir.path(), false);
    let before = n.t.state.clone();
    let (id, entries) = by_l1(&n.register(&principal(7), 17, vec![]));
    names::v2::CHANGE_DRAIN_WORD.set(true);
    assert_eq!(names_of(&n.t.unproved(entries.clone(), vec![]).data).unwrap().ordered, [(id, names::Outcome::Refused)]);
    assert!(!names::v2::CHANGE_DRAIN_WORD.get());
    n.t.state = before;
    assert_eq!(names_of(&n.t.unproved(entries, vec![]).data).unwrap().ordered, [(id, names::Outcome::Done)]);
}
