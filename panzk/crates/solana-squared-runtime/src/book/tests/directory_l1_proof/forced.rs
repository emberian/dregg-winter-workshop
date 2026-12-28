// SPDX-License-Identifier: AGPL-3.0-or-later
//! A name that Solana's inbox ordered: it is registered by claims of the batch that takes its last part in, a lease is paid from the payer's own account, and nothing that is sent there stops
//! a batch or costs anybody a lamport for a name that they did not get.

use super::*;
use oblivious_naming::forced::upload;

/// The initial balance of the payer, before buying a lease.
const FUNDS: u64 = 10_000_000;

struct Forced {
    t: Two,
    scope: Hash,
    top: [u8; 50],
    lease: Lease,
    params: ToprfPublicParams,
    keys_dir: std::path::PathBuf,
    payer: Keys,
    from: Root,
    _dir: tempfile::TempDir,
}

impl Forced {
    /// A network with its directory set up, and one account of `FUNDS` lamports that pays.
    fn new() -> Self {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions {
            pool: false,
            max_seqs: 32,
            max_rounds: 1,
            ticket_bits: 0,
            slot_len: 1,
            relays: Some(0),
            execution: L1ExecutionKind::in_room(crate::cli::ROOM),
            ..KeygenOptions::new(dir.path().join("net"))
        })
        .unwrap();
        let m = made.manifest;
        let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
        let mut t = Two::new(env(1), env(2), DeskState::genesis(&env(3), &m).unwrap());
        let scope = Names::scope(&t.member.inst);
        let authority = load_ed25519_signing_key(made.keys_dir.join("authority.key")).unwrap();
        let setup: Setup = serde_json::from_slice(&std::fs::read(made.keys_dir.join("directory/setup.json")).unwrap()).unwrap();
        let params = setup.committee().unwrap().unwrap();
        let (top, lease) = (*params.key_commit(), setup.lease.clone().unwrap());
        let payer = Keys::new([0x41; 32]);
        let from = home_of(&payer.vk(), None, &PLAIN, 0);
        let create = MempoolAction::CreateAccount { vk: payer.vk(), commitment: PLAIN, number: 0, signer_pubkey_hex: None };
        let configure = Op::Configure { signature: hex::encode(authority.sign(&setup.message(&scope)).to_bytes()), setup };
        let a = t.batch(&[(address_of(&from), FUNDS)], vec![create, item(configure)], &[]);
        assert!(a.results.iter().all(Result::is_ok), "{:?}", a.results);
        Forced { t, scope, top, lease, params, keys_dir: made.keys_dir, payer, from, _dir: dir }
    }

    fn record(owner: &Owner) -> LivingPrincipalRecord {
        LivingPrincipalRecord { record_seq: 1, principal_pin: owner_pin(owner), edge_label: None, slots: vec![] }
    }

    /// `path` under `owner`, which costs nothing, sealed for the record slot `at`.
    fn scoped(&self, owner: &Owner, path: &str, at: u64) -> (Digest50, Op) {
        let locator = NameLocator::ScopedPublic { owner_root: owner_pin(owner), path: path.into() };
        let (key, enc) = locator.derive_zero_committee_keys().unwrap();
        let raw = seal_living_record(&enc, &self.scope, &key, 1, at, 0, &Self::record(owner), [11; 24]).unwrap();
        let stmt = v2::locator_message(&self.scope, &self.top, &raw).unwrap();
        let mut signature = mldsa_sign(owner, &stmt, od::SPUB_REGISTER_CONTEXT);
        signature.extend(locator.scope_opening().unwrap().prove(&stmt));
        (key, Op::Register { record: hex::encode(raw), signature: hex::encode(signature), attestation: None, lease_payment: None })
    }

    /// `@handle` for `owner`, with the payer's signature for its lease.
    fn global(&self, owner: &Owner, handle: &str, at: u64, seed: u8) -> (Digest50, Op) {
        let (key, enc, token) = evaluate_global_handle(&self.keys_dir, &self.params, handle, seed);
        let slot = self.t.state.ledger.slot;
        let raw = seal_living_record(&enc, &self.scope, &key, 2, at, slot + 100, &Self::record(owner), [seed; 24]).unwrap();
        let stmt = v2::locator_message(&self.scope, &self.top, &raw).unwrap();
        let paid = sign_lease_payment(&self.t, &self.payer, self.from, &stmt, key_of(&self.lease.treasury), self.lease.lamports, [seed; 32], slot + 50);
        let op = Op::Register {
            signature: hex::encode(mldsa_sign(owner, &registration_message(&self.scope, &raw), v2::OWNER_CONTEXT)),
            record: hex::encode(raw),
            attestation: Some(hex::encode(token.authorize(&stmt).unwrap())),
            lease_payment: Some(paid),
        };
        (key, op)
    }

    fn lamports(&self) -> i128 {
        net(&self.t.state.ledger.get(&self.from).unwrap().holds(), NATIVE)
    }

    /// Take these entries in, and have a member and Solana's reader check every claim of the batch.
    fn take(&mut self, entries: Vec<Entry>) -> (Vec<([u8; 32], names::Outcome)>, Assembled) {
        let count = entries.len();
        let start = self.t.state.ledger.inbox;
        let a = self.t.take(entries, vec![], &[]);
        assert_eq!(a.deposits.len(), count, "the draft discarded entries");
        assert_eq!(self.t.state.ledger.inbox, start + count as u64);
        assert!(OnL1::of(&self.t.member, a.batch.claims(), &a.proofs).unwrap().is_none());
        all_shown(&mut self.t.member, a.batch.claims(), &a.proofs).unwrap();
        let again = DeskState::from_bytes(&self.t.member, &self.t.state.to_bytes()).unwrap();
        assert_eq!(again.to_bytes(), self.t.state.to_bytes());
        (names_of(&a.data).unwrap().ordered, a)
    }
}

/// A manifest and its parts can exceed the step room. Deliver every part
/// except the last in fitting prefixes. Finish several uploads together by
/// passing their returned entries to the same batch.
pub(in crate::book::tests) fn pending(t: &mut Two, mut parts: Vec<Entry>) -> Entry {
    let last = parts.pop().unwrap();
    let mut rest = parts.as_slice();
    while !rest.is_empty() {
        let n = fitting(t, rest);
        let start = t.state.ledger.inbox;
        let a = t.unproved(rest[..n].to_vec(), vec![]);
        assert_eq!(t.state.ledger.inbox, start + n as u64);
        assert!(names_of(&a.data).unwrap().ordered.is_empty());
        assert!(a.exits.is_empty() && a.batch.claims().is_empty());
        rest = &rest[n..];
    }
    last
}

/// Find a nonempty prefix as the sequencer does. An error other than a
/// capacity limit is a test failure, even if a smaller draft would work.
fn fitting(t: &mut Two, rest: &[Entry]) -> usize {
    let (mut n, mut over) = (0, rest.len() + 1);
    while over - n > 1 {
        let mid = n + (over - n) / 2;
        match Draft::new(&mut t.sequencer, &t.state, &rest[..mid]) {
            Ok(_) => n = mid,
            Err(e) if e.contains(NO_ROOM) => over = mid,
            Err(e) => panic!("{mid} of {} entries: {e}", rest.len()),
        }
    }
    assert_ne!(n, 0, "no batch takes the next entry");
    n
}

type Digest50 = [u8; 50];

/// An upload as entries of Solana's inbox, none of which brings a lamport.
fn posted(op: &Op) -> ([u8; 32], Vec<Entry>) {
    let (id, parts) = upload(&op.encode()).unwrap();
    let entry = |brings: Vec<u8>| {
        let what = dsig_solana_wire::claim_run::dg(&HostKeccak256.keccak256_slices(&[b"SSQPLD01", &brings]));
        Entry { of: Deposit { asset: NATIVE, amount: 0, to: solana_key(&[8; 32]), kind: KIND_SEAL, back: [8; 32], what }, brings }
    };
    (id, parts.into_iter().map(entry).collect())
}

/// A free name and a leased one, sent to Solana's inbox and to no node, are registered. The lease goes from the payer's account to the treasury in the batch that registers the name.
#[test]
fn a_name_that_solanas_inbox_ordered_is_registered_under_proof() {
    let mut f = Forced::new();
    let owner = owner_key(11);
    let (free, op) = f.scoped(&owner, "pay", 0);
    let (id, entries) = posted(&op);
    let last = pending(&mut f.t, entries);
    let (ordered, a) = f.take(vec![last]);
    assert_eq!(ordered, [(id, names::Outcome::Done)]);
    assert!(!a.batch.claims().is_empty());
    assert_eq!(f.t.state.names.v2.machine.entry(&free).unwrap().owner_pin, owner_pin(&owner));
    assert!(a.exits.is_empty());

    // Its owner signed for a later record slot than the next one, not knowing who comes first.
    let (leased, op) = f.global(&owner, "alice", 5, 1);
    let (id, entries) = posted(&op);
    let last = pending(&mut f.t, entries);
    let (ordered, a) = f.take(vec![last]);
    assert_eq!(ordered, [(id, names::Outcome::Done)]);
    assert!(!a.batch.claims().is_empty());
    assert_eq!(f.t.state.names.v2.machine.entry(&leased).unwrap().owner_pin, owner_pin(&owner));
    assert_eq!(f.lamports(), i128::from(FUNDS - f.lease.lamports));
    assert_eq!(a.exits.iter().map(|x| (x.recipient, x.amount)).collect::<Vec<_>>(), [(f.lease.treasury, f.lease.lamports)]);
}

/// What is taken, damaged or unpaid registers nothing, costs nothing, and the names behind it in the same batch are registered.
#[test]
fn an_upload_that_registers_no_name_costs_nothing_and_stops_nothing() {
    let mut f = Forced::new();
    let (first, second) = (owner_key(11), owner_key(12));
    let (key, op) = f.global(&first, "alice", 0, 1);
    let (id, entries) = posted(&op);
    let last = pending(&mut f.t, entries);
    assert_eq!(f.take(vec![last]).0, [(id, names::Outcome::Done)]);
    assert_eq!(f.lamports(), i128::from(FUNDS - f.lease.lamports));
    let (had, nonce) = (f.lamports(), f.t.state.ledger.get(&f.from).unwrap().as_vk().unwrap().nonce);

    // Somebody else's name; a signature with one bit changed; a lease that nobody signed for; and a free name after them.
    let (_, taken) = f.global(&second, "alice", 1, 2);
    let (_, bad) = f.scoped(&second, "bad", 1);
    let Op::Register { record, signature, attestation, .. } = bad else { unreachable!() };
    let mut signature = hex::decode(signature).unwrap();
    signature[2_000] ^= 1;
    let bad = Op::Register { record, signature: hex::encode(signature), attestation, lease_payment: None };
    let (_, unpaid) = f.global(&second, "bob", 1, 3);
    let Op::Register { record, signature, attestation, .. } = unpaid else { unreachable!() };
    let unpaid = Op::Register { record, signature, attestation, lease_payment: None };
    let (good_key, good) = f.scoped(&second, "good", 1);
    let sent: Vec<_> = [&taken, &bad, &unpaid, &good].map(posted).into();
    let ids: Vec<_> = sent.iter().map(|s| s.0).collect();
    let last = sent.into_iter().map(|(_, parts)| pending(&mut f.t, parts)).collect();
    let (ordered, a) = f.take(last);
    use names::Outcome::{Done, Refused, Taken};
    assert_eq!(ordered, ids.into_iter().zip([Taken, Refused, Refused, Done]).collect::<Vec<_>>());
    assert!(a.exits.is_empty());
    assert_eq!((f.lamports(), f.t.state.ledger.get(&f.from).unwrap().as_vk().unwrap().nonce), (had, nonce));
    let machine = &f.t.state.names.v2.machine;
    assert_eq!(machine.entry(&key).unwrap().owner_pin, owner_pin(&first));
    assert_eq!(machine.entry(&good_key).unwrap().owner_pin, owner_pin(&second));
    assert_eq!(machine.len(), 2);

    // A free name that is somebody's is refused with a receipt in the directory, which is a claim too.
    let (again_key, again) = f.scoped(&second, "good", 2);
    assert_eq!(again_key, good_key);
    let (id, entries) = posted(&again);
    let (ordered, a) = f.take(entries);
    assert_eq!(ordered, [(id, Taken)]);
    assert!(!a.batch.claims().is_empty());
    assert!(a.exits.is_empty());
    assert_eq!(f.t.state.names.v2.machine.receipts().len(), 1);
}

/// Whoever makes a batch cannot have a name refused by filling the batch before it: such a batch is none, and one of fewer entries registers the name.
#[test]
fn a_crowded_batch_is_no_refusal() {
    let mut f = Forced::new();
    let sent: Vec<_> = (0..12).map(|i| posted(&f.scoped(&owner_key(20 + i), "pay", u64::from(i)).1)).collect();
    let entries: Vec<Entry> = sent.iter().flat_map(|s| s.1.clone()).collect();
    let mut answered = Vec::new();
    let (mut took, mut batches) = (0, 0);
    while took < entries.len() {
        let rest = &entries[took..];
        let n = fitting(&mut f.t, rest);
        batches += 1;
        let (ordered, _) = f.take(rest[..n].to_vec());
        assert!(ordered.iter().all(|o| o.1 == names::Outcome::Done), "{ordered:?}");
        answered.extend(ordered);
        took += n;
    }
    assert_eq!(answered, sent.iter().map(|(id, _)| (*id, names::Outcome::Done)).collect::<Vec<_>>());
    assert_eq!(f.t.state.names.v2.machine.len(), 12);
    assert!(batches > 1, "the batch was not crowded");
}

/// Open the escrow witness from complete v3 records. No name, certificate,
/// price, or alleged reason supplied beside the payload is trusted.
#[test]
fn custody_upload_opens_the_exact_paid_record_and_bad_certificate() {
    use dsig_solana_wire::bridge_vault::{InboxRecordV3, INBOX_KIND_DEPOSIT, inbox_chain_link_v3, inbox_payload_hash_v3};
    use dsig_binfield::BinZkProfile;
    use v2::answer::NativeSlice;
    use step::closed::custody::{answered::{DirectoryOpening, advance}, decision::Reason};
    let f = Forced::new();
    let owner = owner_key(21);
    let (key, mut op) = f.global(&owner, "alice", 0, 1);
    let state = &f.t.state;
    let env = &f.t.member.bound_names;
    let d = &state.names.v2;
    let before = DirectoryOpening {
        directory: &d.machine,
        meta: d.bound_meta(),
        frame: env.frame(&state.names, &state.studio),
    };
    let post = |op: &Op| {
        let (id, parts) = upload(&op.encode()).unwrap();
        let mut posted: Vec<_> = (state.ledger.inbox..).zip(parts).map(|(seq, body)| {
            let r = InboxRecordV3 {
                seq, posted_slot: 44, mint: [0; 32], amount: 0, refund_to: [17; 32],
                l2_recipient: oblivious_naming::ledger::ACCOUNT, kind: INBOX_KIND_DEPOSIT, decimals: 0,
                payload_hash: inbox_payload_hash_v3(&HostKeccak256, &body), chain: [0; 32],
            };
            (r, body)
        }).collect();
        posted.last_mut().unwrap().0.amount = f.lease.lamports;
        let mut chain = state.inbox_chain;
        for (r, _) in &mut posted {
            chain = inbox_chain_link_v3(
                &HostKeccak256, &chain, r.seq, r.posted_slot, &r.mint, r.amount, &r.refund_to,
                &r.l2_recipient, r.kind, r.decimals, &r.payload_hash,
            );
            r.chain = chain;
        }
        (id, posted)
    };
    let open = |items: &[(InboxRecordV3, Vec<u8>)]| v2::answer::open(env, &state.names, &state.ledger, before, &[], items);
    // Already carrying escrow, an upload cannot spend a payer's signature too.
    assert!(open(&post(&op).1).is_err());
    let Op::Register { lease_payment, .. } = &mut op else { unreachable!() };
    *lease_payment = None;
    let (id, mut sent) = post(&op);
    let got = open(&sent).unwrap();
    assert_eq!(got.id, id);
    assert!(got.answer.refusal.is_none());
    assert_eq!(got.answer.directory.entry(&key).unwrap().owner_pin, owner_pin(&owner));
    let paid = got.answer.exit.unwrap();
    assert_eq!((paid.recipient, paid.amount), (f.lease.treasury, f.lease.lamports));
    assert_eq!(got.answer.meta.mail_count, 1);
    assert_eq!(got.answer.meta.mail_root, advance(step::ZERO, &sent.iter().map(|s| s.0.clone()).collect::<Vec<_>>()));
    // The reader has its own profile and ledger. The native claim pays
    // once from the final inbox entry, with no debit of the local payer.
    let slice = NativeSlice {
        env: &f.t.sequencer, state, before, history: &[], current: &sent, end_chain: sent.last().unwrap().0.chain,
    };
    let input = slice.input().unwrap();
    assert_eq!((input.id, input.profile), (id, f.t.member.profile()));
    assert_eq!(input.operation, op.encode());
    assert_eq!(input.record, got.record);
    // The exact lowercase serde form and the two independent wire
    // authorizations modeled by DirectoryEditChild.RegistrationUpload.
    let Op::Register { signature, attestation: Some(token), .. } = &op else { unreachable!() };
    let encoded = format!(
        r#"DRGNAM02{{"op":"register","record":"{}","signature":"{signature}","attestation":"{token}"}}"#,
        hex::encode(&input.record),
    );
    assert_eq!(input.operation, encoded.as_bytes());
    assert_eq!(input.registration.ciphertext_digest, dsig_realcrypto::sha256::sha256(&input.record));
    assert_eq!(input.certificate, od::NotarylessJudge::encode_global_handle(&hex::decode(token).unwrap()));
    assert_eq!(input.statement, v2::locator_message(&f.scope, &f.top, &got.record).unwrap());
    assert_eq!(input.exit, Some(paid));
    let reader = NativeSlice { env: &f.t.member, ..slice };
    let (checked, draft) = reader.replay(&input).unwrap();
    assert!(checked.refusal.is_none());
    assert_eq!(draft.claims(), std::slice::from_ref(&input.claim));
    assert_eq!(draft.deposits().len(), sent.len());
    assert_eq!(draft.exits().len(), 1);
    assert_eq!((draft.exits()[0].to, draft.exits()[0].n), (key_of(&paid.recipient), paid.amount));
    assert_eq!(draft.ledger().vault, state.ledger.vault);
    assert_eq!(draft.ledger().inbox, input.deposit.seq + 1);
    assert_eq!(input.salt, got.answer.meta.mail_root);
    assert_eq!(net(&draft.ledger().get(&f.from).unwrap().holds(), NATIVE), i128::from(FUNDS));
    assert!(draft.ledger().is_done(&checked.transaction().unwrap().digest()));
    let changed = |mut other: v2::answer::NativeInput, edit: fn(&mut v2::answer::NativeInput)| {
        edit(&mut other);
        assert!(reader.replay(&other).is_err());
    };
    changed(input.clone(), |i| i.instance[0] ^= 1);
    changed(input.clone(), |i| i.id[0] ^= 1);
    changed(input.clone(), |i| i.operation.push(b' '));
    changed(input.clone(), |i| i.record[12] ^= 1);
    changed(input.clone(), |i| i.registration.owner_pin[0] ^= 1);
    changed(input.clone(), |i| i.certificate[2000] ^= 1);
    changed(input.clone(), |i| i.statement[0] ^= 1);
    changed(input.clone(), |i| i.profile = match i.profile {
        BinZkProfile::Standard128 => BinZkProfile::Everyday80,
        _ => BinZkProfile::Standard128,
    });
    changed(input.clone(), |i| i.deposit.refund_to[0] ^= 1);
    changed(input.clone(), |i| i.exit.as_mut().unwrap().recipient[0] ^= 1);
    changed(input.clone(), |i| i.exit.as_mut().unwrap().amount += 1);
    changed(input.clone(), |i| i.salt[0] ^= 1);
    changed(input.clone(), |i| {
        let step::claims::Claim::Leg { tx, .. } = &mut i.claim else { panic!("missing payment leg") };
        tx[0] ^= 1;
    });
    let mut other_chain = reader.end_chain;
    other_chain[0] ^= 1;
    assert!(NativeSlice { end_chain: other_chain, ..reader }.replay(&input).is_err());
    let mut wrong_payment = sent.clone();
    wrong_payment.last_mut().unwrap().0.refund_to[0] ^= 1;
    assert!(NativeSlice { current: &wrong_payment, ..reader }.input().is_err());
    assert!(open(&sent[1..]).is_err());
    sent[1].1[0] ^= 1;
    assert!(open(&sent).is_err());
    sent[1].1[0] ^= 1;
    sent.swap(1, 2);
    assert!(open(&sent).is_err());

    let Op::Register { attestation: Some(token), .. } = &mut op else { unreachable!() };
    let mut bytes = hex::decode(&*token).unwrap();
    bytes[2_000] ^= 1;
    *token = hex::encode(bytes);
    let (_, refused) = post(&op);
    let refusal = NativeSlice {
        env: &f.t.member, state, before, history: &[], current: &refused, end_chain: refused.last().unwrap().0.chain,
    };
    let returned = refusal.input().unwrap();
    assert!(refusal.replay(&input).is_err());
    let (bad, refund_batch) = refusal.replay(&returned).unwrap();
    assert_ne!(returned.salt, input.salt);
    assert_ne!(returned.claim, input.claim);
    assert_eq!(refund_batch.exits()[0].to, key_of(&returned.deposit.refund_to));
    assert!(matches!(bad.refusal, Some(Reason::Certificate(
        step::closed::custody::decision::BadCertificate::Primary(_)
    ))));
    assert!(bad.directory.entry(&key).is_none());
    let refund = bad.exit.unwrap();
    assert_eq!((refund.recipient, refund.amount), ([17; 32], f.lease.lamports));
    assert_eq!(f.lamports(), i128::from(FUNDS));
}
