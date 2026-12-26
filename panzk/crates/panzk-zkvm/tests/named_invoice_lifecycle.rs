// SPDX-License-Identifier: AGPL-3.0-or-later
//! Follow two signed bills from a scoped name to the recipient's exact note openings.

use dark_pouw::{stream_reinspire::BsgsSubringConfig, xof::SeedSource};
use dregg_authmesh::Mldsa44Keyring;
use dregg_onion::hornet::AffineSurbMode;
use dreggference_wire::pool5::DrgPool5Note;
use dsig_realcrypto::{
    mlkem_diversified::Wallet,
    mlkem1024::MlKem1024DecapsKey,
    pq_multikey_fmd::{
        FmdTag, MultiKeyFmdPublicKey, MultiKeyFmdSecret, SHIELDED_PAY_GAMMAS, ServerDetectionKey, note_flag_seed,
        payment_digest,
    },
};
use oblivious_naming::{
    EpochPirClient, EpochPirMirror, NamingRecord, NamingScopeMode, ObliviousDirectory, ObliviousLookupResult,
    Solana2Endpoints, pinned_principal,
    vpir::{EpochContext, VpirActiveClient, VpirCompactMirror, VpirLookupOutcome, VpirSnapshot},
};
use panzk_passkey::prf_custody::{
    FaceIdPrfCustody, NoteDiscoveryEnvelope, PrfDirectoryEntry, seal_note_discovery_with_fixed_seed_for_testing,
};
use panzk_zkvm::solana_squared::{
    NATIVE,
    evm_onboarding::{Plan, memo_digest},
    named_crosschain_invoice::{DirectoryLookup, NamedCrosschainInvoice, Refused, Request, Route},
    shielded_note::{Hash, bytes, pay_to},
};

const BILLING: Hash = [1; 32];
const EXPIRY: u64 = 1_800_000_000;
const NOTES: [u64; 4] = [7; 4];

#[test]
fn named_eth_and_base_invoices_open_only_the_recipients_notes() {
    let custody = FaceIdPrfCustody::from_prf_secret([2; 32]).unwrap();
    let wallet = Wallet::from_seed(&[3; 32], &custody.pk_prf());
    let address = wallet.address(&wallet.index(&[4; 8]));
    let pin = NamedCrosschainInvoice::principal_pin(&BILLING);
    let reader = MlKem1024DecapsKey::keygen_from_seed(&[5; 32], &[6; 32]);
    let reader_key = reader.to_bytes();
    let mode = NamingScopeMode::ScopedPublic { owner_root: pin, label: "pay".into() };
    let record = NamingRecord {
        ek_mlkem1024: address.ek().try_into().unwrap(),
        pk_prf: custody.pk_prf(),
        onion_intro_surb: vec![],
        onion_surb_mode: AffineSurbMode::SingleMac,
        owner_cap_commit: pin,
        lease_era: 8,
        record_seq: 0,
        solana2: Some(Solana2Endpoints { account: [8; 32], solana: [9; 32], payment_index: address.index() }),
    };
    let mut directory = ObliviousDirectory::new([10; 32], 8, 16).unwrap();
    // Registration randomizes the sealed row internally. Only the authenticated plaintext
    // and epoch enter the deterministic payment fixtures.
    let (slot, _) =
        directory.register_scoped_public(&pin, "pay", pin, reader.encapsulation_key(), &record, [11; 32]).unwrap();
    let root = directory.finalize_epoch(5).unwrap();
    let cfg = BsgsSubringConfig::everyday80();
    let entropy = SeedSource::FixedForBenchmark(b"named-invoice-lifecycle");
    let mirror = EpochPirMirror::compile_snapshot_for_testing(&directory, cfg, 3, [12; 32], &entropy).unwrap();
    let mut client = EpochPirClient::new_for_testing(cfg, [12; 32], &entropy).unwrap();
    let (gap, records) = mirror.prestage_client(&client).unwrap();
    let lookup = client.lookup_mode(&mirror, &gap, &records, &root, &mode, Some(&reader_key)).unwrap();
    let ObliviousLookupResult::Found(found) = lookup else { panic!("missing pay endpoint") };
    assert_eq!(found.slot_idx, slot);
    assert_eq!(found.name_key, mode.derive_name_key().unwrap());
    assert_eq!(found.record, record);
    let resolved = found.record.payment_address().unwrap();
    assert!(resolved == address);
    // The authenticated compact reader and the invoice compiler must agree on the same row.
    let context = EpochContext { queue_head: [0; 50], toprf_key_commit: [0; 50], batch_seq: 0 };
    let snapshot = VpirSnapshot::from_directory(&directory, context).unwrap();
    let state = snapshot.dir_state_commit().unwrap();
    let compact = VpirCompactMirror::compile(&snapshot).unwrap();
    let mut active = VpirActiveClient::new(&snapshot, &root, &state).unwrap();
    assert_eq!(
        active.lookup_scoped(&compact, &root, &state, &mode, Some(&reader_key)).unwrap(),
        VpirLookupOutcome::Found {
            slot_idx: slot,
            name_key: found.name_key,
            owner_auth_root: found.owner_auth_root,
            record: found.record.clone(),
        }
    );

    let mut verify = |bill: &NamedCrosschainInvoice, expected: &Request, era| {
        bill.compile_with_directory(
            expected,
            EXPIRY - 1,
            DirectoryLookup {
                client: &mut client,
                mirror: &mirror,
                gap: &gap,
                records: &records,
                checkpoint: &root,
                mode: &mode,
                reader: Some(&reader_key),
                owner: pin,
                era,
            },
        )
    };
    let mut ring = Mldsa44Keyring::new();
    let bills = [(1, 8453, 20), (8453, 1, 21)].map(|(chain, other_chain, nonce)| {
        let route = Route {
            src_chain_id: chain,
            escrow: [13; 20],
            gate: [14; 20],
            program: [15; 32],
            genesis: [16; 32],
            vault: [17; 32],
            notes: NOTES,
        };
        let expected = Request {
            name_key: found.name_key,
            principal_pin: pin,
            min_record_seq: found.record.record_seq,
            route,
            token: [0; 20],
            amount: 2_000_000,
            maker: [18; 20],
            lamports: 1_000_000,
            fee: 5_000,
            back: found.record.solana2.unwrap().solana,
            expiry: EXPIRY,
            nullifier: [nonce; 32],
        };
        let bill = NamedCrosschainInvoice::issue(expected, &resolved, &BILLING, &[nonce + 10; 32]).unwrap();
        assert_eq!(found.enroll(&mut ring, &bill.public_key).unwrap(), pinned_principal(&pin));
        let (compiled, seq) = verify(&bill, &expected, 7).unwrap();
        assert_eq!(seq, expected.min_record_seq);
        assert_eq!(compiled.route(), &route);
        let wire = compiled.plan().gasless_order(chain, &route.escrow).unwrap();
        let (plan, origin, escrow) = Plan::read_gasless(&wire).unwrap();
        assert_eq!((plan, origin, escrow), (*compiled.plan(), chain, route.escrow));
        assert_eq!(plan.maker, expected.maker);
        assert_eq!(plan.wei, expected.amount);
        assert_eq!(plan.expiry, expected.expiry);
        assert_eq!(plan.nullifier, expected.nullifier);
        assert_eq!(plan.invoice.back, expected.back);
        let note_box = compiled.note_box();
        assert_eq!(plan.is_for_box(NOTES, expected.fee), Some(*note_box));
        assert_eq!(plan.invoice.amount, expected.lamports + expected.fee);
        assert_eq!(plan.note, bill.note.commitment());
        assert_eq!(plan.memo, memo_digest(&bill.record.kem[..], &bill.record.body));
        assert_ne!(plan.memo, [0; 32]);
        assert!(note_box.accepts_record(Some(&bill.record)));
        assert!(!note_box.accepts_record(None));

        let other = Request { route: Route { src_chain_id: other_chain, ..route }, ..expected };
        assert_eq!(bill.compile(&other, EXPIRY - 1), Err(Refused::Request));
        let mut relabeled = bill.clone();
        relabeled.request = other;
        assert_eq!(relabeled.compile(&other, EXPIRY - 1), Err(Refused::Signature));
        assert_eq!(bill.compile(&expected, EXPIRY), Err(Refused::Expired));
        (bill, *note_box)
    });

    let [(eth, eth_box), (base, base_box)] = &bills;
    assert_ne!(eth_box.note, base_box.note);
    assert!(!eth_box.accepts_record(Some(&base.record)));
    let mut swapped = base.clone();
    swapped.record = eth.record.clone();
    assert_eq!(swapped.compile(&base.request, EXPIRY - 1), Err(Refused::Recipient));
    // Keep the right commitment so only the memo distinguishes the wrong ciphertext.
    swapped.record.cm = base.record.cm;
    assert!(!base_box.accepts_record(Some(&swapped.record)));
    assert_eq!(swapped.compile(&base.request, EXPIRY - 1), Err(Refused::Signature));
    assert!(swapped.record.open(&wallet, custody.sk_spend()).is_none());

    // Sign a valid request for the next sequence so only the live directory can refuse it.
    let next = Request { min_record_seq: 1, nullifier: [22; 32], ..eth.request };
    let future = NamedCrosschainInvoice::issue(next, &address, &BILLING, &[32; 32]).unwrap();
    future.compile(&next, EXPIRY - 1).unwrap();
    assert_eq!(verify(&future, &next, 7), Err(Refused::Directory));
    assert_eq!(verify(eth, &eth.request, record.lease_era), Err(Refused::Directory));

    // DRGDISC2 and the diversified invoice record have distinct KEM keys and the same spender.
    let entry = custody.directory_entry();
    entry.verify().unwrap();
    assert_eq!(entry.pk_prf, found.record.pk_prf);
    let secret = MultiKeyFmdSecret::from_seed(&[33; 32], &SHIELDED_PAY_GAMMAS).unwrap();
    let published = secret.public_key();
    let public = resolve_discovery(&root, found.record.owner_cap_commit, &entry, &published);
    let opened = scan_payments(root.epoch, &secret, &public, &entry, &custody, [eth.note, base.note]);
    assert_eq!(opened, [(0, eth.note), (64, base.note)]);
    for ((_, note), (bill, note_box)) in opened.iter().zip(&bills) {
        let owned = bill.record.open(&wallet, custody.sk_spend()).unwrap();
        assert_eq!(owned.note, *note);
        assert_eq!(owned.guard, wallet.guardian_root(&address.index()));
        assert_eq!(note.commitment(), note_box.note);
    }
}

// The scoped directory holds the diversified invoice address. The living record for
// the same pin routes DRGDISC2 delivery and authenticates the epoch's full FMD key.
fn resolve_discovery(
    root: &oblivious_naming::DirectoryRoot,
    pin: Hash,
    entry: &PrfDirectoryEntry,
    published: &MultiKeyFmdPublicKey,
) -> MultiKeyFmdPublicKey {
    use oblivious_naming::{
        living::{LivingPrincipalRecord, NameLocator, RoutedCapSlot, ZookoNameResolver},
        toprf::{RateIssuer, RateTokenAdmission, ToprfCommitteeSetup},
        vpir::{COMPACT_RECORD_ROW_BYTES, CapabilityBlobStore, CompactRecordHeaderRow, seal_living_record},
    };

    let locator = NameLocator::GlobalHandle { handle: "alice".into() };
    let committee = ToprfCommitteeSetup::deal_deterministic(root.epoch, 2, 3, &[38; 32]).unwrap();
    let issuer = RateIssuer::new([39; 32]);
    let mut admission = RateTokenAdmission::new(root.epoch, issuer.issuer_pin());
    let mut derive = |seats: [usize; 2], seed: u8| {
        let quorum = seats.map(|i| &committee.seats[i]);
        let ticket = issuer.issue(root.epoch, &seats.map(|i| i as u16), [seed; 32]).unwrap();
        locator.derive_keys_with_toprf(&committee.public, &quorum, &mut admission, ticket, &[seed + 2; 32]).unwrap()
    };
    let (name, write_key) = derive([0, 1], 71);
    let mut store = CapabilityBlobStore::new();
    let living = LivingPrincipalRecord {
        record_seq: 1,
        principal_pin: pin,
        edge_label: None,
        slots: vec![RoutedCapSlot::ShieldedPay {
            mlkem1024_ek_digest: store.put(entry.ek_1024.to_vec()),
            fmd_detect_tag: published.fmd_detect_tag(),
            pool_home: bytes(&NOTES),
        }],
    };
    let scope = &root.directory_scope;
    let sealed = seal_living_record(&write_key, scope, &name, 2, 0, 8, &living, [75; 24]).unwrap();
    let (header, blob) = sealed.split_at(COMPACT_RECORD_ROW_BYTES);
    let row = CompactRecordHeaderRow::from_bytes(header).unwrap();
    let (requested, read_key) = derive([1, 2], 72);
    assert_eq!(row.name_key, requested);
    let stale = CompactRecordHeaderRow { record_seq: 0, ..row };
    assert!(stale.open_living(blob, &read_key, scope).is_err());
    let opened = row.open_living(blob, &read_key, scope).unwrap();
    let mut resolver = ZookoNameResolver::new();
    resolver.register_directory_record("@alice", row.owner_principal_commit, opened).unwrap();
    let endpoint = resolver.resolve_hierarchical_slot("@alice/pay", 0).unwrap();
    assert_eq!(endpoint.leaf_principal, pin);
    let RoutedCapSlot::ShieldedPay { mlkem1024_ek_digest, fmd_detect_tag, pool_home } = endpoint.slot else {
        panic!("expected a shielded payment route");
    };
    assert_eq!(pool_home, bytes(&NOTES));
    assert_eq!(store.get_verified(&mlkem1024_ek_digest).unwrap(), entry.ek_1024);
    MultiKeyFmdPublicKey::from_bytes(&published.to_bytes(), &fmd_detect_tag).unwrap()
}

fn scan_payments(
    epoch: u64,
    secret: &MultiKeyFmdSecret,
    public: &MultiKeyFmdPublicKey,
    entry: &PrfDirectoryEntry,
    custody: &FaceIdPrfCustody,
    notes: [DrgPool5Note; 2],
) -> Vec<(usize, DrgPool5Note)> {
    let bob = FaceIdPrfCustody::from_prf_secret([34; 32]).unwrap();
    let foreign = bob.directory_entry();
    let wallet = Wallet::from_seed(&[35; 32], &foreign.pk_prf);
    let address = wallet.address(&wallet.index(&[36; 8]));
    let other = MultiKeyFmdSecret::from_seed(&[37; 32], &SHIELDED_PAY_GAMMAS).unwrap().public_key();
    assert!(MultiKeyFmdPublicKey::from_bytes(&other.to_bytes(), &public.fmd_detect_tag()).is_none());

    let mut frames = Vec::new();
    let mut flags = Vec::new();
    let mut snapshot = blake3::Hasher::new();
    for i in 0..=64u8 {
        let (recipient, note) = match i {
            0 => (entry, notes[0]),
            64 => (entry, notes[1]),
            _ => (&foreign, pay_to(&address, NATIVE, 1_000_000, &[40 + i; 32]).unwrap().0),
        };
        let frame = seal_note_discovery_with_fixed_seed_for_testing(
            &recipient.ek_1024,
            &recipient.dir_id,
            &note.preimage(),
            &[110 + i; 32],
        )
        .unwrap()
        .encode()
        .unwrap();
        // Force one false candidate at the word boundary by flagging Bob's frame for Alice.
        let key = if matches!(i, 0 | 63 | 64) { public } else { &other };
        let digest = payment_digest(&bytes(&NOTES), epoch, &frame);
        // The flag's seed is of the note that the frame encrypts: whoever opens the frame recomputes the flag.
        let flag = FmdTag::flag_with_seed(key, &digest, &note_flag_seed(&note.preimage())).to_bytes();
        snapshot.update(&digest).update(&flag);
        flags.push((FmdTag::from_bytes(&flag).unwrap(), digest));
        frames.push(frame);
    }
    let snapshot = *snapshot.finalize().as_bytes();
    let replies: Vec<_> = (0..SHIELDED_PAY_GAMMAS.len())
        .rev()
        .map(|i| {
            let key = secret.detection_key(i).unwrap().to_bytes();
            let mirror = ServerDetectionKey::from_bytes(&key[..]).unwrap();
            mirror.scan_epoch(snapshot, flags.iter().map(|(flag, digest)| (flag, digest))).unwrap()
        })
        .collect();
    let count = frames.len();
    assert!(secret.intersect_epoch(&snapshot, count, &replies[1..]).is_none());
    assert!(secret.intersect_epoch(&snapshot, count - 1, &replies).is_none());
    let hits = secret.intersect_epoch(&snapshot, count, &replies).unwrap();
    // Exact candidates for this fixed traffic sample. Only opening authenticates ownership.
    assert_eq!(hits, [0, 63, 64]);
    hits.into_iter()
        .filter_map(|i| {
            let envelope = NoteDiscoveryEnvelope::decode(&frames[i]).unwrap();
            let plaintext = custody.open_note_discovery(&envelope).ok()?;
            // Before reacting to a hit: the posted flag is the one a sender of this note makes for this key and frame.
            let (flag, digest) = &flags[i];
            assert!(flag.verify_sender(public, digest, &note_flag_seed(plaintext.as_slice())));
            assert!(!flag.verify_sender(&other, digest, &note_flag_seed(plaintext.as_slice())));
            let note = DrgPool5Note::from_preimage(plaintext.as_slice().try_into().unwrap()).unwrap();
            Some((i, note))
        })
        .collect()
}
