//! Two distinct consumers of the same unmodified Dragon's Breath transport.
//! Test identities and a local ledger mirror. Neither the directory nor its
//! receipt attests to settlement. Only the encrypted objects travel over TCP.
#[allow(dead_code)]
#[path = "../examples/market_courier.rs"]
mod courier;
#[path = "../support/observer.rs"]
mod observer;
#[path = "support/watch_authority.rs"]
mod watch_authority;
use dragons_breath_condenser::{
    dead_drop::{os_rng, Board, EpochBoardManager, SLOT_HEADER},
    dead_drop_net::{
        pickup_dpf_tcp, rollover_replicated_with_admin_token, submit, unseal, Replica,
        ReplicaTokens, Ticket, SEAL_OVERHEAD,
    },
};
use dreggference_sdk::delegated_watch::{DelegatedWatch, OBSERVE, REQUEST_COLLECTION};
use dreggference_sdk::{
    dreggfi_router::{
        seal_dreggfi_joinsplit_memo, ChainDomain, ChainShieldedPool, DreggFiClientWallet,
    },
    service_watch::{ServiceWatch, WatchAction},
};
use dreggference_wire::{
    pool5::{DrgPool5Note, SparsePool5Tree, POOL5_QUAD_DEPTH},
    pool5_discovery::{TREE_POOL5_L1, V3_FRAME_LEN},
    pool5_joinsplit::pool5_joinsplit_memo_hash,
    pool5_payword::ShieldedPayWordPayer,
};
use panzk_passkey::prf_custody::{FaceIdPrfCustody, NoteDiscoveryEnvelope};
use std::{
    net::{SocketAddr, TcpListener},
    sync::Arc,
    thread,
};
use watch_authority::{authority, delegate, now, setup, TARGET, WATCHER};

// Use one fixed size for both roles, including on the posting leg. Each
// recipient already knows the expected type and length from the agreement.
const SLOT: usize = (2 * V3_FRAME_LEN + SLOT_HEADER + SEAL_OVERHEAD).next_multiple_of(64);
const BODY: usize = SLOT - SLOT_HEADER - SEAL_OVERHEAD;
fn padded(object: &[u8]) -> [u8; BODY] {
    let mut bytes = [0; BODY];
    bytes[..object.len()].copy_from_slice(object);
    bytes
}
fn object(body: &[u8], expected: usize) -> Option<&[u8]> {
    if body.len() != BODY || body.get(expected..)?.iter().any(|&b| b != 0) {
        return None;
    }
    body.get(..expected)
}

fn wallet(id: u8) -> DreggFiClientWallet {
    DreggFiClientWallet::from_webauthn_prf([id; 32], None).unwrap()
}
fn replica(t: ReplicaTokens) -> (SocketAddr, Arc<Replica>) {
    let server = Replica::new(Board::new(7, 64, SLOT).unwrap(), None)
        .with_discovery(16, 4)
        .unwrap()
        .with_admin_tokens(t.admin, t.sync)
        .unwrap();
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    let server = Arc::new(server);
    let bg = server.clone();
    thread::spawn(move || bg.serve(listener).unwrap());
    (addr, server)
}

// The test controls the directory root and both custody fixtures. A
// production caller must authenticate these independently of the mirror.
fn address_watch_ticket<
    T,
    F: FnOnce(&dreggference_sdk::dreggfi_router::WalletPublicDescriptor) -> (Ticket, T),
>(
    post: F,
) -> (Vec<u8>, T) {
    use dark_pouw::{stream_reinspire::BsgsSubringConfig, xof::SeedSource};
    use dregg_onion::hornet::{AffineSurbMode, ClientCircuit, RelayNode, SURB_E2E_TAG_LEN};
    use dreggference_sdk::named_recipient::{ContactError, ContactPin, ContactResolver};
    use dreggference_sdk::oblivious_naming::{
        derive_owner_auth_root, EpochPirClient, EpochPirMirror, NamingRecord, NamingScopeMode,
        ObliviousDirectory, OnlinePirResolution, PetnameBook, SealedAddressDelivery,
        UnifiedAddressResolver,
    };
    let mut dir = ObliviousDirectory::new([61; 32], 8, 50).unwrap();
    let salt = [62; 32];
    let label = "watcher";
    let mode = NamingScopeMode::ScopedSecret {
        secret_salt: salt,
        label: label.into(),
    };
    let circuit = ClientCircuit::setup(
        &[
            RelayNode::new(100),
            RelayNode::new(101),
            RelayNode::new(102),
        ],
        199,
        1,
        0,
        100,
    )
    .unwrap();
    let (surb, _) =
        circuit.build_affine_surb_envelope(AffineSurbMode::SingleMac, 7, SURB_E2E_TAG_LEN + 64);
    let registry_owner = |seed| {
        let c = FaceIdPrfCustody::from_prf_secret([seed; 32]).unwrap();
        derive_owner_auth_root(c.sk_spend(), &[0; 32])
    };
    let receiver = wallet(55).descriptor();
    let record = NamingRecord {
        ek_mlkem1024: receiver.ek_1024,
        pk_prf: receiver.pk_prf,
        onion_intro_surb: surb.to_bytes(),
        onion_surb_mode: AffineSurbMode::SingleMac,
        owner_cap_commit: [63; 32],
        lease_era: 100,
        record_seq: 0,
        solana2: None,
    };
    dir.register_scoped_secret(&salt, label, registry_owner(55), &record, [64; 32])
        .unwrap();
    let trusted_root = dir.finalize_epoch(20).unwrap();
    let cfg = BsgsSubringConfig::everyday80();
    let crs = [65; 32];
    let mirror =
        EpochPirMirror::compile_snapshot(&dir, cfg, 3, crs, &SeedSource::OsEntropy).unwrap();
    let mut client = EpochPirClient::new(cfg, crs, &SeedSource::OsEntropy).unwrap();
    let (gap, records) = mirror.prestage_client(&client).unwrap();
    let mut resolve = |book: &mut PetnameBook, petname: &str, id, era| {
        ContactResolver::resolve_pinned_wallet(
            book,
            ContactPin {
                petname,
                dir_id: id,
                guardian_policy_root: [0; 32],
                directory_scope: [61; 32],
            },
            &mode,
            era,
            OnlinePirResolution {
                client: &mut client,
                mirror: &mirror,
                prestaged_gap: &gap,
                prestaged_record: &records,
                trusted_root: &trusted_root,
                scoped_public_reader: None,
            },
        )
    };
    let mut book = PetnameBook::new();
    book.pin_petname(
        "Keeper",
        registry_owner(56),
        mode.derive_name_key().unwrap(),
        None,
        0,
    )
    .unwrap();
    let (old, old_head) = book.snapshot().unwrap();
    let mut book = PetnameBook::restore(&old, old_head).unwrap();
    let id = receiver.dir_id;
    assert_eq!(
        resolve(&mut book, "Keeper", id, 20).unwrap_err(),
        ContactError::PinRejected
    );
    assert_eq!(
        resolve(&mut book, "Stranger", id, 20).unwrap_err(),
        ContactError::UnknownContact
    );
    assert_eq!(book.snapshot().unwrap().1, old_head);

    // Simulate explicit out-of-band confirmation, never automatic trust
    // in a directory reply that names a different owner.
    book.confirm_owner_rotation("Keeper", registry_owner(55), 0)
        .unwrap();
    let rotated = book.snapshot().unwrap().1;
    assert_eq!(
        resolve(&mut book, "Keeper", wallet(56).descriptor().dir_id, 20).unwrap_err(),
        ContactError::WrongKey
    );
    assert_eq!(
        resolve(&mut book, "Keeper", id, 100).unwrap_err(),
        ContactError::Expired
    );
    assert_eq!(book.snapshot().unwrap().1, rotated);
    let verified = resolve(&mut book, "Keeper", id, 20).unwrap();
    assert_eq!(verified, receiver);
    let (bytes, head) = book.snapshot().unwrap();
    assert!(PetnameBook::restore(&old, head).is_err());
    let mut book = PetnameBook::restore(&bytes, head).unwrap();
    assert_eq!(
        book.get_by_petname("Keeper")
            .unwrap()
            .unwrap()
            .last_verified_epoch,
        trusted_root.epoch
    );
    let (ticket, state) = post(&verified);
    let sealed = UnifiedAddressResolver::resolve_and_seal(
        &mut book,
        &mode,
        &ticket.to_bytes(),
        Some(OnlinePirResolution {
            client: &mut client,
            mirror: &mirror,
            prestaged_gap: &gap,
            prestaged_record: &records,
            trusted_root: &trusted_root,
            scoped_public_reader: None,
        }),
        None,
        None,
    )
    .unwrap();
    let SealedAddressDelivery::DirectoryHitDrgDisc2 {
        resolved,
        pinned_petname,
        wire_bytes,
        ..
    } = sealed
    else {
        panic!("expected a registered watcher")
    };
    assert_eq!(pinned_petname.as_deref(), Some("Keeper"));
    assert_eq!(resolved.record, record);
    (wire_bytes, state)
}

#[test]
fn frozen_pickup_preserves_wallet_and_watcher_checks() {
    let tokens = [1u8, 2].map(|i| ReplicaTokens {
        admin: [i; 32],
        sync: [i + 10; 32],
    });
    use dragons_breath_condenser::{
        dead_drop::{
            discovery::{bucket_rows, BushelDiscoveryDrop, DiscoveryNote},
            dpf_gen, xor_reconstruct,
        },
        dead_drop_net::DropDirectory,
    };
    let nodes = tokens.map(replica);
    let replicas = nodes.each_ref().map(|(addr, _)| *addr);
    let mut pool = ChainShieldedPool::new(
        ChainDomain::Solana {
            cluster_genesis: [1; 32],
            program_id: [2; 32],
            pool_id: [3; 32],
        },
        POOL5_QUAD_DEPTH,
    )
    .unwrap();
    let scope = pool.pool_scope();
    let asset = [6; 32];
    let secret = [7; 32];
    // Existing authenticated directional channels for the two wallet owners.
    let channel = |i: u8| BushelDiscoveryDrop::new(&[i; 32], b"market/settlement-to-owner/v1");
    let (mut host, sender) = setup();
    delegate(
        &mut host,
        &sender,
        TARGET,
        (1 << OBSERVE) | (1 << REQUEST_COLLECTION),
        499,
    );
    let backup = courier::PrivateDir::new(&std::env::temp_dir()).unwrap();
    let retained = backup.0.join("result");
    let publish_pair = |context, memo, pair: &[u8]| {
        let p = submit(replicas, &padded(pair)).unwrap();
        let epoch = p.receipt.epoch;
        let notice = DiscoveryNote::courier_ticket(context, memo, &p.to_bytes()).unwrap();
        for i in [11, 12] {
            let (buckets, row) = channel(i)
                .seal_row(epoch, 16, &notice, &mut os_rng())
                .unwrap();
            for (_, server) in &nodes {
                server
                    .directory_deposit_direct(DropDirectory::Notes, epoch, &buckets, &row)
                    .unwrap();
            }
        }
        epoch
    };
    let (terms, lease, watch_ticket, stale_pin, pin, cms, memo, mut controller, cap, delivery) = {
        let owners = [wallet(11).descriptor(), wallet(12).descriptor()];
        let mut payer = ShieldedPayWordPayer::new(
            [4; 32],
            scope,
            5,
            2,
            500,
            owners[0].owner_root,
            owners[1].owner_root,
        )
        .unwrap();
        let terms = *payer.terms();
        let note = terms.channel_note(asset, 10, &secret, [1; 24]);
        pool.deposit_note(note).unwrap();
        let mut watch = ServiceWatch::new(&pool, scope, terms, &note, 0, &secret, 400).unwrap();
        let (_, stale_pin) = watch.seal_for(&wallet(55).descriptor()).unwrap();
        watch
            .accept(&payer.issue_tick(3).unwrap().to_wire_bytes())
            .unwrap();
        let (watch_ticket, (controller, pin, cap)) = address_watch_ticket(|receiver| {
            let mut control =
                DelegatedWatch::new(watch, authority(&host), receiver.clone()).unwrap();
            let (ticket, pin, cap) = control
                .observe(&host, &pool, now(410), |observation| {
                    let ticket = submit(replicas, &padded(&observation.encrypted))
                        .map_err(|e| e.to_string())?;
                    Ok((ticket, observation.pin, observation.capability))
                })
                .unwrap();
            (ticket, (control, pin, cap))
        });
        let notes = [
            terms.payee_proceeds_note(asset, 6, [2; 24]),
            terms.payer_refund_note(asset, 4, [1; 24]),
        ];
        let frames = [0, 1].map(|i| {
            seal_dreggfi_joinsplit_memo(&owners[i], &scope, &notes, TREE_POOL5_L1, i as u8).unwrap()
        });
        let memo = pool5_joinsplit_memo_hash(&[&frames[0], &frames[1]]);
        let pair = frames.concat();
        // Archive the original application ciphertext independently of
        // the courier's temporary ticket and both recipients' caches.
        courier::write_private(&retained, &pair).unwrap();
        let context =
            dreggference_wire::receipt::sha256(&[b"market/outputs/v1", &scope, &note.commitment()]);
        assert_eq!(publish_pair(context, memo, &pair), 7);
        // An independent sealed ticket to the worker for the same pair.
        // Only the worker should receive its capability. Its expected digest
        // must arrive independently of either replica or ticket.
        assert_eq!(pair.len(), courier::MAX_RECORD);
        assert!(courier::publish(replicas, &owners[0], &[]).is_err());
        assert!(courier::publish(replicas, &owners[0], &vec![0; courier::MAX_RECORD + 1]).is_err());
        let delivery = (
            courier::publish(replicas, &owners[0], &pair).unwrap(),
            dreggference_wire::receipt::sha256(&[&pair]),
        );
        (
            terms,
            note.commitment(),
            watch_ticket,
            stale_pin,
            pin,
            notes.map(|n| n.commitment()),
            memo,
            controller,
            cap,
            delivery,
        )
    };
    let envelope = NoteDiscoveryEnvelope::decode(&watch_ticket).unwrap();
    let open = |seed| {
        FaceIdPrfCustody::from_prf_secret([seed; 32])
            .unwrap()
            .open_note_discovery(&envelope)
    };
    assert!(open(56).is_err());
    let ticket = Ticket::from_bytes(&open(55).unwrap()).unwrap();
    let get = |t: &Ticket| pickup_dpf_tcp(replicas, &t.receipt, &mut os_rng());
    assert!(get(&ticket).is_err());
    let roll = || rollover_replicated_with_admin_token(replicas, &tokens).unwrap();
    roll();
    let sealed = get(&ticket).unwrap();
    let epoch = ticket.receipt.epoch;
    assert!(unseal(&ticket.key, epoch + 1, &sealed).is_err());
    assert_eq!(sealed.len(), SLOT - SLOT_HEADER);
    let body = unseal(&ticket.key, epoch, &sealed).unwrap();
    let recovered = object(&body, NoteDiscoveryEnvelope::STANDARD_BUCKET_WIRE_BYTES).unwrap();
    let resume = |id, p| {
        ServiceWatch::resume(
            &pool,
            410,
            terms,
            &FaceIdPrfCustody::from_prf_secret([id; 32]).unwrap(),
            recovered,
            p,
        )
    };
    assert!(resume(56, pin).is_err());
    assert!(resume(55, stale_pin).is_err());
    assert_eq!(
        resume(55, pin).unwrap().plan(&pool, 410).unwrap(),
        WatchAction::Collect {
            ticks: 3,
            amount: 6
        }
    );

    // Opening the envelope grants no authority. Check the watcher's
    // independent response against the outstanding call and current grant.
    let message = authority(&host).collection_message(&cap, &pin);
    let tag = sender.tag(WATCHER, &message).unwrap();
    assert_eq!(
        controller
            .schedule(&mut host, &pool, now(410), &tag)
            .unwrap(),
        WatchAction::Collect {
            ticks: 3,
            amount: 6
        }
    );
    assert!(controller
        .schedule(&mut host, &pool, now(410), &tag)
        .is_err());
    // The worker decides whether to collect. Simulate only the resulting
    // ordered public appends, including a competing append after sealing.
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
    let other = DrgPool5Note::standard(asset, 1, [9; 32], [10; 24]);
    for cm in [lease, other.commitment(), cms[0], cms[1]] {
        tree.insert(cm).unwrap();
    }
    let context = dreggference_wire::receipt::sha256(&[b"market/outputs/v1", &scope, &lease]);
    let discover = |i, epoch| {
        let ch = channel(i);
        let mut notes = Vec::new();
        for b in ch.spill_buckets(epoch, 16) {
            let keys = dpf_gen(16, b as usize, &mut os_rng()).unwrap();
            let [left, right] = [0, 1].map(|j| {
                nodes[j]
                    .1
                    .directory_dpf_answer_direct(DropDirectory::Notes, epoch, &keys[j])
                    .unwrap()
            });
            assert_eq!(left.0, right.0);
            let rows = bucket_rows(epoch, 4, &xor_reconstruct(&left.1, &right.1)).unwrap();
            notes.extend(ch.open_bucket(epoch, ch.bucket(epoch, 16), &rows));
        }
        DiscoveryNote::select_courier(&notes, epoch, context, memo).unwrap()
    };
    assert!(discover(55, 7).is_none());
    let pair_ticket = discover(11, 7).unwrap();
    // Recipient 12 stays offline until the original epoch is evicted.
    let ticket = Ticket::from_bytes(&pair_ticket).unwrap();
    let sealed = get(&ticket).unwrap();
    assert_eq!(sealed.len(), SLOT - SLOT_HEADER);
    let body = unseal(&ticket.key, ticket.receipt.epoch, &sealed).unwrap();
    let pair = object(&body, 2 * V3_FRAME_LEN).unwrap();
    let mut damaged = body.clone();
    damaged[BODY - 1] = 1;
    assert!(object(&damaged, 2 * V3_FRAME_LEN).is_none());
    assert_eq!(pair.len(), 2 * V3_FRAME_LEN);
    let scan = |pair: &[u8], id, index: u32, digest: &[u8; 32]| {
        wallet(id).scan_joinsplit_memos(
            &scope,
            TREE_POOL5_L1,
            &tree.root(),
            index.into(),
            &cms,
            [
                &tree.opening(index).unwrap().0,
                &tree.opening(index + 1).unwrap().0,
            ],
            digest,
            [&pair[..V3_FRAME_LEN], &pair[V3_FRAME_LEN..]],
        )
    };
    assert!(scan(pair, 11, 1, &memo).is_err());
    assert!(scan(pair, 11, 2, &[0; 32]).is_err());
    for (id, amount, index) in [(11, 6, 2)] {
        let found = scan(pair, id, 2, &memo).unwrap();
        assert_eq!(found.len(), 1);
        assert_eq!((found[0].note.amount, found[0].leaf_idx), (amount, index));
    }
    assert!(scan(pair, 55, 2, &memo).unwrap().is_empty());
    for _ in 1..EpochBoardManager::DEFAULT_RETAINED_EPOCHS {
        roll();
    }
    assert_eq!(get(&ticket).unwrap(), sealed);
    let (notice, expected) = delivery;
    let receive = |seed, pin, wire: &[u8]| {
        let recipient = FaceIdPrfCustody::from_prf_secret([seed; 32]).unwrap();
        courier::receive(replicas, &recipient, pin, wire)
    };
    assert!(receive(55, expected, &notice).is_err());
    assert!(receive(11, [1; 32], &notice).is_err());
    let mut altered = notice.clone();
    *altered.last_mut().unwrap() ^= 1;
    assert!(receive(11, expected, &altered).is_err());
    let archived = receive(11, expected, &notice).unwrap();
    assert!(archived.as_slice() == pair);
    assert_eq!(scan(&archived, 11, 2, &memo).unwrap()[0].note.amount, 6);
    roll();
    assert!(get(&ticket).is_err());
    assert!(receive(11, expected, &notice).is_err());
    assert_eq!(scan(&archived, 11, 2, &memo).unwrap()[0].note.amount, 6);
    let epoch = publish_pair(context, memo, &std::fs::read(&retained).unwrap());
    drop(backup);
    assert!(!retained.exists());
    assert!(epoch > 7);
    roll();
    let notice = discover(12, epoch).unwrap();
    let replacement = Ticket::from_bytes(&notice).unwrap();
    assert_eq!(replacement.receipt.epoch, epoch);
    let fresh = unseal(&replacement.key, epoch, &get(&replacement).unwrap()).unwrap();
    let found = scan(object(&fresh, 2 * V3_FRAME_LEN).unwrap(), 12, 2, &memo).unwrap();
    assert_eq!(found.len(), 1);
    assert_eq!((found[0].note.amount, found[0].leaf_idx), (4, 3));
}
