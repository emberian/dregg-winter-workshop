//! Two distinct consumers of the same unmodified Dragon's Breath transport.
//! Test identities and a local ledger mirror. Neither the directory nor its
//! receipt attests to settlement. Only the encrypted objects travel over TCP.
use dragons_breath_condenser::{
    dead_drop::{os_rng, Board, EpochBoardManager, SLOT_HEADER},
    dead_drop_net::{
        pickup_dpf_tcp, rollover_replicated_with_admin_token, submit, unseal, Replica,
        ReplicaTokens, Ticket, SEAL_OVERHEAD,
    },
};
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
fn replica(t: ReplicaTokens) -> SocketAddr {
    let server = Replica::new(Board::new(7, 64, SLOT).unwrap(), None)
        .with_admin_tokens(t.admin, t.sync)
        .unwrap();
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let addr = listener.local_addr().unwrap();
    thread::spawn(move || Arc::new(server).serve(listener).unwrap());
    addr
}

// The test controls the directory root and both custody fixtures. A
// production caller must authenticate these independently of the mirror.
fn address_watch_ticket(ticket: &Ticket) -> Vec<u8> {
    use dark_pouw::{stream_reinspire::BsgsSubringConfig, xof::SeedSource};
    use dregg_onion::hornet::{AffineSurbMode, ClientCircuit, RelayNode, SURB_E2E_TAG_LEN};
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
    let mut resolve = |book: &mut PetnameBook| {
        UnifiedAddressResolver::resolve_and_seal(
            book,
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
    assert!(resolve(&mut book).is_err());
    // Simulate explicit out-of-band confirmation, never automatic trust
    // in a directory reply that names a different owner.
    book.confirm_owner_rotation("Keeper", registry_owner(55), 0)
        .unwrap();
    let SealedAddressDelivery::DirectoryHitDrgDisc2 {
        resolved,
        pinned_petname,
        wire_bytes,
        ..
    } = resolve(&mut book).unwrap()
    else {
        panic!("expected a registered watcher")
    };
    assert_eq!(pinned_petname.as_deref(), Some("Keeper"));
    assert_eq!(resolved.record, record);
    wire_bytes
}

#[test]
fn frozen_pickup_preserves_wallet_and_watcher_checks() {
    let tokens = [1u8, 2].map(|i| ReplicaTokens {
        admin: [i; 32],
        sync: [i + 10; 32],
    });
    let replicas = tokens.map(replica);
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
    // Hand the recipients their private tickets and independent expectations.
    // A real deployment needs an authenticated private channel for these.
    let (terms, lease, watch_ticket, stale_pin, pin, pair_ticket, cms, memo) = {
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
        let receiver = wallet(55).descriptor();
        let (_, stale_pin) = watch.seal_for(&receiver).unwrap();
        watch
            .accept(&payer.issue_tick(3).unwrap().to_wire_bytes())
            .unwrap();
        let (encrypted, pin) = watch.seal_for(&receiver).unwrap();
        let w = submit(replicas, &padded(&encrypted)).unwrap();
        let notes = [
            terms.payee_proceeds_note(asset, 6, [2; 24]),
            terms.payer_refund_note(asset, 4, [1; 24]),
        ];
        let frames = [0, 1].map(|i| {
            seal_dreggfi_joinsplit_memo(&owners[i], &scope, &notes, TREE_POOL5_L1, i as u8).unwrap()
        });
        let memo = pool5_joinsplit_memo_hash(&[&frames[0], &frames[1]]);
        let pair = frames.concat();
        let p = submit(replicas, &padded(&pair)).unwrap();
        eprintln!(
            "watch {} B, pair {} B, ticket {} B, common slot {SLOT} B",
            encrypted.len(),
            pair.len(),
            Ticket::BYTES
        );
        (
            terms,
            note.commitment(),
            address_watch_ticket(&w),
            stale_pin,
            pin,
            p.to_bytes(),
            notes.map(|n| n.commitment()),
            memo,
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

    // The worker decides whether to collect. Simulate only the resulting
    // ordered public appends, including a competing append after sealing.
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
    let other = DrgPool5Note::standard(asset, 1, [9; 32], [10; 24]);
    for cm in [lease, other.commitment(), cms[0], cms[1]] {
        tree.insert(cm).unwrap();
    }
    let ticket = Ticket::from_bytes(&pair_ticket).unwrap();
    let sealed = get(&ticket).unwrap();
    assert_eq!(sealed.len(), SLOT - SLOT_HEADER);
    let body = unseal(&ticket.key, ticket.receipt.epoch, &sealed).unwrap();
    let pair = object(&body, 2 * V3_FRAME_LEN).unwrap();
    let mut damaged = body.clone();
    damaged[BODY - 1] = 1;
    assert!(object(&damaged, 2 * V3_FRAME_LEN).is_none());
    assert_eq!(pair.len(), 2 * V3_FRAME_LEN);
    let scan = |id, index: u32, digest: &[u8; 32]| {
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
    assert!(scan(11, 1, &memo).is_err());
    assert!(scan(11, 2, &[0; 32]).is_err());
    for (id, amount, index) in [(11, 6, 2), (12, 4, 3)] {
        let found = scan(id, 2, &memo).unwrap();
        assert_eq!(found.len(), 1);
        assert_eq!((found[0].note.amount, found[0].leaf_idx), (amount, index));
    }
    assert!(scan(55, 2, &memo).unwrap().is_empty());
    for _ in 1..EpochBoardManager::DEFAULT_RETAINED_EPOCHS {
        roll();
    }
    assert_eq!(get(&ticket).unwrap(), sealed);
    roll();
    assert!(get(&ticket).is_err());
    assert_eq!(scan(12, 2, &memo).unwrap()[0].note.amount, 4);
}
