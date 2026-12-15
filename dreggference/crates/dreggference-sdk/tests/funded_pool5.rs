//! From a verified auction certificate to ordinary Pool5 spendability.
//! Cleartext fixture. Trusted frozen funds and the recipient's trusted
//! snapshot are inputs here. The spend proof does not prove auction issuance.
use dreggference_sdk::dreggfi_router::{
    seal_dreggfi_discovery_memo, seal_dreggfi_joinsplit_memo, AuctionDelivery, ChainDomain,
    ChainShieldedPool, DreggFiClientWallet, PayWordStatus,
};
use dreggference_wire::{
    pool5::{pool5_spend_binding, DrgPool5Note},
    pool5_discovery::TREE_POOL5_L1,
};
use dsig_dark_coord::dark_fba::{
    clear_ext5_fba,
    funded::{FundedOrder, Holdings, Terms},
    ingest_sealed_order, setup_ext5_committee, Order,
};
use dsig_field::rng::XofRng;
use dsig_solana_wire::pcs::SolanaSecurityTier;
use panzk_passkey_wasm::pool5::{
    DiscoveredPool5Note, Pool5DepthMode, Pool5SpendRequest, Pool5VaultInput, WasmPool5Vault,
};

const GOODS: [u8; 32] = [8; 32];
const QUOTE: [u8; 32] = [9; 32];

// This fixture's choice never changes the minimum accepted by another host.
fn fixture_tier() -> SolanaSecurityTier {
    match std::env::var("DREGG_AUCTION_TIER").as_deref() {
        Ok("Standard128") => SolanaSecurityTier::Standard128,
        Ok("Everyday80") | Err(std::env::VarError::NotPresent) => SolanaSecurityTier::Everyday80,
        _ => panic!("expected Everyday80 or Standard128"),
    }
}

fn cleared_auction() -> (ChainShieldedPool, AuctionDelivery) {
    let domain = ChainDomain::Solana {
        program_id: [1; 32],
        cluster_genesis: [2; 32],
        pool_id: [3; 32],
    };
    // Simulated WebAuthn outputs. Only the two descriptors go to clearing.
    let recipients = [41, 42].map(|id| {
        DreggFiClientWallet::from_webauthn_prf([id; 32], None)
            .unwrap()
            .descriptor()
    });
    {
        let address = [4; 32];
        let salt = [5; 32];
        let terms = Terms {
            lot: 10,
            base: 100,
            step: 5,
        };
        let mut rng = XofRng::from_seed([6; 32]);
        let mut committee = setup_ext5_committee([3, 7], &mut rng);
        let locks = [0, 1].map(|i| {
            let buy = i == 1;
            let order = Order {
                buy,
                tick: if buy { 5 } else { 2 },
                quantity: if buy { 2 } else { 1 },
            };
            ingest_sealed_order(&mut committee, order, &mut rng).unwrap();
            FundedOrder {
                order,
                held: Holdings {
                    key: [10 + i as u8; 32],
                    owner: recipients[i].owner_root,
                    goods: if buy { 0 } else { 10 },
                    quote: if buy { 250 } else { 0 },
                },
                expiry: 8,
            }
        });
        let cert = clear_ext5_fba(&committee, address, salt).unwrap().cert;
        assert_eq!((cert.price, cert.dual), (2, 5));
        let settle = |host: &mut ChainShieldedPool| {
            host.settle_funded_auction(salt, terms, &locks, &cert, 7, [GOODS, QUOTE], &recipients)
        };
        let snapshot = |host: &ChainShieldedPool| {
            (
                host.current_root(),
                host.tree().len(),
                host.vault_balances().clone(),
                host.known_roots().to_vec(),
                host.spent_nullifier_count(),
                host.published_memos().to_vec(),
            )
        };
        // Three available slots cannot fit two complete pairs.
        let mut small = ChainShieldedPool::new(domain, 1).unwrap();
        small
            .deposit_note(DrgPool5Note::standard(
                GOODS,
                1,
                recipients[0].owner_root,
                [22; 24],
            ))
            .unwrap();
        let before = snapshot(&small);
        assert!(settle(&mut small).is_err());
        assert_eq!(snapshot(&small), before);

        let mut host = ChainShieldedPool::new(domain, 12).unwrap();
        // The first pair seals successfully, but the second descriptor
        // belongs to the wrong owner. Even the first pair must remain hidden.
        let before = snapshot(&host);
        let wrong = [recipients[0].clone(), recipients[0].clone()];
        assert!(host
            .settle_funded_auction(salt, terms, &locks, &cert, 7, [GOODS, QUOTE], &wrong)
            .is_err());
        assert_eq!(snapshot(&host), before);
        let issued = settle(&mut host).unwrap();
        assert_eq!(issued.len(), 2);
        assert_eq!(host.published_memos().len(), 4);
        assert_eq!(host.tree().len(), 4);
        assert_eq!(
            (host.vault_balance(&GOODS), host.vault_balance(&QUOTE)),
            (10, 250)
        );
        let after = snapshot(&host);
        assert!(settle(&mut host).is_err());
        assert_eq!(snapshot(&host), after);

        (host, issued[1])
    }
}

fn scan_pair(
    host: &ChainShieldedPool,
    delivery: AuctionDelivery,
    wallet: &WasmPool5Vault,
) -> Vec<DiscoveredPool5Note> {
    let frames = &host.published_memos()[delivery.first_memo..][..2];
    let indices = [delivery.first_leaf, delivery.first_leaf + 1];
    let commitments = indices.map(|idx| host.leaf_commitment(idx.into()).unwrap());
    let paths = indices.map(|index| host.tree().opening(index).unwrap().0);
    wallet
        .scan_pool5_joinsplit_memos(
            &host.pool_scope(),
            TREE_POOL5_L1,
            &host.current_root(),
            delivery.first_leaf.into(),
            &commitments,
            [&paths[0], &paths[1]],
            &delivery.memo_hash,
            [&frames[0], &frames[1]],
        )
        .unwrap()
}

#[test]
fn partial_fill_reopens_both_assets_and_spends_each_after_restart() {
    let (mut host, delivery) = cleared_auction();
    // The committee and original note preimages are gone. Only the pool
    // and the public delivery record survive between wallet sessions.
    let auction_root = host.current_root();
    for (turn, (asset, amount)) in [(GOODS, 10), (QUOTE, 140)].into_iter().enumerate() {
        let root = host.current_root();
        if turn == 1 {
            assert_ne!(root, auction_root);
        }
        let scan = |wallet: &WasmPool5Vault| scan_pair(&host, delivery, wallet);
        if turn == 0 {
            let seller = WasmPool5Vault::open([41; 32], None).unwrap();
            assert!(scan(&seller).is_empty());
        }
        let buyer = WasmPool5Vault::open([42; 32], None).unwrap();
        let notes = scan(&buyer);
        assert_eq!(notes.len(), 2);
        // Discovery still sees both envelopes after withdrawal. The public
        // nullifier set determines which one is spendable at the new root.
        assert_eq!(host.is_nullifier_spent(&notes[0].nullifier), turn == 1);
        assert!(!host.is_nullifier_spent(&notes[1].nullifier));
        let input = notes
            .iter()
            .find(|n| !host.is_nullifier_spent(&n.nullifier))
            .unwrap();
        assert_eq!((input.note.asset_id, input.note.amount), (asset, amount));
        withdraw(&mut host, &buyer, input, None, 10 * turn as u8);
    }
    assert_eq!(host.tree().len(), 4 + 2 * 3);
    assert_eq!(
        (host.vault_balance(&GOODS), host.vault_balance(&QUOTE)),
        (0, 110)
    );
}

fn withdraw(
    host: &mut ChainShieldedPool,
    buyer: &WasmPool5Vault,
    input: &DiscoveredPool5Note,
    other: Option<&DiscoveredPool5Note>,
    offset: u8,
) {
    let tier = fixture_tier();
    let root = host.current_root();
    let scope = host.pool_scope();
    let asset = input.note.asset_id;
    let amount = input.note.amount + other.map_or(0, |n| n.note.amount);
    let as_input = |n: &DiscoveredPool5Note| {
        assert_eq!(n.note.asset_id, asset);
        Pool5VaultInput {
            note: n.note,
            is_dummy: false,
            leaf_idx: n.leaf_idx,
            path: host.tree().opening(n.leaf_idx as u32).unwrap().0,
        }
    };
    let request = Pool5SpendRequest {
        mode: Pool5DepthMode::ProductionD12,
        tier,
        pool_root: root,
        pool_scope: scope,
        tx_asset_id: asset,
        inputs: [
            as_input(input),
            other.map(as_input).unwrap_or_else(|| {
                Pool5VaultInput::dummy(12, input.note.owner_root, [77 + offset; 24])
            }),
        ],
        outputs: [81, 82, 83]
            .map(|s| DrgPool5Note::standard(asset, 0, input.note.owner_root, [s + offset; 24])),
        pub_out: amount,
        reveal_pub_asset_when_zero: false,
        binding: pool5_spend_binding(
            &[1; 32],
            &[3; 32],
            &[91; 32],
            &[92 + offset; 32],
            0,
            &[0; 32],
        ),
    };
    let bundle = buyer.prove_spend(&request, &[97 + offset; 32]).unwrap();
    assert_eq!(bundle.verify(tier).unwrap(), tier);
    let stmt = bundle.statement;
    assert_eq!((stmt.pool_root, stmt.pool_scope), (root, scope));
    assert_eq!(stmt.binding, request.binding);
    assert_eq!(stmt.nf0, input.nullifier);
    if let Some(n) = other {
        assert_eq!(stmt.nf1, n.nullifier);
    }
    assert_eq!((stmt.pub_asset, stmt.pub_out), (asset, amount));
    assert_eq!(stmt.cm_out, request.outputs.map(|n| n.commitment()));
    let balance = host.vault_balance(&asset);
    host.apply_spend_transition(&stmt).unwrap();
    assert_eq!(host.vault_balance(&asset), balance - amount);
    assert!(host.is_nullifier_spent(&stmt.nf0));
    assert!(host.is_nullifier_spent(&stmt.nf1));
    let applied_root = host.current_root();
    assert!(host.apply_spend_transition(&stmt).is_err());
    assert_eq!(host.current_root(), applied_root);
    eprintln!(
        "depth-12 Pool5 {tier:?} withdrawal amount={amount} proof {} bytes",
        bundle.proof_bytes.len()
    );
}

/// Host-only state transition fixture for the older two-output adapter.
/// Production callers verify the corresponding proof before applying it.
#[test]
fn two_output_host_debits_fee_and_checks_both_leaves_before_mutating() {
    use dreggference_wire::pool5_joinsplit::Pool5JoinSplitPublic;

    let domain = ChainDomain::Solana {
        program_id: [1; 32],
        cluster_genesis: [2; 32],
        pool_id: [3; 32],
    };
    let mut host = ChainShieldedPool::new(domain, 1).unwrap();
    host.deposit_note(DrgPool5Note::standard(GOODS, 10, [4; 32], [5; 24]))
        .unwrap();
    let mut stmt = Pool5JoinSplitPublic {
        pool_scope: domain.pool_scope(),
        pool_root: host.current_root(),
        nf0: [6; 32],
        nf1: [7; 32],
        cm_out0: [8; 32],
        cm_out1: [0; 32],
        pub_asset: GOODS,
        public_withdraw_amount: 3,
        relayer_fee: 2,
        relayer_recipient_binding: [10; 32],
        poi_link_commit0: [11; 32],
        poi_link_commit1: [12; 32],
    };
    assert!(host.apply_joinsplit_transition(&stmt).is_err());
    assert_eq!(host.current_root(), stmt.pool_root);
    assert_eq!(host.vault_balance(&GOODS), 10);
    assert_eq!(host.spent_nullifier_count(), 0);
    stmt.cm_out1 = [9; 32];
    let (indices, root) = host.apply_joinsplit_transition(&stmt).unwrap();
    assert_eq!(indices, [1, 2]);
    assert_eq!(root, host.current_root());
    assert_eq!(host.vault_balance(&GOODS), 5);
    assert_eq!(host.spent_nullifier_count(), 2);
}

use dreggference_node::bonsai_engine::{
    meter::{InferenceMeter, InferencePolicy, VrfServerCommitment, WorkerJournal, WorkerMeter},
    stapled_prompt_digest_for_tokens, synth_bonsai_model, BonsaiModelState, BonsaiRunConfig,
    ClearFp32Backend, StapledBonsaiBackend, StapledReplayModel, StapledStepChain,
};
use dreggference_wire::{
    pool5_joinsplit::pool5_joinsplit_memo_hash,
    pool5_payword::Pool5PayWordChannelTerms,
    pool5_payword::{
        pool5_payword_binding, prove_pool5_payword_settle_os, Pool5PayWordSettleWitness,
        PAYWORD_SETTLE_MODE_REFUND, PAYWORD_SETTLE_MODE_TICKS, POOL5_PAYWORD_DEFAULT_MAX_STEPS,
    },
    receipt::sha256,
};
use panzk_passkey::prf_custody::FaceIdPrfCustody;

#[path = "support/observer.rs"]
mod observer;
use panzk_zkvm::{
    anchor_powercall::{AnchorPortalHost, PowercallStatus},
    captp_vat::MembraneRegistry,
};

const TEMP: u32 = 65536;
const SEED: u64 = 0x57A9_1ED1;
const PROMPTS: [[u32; 2]; 2] = [[1, 2], [3, 4]];

// Each worker builds its own model, state and proofs. Only compact response
// bytes cross back. The payer never gets the worker's logits or KV state.
fn serve(i: usize, client: &mut InferenceMeter, worker: &mut WorkerMeter) {
    let model = synth_bonsai_model(false, &mut { SEED });
    let cfg = BonsaiRunConfig::default();
    let mut state = BonsaiModelState::new_for_model(&model, cfg.chunk_buf_config());
    let mut backend =
        StapledBonsaiBackend::new(ClearFp32Backend::default(), "tiny", cfg.act_bits, None);
    let mut input = PROMPTS[i].to_vec();
    let mut chain = StapledStepChain::new(stapled_prompt_digest_for_tokens(&input));
    let mut lair = observer::observer(400);
    let mut registry = MembraneRegistry::new();
    let book = [0x47; 50]; // local policy identifier
    registry.create_membrane(1, lair.lair_id, book).unwrap();
    let mut wrong = MembraneRegistry::new();
    wrong.create_membrane(1, lair.lair_id, [0x48; 50]).unwrap();
    let mut revoked = registry.clone();
    revoked.revoke_membrane(1).unwrap();
    let mut portal = AnchorPortalHost::new([0x61; 32], 400, 6, false).unwrap();
    let mut policy = InferencePolicy {
        portal: &mut portal,
        lair: &mut lair,
        registry: &registry,
        membrane: 1,
        constraint_book: book,
    };
    let mut last: Option<([u8; 108], Vec<u8>)> = None;
    for step in 0..[2, 4][i] {
        let commit = worker.offer(400).unwrap();
        let call = policy.request(client, commit).unwrap();
        let nonce = call.nonce();
        assert!(policy.request(client, commit).is_err());
        let (expected, bytes) = worker
            .respond(
                &model,
                &mut backend,
                &mut state,
                &input,
                &chain,
                TEMP,
                nonce,
            )
            .unwrap();
        assert!(worker.offer(400).is_err());
        assert_eq!(worker.pending_response().unwrap(), bytes);
        let digest = sha256(&[&bytes]);
        // Same perfectly valid response with the capability revoked.
        // Both callback states and the payment frontier must stay pending.
        policy.registry = &wrong;
        assert!(policy.fulfill(client, &call, bytes.clone()).is_err());
        policy.registry = &revoked;
        assert!(policy.fulfill(client, &call, bytes.clone()).is_err());
        assert_eq!(client.released(), step as u32);
        assert!(!policy.lair.soons.get(call.id()).unwrap().is_resolved());
        assert_eq!(
            policy.portal.async_powercall(call.id()).unwrap().status,
            PowercallStatus::Pending
        );
        policy.registry = &registry;
        let (token, frame) = policy.fulfill(client, &call, bytes.clone()).unwrap();
        assert!(policy.lair.soons.get(call.id()).unwrap().is_resolved());
        assert!(matches!(
            policy.portal.async_powercall(call.id()).unwrap().status,
            PowercallStatus::Fulfilled {
                return_amount: 0,
                ..
            }
        ));
        assert_eq!(token, expected);
        assert!(policy.fulfill(client, &call, bytes.clone()).is_err());
        assert_eq!(client.released(), step as u32 + 1);
        let wire = frame.to_wire_bytes();
        let retry = client.last_payment(&bytes).unwrap();
        assert_eq!((retry.0, retry.1.to_wire_bytes()), (token, wire));
        assert_eq!(client.released(), step as u32 + 1);
        let mut bad = wire;
        bad[107] ^= 1;
        assert!(worker.acknowledge(&bad).is_err());
        assert!(worker.offer(401).is_err());
        if let Some((prior, _)) = &last {
            assert!(!worker.acknowledge(prior).unwrap());
            assert_eq!(worker.pending_response().unwrap(), bytes);
        }
        // Drop B's final payment packet. Both endpoints will disappear.
        if !(i == 1 && step == 3) {
            assert!(worker.acknowledge(&wire).unwrap());
            assert!(!worker.acknowledge(&wire).unwrap());
            assert!(worker.pending_response().is_err());
        }
        eprintln!(
            "worker {i} DRGRPLY1 {} B sha256={} token={token} tick={}",
            bytes.len(),
            digest
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect::<String>(),
            frame.tick
        );
        chain.advance(step, token);
        input = vec![token];
        last = Some((wire, bytes));
    }
    let (_, stale) = last.unwrap();
    // One worker proves the wrong continuation under a fresh challenge.
    // The other replays a genuine earlier response. Neither earns a tick.
    let next = if i == 0 {
        worker.offer(402).unwrap()
    } else {
        assert!(worker.offer(402).is_err());
        VrfServerCommitment::commit(&[0x93; 32])
    };
    policy.portal.advance_era(402).unwrap();
    let call = policy.request(client, next).unwrap();
    let nonce = call.nonce();
    let rejected = if i == 0 {
        input[0] ^= 1;
        worker
            .respond(
                &model,
                &mut backend,
                &mut state,
                &input,
                &chain,
                TEMP,
                nonce,
            )
            .unwrap()
            .1
    } else {
        stale
    };
    assert!(policy.fulfill(client, &call, rejected).is_err());
    assert!(!policy.lair.soons.get(call.id()).unwrap().is_resolved());
    let expired = policy.portal.advance_era(500).unwrap();
    assert_eq!(expired.len(), 1);
    assert_eq!(expired[0].soon_id, call.id());
    assert_eq!(expired[0].refunded_amount, 0);
    policy.lair.tick_era(500, &registry);
    assert!(policy.lair.soons.get(call.id()).unwrap().is_broken());
    assert!(policy.request(client, next).is_err());
    assert_eq!(client.released(), [2, 4][i]);
    assert_eq!(worker.voucher().tick, [2, 3][i]);
}

// A fresh process has no model, payer seed, live verifier or pending bytes.
// Test-only terms and slot assignments are fixed apart from three public words.
fn restart_last_payment(dir: &std::path::Path) {
    let words = std::fs::read(dir.join("public")).unwrap();
    let scope = words[..32].try_into().unwrap();
    let leaf = words[32..64].try_into().unwrap();
    let terms = Pool5PayWordChannelTerms {
        pay_root: words[64..].try_into().unwrap(),
        max_ticks: 5,
        unit_price: 2,
        expiry_slot: 500,
        payee_owner_root: WasmPool5Vault::open([44; 32], None).unwrap().owner_root(),
        payer_refund_owner_root: WasmPool5Vault::open([42; 32], None).unwrap().owner_root(),
    };
    let path = dir.join("worker1");
    let mut worker = WorkerMeter::open(
        scope,
        leaf,
        QUOTE,
        terms.payee_owner_root,
        2,
        terms,
        &[71; 32],
        [73; 24],
        WorkerJournal::Resume(&path),
    )
    .unwrap();
    assert_eq!(worker.voucher().tick, 3);
    assert!(worker.offer(430).is_err());
    let mut bytes = worker.pending_response().unwrap();
    let retry = |response: &[u8]| {
        InferenceMeter::recover_payment(&dir.join("client1"), scope, terms, response)
    };
    bytes[100] ^= 1;
    assert!(retry(&bytes).is_err());
    bytes[100] ^= 1;
    let (_, frame) = retry(&bytes).unwrap();
    assert_eq!(frame.tick, 4);
    assert!(worker.acknowledge(&frame.to_wire_bytes()).unwrap());
    assert!(!worker
        .acknowledge(&retry(&bytes).unwrap().1.to_wire_bytes())
        .unwrap());
    assert!(worker.pending_response().is_err());
    // Skip destructors. The parent must be able to collect immediately.
    std::process::exit(0);
}

#[test]
fn auction_change_funds_meter_and_worker_collects_after_client_departure() {
    const RESTART: &str = "DWW_TEST_RETRY_LAST_PAYMENT";
    if let Some(dir) = std::env::var_os(RESTART) {
        return restart_last_payment(std::path::Path::new(&dir));
    }
    let dir = std::env::temp_dir().join(format!(
        "pool5-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    std::fs::create_dir(&dir).unwrap();
    let journals = [0, 1].map(|i| dir.join(format!("worker{i}")));

    let (mut host, delivery) = cleared_auction();
    let tier = fixture_tier();
    let scope = host.pool_scope();
    let descriptor = |id| {
        DreggFiClientWallet::from_webauthn_prf([id; 32], None)
            .unwrap()
            .descriptor()
    };
    let workers = [descriptor(43), descriptor(44)];
    let buyer = descriptor(42);
    let secrets = [[70; 32], [71; 32]];
    let salts = [[72; 24], [73; 24]];
    let (terms, notes, channels, change_frame) = {
        let wallet = WasmPool5Vault::open([42; 32], None).unwrap();
        let received = scan_pair(&host, delivery, &wallet);
        let quote = &received[1];
        assert_eq!((quote.note.asset_id, quote.note.amount), (QUOTE, 140));
        let local = synth_bonsai_model(false, &mut { SEED });
        let committed = StapledReplayModel::commit(&local).unwrap();
        let client = |i: usize, limit| {
            InferenceMeter::new(
                &committed,
                &BonsaiRunConfig::default(),
                &PROMPTS[i],
                TEMP,
                scope,
                limit,
                2,
                500,
                workers[i].owner_root,
                buyer.owner_root,
                &dir.join(format!("client{i}")),
            )
        };
        assert!(client(0, POOL5_PAYWORD_DEFAULT_MAX_STEPS as u32 + 1).is_err());
        let mut clients = [0, 1].map(|i| client(i, 5).unwrap());
        let terms = clients.each_ref().map(|c| *c.terms());
        assert_ne!(terms[0].pay_root, terms[1].pay_root);
        let notes = [0, 1].map(|i| terms[i].channel_note(QUOTE, 10, &secrets[i], salts[i]));
        let change = DrgPool5Note::standard(QUOTE, 120, buyer.owner_root, [74; 24]);
        let frame = seal_dreggfi_discovery_memo(
            &buyer.ek_1024,
            &buyer.dir_id,
            &scope,
            &change,
            u64::from(host.tree().len()) + 2,
            &[],
        )
        .unwrap();
        let memo_hash = pool5_joinsplit_memo_hash(&[&frame]);
        let req = Pool5SpendRequest {
            mode: Pool5DepthMode::ProductionD12,
            tier,
            pool_root: host.current_root(),
            pool_scope: scope,
            tx_asset_id: QUOTE,
            inputs: [
                Pool5VaultInput {
                    note: quote.note,
                    is_dummy: false,
                    leaf_idx: quote.leaf_idx,
                    path: host.tree().opening(quote.leaf_idx as u32).unwrap().0,
                },
                Pool5VaultInput::dummy(12, buyer.owner_root, [75; 24]),
            ],
            outputs: [notes[0], notes[1], change],
            pub_out: 0,
            reveal_pub_asset_when_zero: false,
            binding: pool5_spend_binding(&[1; 32], &[3; 32], &[0; 32], &[0; 32], 0, &memo_hash),
        };
        let proof = wallet.prove_spend(&req, &[76; 32]).unwrap();
        assert_eq!(proof.verify(tier).unwrap(), tier);
        eprintln!(
            "depth-12 Pool5 {tier:?} channel funding {} bytes",
            proof.proof_bytes.len()
        );
        let stmt = proof.statement;
        assert_eq!(stmt.nf0, quote.nullifier);
        assert_eq!(stmt.cm_out, req.outputs.map(|n| n.commitment()));
        assert_eq!(stmt.pub_out, 0);
        assert_eq!(stmt.binding, req.binding);
        let ([a, b, _], _) = host.apply_spend_transition(&stmt).unwrap();
        let change_frame = host.published_memos().len();
        host.publish_memo(frame);
        assert!(host.is_nullifier_spent(&quote.nullifier));
        assert!(!host.is_nullifier_spent(&received[0].nullifier));
        assert_eq!(host.vault_balance(&QUOTE), 250);
        let channels = [a, b];
        for i in [0, 1] {
            assert_eq!(terms[i].payee_owner_root, workers[i].owner_root);
            assert_eq!(terms[i].unit_price * terms[i].max_ticks, 10);
            assert_eq!(
                host.leaf_commitment(channels[i].into()),
                Some(notes[i].commitment())
            );
            let open = |leaf| {
                WorkerMeter::open(
                    scope,
                    leaf,
                    QUOTE,
                    workers[i].owner_root,
                    2,
                    terms[i],
                    &secrets[i],
                    salts[i],
                    WorkerJournal::Create(&journals[i]),
                )
            };
            assert!(open(host.leaf_commitment(channels[1 - i].into()).unwrap()).is_err());
            let mut verifier = open(
                host.live_payword_leaf(&terms[i], &notes[i], channels[i].into(), &secrets[i])
                    .unwrap(),
            )
            .unwrap();
            assert!(open(notes[i].commitment()).is_err());
            serve(i, &mut clients[i], &mut verifier);
        }
        std::fs::write(
            dir.join("public"),
            [scope, notes[1].commitment(), terms[1].pay_root].concat(),
        )
        .unwrap();
        (terms, notes, channels, change_frame)
    };
    let child = std::process::Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "auction_change_funds_meter_and_worker_collects_after_client_departure",
            "--nocapture",
        ])
        .env(RESTART, &dir)
        .status()
        .unwrap();
    assert!(child.success());
    // The client and live worker state are gone. Each worker needs its channel opening,
    // last DTIK0001 and custody, plus public descriptors and pool history.
    let claims = [0, 1].map(|i| {
        let terms = terms[i];
        let channel = channels[i];
        let channel_secret = secrets[i];
        let channel_salt = salts[i];
        let restore = |path: &std::path::Path| {
            WorkerMeter::open(
                scope,
                host.live_payword_leaf(&terms, &notes[i], channel.into(), &channel_secret)
                    .unwrap(),
                QUOTE,
                workers[i].owner_root,
                2,
                terms,
                &channel_secret,
                channel_salt,
                WorkerJournal::Resume(path),
            )
        };
        assert!(restore(&journals[1 - i]).is_err());
        let torn = dir.join("torn");
        let mut data = std::fs::read(&journals[i]).unwrap();
        data.pop();
        std::fs::write(&torn, data).unwrap();
        assert!(restore(&torn).is_err());
        let voucher = restore(&journals[i]).unwrap().voucher();
        let due = u64::from(voucher.tick) * terms.unit_price;
        let worker = &workers[i];
        let custody = FaceIdPrfCustody::from_prf_secret([43 + i as u8; 32]).unwrap();
        let payee_salt = [77 + 2 * i as u8; 24];
        let outputs = [
            terms.payee_proceeds_note(QUOTE, due, payee_salt),
            terms.payer_refund_note(QUOTE, 10 - due, channel_salt),
        ];
        let mut envelopes = [0, 1].map(|i| {
            seal_dreggfi_joinsplit_memo(
                [worker, &buyer][i],
                &scope,
                &outputs,
                TREE_POOL5_L1,
                i as u8,
            )
            .unwrap()
        });
        // B binds a correctly framed but unreadable buyer memo *before*
        // proving. A valid payment proof authenticates bytes, not delivery.
        if i == 1 {
            envelopes[1][100] ^= 1;
        }
        let hash = pool5_joinsplit_memo_hash(&[&envelopes[0], &envelopes[1]]);
        let wit = Pool5PayWordSettleWitness {
            depth: 12,
            max_steps: POOL5_PAYWORD_DEFAULT_MAX_STEPS,
            pool_root: host.current_root(),
            pool_scope: scope,
            asset_id: QUOTE,
            deposit_amt: 10,
            salt_in: channel_salt,
            leaf_idx: channel.into(),
            chan_secret: channel_secret,
            terms,
            path: host.tree().opening(channel).unwrap().0,
            k: voucher.tick.into(),
            tick_preimage: voucher.preimage,
            payee_salt,
            auth_sk: *custody.sk_spend(),
            auth_guardian_policy_root: [0; 32],
            binding: pool5_payword_binding(
                &[1; 32],
                &[3; 32],
                &scope,
                terms.expiry_slot,
                PAYWORD_SETTLE_MODE_TICKS,
                &[79; 32],
                &[80; 32],
                &hash,
            ),
        };
        let (stmt, proof) = prove_pool5_payword_settle_os(&wit, tier).unwrap();
        assert_eq!(
            [stmt.payee_proceeds_cm, stmt.payer_refund_cm],
            outputs.map(|n| n.commitment())
        );
        (stmt, proof, envelopes, hash)
    });
    std::fs::remove_dir_all(&dir).unwrap();
    assert_ne!(claims[0].0.nf, claims[1].0.nf);
    let collect = |pool: &mut ChainShieldedPool, i: usize, frames| {
        let (stmt, proof, _, _) = &claims[i];
        pool.settle_payword(stmt, proof, tier, 450, [79; 32], [80; 32], frames)
    };
    let status = |pool: &ChainShieldedPool, i: usize| {
        let reopened = DreggFiClientWallet::from_webauthn_prf([42; 32], None).unwrap();
        let note = notes[i];
        let idx = channels[i].into();
        assert!(reopened
            .payword_status(pool, &terms[i], &note, idx, &secrets[1 - i])
            .is_err());
        reopened
            .payword_status(pool, &terms[i], &note, idx, &secrets[i])
            .unwrap()
    };
    let funded_root = host.current_root();
    let paths = channels.map(|leaf| host.tree().opening(leaf).unwrap().0);
    let mut idle = host.clone();
    let mut mixed = host.clone();
    collect(&mut mixed, 0, claims[0].2.to_vec()).unwrap();
    assert_eq!(status(&mixed, 1), PayWordStatus::Open);
    let mut reverse = host.clone();
    for i in [1, 0] {
        collect(&mut reverse, i, claims[i].2.to_vec()).unwrap();
    }
    let receipts = [0, 1].map(|i| {
        let (stmt, _, envelopes, memo_hash) = &claims[i];
        let first_memo = host.published_memos().len();
        let mut changed = envelopes.to_vec();
        changed[0][100] ^= 1;
        assert!(collect(&mut host, i, changed).is_err());
        assert!(collect(&mut host, i, envelopes.iter().rev().cloned().collect()).is_err());
        assert_eq!(host.published_memos().len(), first_memo);
        assert!(!host.is_nullifier_spent(&stmt.nf));
        assert_eq!(status(&host, i), PayWordStatus::Open);
        let (first_leaf, count) = collect(&mut host, i, envelopes.to_vec()).unwrap();
        assert_eq!(count, 2);
        assert!(collect(&mut host, i, envelopes.to_vec()).is_err());
        assert!(host
            .live_payword_leaf(&terms[i], &notes[i], channels[i].into(), &secrets[i])
            .is_none());
        assert!(reverse.is_nullifier_spent(&stmt.nf));
        assert!(host.is_nullifier_spent(&stmt.nf));
        AuctionDelivery {
            first_leaf,
            first_memo,
            memo_hash: *memo_hash,
        }
    });
    // Independent timeout branch. No client challenge, receipt or voucher needed.
    for i in [0, 1] {
        let terms = terms[i];
        let channel = channels[i];
        let channel_salt = salts[i];
        let channel_secret = secrets[i];
        let stmt = &claims[i].0;
        let whole = terms.payer_refund_note(QUOTE, 10, channel_salt);
        let envelope = seal_dreggfi_discovery_memo(
            &buyer.ek_1024,
            &buyer.dir_id,
            &scope,
            &whole,
            idle.tree().len().into(),
            &[],
        )
        .unwrap();
        let timeout_hash = pool5_joinsplit_memo_hash(&[&envelope]);
        let (timeout, timeout_proof) = {
            let custody = FaceIdPrfCustody::from_prf_secret([42; 32]).unwrap();
            prove_pool5_payword_settle_os(
                &Pool5PayWordSettleWitness {
                    depth: 12,
                    max_steps: POOL5_PAYWORD_DEFAULT_MAX_STEPS,
                    pool_root: funded_root,
                    pool_scope: scope,
                    asset_id: QUOTE,
                    deposit_amt: 10,
                    salt_in: channel_salt,
                    leaf_idx: channel.into(),
                    chan_secret: channel_secret,
                    terms,
                    path: paths[i].clone(),
                    k: 0,
                    tick_preimage: terms.pay_root,
                    payee_salt: [82; 24],
                    auth_sk: *custody.sk_spend(),
                    auth_guardian_policy_root: [0; 32],
                    binding: pool5_payword_binding(
                        &[1; 32],
                        &[3; 32],
                        &scope,
                        terms.expiry_slot,
                        PAYWORD_SETTLE_MODE_REFUND,
                        &[83; 32],
                        &[84; 32],
                        &timeout_hash,
                    ),
                },
                tier,
            )
            .unwrap()
        };
        eprintln!(
            "depth-12 Pool5 {tier:?} timeout {} bytes",
            timeout_proof.proof_bytes.len()
        );
        assert_eq!(timeout.nf, stmt.nf);
        let refund = |pool: &mut ChainShieldedPool, slot| {
            pool.settle_payword(
                &timeout,
                &timeout_proof,
                tier,
                slot,
                [83; 32],
                [84; 32],
                vec![envelope.clone()],
            )
        };
        assert!(refund(&mut idle, 499).is_err());
        assert!(!idle.is_nullifier_spent(&timeout.nf));
        if i == 1 {
            // The first worker collected instead of timing out. This moves
            // the second refund to a different index from the memo hint.
            refund(&mut mixed, 500).unwrap();
            assert!(matches!(
                status(&mixed, 0),
                PayWordStatus::Refund {
                    ticks: 2,
                    spent: false,
                    ..
                }
            ));
            assert!(matches!(
                status(&mixed, 1),
                PayWordStatus::Refund {
                    ticks: 0,
                    spent: false,
                    ..
                }
            ));
        }
        let (idx, count) = refund(&mut idle, 500).unwrap();
        assert_eq!(count, 1);
        let reopened = WasmPool5Vault::open([42; 32], None).unwrap();
        let recovered =
            reopened.scan_pool5_discovery_memos(&scope, &[idle.published_memos().last().unwrap()]);
        assert_eq!(recovered.len(), 1);
        assert_eq!(recovered[0].note, whole);
        assert_eq!(recovered[0].leaf_idx, u64::from(idx));
        assert_eq!(
            idle.leaf_commitment(idx.into()),
            Some(recovered[0].commitment)
        );
        assert!(idle
            .settle_payword(
                stmt,
                &claims[i].1,
                tier,
                501,
                [79; 32],
                [80; 32],
                claims[i].2.to_vec()
            )
            .is_err());
        assert!(refund(&mut host, 500).is_err());
    }
    assert_eq!(host.vault_balance(&QUOTE), 250);
    for i in [0, 1] {
        let id = 43 + i as u8;
        let wallet = WasmPool5Vault::open([id; 32], None).unwrap();
        let found = scan_pair(&host, receipts[i], &wallet);
        assert_eq!(found.len(), 1);
        assert_eq!(
            (found[0].note.asset_id, found[0].note.amount),
            (QUOTE, [4, 8][i])
        );
        withdraw(&mut host, &wallet, &found[0], None, id);
    }
    let wallet = WasmPool5Vault::open([42; 32], None).unwrap();
    let refunds = [0, 1].map(|i| {
        let found = scan_pair(&host, receipts[i], &wallet);
        assert_eq!(found.len(), if i == 0 { 1 } else { 0 });
        let PayWordStatus::Refund {
            ticks,
            output,
            spent: false,
        } = status(&host, i)
        else {
            panic!("missing unspent refund")
        };
        assert_eq!(ticks, [2, 4][i]);
        assert_eq!(output.leaf_idx, u64::from(receipts[i].first_leaf) + 1);
        assert_eq!(
            output.nullifier,
            wallet.compute_nullifier(&output.commitment, output.leaf_idx, &scope)
        );
        if let Some(n) = found.first() {
            assert_eq!(output.note, n.note);
        }
        DiscoveredPool5Note {
            memo_index: output.memo_index,
            note: output.note,
            leaf_idx: output.leaf_idx,
            commitment: output.commitment,
            nullifier: output.nullifier,
            app_metadata: output.app_metadata,
        }
    });
    assert_eq!(refunds.each_ref().map(|n| n.note.amount), [6, 2]);
    withdraw(&mut host, &wallet, &refunds[0], Some(&refunds[1]), 45);
    for i in [0, 1] {
        assert!(matches!(
            status(&host, i),
            PayWordStatus::Refund { spent: true, .. }
        ));
    }
    let change =
        wallet.scan_pool5_discovery_memos(&scope, &[&host.published_memos()[change_frame]]);
    assert_eq!(change.len(), 1);
    assert_eq!(
        (change[0].note.asset_id, change[0].note.amount),
        (QUOTE, 120)
    );
    withdraw(&mut host, &wallet, &change[0], None, 55);
    assert_eq!(host.vault_balance(&QUOTE), 110);
    eprintln!("Pool5 {tier:?} workers=4+8 buyer=6+2+120 seller=110 idle=10+10");
}
