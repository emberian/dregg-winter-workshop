//! From a verified auction certificate to ordinary Pool5 spendability.
//! Cleartext fixture. Trusted frozen funds and the recipient's trusted
//! snapshot are inputs here. The spend proof does not prove auction issuance.
use dreggference_sdk::dreggfi_router::{
    seal_dreggfi_discovery_memo, seal_dreggfi_joinsplit_memo, AuctionDelivery, ChainDomain,
    ChainShieldedPool, DreggFiClientWallet,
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

/// The service ticks here represent simulated work. Funding, tick verification,
/// settlement and the recipient wallets use the ordinary shielded circuits.
#[test]
fn auction_change_funds_meter_and_worker_collects_after_client_departure() {
    use dreggference_wire::pool5_joinsplit::pool5_joinsplit_memo_hash;
    use dreggference_wire::pool5_payword::{
        pool5_payword_binding, prove_pool5_payword_settle_os, Pool5PayWordSettleWitness,
        ShieldedPayWordPayer, ShieldedPayWordVerifier, PAYWORD_SETTLE_MODE_REFUND,
        PAYWORD_SETTLE_MODE_TICKS, POOL5_PAYWORD_DEFAULT_MAX_STEPS,
    };
    use panzk_passkey::prf_custody::FaceIdPrfCustody;
    let (mut host, delivery) = cleared_auction();
    let tier = fixture_tier();
    let scope = host.pool_scope();
    let descriptor = |id| {
        DreggFiClientWallet::from_webauthn_prf([id; 32], None)
            .unwrap()
            .descriptor()
    };
    let worker = descriptor(43);
    let buyer = descriptor(42);
    let channel_secret = [70; 32];
    let channel_salt = [71; 24];
    let (terms, channel, voucher, change_delivery) = {
        let wallet = WasmPool5Vault::open([42; 32], None).unwrap();
        let received = scan_pair(&host, delivery, &wallet);
        let quote = &received[1];
        assert_eq!((quote.note.asset_id, quote.note.amount), (QUOTE, 140));
        let mut payer = ShieldedPayWordPayer::new(
            [72; 32],
            scope,
            10,
            2,
            500,
            worker.owner_root,
            buyer.owner_root,
        )
        .unwrap();
        let terms = *payer.terms();
        // The standard change and dummy fee form a contiguous output pair.
        let change = [
            DrgPool5Note::standard(QUOTE, 120, buyer.owner_root, [74; 24]),
            DrgPool5Note::standard(QUOTE, 0, buyer.owner_root, [75; 24]),
        ];
        let frames = [0, 1].map(|i| {
            seal_dreggfi_joinsplit_memo(&buyer, &scope, &change, TREE_POOL5_L1, i).unwrap()
        });
        let memo_hash = pool5_joinsplit_memo_hash(&[&frames[0], &frames[1]]);
        let req = Pool5SpendRequest::fund_payword_channel(
            Pool5DepthMode::ProductionD12,
            tier,
            host.current_root(),
            scope,
            QUOTE,
            [
                Pool5VaultInput {
                    note: quote.note,
                    is_dummy: false,
                    leaf_idx: quote.leaf_idx,
                    path: host.tree().opening(quote.leaf_idx as u32).unwrap().0,
                },
                Pool5VaultInput::dummy(12, buyer.owner_root, [73; 24]),
            ],
            20,
            &terms,
            &channel_secret,
            channel_salt,
            change[0],
            change[1],
            pool5_spend_binding(&[1; 32], &[3; 32], &[0; 32], &[0; 32], 0, &memo_hash),
        );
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
        let ([channel, first_leaf, _], _) = host.apply_spend_transition(&stmt).unwrap();
        let change_delivery = AuctionDelivery {
            first_leaf,
            first_memo: host.published_memos().len(),
            memo_hash,
        };
        for frame in frames {
            host.publish_memo(frame);
        }
        assert!(host.is_nullifier_spent(&quote.nullifier));
        assert!(!host.is_nullifier_spent(&received[0].nullifier));
        assert_eq!(host.vault_balance(&QUOTE), 250);
        let mut verifier = ShieldedPayWordVerifier::new(terms, scope, 3).unwrap();
        for tick in [3, 6] {
            let wire = payer.issue_tick(tick).unwrap().to_wire_bytes();
            assert_eq!(verifier.verify_wire_tick(&wire).unwrap(), 3);
            assert!(verifier.verify_wire_tick(&wire).is_err());
        }
        (terms, channel, verifier.current_voucher(), change_delivery)
    };
    // Only the agreed channel opening and cumulative voucher survive at the worker.
    let (stmt, proof, envelopes, memo_hash) = {
        let custody = FaceIdPrfCustody::from_prf_secret([43; 32]).unwrap();
        let outputs = [
            terms.payee_proceeds_note(QUOTE, 12, [77; 24]),
            terms.payer_refund_note(QUOTE, 8, [78; 24]),
        ];
        let envelopes = [0, 1].map(|i| {
            seal_dreggfi_joinsplit_memo(
                [&worker, &buyer][i],
                &scope,
                &outputs,
                TREE_POOL5_L1,
                i as u8,
            )
            .unwrap()
        });
        let hash = pool5_joinsplit_memo_hash(&[&envelopes[0], &envelopes[1]]);
        let wit = Pool5PayWordSettleWitness {
            depth: 12,
            max_steps: POOL5_PAYWORD_DEFAULT_MAX_STEPS,
            pool_root: host.current_root(),
            pool_scope: scope,
            asset_id: QUOTE,
            deposit_amt: 20,
            salt_in: channel_salt,
            leaf_idx: channel.into(),
            chan_secret: channel_secret,
            terms,
            path: host.tree().opening(channel).unwrap().0,
            k: voucher.tick.into(),
            tick_preimage: voucher.preimage,
            payee_salt: [77; 24],
            refund_salt: [78; 24],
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
    };
    // Counterfactual from the same funded root. If no worker settles by
    // expiry, the payer can reclaim the entire escrow with no tick secret.
    // A voucher alone does not protect an offline worker past that race.
    let mut idle = host.clone();
    let whole = terms.payer_refund_note(QUOTE, 20, [81; 24]);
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
                pool_root: idle.current_root(),
                pool_scope: scope,
                asset_id: QUOTE,
                deposit_amt: 20,
                salt_in: channel_salt,
                leaf_idx: channel.into(),
                chan_secret: channel_secret,
                terms,
                path: idle.tree().opening(channel).unwrap().0,
                k: 0,
                tick_preimage: terms.pay_root,
                payee_salt: [82; 24],
                refund_salt: [81; 24],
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
            &stmt,
            &proof,
            tier,
            501,
            [79; 32],
            [80; 32],
            envelopes.to_vec()
        )
        .is_err());
    drop(reopened);
    let collect = |pool: &mut ChainShieldedPool, frames| {
        pool.settle_payword(&stmt, &proof, tier, 450, [79; 32], [80; 32], frames)
    };
    let first_memo = host.published_memos().len();
    let mut changed = envelopes.to_vec();
    changed[0][100] ^= 1;
    assert!(collect(&mut host, changed).is_err());
    assert!(collect(&mut host, envelopes.iter().rev().cloned().collect()).is_err());
    assert_eq!(host.published_memos().len(), first_memo);
    assert!(!host.is_nullifier_spent(&stmt.nf));
    let (first_leaf, count) = collect(&mut host, envelopes.to_vec()).unwrap();
    assert_eq!(count, 2);
    let receipt = AuctionDelivery {
        first_leaf,
        first_memo,
        memo_hash,
    };
    assert!(collect(&mut host, envelopes.into()).is_err());
    assert!(refund(&mut host, 500).is_err());
    assert_eq!(host.published_memos().len(), first_memo + 2);
    assert!(host.is_nullifier_spent(&stmt.nf));
    assert_eq!(host.vault_balance(&QUOTE), 250);
    for (id, amount) in [(43, 12), (42, 8)] {
        let reopened = WasmPool5Vault::open([id; 32], None).unwrap();
        let change = if id == 42 {
            let change = scan_pair(&host, change_delivery, &reopened);
            assert_eq!(
                (change[0].note.asset_id, change[0].note.amount),
                (QUOTE, 120)
            );
            assert!(!host.is_nullifier_spent(&change[0].nullifier));
            change.into_iter().next()
        } else {
            None
        };
        let found = scan_pair(&host, receipt, &reopened);
        assert_eq!(found.len(), 1);
        assert_eq!(
            (found[0].note.asset_id, found[0].note.amount),
            (QUOTE, amount)
        );
        assert!(!host.is_nullifier_spent(&found[0].nullifier));
        // Worker exits first. The buyer then consolidates the unused channel
        // value and the unreserved change against the updated root.
        withdraw(&mut host, &reopened, &found[0], change.as_ref(), id);
    }
    assert_eq!(host.vault_balance(&QUOTE), 110);
    eprintln!(
        "depth-12 Pool5 {tier:?} worker collection {} bytes",
        proof.proof_bytes.len()
    );
}
