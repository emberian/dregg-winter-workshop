//! From a verified auction certificate to ordinary Pool5 spendability.
//! Cleartext fixture. Trusted frozen funds and the recipient's trusted
//! snapshot are inputs here. The spend proof does not prove auction issuance.
use dreggference_sdk::dreggfi_router::{ChainDomain, ChainShieldedPool, DreggFiClientWallet};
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
    Pool5DepthMode, Pool5SpendRequest, Pool5VaultInput, WasmPool5Vault,
};

const GOODS: [u8; 32] = [8; 32];
const QUOTE: [u8; 32] = [9; 32];

#[test]
fn partial_fill_reopens_both_assets_and_spends_each_after_restart() {
    let domain = ChainDomain::Solana {
        program_id: [1; 32],
        cluster_genesis: [2; 32],
        pool_id: [3; 32],
    };
    let scope = domain.pool_scope();
    // Simulated WebAuthn outputs. Only the two descriptors go to clearing.
    let recipients = [41, 42].map(|id| {
        DreggFiClientWallet::from_webauthn_prf([id; 32], None)
            .unwrap()
            .descriptor()
    });
    let (mut host, delivery) = {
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
    };
    // The committee and original note preimages are gone. Only the pool
    // and the public delivery record survive between wallet sessions.
    let tier = SolanaSecurityTier::Standard128;
    let auction_root = host.current_root();
    for (turn, (asset, amount)) in [(GOODS, 10), (QUOTE, 140)].into_iter().enumerate() {
        let root = host.current_root();
        let frames = &host.published_memos()[delivery.first_memo..][..2];
        let envelopes = [&frames[0][..], &frames[1][..]];
        let indices = [delivery.first_leaf, delivery.first_leaf + 1];
        let commitments = indices.map(|idx| host.leaf_commitment(idx.into()).unwrap());
        if turn == 1 {
            assert_ne!(root, auction_root);
        }
        let paths = indices.map(|index| host.tree().opening(index).unwrap().0);
        let scan = |wallet: &WasmPool5Vault| {
            wallet
                .scan_pool5_joinsplit_memos(
                    &scope,
                    TREE_POOL5_L1,
                    &root,
                    delivery.first_leaf.into(),
                    &commitments,
                    [&paths[0], &paths[1]],
                    &delivery.memo_hash,
                    envelopes,
                )
                .unwrap()
        };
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
        let offset = 10 * turn as u8;
        let request = Pool5SpendRequest {
            mode: Pool5DepthMode::ProductionD12,
            tier,
            pool_root: root,
            pool_scope: scope,
            tx_asset_id: asset,
            inputs: [
                Pool5VaultInput {
                    note: input.note,
                    is_dummy: false,
                    leaf_idx: input.leaf_idx,
                    path: paths.into_iter().nth(input.memo_index).unwrap(),
                },
                Pool5VaultInput::dummy(12, input.note.owner_root, [77 + offset; 24]),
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
            "depth-12 Pool5 Standard128 withdrawal {turn} proof {} bytes",
            bundle.proof_bytes.len()
        );
    }
    assert_eq!(host.tree().len(), 4 + 2 * 3);
    assert_eq!(
        (host.vault_balance(&GOODS), host.vault_balance(&QUOTE)),
        (0, 110)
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
