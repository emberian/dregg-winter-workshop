//! From a verified auction certificate to ordinary Pool5 spendability.
//! Cleartext fixture. Frozen funds, atomic append and the recipient's trusted
//! snapshot are inputs here. The spend proof does not prove auction issuance.
use dreggference_sdk::dreggfi_router::{seal_dreggfi_joinsplit_memo, DreggFiClientWallet};
use dreggference_wire::{
    pool5::{pool5_scope, pool5_spend_binding, DrgPool5Note, SparsePool5Tree},
    pool5_discovery::TREE_POOL5_L1,
    pool5_joinsplit::pool5_joinsplit_memo_hash,
};
use dsig_dark_coord::dark_fba::{
    clear_ext5_fba,
    funded::{FundedBatch, FundedOrder, Holdings, Terms},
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
fn partial_fill_reopens_both_assets_and_spends_goods() {
    let scope = pool5_scope(&[1; 32], &[2; 32], &[3; 32]);
    let mut pool = SparsePool5Tree::new(12).unwrap();
    // Simulated WebAuthn outputs. Only the two descriptors go to clearing.
    let recipients = [41, 42].map(|id| {
        DreggFiClientWallet::from_webauthn_prf([id; 32], None)
            .unwrap()
            .descriptor()
    });
    let (commitments, memo_hash, frames) = {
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
        let mut batch = FundedBatch::freeze(address, salt, terms, &locks).unwrap();
        let cert = clear_ext5_fba(&committee, address, salt).unwrap().cert;
        assert_eq!((cert.price, cert.dual), (2, 5));
        let issued = batch.settle(&cert, 7).unwrap();
        // Fixed goods/quote order even for a zero balance. Test salts only.
        let pairs = [0, 1].map(|i| {
            let h = issued[i];
            let notes = [
                DrgPool5Note::standard(GOODS, h.goods, h.owner, [20 + 2 * i as u8; 24]),
                DrgPool5Note::standard(QUOTE, h.quote, h.owner, [21 + 2 * i as u8; 24]),
            ];
            let frames = [0, 1].map(|slot| {
                seal_dreggfi_joinsplit_memo(&recipients[i], &scope, &notes, TREE_POOL5_L1, slot)
                    .unwrap()
            });
            let cms = notes.map(|n| n.commitment());
            for cm in cms {
                pool.insert(cm).unwrap();
            }
            let digest = pool5_joinsplit_memo_hash(&[&frames[0], &frames[1]]);
            (cms, digest, frames)
        });
        let [_, buyer] = pairs;
        buyer
    };
    // The committee, book, original note preimages and settlement state are gone.
    let envelopes = [&frames[0][..], &frames[1][..]];
    let [goods_path, quote_path] = [2, 3].map(|index| pool.opening(index).unwrap().0);
    let scan = |wallet: &WasmPool5Vault| {
        wallet
            .scan_pool5_joinsplit_memos(
                &scope,
                TREE_POOL5_L1,
                &pool.root(),
                2,
                &commitments,
                [&goods_path, &quote_path],
                &memo_hash,
                envelopes,
            )
            .unwrap()
    };
    let seller = WasmPool5Vault::open([41; 32], None).unwrap();
    assert!(scan(&seller).is_empty());
    let buyer = WasmPool5Vault::open([42; 32], None).unwrap();
    let notes = scan(&buyer);
    assert_eq!(notes.len(), 2);
    assert_eq!((notes[0].note.asset_id, notes[0].note.amount), (GOODS, 10));
    assert_eq!((notes[1].note.asset_id, notes[1].note.amount), (QUOTE, 140));
    let input = &notes[0];
    let tier = SolanaSecurityTier::Standard128;
    let request = Pool5SpendRequest {
        mode: Pool5DepthMode::ProductionD12,
        tier,
        pool_root: pool.root(),
        pool_scope: scope,
        tx_asset_id: GOODS,
        inputs: [
            Pool5VaultInput {
                note: input.note,
                is_dummy: false,
                leaf_idx: input.leaf_idx,
                path: goods_path,
            },
            Pool5VaultInput::dummy(12, input.note.owner_root, [77; 24]),
        ],
        outputs: [81, 82, 83]
            .map(|s| DrgPool5Note::standard(GOODS, 0, input.note.owner_root, [s; 24])),
        pub_out: 10,
        reveal_pub_asset_when_zero: false,
        binding: pool5_spend_binding(&[1; 32], &[3; 32], &[91; 32], &[92; 32], 0, &[0; 32]),
    };
    let bundle = buyer.prove_spend(&request, &[97; 32]).unwrap();
    assert_eq!(bundle.verify(tier).unwrap(), tier);
    assert_eq!(bundle.statement.nf0, input.nullifier);
    assert_eq!(bundle.statement.pub_out, 10);
    assert_eq!(bundle.statement.pub_asset, GOODS);
    eprintln!(
        "depth-12 Pool5 Standard128 withdrawal proof {} bytes",
        bundle.proof_bytes.len()
    );
}
