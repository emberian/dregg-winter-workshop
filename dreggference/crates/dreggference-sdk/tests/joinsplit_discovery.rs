//! One ordered pair, two implementations on both sides of the wire.
use dreggference_sdk::dreggfi_router::{seal_dreggfi_joinsplit_memo, DreggFiClientWallet};
use dreggference_wire::{
    pool5::{DrgPool5Note, SparsePool5Tree},
    pool5_discovery::TREE_LAYERLESS_SPINE,
    pool5_joinsplit::pool5_joinsplit_memo_hash,
};
use panzk_passkey_wasm::pool5::{seal_pool5_joinsplit_memo, WasmPool5Vault};

#[test]
fn sdk_and_wasm_agree_on_mixed_sender_pair() {
    let native = DreggFiClientWallet::from_webauthn_prf([7; 32], None).unwrap();
    let wasm = WasmPool5Vault::open([7; 32], None).unwrap();
    let scope = [11; 32];
    let tree = TREE_LAYERLESS_SPINE;
    let desc = native.descriptor();
    let notes = [
        DrgPool5Note::standard([8; 32], 17, native.owner_root(), [2; 24]),
        DrgPool5Note::standard([8; 32], 11, wasm.owner_root(), [3; 24]),
    ];
    let frame0 = seal_dreggfi_joinsplit_memo(&desc, &scope, &notes, tree, 0).unwrap();
    let frame1 = seal_pool5_joinsplit_memo(
        &desc.ek_1024,
        &desc.dir_id,
        &scope,
        &notes,
        tree,
        1,
        &[15; 32],
    )
    .unwrap();
    let envelopes = [&frame0[..], &frame1[..]];
    let hash = pool5_joinsplit_memo_hash(&envelopes);
    let cm = notes.map(|n| n.commitment());
    let mut pool = SparsePool5Tree::new(12).unwrap();
    pool.insert([17; 32]).unwrap();
    pool.insert(cm[0]).unwrap();
    pool.insert(cm[1]).unwrap();
    let a = pool.opening(1).unwrap().0;
    let b = pool.opening(2).unwrap().0;
    let paths = [&a[..], &b[..]];
    let received = native
        .scan_joinsplit_memos(&scope, tree, &pool.root(), 1, &cm, paths, &hash, envelopes)
        .unwrap();
    let browser = wasm
        .scan_pool5_joinsplit_memos(&scope, tree, &pool.root(), 1, &cm, paths, &hash, envelopes)
        .unwrap();
    assert_eq!(received.len(), 2);
    assert_eq!(browser.len(), 2);
    for (i, (n, w)) in received.iter().zip(&browser).enumerate() {
        assert_eq!(n.note, notes[i]);
        assert_eq!(n.note, w.note);
        assert_eq!(n.leaf_idx, 1 + i as u64);
        assert_eq!(n.leaf_idx, w.leaf_idx);
        assert_eq!(n.nullifier, w.nullifier);
    }
}
