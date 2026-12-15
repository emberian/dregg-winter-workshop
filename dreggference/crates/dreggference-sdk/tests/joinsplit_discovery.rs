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
    check_pair(
        &native,
        &wasm,
        scope,
        tree,
        notes,
        [&frame0[..], &frame1[..]],
    );
}

// An immutable pair of randomized V3 frames from the public fixture wallet.
// Pin both decoders to these exact bytes even when both producers change.
#[test]
fn naming_v3_golden_pair() {
    use dreggference_wire::{pool5_discovery::V3_FRAME_LEN, receipt::sha256};
    let native = DreggFiClientWallet::from_webauthn_prf([7; 32], None).unwrap();
    let wasm = WasmPool5Vault::open([7; 32], None).unwrap();
    let notes = [
        DrgPool5Note::standard([8; 32], 17, native.owner_root(), [2; 24]),
        DrgPool5Note::standard([8; 32], 11, wasm.owner_root(), [3; 24]),
    ];
    let pair: &[u8; 2 * V3_FRAME_LEN] = include_bytes!("fixtures/join-v3-pair.bin");
    let (a, b) = pair.split_at(V3_FRAME_LEN);
    assert_eq!(
        hex(sha256(&[a])),
        "7ef7fc200ef685e7753fd87672c5727192493fbad353cf1c2d37823efef467df"
    );
    assert_eq!(
        hex(sha256(&[b])),
        "ba7474a719af83cbc8002b5bc82db915e1235ad931f2d65ffeaf97aeb7ce594a"
    );
    let (hash, root, nfs) = check_pair(
        &native,
        &wasm,
        [11; 32],
        TREE_LAYERLESS_SPINE,
        notes,
        [a, b],
    );
    assert_eq!(
        hex(hash),
        "5105b50f5294f3c763deba2bf1e2b92e9ccee95a80a3542660fa9e3471a6d135"
    );
    assert_eq!(
        hex(root),
        "48bcaf3ef054b599194dce3471cfa5c15a9222dd711494fa943dcae497abfab8"
    );
    assert_eq!(
        hex(nfs[0]),
        "9e9f262c7d3c8c624fa47c351ffc7e0709a11d60e6ef01498a3897ced0b07b3c"
    );
    assert_eq!(
        hex(nfs[1]),
        "2899be47a492a624381f57a961ccc0b216536115ef94ffec25d4482c881419f0"
    );
}
type Hash = [u8; 32];
fn hex(x: Hash) -> String {
    x.iter().map(|v| format!("{v:02x}")).collect()
}
fn check_pair(
    native: &DreggFiClientWallet,
    wasm: &WasmPool5Vault,
    scope: Hash,
    tree: u8,
    notes: [DrgPool5Note; 2],
    envelopes: [&[u8]; 2],
) -> (Hash, Hash, [Hash; 2]) {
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
    (
        hash,
        pool.root(),
        [received[0].nullifier, received[1].nullifier],
    )
}
