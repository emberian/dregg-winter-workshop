//! A wallet can seal both jobs before either is placed on its destination tree.
use dreggference_wire::{
    pool5::{DrgPool5Note, SparsePool5Tree, pool5_nullifier},
    pool5_discovery::{TREE_LAYERLESS_SPINE, TREE_POOL5_L1, V3_FRAME_LEN, v3_envelope},
    pool5_joinsplit::pool5_joinsplit_memo_hash,
};
use panzk_passkey::prf_custody::FaceIdPrfCustody;
use panzk_passkey_wasm::pool5::{WasmPool5Vault, seal_pool5_joinsplit_memo};

const SCOPE: [u8; 32] = [43; 32];

fn pair(to: &WasmPool5Vault, change: &WasmPool5Vault, amount: u8) -> [DrgPool5Note; 2] {
    [
        DrgPool5Note::standard([6; 32], amount.into(), to.owner_root(), [amount; 24]),
        DrgPool5Note::standard([6; 32], 9, change.owner_root(), [amount + 1; 24]),
    ]
}

fn seal(wallets: [&WasmPool5Vault; 2], notes: &[DrgPool5Note; 2], tree: u8) -> [Vec<u8>; 2] {
    std::array::from_fn(|slot| {
        let desc = wallets[slot].descriptor();
        let frame = seal_pool5_joinsplit_memo(
            &desc.ek_1024,
            &desc.dir_id,
            &SCOPE,
            notes,
            tree,
            slot as u8,
            &[17 + slot as u8; 32],
        )
        .unwrap();
        assert_eq!(frame.len(), V3_FRAME_LEN);
        assert_eq!(v3_envelope(&frame, tree, slot as u8).unwrap().len(), 2126);
        frame
    })
}

#[test]
fn simultaneous_senders_can_land_in_reverse_order() {
    let alice = WasmPool5Vault::open([1; 32], None).unwrap();
    let bob = WasmPool5Vault::open([2; 32], None).unwrap();
    let carol = WasmPool5Vault::open([3; 32], None).unwrap();
    for tree in [TREE_POOL5_L1, TREE_LAYERLESS_SPINE] {
        let mut pool = SparsePool5Tree::new(2).unwrap();
        let a = pair(&alice, &bob, 42);
        let b = pair(&alice, &carol, 84);
        let fa = seal([&alice, &bob], &a, tree);
        let fb = seal([&alice, &carol], &b, tree);
        // Three unrelated leaves, crossing the first quaternary boundary.
        for cm in [[8; 32], [9; 32], [10; 32]] {
            pool.insert(cm).unwrap();
        }
        for note in b.iter().chain(&a) {
            pool.insert(note.commitment()).unwrap();
        }
        for (first, notes, frames, sender, sender_key) in
            [(3, b, fb, &carol, 3), (5, a, fa, &bob, 2)]
        {
            let cm = notes.map(|note| note.commitment());
            let raw = [frames[0].as_slice(), frames[1].as_slice()];
            let mh = pool5_joinsplit_memo_hash(&raw);
            let paths = [
                pool.opening(first).unwrap().0,
                pool.opening(first + 1).unwrap().0,
            ];
            for (slot, wallet, key) in [(0, &alice, 1), (1, sender, sender_key)] {
                let opened = wallet
                    .scan_pool5_joinsplit_memos(
                        &SCOPE,
                        tree,
                        &pool.root(),
                        first.into(),
                        &cm,
                        [&paths[0], &paths[1]],
                        &mh,
                        raw,
                    )
                    .unwrap();
                assert_eq!(opened.len(), 1);
                let found = &opened[0];
                assert_eq!(found.note, notes[slot]);
                assert_eq!(found.memo_index, slot);
                assert_eq!(found.leaf_idx, first as u64 + slot as u64);
                // Derive the canonical nullifier directly from the fixture PRF.
                // The output slot and the predicted index before proving are
                // both different from the actual append position.
                let custody = FaceIdPrfCustody::from_prf_secret([key; 32]).unwrap();
                assert_eq!(found.commitment, cm[slot]);
                assert_eq!(
                    found.nullifier,
                    pool5_nullifier(
                        custody.sk_spend(),
                        &cm[slot],
                        first as u64 + slot as u64,
                        &SCOPE,
                    )
                );
                assert_ne!(
                    found.nullifier,
                    pool5_nullifier(custody.sk_spend(), &cm[slot], slot as u64, &SCOPE,)
                );
            }
        }
    }
}

#[test]
fn reject_misplaced_or_relabelled_frames_and_noncanonical_paths() {
    let alice = WasmPool5Vault::open([1; 32], None).unwrap();
    let bob = WasmPool5Vault::open([2; 32], None).unwrap();
    let notes = pair(&alice, &bob, 42);
    let mut pool = SparsePool5Tree::new(2).unwrap();
    let cm = notes.map(|note| note.commitment());
    pool.insert(cm[0]).unwrap();
    pool.insert(cm[1]).unwrap();
    let frames = seal([&alice, &bob], &notes, 0);
    let raw = [frames[0].as_slice(), frames[1].as_slice()];
    let hash = pool5_joinsplit_memo_hash(&raw);
    let p0 = pool.opening(0).unwrap().0;
    let p1 = pool.opening(1).unwrap().0;
    let paths = [&p0[..], &p1[..]];
    let root = pool.root();
    let scan = |scope: &[u8; 32],
                tree,
                root: &[u8; 32],
                first,
                paths: [&[_]; 2],
                mh: &[u8; 32],
                pair: [&[u8]; 2]| {
        alice.scan_pool5_joinsplit_memos(scope, tree, root, first, &cm, paths, mh, pair)
    };
    assert!(scan(&SCOPE, 1, &root, 0, paths, &hash, raw).is_err());
    assert!(scan(&SCOPE, 0, &[0; 32], 0, paths, &hash, raw).is_err());
    assert!(scan(&SCOPE, 0, &root, 1, paths, &hash, raw).is_err());
    assert!(scan(&SCOPE, 0, &root, 16, paths, &hash, raw).is_err());
    assert!(scan(&SCOPE, 0, &root, u64::MAX, paths, &hash, raw).is_err());
    assert!(scan(&SCOPE, 0, &root, 0, paths, &[0; 32], raw).is_err());
    assert!(scan(&SCOPE, 0, &root, 0, paths, &hash, [raw[1], raw[0]]).is_err());
    assert!(
        scan(&[0; 32], 0, &root, 0, paths, &hash, raw)
            .unwrap()
            .is_empty()
    );
    let mut invalid = p1.clone();
    invalid[0].position |= 4;
    assert!(scan(&SCOPE, 0, &root, 0, [&p0, &invalid], &hash, raw).is_err());
    // Even after recomputing the public memo hash, modified tree labels and
    // a foreign sibling output fail the encrypted context checks.
    let mut switched = frames.clone();
    for f in &mut switched {
        f[8] = 1;
    }
    let mislabeled = [&switched[0][..], &switched[1][..]];
    assert!(
        scan(
            &SCOPE,
            1,
            &root,
            0,
            paths,
            &pool5_joinsplit_memo_hash(&mislabeled),
            mislabeled
        )
        .unwrap()
        .is_empty()
    );
    let other = seal([&alice, &bob], &[notes[0], pair(&alice, &bob, 54)[1]], 0);
    let mixed = [&other[0][..], raw[1]];
    assert!(
        scan(
            &SCOPE,
            0,
            &root,
            0,
            paths,
            &pool5_joinsplit_memo_hash(&mixed),
            mixed
        )
        .unwrap()
        .is_empty()
    );
    let wrong_owner = seal([&alice, &alice], &notes, 0);
    let wrong = [&wrong_owner[0][..], &wrong_owner[1][..]];
    assert_eq!(
        scan(
            &SCOPE,
            0,
            &root,
            0,
            paths,
            &pool5_joinsplit_memo_hash(&wrong),
            wrong
        )
        .unwrap()
        .len(),
        1
    );
}
