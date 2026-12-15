// SPDX-License-Identifier: Apache-2.0 OR MIT
#![cfg(feature = "alloc")]

use dreggference_wire::solana_fill::evidence::{verify, verify_empty, Checkpoint};

const EXPORT: &[u8; 852] = include_bytes!("../../dreggference-sdk/tests/fixtures/solana-fill.bin");

fn file(name: &str) -> Vec<u8> {
    let root = std::env::var_os("SOLANA_EVIDENCE_DIR")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| {
            std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("tests/fixtures/solana-fill-evidence")
        });
    std::fs::read(root.join(name)).unwrap()
}

fn pin(name: &str) -> Checkpoint {
    // A fresh Anvil can mint a new block hash. The vault identity and
    // chain stay fixed across all runs, including the refusal controls.
    let configured = include_bytes!("fixtures/solana-fill-evidence/pin.bin");
    let b = file(name);
    assert_eq!(&b[32..], &configured[32..]);
    Checkpoint::decode(&b).unwrap()
}

#[test]
fn both_receipts_and_post_deadline_gap_for_the_exact_order() {
    let yes = pin("pin.bin");
    let no = pin("empty-pin.bin");
    let fill = verify(&yes, &file("fill.bin")).unwrap();
    assert_eq!(&fill.legacy, EXPORT);
    assert_eq!(fill.checkpoint, yes.block_hash);
    assert_eq!(fill.fill.payout_account, [0x12; 32]);
    assert_eq!(fill.note.amount, 100); // 99 declared, 100 actually paid
    assert_eq!(fill.note.commitment(), EXPORT[788..820]);
    assert_eq!((fill.index, fill.count), (0, 1));
    assert_ne!(fill.committed_root, [0; 32]);
    let absent = verify_empty(&no, &file("empty.bin")).unwrap();
    assert_eq!(absent.checkpoint, no.block_hash);
    assert_ne!(absent.checkpoint, fill.checkpoint);
    assert_eq!(absent.order, EXPORT[..596]);
    assert_eq!(absent.intent_id, fill.fill.claim.intent_id);
    let deadline = u64::from_be_bytes(EXPORT[508..516].try_into().unwrap());
    assert_eq!(absent.timestamp, deadline + 1);
}

#[test]
fn a_negative_requires_both_expiry_and_absence() {
    for (name, reason) in [
        ("at-expiry", "still fillable"),
        ("already-filled", "filled key"),
    ] {
        let trusted = pin(&format!("{name}-pin.bin"));
        let bytes = file(&format!("{name}.bin"));
        assert_eq!(verify_empty(&trusted, &bytes), Err(reason));
    }
}

#[test]
fn independent_pins_and_every_authenticated_path_matter() {
    let fill = file("fill.bin");
    let absent = file("empty.bin");
    let yes = pin("pin.bin");
    let no = pin("empty-pin.bin");
    assert!(verify(&no, &fill).is_err());
    assert!(verify_empty(&yes, &absent).is_err());
    assert!(verify_empty(&yes, &fill).is_err());
    assert!(verify(&no, &absent).is_err());
    assert!(Checkpoint::decode(&file("pin.bin")[..91]).is_none());
    for offset in [0, 32, 40, 60] {
        // block, chain, address, code
        let mut bad = file("pin.bin");
        bad[offset] ^= 1;
        assert!(verify(&Checkpoint::decode(&bad).unwrap(), &fill).is_err());
        let mut bad = file("empty-pin.bin");
        bad[offset] ^= 1;
        assert!(verify_empty(&Checkpoint::decode(&bad).unwrap(), &absent).is_err());
    }
    // Modify the high twelve bytes of the Solana key inside the receipt,
    // then the publication receipt. Neither is part of the legacy prefix.
    let payout = fill.windows(128).position(|w| w == &EXPORT[724..]).unwrap();
    for offset in [
        payout,
        payout + 11,
        payout + 63,
        payout + 64,
        fill.len() - 1,
    ] {
        let mut bad = fill.clone();
        bad[offset] ^= 1;
        assert_eq!(verify(&yes, &bad), Err("trie node hash"));
    }
    // Corrupting the final authenticated storage node never proves a gap.
    let mut bad = absent.clone();
    *bad.last_mut().unwrap() ^= 1;
    assert_eq!(verify_empty(&no, &bad), Err("trie node hash"));
    for len in 0..absent.len() {
        assert!(verify_empty(&no, &absent[..len]).is_err());
    }
    let mut suffix = absent;
    suffix.push(0);
    assert!(verify_empty(&no, &suffix).is_err());
}

#[test]
fn authenticated_receipts_bind_the_quoted_intent() {
    let yes = pin("pin.bin");
    let mut fill = file("fill.bin");
    let start = fill.windows(596).position(|w| w == &EXPORT[..596]).unwrap();
    // The destination receipts stay authentic under this header, but a
    // different receiver produces a different intent and proceeds note.
    fill[start + 220 + 192] ^= 1;
    assert_eq!(verify(&yes, &fill), Err("fill mismatch"));

    let mut absent = file("empty.bin");
    let start = absent
        .windows(596)
        .position(|w| w == &EXPORT[..596])
        .unwrap();
    // A gap at a key is useless with the wrong open-order nonce.
    absent[start + 188] ^= 1;
    assert_eq!(
        verify_empty(&pin("empty-pin.bin"), &absent),
        Err("order mismatch")
    );
}

#[test]
fn committed_nonzero_leaf_requires_exactly_the_left_frontier() {
    let input = include_bytes!("fixtures/solana-fill-evidence/five-fill.bin");
    let pin =
        Checkpoint::decode(include_bytes!("fixtures/solana-fill-evidence/five-pin.bin")).unwrap();
    let fill = verify(&pin, input).unwrap();
    assert_eq!((fill.index, fill.count, fill.frontier.len()), (5, 6, 64));
    assert_eq!(fill.legacy, *EXPORT);
    let record = fill.record().unwrap();
    assert_eq!(&record[104..], &fill.frontier);
    assert_eq!(&record[56..60], &5u32.to_be_bytes());
    for i in 0..64 {
        let mut altered = *input;
        altered[input.len() - 64 + i] ^= 1;
        assert_eq!(verify(&pin, &altered), Err("note not committed"));
    }
    let mut reordered = *input;
    reordered[input.len() - 64..].rotate_left(32);
    assert!(verify(&pin, &reordered).is_err());
    assert!(verify(&pin, &input[..input.len() - 1]).is_err());
    assert_eq!(
        dreggference_wire::solana_fill::origin::frontier_bytes(u32::MAX),
        1536
    );
}
