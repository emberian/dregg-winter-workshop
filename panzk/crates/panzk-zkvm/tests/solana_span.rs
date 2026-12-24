// SPDX-License-Identifier: AGPL-3.0-or-later
//! A span of consecutive Solana mainnet slots under one certificate
//! (`panzk_zkvm::solana_slot::span`, prototype; the Lean receiver linked, feature `lean-native`):
//! proved from the slots' captured data ([`SpanCapture`]), written as bytes and received from them
//! by one receiver from what it holds (the epoch's stake rows, the bank hash and last blockhash of
//! the block before the span) and the bank keys it computes from the receipt's shapes; then the
//! receiver's answer when one block, one seam or one byte no longer agrees with the rest.
//!
//! Inputs: under `$SOLANA_SPAN_ROOT` (the repository by default) [`SpanCapture`]'s files, for a
//! span of `$SOLANA_SPAN_SLOTS` blocks (3 by default) ending at slot 482,658,308, certified in
//! block 482,658,310's footer: every block's `consensus/solcap/mainnet/block-<slot>.{wire,entries}`,
//! the tip's `opening.json`, the footer of the block before the span, the carrier's footer and
//! stakes, the epoch's key copies; and every block's bank step under a directory of
//! `$SOLANA_BLOCK_DIR` (`solana-consensus-emit <dir> replay-span block-<slot>.bank ...`, the span's
//! blocks in order: a later step reads the old sides an earlier one wrote).
//!
//! ```sh
//! DSIG_THREADS=1 SOLANA_SPAN_ROOT=... SOLANA_BLOCK_DIR=... cargo test --locked -p panzk-zkvm --features lean-native \
//!     --test solana_span -- --ignored --exact span_receipt_binds_its_blocks --nocapture
//! ```
#![cfg(feature = "lean-native")]
use dsig_field::rng::XofRng;
use panzk_zkvm::solana_slot::span::{SpanCapture, SpanParts, SpanReceiver};
use panzk_zkvm::solana_slot::{Everyday80, Level, Standard128};
use std::path::PathBuf;
use std::time::Instant;

const TIP: u64 = 482_658_308;
const CARRIER: u64 = 482_658_310;

fn capture() -> SpanCapture {
    let root = std::env::var("SOLANA_SPAN_ROOT")
        .map(PathBuf::from)
        .unwrap_or_else(|_| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../.."));
    let slots: usize = std::env::var("SOLANA_SPAN_SLOTS").map_or(3, |n| n.parse().expect("SOLANA_SPAN_SLOTS is a count"));
    assert!(slots >= 3, "the refusals below move two links");
    SpanCapture {
        root,
        first: TIP + 1 - slots as u64,
        slots,
        carrier: CARRIER,
        bank_dirs: std::env::var("SOLANA_BLOCK_DIR").expect("SOLANA_BLOCK_DIR holding <slot>/solana_bank_step_open.* of every block"),
    }
}

/// Where the first transaction of a block's entries (`Solana.SlotReceipt.entry`'s layout) begins,
/// and its length: the first entry that holds one.
fn first_transaction(entries: &[u8]) -> (usize, usize) {
    let le = |at: usize, n: usize| entries[at..at + n].iter().rev().fold(0usize, |a, &x| a << 8 | x as usize);
    let mut at = 4;
    for _ in 0..le(0, 4) {
        at += 8 + 32;
        let txs = le(at, 4);
        at += 4;
        if txs > 0 {
            return (at + 2, le(at, 2));
        }
    }
    panic!("a block with no transaction");
}

/// The span proved as one receipt and received from its bytes on one thread and on several; then,
/// with the same keys, the receiver refuses it whenever a link's claimed bank hash, a seam, a
/// block's entries, a transaction's bytes or the frame no longer agrees with the rest.
#[test]
#[ignore = "proves the epoch's 644 key copies and three mainnet blocks; needs SOLANA_SPAN_ROOT, SOLANA_BLOCK_DIR and scripts/emit-all panzk/alpenglow-cert"]
fn span_receipt_binds_its_blocks() {
    binds_its_blocks::<Everyday80, Standard128>();
}

/// The same at `Standard128`.
#[test]
#[ignore = "as span_receipt_binds_its_blocks, at Standard128"]
fn span_receipt_binds_its_blocks_at_standard128() {
    binds_its_blocks::<Standard128, Everyday80>();
}

fn binds_its_blocks<L: Level, Other: Level>() {
    let span = capture();
    let ranks = span.ranks().unwrap();
    let cert = span.certificate(ranks).unwrap();
    let held = span.held(cert.shred_version.into()).unwrap();

    let t = Instant::now();
    let prover = span.prover::<L>().unwrap();
    println!("{}: prover's layouts and inputs {:.1} s", L::name(), t.elapsed().as_secs_f64());
    let t = Instant::now();
    let (receipt, ms) = prover.prove(&mut XofRng::from_seed([0x5b; 32])).unwrap();
    let bytes = prover.receipt_bytes(&receipt);
    println!("span {}..={TIP} proved in {:.1} s: {} bytes; {ms:?}", span.first, t.elapsed().as_secs_f64(), bytes.len());
    assert_eq!(receipt.links.len(), span.slots - 1);

    let receiver = SpanReceiver::<L>::new(held.clone(), ranks).unwrap();
    let first = receiver.receive_bytes(&bytes, 1).expect("the span is received");
    let st = &first.statement;
    println!("received on one thread, the keys computed from the shapes: {:?}", first.ms);
    println!("bytes by part: {:?} (total {})", first.bytes, first.bytes.total());
    assert_eq!(first.bytes.total(), bytes.len());
    assert_eq!((st.blocks(), st.tip.slot), (span.slots, TIP));
    // The chain the receiver read: each link ends at the bank hash it claims, the next begins there.
    for (k, l) in st.links.iter().enumerate() {
        assert_eq!(l.bank, receipt.links[k].bank);
    }
    // Received again (the keys kept), on four threads: the same statement.
    let again = receiver.receive_bytes(&bytes, 4).expect("the span is received on four threads");
    println!("received on four threads, the keys kept: {:?}", again.ms);
    assert_eq!(again.statement, *st);
    assert!(again.ms.keys.iter().sum::<f64>() < first.ms.keys.iter().sum::<f64>(), "the second receive computes no key");

    // A next receiver holds the tip's bank hash and last blockhash; this one, holding them, has
    // the wrong parent for the span's first block.
    let mut next = held.clone();
    (next.parent, next.parent_last) = (st.tip.bank, st.tip.last);
    let refused = |what: &str, r: &SpanReceiver<L>, bytes: &[u8], want: &[&str]| {
        let e = r.receive_bytes(bytes, 2).expect_err(what);
        println!("refused ({what}): {e}");
        assert!(want.iter().any(|w| e.contains(w)), "{what}: refused with {e:?}, not one of {want:?}");
    };
    let moved = SpanReceiver::<L>::new(next, ranks).unwrap();
    refused("a receiver holding the span's own end as its parent", &moved, &bytes, &["the receiver: "]);

    let parts = SpanParts::read(&bytes).unwrap();

    // A link's claimed bank hash moved by one bit: its own bank step no longer ends there (and
    // the next no longer begins there).
    let mut bank = parts.links[0].bank.to_vec();
    bank[7] ^= 1;
    refused("a link's claimed bank hash moved", &receiver, &with(&parts, |p| p.links[0].bank = &bank), &["bank step of block 0"]);

    // The seam between two links broken another way: the second link's bank proof on the first.
    refused("two links' bank proofs exchanged", &receiver, &with(&parts, |p| {
        let (a, b) = (p.links[0].proof, p.links[1].proof);
        (p.links[0].proof, p.links[1].proof) = (b, a);
    }), &["bank step of block 0", "seam: "]);

    // The old sides the second and third blocks read: without the seam proof, with a word of it moved,
    // and with a record's place in the shape moved (another key, whose proof this is not).
    assert!(!parts.seam.is_empty(), "consecutive mainnet slots rewrite accounts, so later steps read earlier ones' records");
    println!("the seam: {} bytes", parts.seam.len());
    refused("the seam proof left out", &receiver, &with(&parts, |p| p.seam = b""), &["seam: a block reads"]);
    let mut seam = parts.seam.to_vec();
    *seam.last_mut().unwrap() ^= 1;
    refused("a seam value moved", &receiver, &with(&parts, |p| p.seam = &seam), &["seam", "bank step"]);
    let mut shape = parts.links[1].shape.to_vec();
    // The last pick's number, its last digit: another record of the step before.
    *shape.last_mut().unwrap() ^= 1;
    refused("a read record's source moved", &receiver, &with(&parts, |p| p.links[1].shape = &shape), &["seam", "bank step", "bank key"]);

    // The links in another order: the second's entries do not chain from the held last blockhash.
    refused("the links exchanged", &receiver, &with(&parts, |p| p.links.swap(0, 1)), &["the receiver: "]);

    // A link left out: the next block's entries do not chain from the block before it.
    refused("the first link left out", &receiver, &with(&parts, |p| {
        p.links.remove(0);
    }), &["the receiver: ", "span: it counts"]);

    // A transaction left out of a link: its entry counts one more than it holds.
    let (tx, len) = first_transaction(parts.links[1].entries);
    let missing = [&parts.links[1].entries[..tx - 2], &parts.links[1].entries[tx + len..]].concat();
    refused("a transaction left out of a link", &receiver, &with(&parts, |p| p.links[1].entries = &missing), &["the receiver: "]);

    // A signature forged: one bit of a transaction's first signature. The proof of history mixes
    // the signatures in, so the entry's hash no longer follows.
    let mut forged = parts.links[1].entries.to_vec();
    forged[tx + 1] ^= 1;
    refused("a signature's bit moved", &receiver, &with(&parts, |p| p.links[1].entries = &forged), &["the receiver: "]);

    // A signed message forged: the last byte of that transaction. The proof of history does not
    // see it (it mixes signatures only); the signature no longer verifies on it.
    let mut message = parts.links[1].entries.to_vec();
    message[tx + len - 1] ^= 1;
    refused("a signed message's bit moved", &receiver, &with(&parts, |p| p.links[1].entries = &message), &["signatures"]);

    // The frame: a link more than the receipt holds, the signature count moved, a slot receipt's
    // tag, a byte appended.
    let mut more = bytes.clone();
    more[24..32].copy_from_slice(&(parts.links.len() as u64 + 1).to_le_bytes());
    refused("the link count moved", &receiver, &more, &["span:"]);
    refused("the signature count moved", &receiver, &with(&parts, |p| p.signatures -= 1), &["the span counts", "span:"]);
    let mut slot = bytes.clone();
    slot[..8].copy_from_slice(b"SLOTRCP2");
    refused("a slot receipt's tag", &receiver, &slot, &["not SPANRCP3"]);
    refused("a byte appended", &receiver, &[&bytes[..], &[0]].concat(), &["span:"]);

    // The other level's receiver.
    let other = SpanReceiver::<Other>::new(held, ranks).unwrap();
    let e = other.receive_bytes(&bytes, 1).expect_err("the other level's receiver");
    println!("refused (the other level's receiver): {e}");
    assert!(e.contains("level word"), "{e}");

    // The untouched span is still received.
    receiver.receive_bytes(&with(&parts, |_| ()), 1).expect("the span written back from its parts is received");
}

/// The bytes of `parts` after `edit`.
fn with<'a>(parts: &SpanParts<'a>, edit: impl FnOnce(&mut SpanParts<'a>)) -> Vec<u8> {
    let mut p = parts.clone();
    edit(&mut p);
    p.write()
}

/// A conservation section over a span's blocks (`panzk_zkvm::solana_slot::partial_zk`): found in the blocks'
/// account changes, proved with the span, and received with it; then the span with its section altered, taken
/// out, or read by a receiver that holds other mints.
///
/// Inputs beside [`SpanCapture`]'s: `$SOLANA_SBNK_DIR/block-<slot>.bank` (`SBNK` v2) of the span's blocks and
/// of those from `$SOLANA_FOLLOW_FROM` (the span's first by default), whose mints and lookup tables both sides
/// hold.
#[test]
#[ignore = "reads captured mainnet slots; minutes"]
fn span_receipt_carries_a_conservation_section() {
    use panzk_zkvm::solana_slot::partial_zk::{HeldAccounts, PartialExecProof, parse_sbnk_v2_changes};
    let span = capture();
    let sbnk = PathBuf::from(std::env::var("SOLANA_SBNK_DIR").expect("SOLANA_SBNK_DIR holding block-<slot>.bank"));
    let from = std::env::var("SOLANA_FOLLOW_FROM").map_or(span.first, |n| n.parse().expect("SOLANA_FOLLOW_FROM is a slot"));
    let mut accounts = HeldAccounts { slot: span.first - 1, ..HeldAccounts::default() };
    for slot in from..span.first {
        if let Ok(b) = std::fs::read(sbnk.join(format!("block-{slot}.bank"))) {
            accounts.follow(slot, &parse_sbnk_v2_changes(&b).unwrap());
        }
    }
    accounts.learn(span.first - 1, &[]);

    let mut prover = span.prover::<Everyday80>().unwrap();
    prover.accounts = Some((span.block_accounts(&sbnk).unwrap(), accounts.clone()));
    let mut rng = XofRng::from_seed([0x3C; 32]);
    let (receipt, ms) = prover.prove(&mut rng).unwrap();
    let bytes = prover.receipt_bytes(&receipt);
    println!("section: found in {:.0} ms, proved in {:.0} ms; {} mints and tables held", ms.partial.0, ms.partial.1, accounts.images.len());

    let ranks = span.ranks().unwrap();
    let version = span.certificate(ranks).unwrap().shred_version;
    let mut receiver = SpanReceiver::<Everyday80>::new(span.held(version.into()).unwrap(), ranks).unwrap();
    receiver.accounts = accounts;
    let r = receiver.receive_bytes(&bytes, 4).unwrap();
    println!("{}\nreceived in {:.1} ms of {:.1}; {} of {} B", r.partial.expect("a section"), r.ms.partial, r.ms.wall, r.bytes.partial, r.bytes.total());
    assert_eq!(r.seen, receipt.partial.as_ref().unwrap().seen);

    let parts = SpanParts::read(&bytes).unwrap();
    let with = |section: &[u8]| receiver.receive_bytes(&SpanParts { partial: section, ..parts.clone() }.write(), 4);
    // The span stands without its section, which then says nothing.
    assert_eq!(with(&[]).unwrap().partial, None);
    let altered = |edit: &dyn Fn(&mut PartialExecProof)| {
        let mut p = receipt.partial.clone().unwrap();
        edit(&mut p);
        with(&p.to_bytes()).expect_err("an altered section")
    };
    let e = altered(&|p| p.blocks[0].accounts.iter_mut().find_map(|a| a.post.as_mut()).unwrap().lamports += 1);
    assert!(e.contains("BankOpen binding refused"), "{e}");
    let e = altered(&|p| {
        p.blocks.last_mut().unwrap().steps.pop();
    });
    assert!(e.contains("partial-zk"), "{e}");
    if receipt.partial.as_ref().unwrap().blocks.len() > 1 {
        let e = altered(&|p| p.blocks.swap(0, 1));
        assert!(e.contains("not the receipt's in order"), "{e}");
    }
    for k in 0..8 {
        let mut b = parts.partial.to_vec();
        let at = k * b.len() / 8 + 11;
        b[at] ^= 1 << k;
        assert!(with(&b).is_err(), "byte {at} of the section");
    }
}
