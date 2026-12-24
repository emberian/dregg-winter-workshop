//! One receipt for Solana mainnet slot 482,658,308 (`panzk_zkvm::solana_slot`, prototype; the
//! Lean receiver linked, feature `lean-native`): proved from the slot's captured data ([`Capture`]),
//! written as bytes and received from them by one receiver from what it holds (the epoch's stake
//! rows, the parent's bank hash and last blockhash) and the bank key it computes from the receipt's
//! shape, its bytes and receive
//! time by part; the bytes read back to the same receipt; and the receiver's answer when one byte,
//! one length or one shared field no longer agrees with the rest. Once at each security level
//! (`solana_slot::Level`): a receipt of one level is refused by the other level's receiver.
//!
//! Inputs: [`Capture`]'s files under the repository and the bank step under a directory of
//! `$SOLANA_BLOCK_DIR` (`solana-consensus-emit <dir>/482658308 replay block-482658308.bank`).
//!
//! ```sh
//! DSIG_THREADS=1 SOLANA_BLOCK_DIR=... cargo test --locked -p panzk-zkvm --features lean-native --test solana_slot \
//!     -- --ignored --exact slot_receipt_binds_its_parts --nocapture
//! ... --exact slot_receipt_binds_its_parts_at_standard128 --nocapture
//! ```
#![cfg(feature = "lean-native")]
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::LoadedSlabCircuit;
use panzk_zkvm::solana_slot::{
    BANK_WORDS, Capture, Everyday80, Level, ProveMs, ReceiptParts, Receiver, SlotReceipt, Standard128, lean_open_key,
};
use std::path::PathBuf;
use std::time::Instant;

const SLOT: u64 = 482_658_308;
const CARRIER: u64 = 482_658_310;
const OTHER: u64 = 482_658_396;

fn root() -> PathBuf {
    PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").unwrap_or_else(|_| env!("CARGO_MANIFEST_DIR").to_string())).join("../../..")
}

/// Where a receipt's level word and signature count are: after the tag.
const LEVEL_AT: usize = 8;
const COUNT_AT: usize = 16;

/// The offsets of a receipt's length words: the shared fields', the epoch proof's, the
/// certificate proofs', each signature proof's, the shape's, the bank proof's and the partial
/// execution proof's.
fn length_words(bytes: &[u8]) -> Vec<usize> {
    let word = |at: usize| u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap()) as usize;
    let mut at = 24;
    let mut out = Vec::new();
    for _ in 0..3 {
        out.push(at);
        at += 8 + word(at);
    }
    let batches = word(at);
    at += 8;
    for _ in 0..batches + 3 {
        out.push(at);
        at += 8 + word(at);
    }
    assert_eq!(at, bytes.len());
    out
}

/// Where the first change of a shape (`PanZk.Solana.BankOpen.encode`) has its differing word and,
/// after it, the flag that its old side is read. The change must be a pair: another word is then another
/// circuit.
fn first_diff_at(shape: &[u8]) -> usize {
    let number = |at: &mut usize| {
        let (mut n, mut k) = (0usize, 0);
        loop {
            let b = shape[*at];
            *at += 1;
            n |= ((b & 127) as usize) << (7 * k);
            k += 1;
            if b < 128 {
                return n;
            }
        }
    };
    let mut at = 0;
    number(&mut at);
    let mut side = || {
        assert_eq!(shape[at], 1);
        at += 1;
        number(&mut at)
    };
    assert_eq!(side(), side(), "the first change is a pair");
    for _ in 0..number(&mut at) {
        number(&mut at);
    }
    at
}

/// Slot 482,658,308 proved as one receipt, written as bytes and received from them by one
/// receiver; the bytes read back to the same receipt and are refused whole when a byte is added
/// or dropped or a length moves; then the receiver refuses the receipt whenever one shared field
/// or held value no longer agrees with the rest.
#[test]
#[ignore = "proves the epoch's 644 key copies (about 7 GB) and the slot; needs SOLANA_BLOCK_DIR and scripts/emit-all panzk/alpenglow-cert"]
fn slot_receipt_binds_its_parts() {
    binds_its_parts::<Everyday80, Standard128>();
}

/// The same at `Standard128`: challenges in the quadratic extensions, the bank step at `Qrom128`.
#[test]
#[ignore = "proves the epoch's 644 key copies and the slot at Standard128; needs SOLANA_BLOCK_DIR and scripts/emit-all panzk/alpenglow-cert"]
fn slot_receipt_binds_its_parts_at_standard128() {
    binds_its_parts::<Standard128, Everyday80>();
}

/// The receipt proved and received at level `L`; `Other` is the other level.
fn binds_its_parts<L: Level, Other: Level>() {
    let capture = Capture {
        root: root(),
        slot: SLOT,
        carrier: CARRIER,
        bank_dirs: std::env::var("SOLANA_BLOCK_DIR").expect("SOLANA_BLOCK_DIR holding 482658308/solana_bank_step_open.*"),
    };
    let n = capture.ranks().unwrap();
    let cert = capture.certificate(CARRIER, n).unwrap();
    assert_eq!(cert.slot, SLOT);
    let held = capture.held(cert.shred_version.into()).unwrap();
    let bank = capture.bank().unwrap();
    let (slcl, frozen) = (bank.slcl.clone(), bank.frozen.clone());

    // The prover.
    let t = Instant::now();
    let prover = capture.prover::<L>(n, &cert, bank).unwrap();
    let setup = t.elapsed().as_secs_f64();
    let signatures: usize = prover.sigs.iter().map(|(sc, _)| sc.n).sum();
    let shared_ok = capture.shared(&cert, |_, _| ()).unwrap();
    // A fixed seed: the printed bytes and times are comparable between runs.
    let (receipt, pms) = prover.prove(shared_ok.clone(), &mut XofRng::from_seed([0x5b; 32])).unwrap();
    println!(
        "slot {SLOT} proved as one receipt at {} (prover layouts {setup:.1} s): {}",
        L::name(),
        pms.0.iter().zip(ProveMs::NAMES).map(|(ms, n)| format!("{n} {ms:.0} ms")).collect::<Vec<_>>().join(", ")
    );

    // Its bytes: each proof's wire form is its `byte_len`, the receipt reads back to itself and
    // writes the same bytes again.
    let bytes = prover.receipt_bytes(&receipt);
    let batches: Vec<_> = prover.sigs.iter().map(|(sc, _)| sc).collect();
    assert_eq!(receipt.proofs.epoch.to_bytes(&prover.epoch.keys).len(), receipt.proofs.epoch.byte_len(&prover.epoch.keys));
    assert_eq!(receipt.proofs.cert.to_bytes(&prover.cert).len(), receipt.proofs.cert.byte_len(&prover.cert));
    for (p, sc) in receipt.proofs.sigs.iter().zip(&batches) {
        assert_eq!(p.to_bytes(sc).len(), p.byte_len(sc));
    }
    assert_eq!(receipt.proofs.bank.to_bytes().len(), receipt.proofs.bank.byte_len());
    let (back, layouts) = SlotReceipt::<L>::from_bytes(&bytes, &prover.epoch, &prover.cert).unwrap();
    assert_eq!(back, receipt);
    assert_eq!(back.to_bytes(&prover.epoch, &prover.cert, &layouts.iter().collect::<Vec<_>>()), bytes);

    // The receiver, from the bytes.
    let t = Instant::now();
    let receiver = Receiver::<L>::new(held.clone(), n).unwrap();
    let rsetup = t.elapsed().as_secs_f64() * 1e3;
    let (st, ms, b) = receiver.receive_bytes(&bytes).unwrap();
    let (st2, ms2, _) = receiver.receive_bytes(&bytes).unwrap();
    assert_eq!(st, st2);
    assert_eq!(b.total(), bytes.len());
    assert_eq!(st.slot, SLOT);
    assert_eq!(st.signatures as usize, signatures);
    assert_eq!(st.items.len(), signatures);
    assert_eq!(&st.bank[..], frozen, "the certified bank hash is the step's recorded output");
    let threads = dsig_field::par::threads();
    println!(
        "\nslot {SLOT} at {}: one receipt of {} bytes, received (prover threads {threads}); bytes and receive ms by part (second receive in brackets)",
        L::name(),
        bytes.len()
    );
    println!("{:<44} {:>10} {:>18}", "part", "bytes", "receive ms");
    for (part, by, m, m2) in [
        ("frame (tag, counts, lengths) and decoding", b.frame, ms.decode, ms2.decode),
        ("certificate and BlockId opening", b.certificate_and_opening, ms.receive, ms2.receive),
        ("entries and transactions (receive)", b.entries, 0.0, 0.0),
        ("epoch key table proof", b.epoch, ms.epoch, ms2.epoch),
        ("certificate proofs (+ H)", b.certificate, ms.certificate, ms2.certificate),
        ("Ed25519 batches (+ k)", b.signatures, ms.signatures, ms2.signatures),
        ("bank step's shape (its key computed)", b.shape, ms.key, ms2.key),
        ("bank step (off-chain rows)", b.bank, ms.bank, ms2.bank),
    ] {
        println!("{part:<44} {by:>10} {m:>9.1} ({m2:>6.1})");
    }
    println!(
        "{:<44} {:>10} {:>9.1} ({:>6.1}); the receive row is the receiver of the shared fields (Votor, the opening, the entries' PoH); \
         layouts: receiver {rsetup:.0} ms + signature batches {:.0} ms",
        "whole receipt",
        b.total(),
        ms.total(),
        ms2.total(),
        ms.setup
    );
    println!(
        "the receiver holds: {} B of schedule and checkpoint ({} stake rows, parent bank hash and last blockhash); signatures {}, \
         transactions' bytes inside the receipt",
        held.byte_len(),
        held.rows.len() / 121,
        st.signatures
    );
    // The key the receiver computed is, byte for byte, the one the prover's emitter wrote.
    let t = Instant::now();
    assert!(lean_open_key(&receipt.shape, BANK_WORDS).unwrap() == slcl, "the shape's key is the emitted key");
    println!(
        "the bank key: {} B SLCL from {} B of shape in {:.0} ms, equal to the emitted one",
        slcl.len(),
        receipt.shape.len(),
        t.elapsed().as_secs_f64() * 1e3
    );

    // One byte more or less, or one length word moved, and the bytes are not one receipt: refused
    // while they are read, before the Lean receiver or any proof check runs.
    let refused_whole = |b: &[u8], what: &str| {
        assert!(ReceiptParts::read(b).is_err() || SlotReceipt::<L>::from_bytes(b, &prover.epoch, &prover.cert).is_err(), "{what}");
        let e = receiver.receive_bytes(b).expect_err(what);
        assert!(e.starts_with("receipt:"), "{what}: refused late: {e}");
        println!("refused as bytes, {what}: {e}");
    };
    refused_whole(&[&bytes[..], &[0]].concat(), "one byte appended");
    refused_whole(&bytes[..bytes.len() - 1], "the last byte removed");
    for at in length_words(&bytes) {
        for d in [1u64, u64::MAX] {
            let mut moved = bytes.clone();
            let len = u64::from_le_bytes(moved[at..at + 8].try_into().unwrap()).wrapping_add(d);
            moved[at..at + 8].copy_from_slice(&len.to_le_bytes());
            refused_whole(&moved, &format!("the length word at {at} moved by {}", d as i64));
        }
    }
    // The level word and the signature count are words no part's length checks. Another level,
    // or a count the shared fields are too short to hold (which would otherwise size the
    // receiver's batch layouts), is refused as bytes. A count off by one lays the batches out
    // differently, so the signature proofs no longer decode or no longer verify.
    let with_word = |at: usize, w: u64| {
        let mut moved = bytes.clone();
        moved[at..at + 8].copy_from_slice(&w.to_le_bytes());
        moved
    };
    refused_whole(&with_word(LEVEL_AT, Other::tag() as u64), "the other level's word");
    refused_whole(&with_word(LEVEL_AT, 2), "a level word that names no level");
    refused_whole(&with_word(LEVEL_AT, 1 << 32), "a level word past a byte");
    refused_whole(&with_word(COUNT_AT, u64::MAX), "the largest signature count");
    refused_whole(&with_word(COUNT_AT, (shared_ok.len() / 64 + 1) as u64), "more signatures than the shared fields hold");
    for d in [1u64, u64::MAX] {
        let e = receiver.receive_bytes(&with_word(COUNT_AT, (signatures as u64).wrapping_add(d))).expect_err("a signature count off by one");
        println!("refused, the signature count moved by {}: {e}", d as i64);
    }
    // The other level's receiver refuses these bytes before any check.
    let other = Receiver::<Other>::new(held.clone(), n).unwrap();
    let e = other.receive_bytes(&bytes).expect_err("a receipt of another level");
    assert!(e.starts_with("receipt: its level word"), "{e}");
    println!("refused by the {} receiver: {e}", Other::name());

    // One field changed at a time: the parts no longer agree and the receiver refuses.
    let refuse = |r: &SlotReceipt<L>, h: &panzk_zkvm::solana_slot::Held, what: &str| {
        let rx = Receiver::<L>::new(h.clone(), n).unwrap();
        let e = rx.receive_bytes(&prover.receipt_bytes(r)).expect_err(what);
        println!("refused, {what}: {e}");
    };
    let with_shared = |shared: Vec<u8>| SlotReceipt { shared, ..receipt.clone() };
    // Another slot's certificate (482,658,395, same epoch) with this slot's opening.
    refuse(&with_shared(capture.shared(&capture.certificate(OTHER, n).unwrap(), |_, _| ()).unwrap()), &held, "another slot's certificate");
    // One signature of the block changed (a byte of the first transaction's first signature): its
    // entry's mixin moves.
    refuse(&with_shared(capture.shared(&cert, |_, wire| wire[8 + 2 + 1] ^= 1).unwrap()), &held, "a signature of the block changed");
    // The first entry with transactions dropped, with its transactions (the wire's first ones).
    let dropped = capture
        .shared(&cert, |entries, wire| {
            let count = u32::from_le_bytes(entries[8..12].try_into().unwrap());
            let tx_count = |o: usize| u32::from_le_bytes(entries[o + 40..o + 44].try_into().unwrap()) as usize;
            let at = (12..entries.len()).step_by(44).find(|&o| tx_count(o) > 0).unwrap();
            let k = tx_count(at);
            entries.drain(at..at + 44);
            entries[8..12].copy_from_slice(&(count - 1).to_le_bytes());
            let mut cut = 8;
            for _ in 0..k {
                cut += 2 + u16::from_le_bytes([wire[cut], wire[cut + 1]]) as usize;
            }
            wire.drain(8..cut);
        })
        .unwrap();
    refuse(&with_shared(dropped), &held, "an entry and its transactions dropped");
    // The bank step's shape changed: another key, no key, or too much work.
    let with_shape = |edit: &dyn Fn(&mut Vec<u8>)| {
        let mut shape = receipt.shape.clone();
        edit(&mut shape);
        let e = receiver.receive_bytes(&prover.receipt_bytes(&SlotReceipt { shape, ..receipt.clone() })).expect_err("another shape");
        println!("refused, the shape changed: {e}");
        e
    };
    let at = first_diff_at(&receipt.shape);
    let e = with_shape(&|s| s[at] = (s[at] + 1) % 24);
    assert!(e.starts_with("bank: "), "one differing word moved is another circuit, which the proof is not for: {e}");
    let e = with_shape(&|s| s[at + 1] = 1);
    assert!(e.contains("does not check"), "an old side read from a record that no pick names: {e}");
    let e = with_shape(&|s| s[at] = 24);
    assert!(e.contains("does not check"), "a differing word past the root output: {e}");
    let e = with_shape(&|s| s.push(0));
    assert!(e.contains("not one shape"), "a byte after the shape: {e}");
    // 2,000 closed accounts of 10 MiB each: refused by the count of their chunks.
    // One form with its count, the order of the 2,000 addresses, no picks.
    let order = (0..2000u16).flat_map(|m| if m < 128 { vec![m as u8] } else { vec![(m % 128) as u8 + 128, (m / 128) as u8] });
    let closed: Vec<u8> =
        [1, 1, 0x80, 0x80, 0x80, 5, 0, 0, 0, 0, 0, 0, 0xd0, 15, 0xd0, 15].into_iter().chain(order).chain([0]).collect();
    let e = with_shape(&|s| s.clone_from(&closed));
    assert!(e.contains("chunks, past the limit"), "a shape past the limit: {e}");
    // A different parent bank hash held: the bank step's public words move.
    let mut h = held.clone();
    h.parent[31] ^= 1;
    refuse(&receipt, &h, "a different parent bank hash word");
    // A different parent last blockhash held: the proof of history does not end at the opened one.
    let mut h = held.clone();
    h.parent_last[0] ^= 1;
    refuse(&receipt, &h, "a different parent last blockhash");
    // The bank step proved for this slot, checked against one bank hash word changed.
    let mut io = st.pub_io.clone();
    *io.last_mut().unwrap() ^= 1;
    assert!(
        dsig_slab::slab_circuit::verify_slab_circuit_transparent(
            &LoadedSlabCircuit::from_slcl_bytes(&slcl).unwrap(),
            &io,
            panzk_zkvm::solana_slot::CONTEXT,
            L::BANK,
            dsig_binfield::pcs_plan::Destination::Offchain,
            &receipt.proofs.bank
        )
        .is_err(),
        "the bank step is for the certified bank hash"
    );
    println!("refused, a different bank hash word: the bank step does not verify");
}
