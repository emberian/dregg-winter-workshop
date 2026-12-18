//! One receipt for Solana mainnet slot 482,658,308 (`panzk_zkvm::solana_slot`, prototype; the
//! Lean receiver linked, feature `lean-native`): proved from the slot's captured data ([`Capture`]),
//! written as bytes and received from them by one receiver from what it holds (the epoch's stake
//! rows, the parent's bank hash and last blockhash, the slot's bank key), its bytes and receive
//! time by part; the bytes read back to the same receipt; and the receiver's answer when one byte,
//! one length or one shared field no longer agrees with the rest.
//!
//! Inputs: [`Capture`]'s files under the repository and the bank step under a directory of
//! `$SOLANA_BLOCK_DIR`.
//!
//! ```sh
//! DSIG_THREADS=1 SOLANA_BLOCK_DIR=... cargo test --locked -p panzk-zkvm --features lean-native --test solana_slot \
//!     -- --ignored --exact slot_receipt_binds_its_parts --nocapture
//! ```
#![cfg(feature = "lean-native")]
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::LoadedSlabCircuit;
use panzk_zkvm::solana_slot::{Capture, ProveMs, ReceiptParts, Receiver, SlotReceipt};
use std::path::PathBuf;
use std::time::Instant;

const SLOT: u64 = 482_658_308;
const CARRIER: u64 = 482_658_310;
const OTHER: u64 = 482_658_396;

fn root() -> PathBuf {
    PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").unwrap_or_else(|_| env!("CARGO_MANIFEST_DIR").to_string())).join("../../..")
}

/// The offsets of a receipt's length words: the shared fields', the epoch proof's, the
/// certificate proofs', each signature proof's and the bank proof's.
fn length_words(bytes: &[u8]) -> Vec<usize> {
    let word = |at: usize| u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap()) as usize;
    let mut at = 16;
    let mut out = Vec::new();
    for _ in 0..3 {
        out.push(at);
        at += 8 + word(at);
    }
    let batches = word(at);
    at += 8;
    for _ in 0..batches + 1 {
        out.push(at);
        at += 8 + word(at);
    }
    assert_eq!(at, bytes.len());
    out
}

/// Slot 482,658,308 proved as one receipt, written as bytes and received from them by one
/// receiver; the bytes read back to the same receipt and are refused whole when a byte is added
/// or dropped or a length moves; then the receiver refuses the receipt whenever one shared field
/// or held value no longer agrees with the rest.
#[test]
#[ignore = "proves the epoch's 644 key copies (about 7 GB) and the slot; needs SOLANA_BLOCK_DIR and scripts/emit-all panzk/alpenglow-cert"]
fn slot_receipt_binds_its_parts() {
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
    let prover = capture.prover(n, &cert, bank).unwrap();
    let setup = t.elapsed().as_secs_f64();
    let signatures: usize = prover.sigs.iter().map(|(sc, _)| sc.n).sum();
    let shared_ok = capture.shared(&cert, |_, _| ()).unwrap();
    let (receipt, pms) = prover.prove(shared_ok.clone(), &mut XofRng::from_seed([0x5b; 32])).unwrap();
    println!(
        "slot {SLOT} proved as one receipt (prover layouts {setup:.1} s): {}",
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
    let (back, layouts) = SlotReceipt::from_bytes(&bytes, &prover.epoch, &prover.cert).unwrap();
    assert_eq!(back, receipt);
    assert_eq!(back.to_bytes(&prover.epoch, &prover.cert, &layouts.iter().collect::<Vec<_>>()), bytes);

    // The receiver, from the bytes.
    let t = Instant::now();
    let receiver = Receiver::new(held.clone(), n, &slcl).unwrap();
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
    println!("\nslot {SLOT}: one receipt of {} bytes, received (prover threads {threads}); bytes and receive ms by part (second receive in brackets)", bytes.len());
    println!("{:<44} {:>10} {:>18}", "part", "bytes", "receive ms");
    for (part, by, m, m2) in [
        ("frame (tag, counts, lengths) and decoding", b.frame, ms.decode, ms2.decode),
        ("certificate and BlockId opening", b.certificate_and_opening, ms.lean, ms2.lean),
        ("entries and transactions (Lean receive)", b.entries, 0.0, 0.0),
        ("epoch key table proof", b.epoch, ms.epoch, ms2.epoch),
        ("certificate proofs (+ H)", b.certificate, ms.certificate, ms2.certificate),
        ("Ed25519 batches (+ k)", b.signatures, ms.signatures, ms2.signatures),
        ("bank step (off-chain rows)", b.bank, ms.bank, ms2.bank),
    ] {
        println!("{part:<44} {by:>10} {m:>9.1} ({m2:>6.1})");
    }
    println!(
        "{:<44} {:>10} {:>9.1} ({:>6.1}); the Lean receive row is the linked Lean receiver (Votor, the opening, the entries' PoH); \
         layouts: receiver {rsetup:.0} ms + signature batches {:.0} ms",
        "whole receipt",
        b.total(),
        ms.total(),
        ms2.total(),
        ms.setup
    );
    println!(
        "the receiver holds: {} B of schedule and checkpoint ({} stake rows, parent bank hash and last blockhash), the slot's bank key \
         ({} B SLCL); signatures {}, transactions' bytes inside the receipt",
        held.byte_len(),
        held.rows.len() / 121,
        slcl.len(),
        st.signatures
    );

    // One byte more or less, or one length word moved, and the bytes are not one receipt: refused
    // while they are read, before the Lean receiver or any proof check runs.
    let refused_whole = |b: &[u8], what: &str| {
        assert!(ReceiptParts::read(b).is_err() || SlotReceipt::from_bytes(b, &prover.epoch, &prover.cert).is_err(), "{what}");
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

    // One field changed at a time: the parts no longer agree and the receiver refuses.
    let refuse = |r: &SlotReceipt, h: &panzk_zkvm::solana_slot::Held, what: &str| {
        let rx = Receiver::new(h.clone(), n, &slcl).unwrap();
        let e = rx.receive_bytes(&prover.receipt_bytes(r)).expect_err(what);
        println!("refused, {what}: {e}");
    };
    let with_shared = |shared: Vec<u8>| SlotReceipt { shared, proofs: receipt.proofs.clone() };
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
            dsig_binfield::BinTarget::Everyday80,
            dsig_binfield::pcs_plan::Destination::Offchain,
            &receipt.proofs.bank
        )
        .is_err(),
        "the bank step is for the certified bank hash"
    );
    println!("refused, a different bank hash word: the bank step does not verify");
}
