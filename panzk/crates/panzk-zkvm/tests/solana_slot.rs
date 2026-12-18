//! One receipt for Solana mainnet slot 482,658,308 (`panzk_zkvm::solana_slot`, prototype: the
//! Lean receiver runs as a child process): proved from the slot's captured data, received by one receiver from what it holds
//! (the epoch's stake rows, the parent's bank hash and last blockhash, the slot's bank key), its
//! bytes and receive time by part; and the receiver's answer when one shared field no longer
//! agrees with the others.
//!
//! Inputs: `consensus/solcap/mainnet/block-482658308.{wire,entries,opening.json}`, the parent
//! checkpoint `block-482658307.footer.json`, the certificate and the epoch's stakes in
//! `consensus/helius/mainnet/block-482658310.footer.{json,solcap}`, the epoch's key copies
//! `dsig-sidecar/circuits/alpenglow_keys_1117.wit` (`scripts/emit-all panzk/alpenglow-cert`), the
//! bank step `<dir>/482658308/solana_bank_step_open.{slcl,vec,slrn}` for a directory of
//! `$SOLANA_BLOCK_DIR`, and `slot-receive` at `$SLOT_RECEIVE` (default
//! `panzk/lean/.lake/build/bin/slot-receive`, `lake build slot-receive`).
//!
//! ```sh
//! DSIG_THREADS=1 SOLANA_BLOCK_DIR=... SLOT_RECEIVE=... cargo test --locked -p panzk-zkvm --test solana_slot \
//!     -- --ignored --exact slot_receipt_binds_its_parts --nocapture
//! ```
use dsig_field::rng::XofRng;
use dsig_sidecar::basefold::CircleP256Profile;
use dsig_sidecar::bls12381::alpenglow::{FastCertificate, rank_map, solcap_rows};
use dsig_sidecar::bls12381::{BlsCertificate, BlsEpoch, parse_witnesses};
use dsig_sidecar::ed25519;
use dsig_sidecar::fields::{Fp25519, FpBls381};
use dsig_slab::slab_circuit::LoadedSlabCircuit;
use panzk_zkvm::solana_slot::{Held, Prover, Receiver, SlotReceipt, batch_sizes, hash_to_g2, placed, shared_from_capture};
use std::path::PathBuf;
use std::time::Instant;

const SLOT: u64 = 482_658_308;
const CARRIER: u64 = 482_658_310;
const OTHER: (u64, u64) = (482_658_395, 482_658_396);

fn root() -> PathBuf {
    PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").unwrap_or_else(|_| env!("CARGO_MANIFEST_DIR").to_string())).join("../../..")
}

fn repo(path: &str) -> Vec<u8> {
    let p = root().join(path);
    std::fs::read(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

fn text(path: &str) -> String {
    String::from_utf8(repo(path)).unwrap()
}

fn from_dirs(var: &str, name: &str) -> Option<Vec<u8>> {
    let dirs = std::env::var(var).ok()?;
    dirs.split(':').map(|d| std::path::Path::new(d).join(name)).find(|p| p.is_file()).map(|p| std::fs::read(p).unwrap())
}

/// The 32 bytes a base58 string spells.
fn base58_32(s: &str) -> [u8; 32] {
    const A: &[u8] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    let mut out = [0u8; 32];
    for c in s.bytes() {
        let mut carry = A.iter().position(|&a| a == c).expect("base58") as u32;
        for b in out.iter_mut().rev() {
            carry += 58 * *b as u32;
            *b = carry as u8;
            carry >>= 8;
        }
        assert_eq!(carry, 0, "base58 value over 32 bytes");
    }
    out
}

/// The string value of `"key": "..."` after `from` in a JSON text.
fn quoted_after<'a>(json: &'a str, from: &str, key: &str) -> &'a str {
    let s = &json[json.find(from).unwrap()..];
    let s = &s[s.find(&format!("\"{key}\"")).unwrap() + key.len() + 2..];
    let s = &s[s.find('"').unwrap() + 1..];
    &s[..s.find('"').unwrap()]
}

fn slot_receive() -> PathBuf {
    std::env::var("SLOT_RECEIVE").map(PathBuf::from).unwrap_or_else(|_| root().join("panzk/lean/.lake/build/bin/slot-receive"))
}

/// The certificate in `carrier`'s footer over the epoch's `ranks` voters.
fn certificate(carrier: u64, ranks: usize) -> FastCertificate {
    FastCertificate::from_footer(&text(&format!("consensus/helius/mainnet/block-{carrier}.footer.json")), ranks).unwrap()
}

/// The shared fields of slot 482,658,308 with `cert` and its entries (`edit` applied to the
/// entries' bytes) and transactions.
fn shared(cert: &FastCertificate, edit: impl FnOnce(&mut Vec<u8>, &mut Vec<u8>)) -> Vec<u8> {
    let mut entries = repo(&format!("consensus/solcap/mainnet/block-{SLOT}.entries"));
    let mut wire = repo(&format!("consensus/solcap/mainnet/block-{SLOT}.wire"));
    edit(&mut entries, &mut wire);
    shared_from_capture(cert, &text(&format!("consensus/solcap/mainnet/block-{SLOT}.opening.json")), &entries, &wire).unwrap()
}

/// Slot 482,658,308 proved as one receipt and received by one receiver; then the receiver refuses
/// the receipt whenever one shared field or held value no longer agrees with the rest.
#[test]
#[ignore = "proves the epoch's 644 key copies (about 7 GB) and the slot; needs SOLANA_BLOCK_DIR, slot-receive and scripts/emit-all panzk/alpenglow-cert"]
fn slot_receipt_binds_its_parts() {
    let profile = CircleP256Profile::Everyday80;
    let dest = dsig_sidecar::Destination::Offchain;
    let solcap = repo(&format!("consensus/helius/mainnet/block-{CARRIER}.footer.solcap"));
    let (_, stakes) = solcap_rows(&solcap).unwrap();
    let table = rank_map(&stakes);
    let n = table.len();
    let cert = certificate(CARRIER, n);
    assert_eq!(cert.slot, SLOT);
    let parent_json = text(&format!("consensus/solcap/mainnet/block-{}.footer.json", SLOT - 1));
    let held = Held::new(
        &solcap,
        cert.shred_version.into(),
        SLOT,
        base58_32(quoted_after(&parent_json, "\"footer\"", "bank_hash")),
        base58_32(quoted_after(&parent_json, "\"blockhash\"", "blockhash").trim()),
    )
    .unwrap();

    // The prover.
    let at = |name: &str| from_dirs("SOLANA_BLOCK_DIR", &format!("{SLOT}/{name}")).unwrap_or_else(|| panic!("{SLOT}/{name} in SOLANA_BLOCK_DIR"));
    let (slcl, vec, slrn) = (at("solana_bank_step_open.slcl"), at("solana_bank_step_open.vec"), at("solana_bank_step_open.slrn"));
    let (_, bank_values, frozen) = placed(&vec);
    let epoch = BlsEpoch::new::<FpBls381>(n, profile, dest).unwrap();
    let key_copies = parse_witnesses(&repo("dsig-v2/crates/dsig-sidecar/circuits/alpenglow_keys_1117.wit"), epoch.keys.circuit.in_size).unwrap();
    let sigs = Prover::wire_signatures(&repo(&format!("consensus/solcap/mainnet/block-{SLOT}.wire"))).unwrap();
    let mut start = 0;
    let batches = batch_sizes(sigs.len())
        .into_iter()
        .map(|k| {
            start += k;
            (ed25519::batch::<Fp25519>(k, profile, dest).unwrap(), sigs[start - k..start].to_vec())
        })
        .collect();
    let t = Instant::now();
    let prover = Prover {
        epoch,
        cert: BlsCertificate::new::<FpBls381>(n, profile, dest).unwrap(),
        key_copies,
        cert_bits: cert.bits.clone(),
        cert_sig: cert.sig,
        cert_h: hash_to_g2(&cert.payload()),
        sigs: batches,
        bank: LoadedSlabCircuit::from_slcl_bytes(&slcl).unwrap(),
        bank_values,
        bank_slrn: slrn,
    };
    let setup = t.elapsed().as_secs_f64();
    let shared_ok = shared(&cert, |_, _| ());
    let (receipt, pms) = prover.prove(shared_ok.clone(), &mut XofRng::from_seed([0x5b; 32])).unwrap();
    println!(
        "slot {SLOT} proved as one receipt (prover layouts {setup:.1} s): {}",
        pms.0.iter().zip(panzk_zkvm::solana_slot::ProveMs::NAMES).map(|(ms, n)| format!("{n} {ms:.0} ms")).collect::<Vec<_>>().join(", ")
    );

    // The receiver.
    let t = Instant::now();
    let receiver = Receiver::new(held.clone(), n, &slcl, &slot_receive()).unwrap();
    let rsetup = t.elapsed().as_secs_f64() * 1e3;
    let (st, ms, bytes) = receiver.receive(&receipt).unwrap();
    let (_, ms2, _) = receiver.receive(&receipt).unwrap();
    assert_eq!(st.slot, SLOT);
    assert_eq!(st.signatures as usize, sigs.len());
    assert_eq!(st.items.len(), sigs.len());
    assert_eq!(&st.bank[..], frozen, "the certified bank hash is the step's recorded output");
    let threads = dsig_field::par::threads();
    println!("\nslot {SLOT}: one receipt, received (prover threads {threads}); bytes and receive ms by part (second receive in brackets)");
    println!("{:<44} {:>10} {:>18}", "part", "bytes", "receive ms");
    for (part, b, m, m2) in [
        ("certificate and BlockId opening", bytes.certificate_and_opening, ms.lean, ms2.lean),
        ("entries and transactions (Lean receive)", bytes.entries, 0.0, 0.0),
        ("epoch key table proof", bytes.epoch, ms.epoch, ms2.epoch),
        ("certificate proofs (+ H)", bytes.certificate, ms.certificate, ms2.certificate),
        ("Ed25519 batches (+ k)", bytes.signatures, ms.signatures, ms2.signatures),
        ("bank step (off-chain rows)", bytes.bank, ms.bank, ms2.bank),
    ] {
        println!("{part:<44} {b:>10} {m:>9.1} ({m2:>6.1})");
    }
    println!(
        "{:<44} {:>10} {:>9.1} ({:>6.1}); the Lean receive row is slot-receive's process (Votor, the opening, the entries' PoH); \
         layouts: receiver {rsetup:.0} ms + signature batches {:.0} ms",
        "whole receipt",
        bytes.total(),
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

    // One field changed at a time: the parts no longer agree and the receiver refuses.
    let refuse = |r: &SlotReceipt, h: &Held, what: &str| {
        let rx = Receiver::new(h.clone(), n, &slcl, &slot_receive()).unwrap();
        let e = rx.receive(r).expect_err(what);
        println!("refused, {what}: {e}");
    };
    // Another slot's certificate (482,658,395, same epoch) with this slot's opening.
    let other = SlotReceipt { shared: shared(&certificate(OTHER.1, n), |_, _| ()), proofs: receipt.proofs.clone() };
    refuse(&other, &held, "another slot's certificate");
    // One signature of the block changed (a byte of the first transaction's first signature): its
    // entry's mixin moves.
    let changed = SlotReceipt {
        shared: shared(&cert, |_, wire| wire[8 + 2 + 1] ^= 1),
        proofs: receipt.proofs.clone(),
    };
    refuse(&changed, &held, "a signature of the block changed");
    // The first entry with transactions dropped, with its transactions (the wire's first ones).
    let dropped = SlotReceipt {
        shared: shared(&cert, |entries, wire| {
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
        }),
        proofs: receipt.proofs.clone(),
    };
    refuse(&dropped, &held, "an entry and its transactions dropped");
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
