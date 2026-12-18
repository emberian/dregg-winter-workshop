//! The Ed25519 sidecar's input vectors of every signature of two captured mainnet slots
//! (482,658,242: 554 signatures; 482,658,308: 1,110), computed in Rust by the circuit's run order
//! (`ed25519::witness`, Lean `Dsig.Sidecar.Ed25519Run`, whose `run_eq` says the order reproduces
//! the Lean witness generator's vector), each one the circuit holds on (`ed25519_batch::holds`,
//! Lean `Holds`). Prints the time a signature's vector takes on one thread.
//!
//! The signatures are read from the slot's `SVMWIRE1` capture (`consensus/solcap/mainnet/`) by
//! [`ed25519::wire_signatures`]. The vectors equal the Lean generator's on the three vectors of
//! `ed25519_vectors.wit` (`ed25519::tests::run_order_gives_the_lean_vectors`).

use dsig_sidecar::ed25519::{self, ED25519_QCIR};
use dsig_sidecar::ed25519_batch::holds;
use dsig_sidecar::fields::Fp25519;
use dsig_sidecar::qcir::QCircuit;
use dsig_sidecar::PrimeField;
use std::time::Instant;

#[test]
fn run_order_vectors_of_two_mainnet_slots_hold_on_the_circuit() {
    let dir = env!("CARGO_MANIFEST_DIR");
    let circuit = QCircuit::<Fp25519>::from_bytes(ED25519_QCIR).unwrap();
    for (slot, count) in [(482_658_242u64, 554usize), (482_658_308, 1_110)] {
        let wire = std::fs::read(format!("{dir}/../../../consensus/solcap/mainnet/block-{slot}.wire")).unwrap();
        let sigs = ed25519::wire_signatures(&wire).unwrap();
        assert_eq!(sigs.len(), count);
        let t = Instant::now();
        let ours: Vec<_> = sigs.iter().map(|(key, sig, msg)| ed25519::witness(key, sig, msg)).collect();
        let secs = t.elapsed().as_secs_f64();
        println!(
            "slot {slot}: {count} input vectors in {:.1} ms on one thread, {:.1} us a signature",
            secs * 1e3,
            secs * 1e6 / count as f64
        );
        for (i, v) in ours.iter().enumerate() {
            let full: Vec<Fp25519> = core::iter::once(<Fp25519 as PrimeField>::ONE).chain(v.iter().copied()).collect();
            assert!(holds(&circuit, &full), "slot {slot}, signature {i}");
        }
        // Another message for the first signature: k changes and the circuit does not hold.
        let (key, sig, msg) = &sigs[0];
        let other: Vec<Fp25519> = core::iter::once(<Fp25519 as PrimeField>::ONE)
            .chain(ed25519::witness(key, sig, &msg[1..]))
            .collect();
        assert!(!holds(&circuit, &other), "slot {slot}: another message");
    }
}
