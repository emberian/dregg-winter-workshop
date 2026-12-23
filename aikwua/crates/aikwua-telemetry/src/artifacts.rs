//! The Lean-emitted circuits.
//!
//! * `state_chain.slbc`: `lake exe aikwua-emit state-chain OUT`
//!   (`Aikwua.StateChainSlab.stateChainCircuit`). A proof's transcript absorbs the circuit's digest.
//! * `envelope.dsig.cbor` / `envelope.pin`: `lake exe aikwua-emit envelope 8 OUT`
//!   (`Aikwua.Envelope.envDescriptor 8`).

use std::sync::OnceLock;

use dsig_piop::PiopDescriptor;
use dsig_slab::slab_circuit::LoadedSlabCircuit;

fn hex32(s: &str) -> [u8; 32] {
    let s = s.trim();
    assert_eq!(s.len(), 64, "a pin is 32 bytes of hex");
    core::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).expect("a hex pin"))
}

/// The state-chain circuit.
pub fn state_chain() -> &'static LoadedSlabCircuit {
    static C: OnceLock<LoadedSlabCircuit> = OnceLock::new();
    C.get_or_init(|| {
        LoadedSlabCircuit::from_slbc_bytes(include_bytes!("../artifacts/state_chain.slbc")).expect("the emitted circuit")
    })
}

/// The standalone envelope automaton descriptor, loaded under its pinned digest.
pub fn envelope() -> &'static PiopDescriptor {
    static DESC: OnceLock<PiopDescriptor> = OnceLock::new();
    DESC.get_or_init(|| {
        PiopDescriptor::from_canonical_dcbor(
            include_bytes!("../artifacts/envelope.dsig.cbor"),
            &hex32(include_str!("../artifacts/envelope.pin")),
        )
        .expect("the pinned envelope automaton")
    })
}

/// The standalone envelope descriptor's TurboSHAKE256 pin.
pub fn envelope_pin() -> [u8; 32] {
    hex32(include_str!("../artifacts/envelope.pin"))
}
