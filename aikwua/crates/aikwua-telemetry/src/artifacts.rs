//! Lean-emitted canonical dCBOR PIOP descriptors loaded under their pinned TurboSHAKE256 digests.
//!
//! * `state_chain.dsig.cbor` / `state_chain.pin`: `lake exe aikwua-emit state-chain OUT`
//!   (`Aikwua.StateChain.stateChainDescriptor`).
//! * `envelope.dsig.cbor` / `envelope.pin`: `lake exe aikwua-emit envelope 8 OUT`
//!   (`Aikwua.Envelope.envDescriptor 8`).

use std::sync::OnceLock;

use dsig_piop::PiopDescriptor;

fn hex32(s: &str) -> [u8; 32] {
    let s = s.trim();
    assert_eq!(s.len(), 64, "a pin is 32 bytes of hex");
    core::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).expect("a hex pin"))
}

/// The hiding cumulative state-chain descriptor, loaded under its pinned digest.
pub fn state_chain() -> &'static PiopDescriptor {
    static DESC: OnceLock<PiopDescriptor> = OnceLock::new();
    DESC.get_or_init(|| {
        PiopDescriptor::from_canonical_dcbor(
            include_bytes!("../artifacts/state_chain.dsig.cbor"),
            &hex32(include_str!("../artifacts/state_chain.pin")),
        )
        .expect("the pinned state-chain descriptor")
    })
}

/// The state-chain descriptor's TurboSHAKE256 pin.
pub fn state_chain_pin() -> [u8; 32] {
    hex32(include_str!("../artifacts/state_chain.pin"))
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
