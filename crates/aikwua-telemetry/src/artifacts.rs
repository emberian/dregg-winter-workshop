//! The Lean-emitted envelope descriptor.
//!
//! `envelope.dsig.cbor` is `lake exe aikwua-emit envelope 8 OUT` (`lean/Emit.lean`): the canonical
//! dCBOR of `Aikwua.Envelope.envDescriptor 8`, 256 trace rows. `envelope.pin` is the pin the
//! emitter printed, which loading checks; `aikwua-emit envelope --check 8 OUT` re-emits the file
//! byte for byte.

use std::sync::OnceLock;

use dsig_piop::PiopDescriptor;

fn hex32(s: &str) -> [u8; 32] {
    let s = s.trim();
    assert_eq!(s.len(), 64, "a pin is 32 bytes of hex");
    core::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).expect("a hex pin"))
}

/// The envelope automaton's descriptor, loaded under its pin.
pub fn envelope() -> &'static PiopDescriptor {
    static DESC: OnceLock<PiopDescriptor> = OnceLock::new();
    DESC.get_or_init(|| {
        PiopDescriptor::from_canonical_dcbor(include_bytes!("../artifacts/envelope.dsig.cbor"), &hex32(include_str!("../artifacts/envelope.pin")))
            .expect("the pinned envelope automaton")
    })
}

/// The pin, absorbed into the statement.
pub fn envelope_pin() -> [u8; 32] {
    hex32(include_str!("../artifacts/envelope.pin"))
}
