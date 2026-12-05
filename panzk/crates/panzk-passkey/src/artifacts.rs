//! The Lean-emitted artifacts the system is built from.
//!
//! * `glue_{CDJLEN}_{PREFIXLEN}.schedule` holds the routing schedule from the Lean program.
//!   Its SHA-256 pin is checked on load. The emitted XOR-AND files are regression fixtures.
//! * `cdj_dfa.dsig.cbor`: `panzk-passkey-dfa-emit cdj-dfa 9`, the descriptor
//!   `compileDfaRoutingDescriptor cdjDfa 9 16` (clientDataJSON up to 512 bytes), loaded under the pin
//!   in `cdj_dfa.pin` that the emitter printed; `--check` re-emits it byte for byte.

use std::borrow::Cow;
use std::sync::OnceLock;

use dsig_piop::PiopDescriptor;

use crate::glue_gen;

/// A glue artifact checked against its pin: SHA-256 of the file `panzk-passkey-emit` wrote, which
/// `panzk-passkey-emit check` re-emits byte for byte.
fn pinned(text: &'static str, pin: &'static str) -> &'static str {
    assert_eq!(dsig_realcrypto::sha256::sha256(text.as_bytes()), hex32(pin), "a glue artifact does not match its pin");
    text
}

macro_rules! pinned_schedule {
    ($name:literal) => {
        Cow::Borrowed(pinned(include_str!(concat!("../artifacts/", $name, ".schedule")),
            include_str!(concat!("../artifacts/", $name, ".schedule.pin"))))
    };
}

/// Routing schedule for the lowered glue. Checked-in shapes are pinned to the Lean emission.
pub fn schedule(cdj_len: usize, prefix_len: usize) -> Option<Cow<'static, str>> {
    match (cdj_len, prefix_len) {
        (132, 131) => Some(pinned_schedule!("glue_132_131")),
        (241, 131) => Some(pinned_schedule!("glue_241_131")),
        _ => glue_gen::render_schedule(cdj_len, prefix_len).ok().map(Cow::Owned),
    }
}

fn hex32(s: &str) -> [u8; 32] {
    let s = s.trim();
    core::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).expect("a hex pin"))
}

/// The clientDataJSON automaton's descriptor.
pub fn cdj_dfa() -> &'static PiopDescriptor {
    static DESC: OnceLock<PiopDescriptor> = OnceLock::new();
    DESC.get_or_init(|| {
        PiopDescriptor::from_canonical_dcbor(include_bytes!("../artifacts/cdj_dfa.dsig.cbor"), &hex32(include_str!("../artifacts/cdj_dfa.pin")))
            .expect("the pinned clientDataJSON automaton")
    })
}
