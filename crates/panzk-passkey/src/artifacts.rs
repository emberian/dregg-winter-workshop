//! The Lean-emitted artifacts the system is built from.
//!
//! * `glue_{CDJLEN}_{PREFIXLEN}.gates` and `.schedule`: `panzk-passkey-emit gates|schedule CDJLEN
//!   PREFIXLEN` for the glue program of that shape (`lean/PasskeyEmit.lean`).
//! * `cdj_dfa.dsig.cbor`: `panzk-passkey-dfa-emit cdj-dfa 8`, the descriptor
//!   `compileDfaRoutingDescriptor cdjDfa 8 16` (clientDataJSON up to 256 bytes), loaded under the pin
//!   in `cdj_dfa.pin` that the emitter printed; `--check` re-emits it byte for byte.

use std::sync::OnceLock;

use dsig_piop::PiopDescriptor;

use crate::json::DfaCo;
use crate::statement::Statement;
use crate::system::{PasskeyError, System};

/// The glue program's gate table and schedule for a clientDataJSON length and prefix length.
pub fn glue(cdj_len: usize, prefix_len: usize) -> Option<(&'static str, &'static str)> {
    match (cdj_len, prefix_len) {
        (132, 131) => Some((include_str!("../artifacts/glue_132_131.schedule"), include_str!("../artifacts/glue_132_131.gates"))),
        (241, 131) => Some((include_str!("../artifacts/glue_241_131.schedule"), include_str!("../artifacts/glue_241_131.gates"))),
        _ => None,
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

/// The system for a statement's shape, if its glue program has been emitted.
pub fn system(stmt: &Statement) -> Result<System, PasskeyError> {
    let (schedule, gates) = glue(stmt.cdj_len, stmt.prefix().len())
        .ok_or_else(|| PasskeyError::Artifact(format!("no glue program for clientDataJSON {} bytes, prefix {}", stmt.cdj_len, stmt.prefix().len())))?;
    let dfa = DfaCo::new(cdj_dfa(), "cdj").map_err(PasskeyError::Artifact)?;
    System::new(schedule, gates, dfa)
}
