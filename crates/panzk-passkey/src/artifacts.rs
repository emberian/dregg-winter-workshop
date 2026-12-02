//! The Lean-emitted artifacts the system is built from.
//!
//! * `glue_{CDJLEN}_{PREFIXLEN}.gates` and `.schedule`: `panzk-passkey-emit gates|schedule CDJLEN
//!   PREFIXLEN` for the glue program of that shape (`lean/PasskeyEmit.lean`), each with a `.pin` (its
//!   SHA-256) that loading checks; `panzk-passkey-emit check` re-emits them byte for byte.
//! * `cdj_dfa.dsig.cbor`: `panzk-passkey-dfa-emit cdj-dfa 8`, the descriptor
//!   `compileDfaRoutingDescriptor cdjDfa 8 16` (clientDataJSON up to 256 bytes), loaded under the pin
//!   in `cdj_dfa.pin` that the emitter printed; `--check` re-emits it byte for byte.

use std::borrow::Cow;
use std::sync::OnceLock;

use dsig_piop::PiopDescriptor;

use crate::glue_gen;
use crate::json::DfaCo;
use crate::statement::Statement;
use crate::system::{PasskeyError, System};

/// A glue artifact checked against its pin: SHA-256 of the file `panzk-passkey-emit` wrote, which
/// `panzk-passkey-emit check` re-emits byte for byte.
fn pinned(text: &'static str, pin: &'static str) -> &'static str {
    assert_eq!(dsig_realcrypto::sha256::sha256(text.as_bytes()), hex32(pin), "a glue artifact does not match its pin");
    text
}

macro_rules! glue_files {
    ($name:literal) => {
        (
            Cow::Borrowed(pinned(include_str!(concat!("../artifacts/", $name, ".schedule")), include_str!(concat!("../artifacts/", $name, ".schedule.pin")))),
            Cow::Borrowed(pinned(include_str!(concat!("../artifacts/", $name, ".gates")), include_str!(concat!("../artifacts/", $name, ".gates.pin")))),
        )
    };
}

/// The glue program's schedule and gate table for any valid `(cdj_len, prefix_len)` with
/// `1 <= prefix_len < cdj_len <= 256`. Uses the pre-emitted pinned artifacts where available and
/// generates the exact `PanZk.Passkey.Program` schedule and gate table dynamically for any other
/// valid WebAuthn origin, challenge length, and `clientDataJSON` length.
pub fn glue(cdj_len: usize, prefix_len: usize) -> Option<(Cow<'static, str>, Cow<'static, str>)> {
    match (cdj_len, prefix_len) {
        (132, 131) => Some(glue_files!("glue_132_131")),
        (241, 131) => Some(glue_files!("glue_241_131")),
        _ => glue_gen::generate_glue(cdj_len, prefix_len).ok().map(|(s, g)| (Cow::Owned(s), Cow::Owned(g))),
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
    system_with(stmt, crate::sha::ShaBackend::Fp)
}

/// [`system`] with the SHA-256 backend given.
pub fn system_with(stmt: &Statement, backend: crate::sha::ShaBackend) -> Result<System, PasskeyError> {
    let (schedule, gates) = glue(stmt.cdj_len, stmt.prefix().len())
        .ok_or_else(|| PasskeyError::Artifact(format!("invalid passkey shape: clientDataJSON {} bytes, prefix {}", stmt.cdj_len, stmt.prefix().len())))?;
    let dfa = DfaCo::new(cdj_dfa(), "cdj").map_err(PasskeyError::Artifact)?;
    System::with_sha(&schedule, &gates, dfa, backend)
}

/// [`system_with`] with the P-256 descriptor variant given.
pub fn system_with_p256(stmt: &Statement, backend: crate::sha::ShaBackend, p256: crate::ecdsa::Variant) -> Result<System, PasskeyError> {
    let (schedule, gates) = glue(stmt.cdj_len, stmt.prefix().len())
        .ok_or_else(|| PasskeyError::Artifact(format!("invalid passkey shape: clientDataJSON {} bytes, prefix {}", stmt.cdj_len, stmt.prefix().len())))?;
    let dfa = DfaCo::new(cdj_dfa(), "cdj").map_err(PasskeyError::Artifact)?;
    System::with_backends(&schedule, &gates, dfa, backend, p256)
}
