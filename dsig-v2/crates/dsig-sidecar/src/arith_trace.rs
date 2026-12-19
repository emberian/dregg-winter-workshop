//! The values `Dsig.Sidecar.VerifierArith.circuit` reads, recorded as `Sidecar::verify` computes
//! them (`quad_gkr::verify_layers`, `basefold::verify`), for a test that the Lean-emitted circuit
//! holds on exactly those values. Off until [`start`]; every [`record`] is then one tagged scalar
//! (its little-endian bytes) in the verifier's own order, and [`take`] ends the recording.
//!
//! The order, which `VerifierArith`'s slot layout reads: per GKR layer `S1`, phase 1's rounds
//! (`P0, P2, [P3], R, Out` each), `Yu`, `S2`, phase 2's rounds, `Yv`, `Wiring`, then the next
//! layer's `Alpha, Beta`; then `Eta`, `Kw` (the known part of the input's extension), `Pw` (the
//! pins' claims), `E0` (the first mask relation's scale); then the opening's `Batch` (its claim),
//! `fold0` rounds, `Mask`, `BetaFold`, the later rounds, every `Final` and every `Wf`.

use core::cell::RefCell;

use crate::field::Scalar;

/// What a recorded value is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tag {
    S1,
    Yu,
    S2,
    Yv,
    Wiring,
    Alpha,
    Beta,
    P0,
    P2,
    P3,
    R,
    Out,
    Eta,
    Kw,
    Pw,
    E0,
    Batch,
    Mask,
    BetaFold,
    Final,
    Wf,
}

std::thread_local! {
    static TRACE: RefCell<Option<Vec<(Tag, Vec<u8>)>>> = const { RefCell::new(None) };
}

/// Start recording on this thread.
pub fn start() {
    TRACE.with(|t| *t.borrow_mut() = Some(Vec::new()));
}

/// Stop recording and return what was recorded.
pub fn take() -> Vec<(Tag, Vec<u8>)> {
    TRACE.with(|t| t.borrow_mut().take()).unwrap_or_default()
}

/// Record `v` under `tag` when recording.
#[inline]
pub fn record<S: Scalar>(tag: Tag, v: S) {
    TRACE.with(|t| {
        if let Some(tr) = t.borrow_mut().as_mut() {
            let mut b = Vec::with_capacity(S::BYTES);
            v.append_bytes(&mut b);
            tr.push((tag, b));
        }
    });
}
