//! Verifiable tool calls: an agent's call to a web2 service under a capability it was granted.
//!
//! The objects and the admission are `PanZk.ToolCall` (`panzk/lean/PanZk/ToolCall/Record.lean`,
//! `Statement.lean`); this crate reads and writes their bytes and asks the linked decisions.
//!
//! * A [`Capability`] is one call shape of one server: the witnessed-call template (method,
//!   target, headers with the credential header's value a hole the broker fills, the body's JSON
//!   skeleton), the holes it pins, the named slots a caller fills, how the response is read, and
//!   the price of a call. Its bytes are what Lean's `Capability.bytes` writes, so a capability
//!   defined as a Lean value (`PanZk.ToolCall.Shapes`) is loaded, not transcribed. As an Authmesh
//!   object ([`Capability::object`]) its host is the bushel and its call shape the instance, and
//!   its method is an operation bit ([`methods`]).
//! * A [`CallAuth`] is what authorizes one call; its 32-byte [`CallAuth::digest`] is the `auth` of
//!   the witnessed call's context ([`witnessed_context`], `PanZk.WitnessedCall.Run.context`), so
//!   the notary's signed statement commits to the authorization.
//! * A [`CallRecord`] is a `CallAuth` and its [`Outcome`]; [`CallRecord::words`] are the four words
//!   an entry of the agent's cell publishes for it.
//! * [`call_clause`] is `callClause`: `Ok` admits the call; otherwise the first [`Clause`] that
//!   does not hold. The spend clauses are the compiled `spendClause64`
//!   ([`dregg_authmesh::word::spend_clause`]); the slot fills are walked as `argsClause` states.
//! * [`render`] assembles the request a broker sends: Lean's `requestBytes` of the capability with
//!   the body's skeleton rendered (`render`, escaping as `esc`), and the byte ranges pqtlsn's seats
//!   must not see (the credential, the hidden and committed slot values). The request's pieces, its
//!   escaping and its [`layout_blocks`] are the Lean definitions compiled to C (`layout`, from
//!   `PanZk.WitnessedCall.LayoutC`); [`check_template`] compares a notarized request with them.
//!
//! * [`episode`]: an operatorless agent's calls in one episode, a function of its thought under
//!   its plan (`PanZk.ToolCall.Episode`).
//!
//! Every byte layout and digest here is pinned to the Lean definitions by known answers computed
//! in Lean (`tests` below).

mod capability;
pub mod episode;
mod layout;
mod record;
mod request;
pub mod shapes;
mod wire;

pub use episode::{Episode, Intent, PlannedCall, Source, ToolPlan, token_text};
pub use capability::{Capability, HeaderValue, HoleView, Piece, PreparedCapability, ResponseForm, methods, method_bit};
pub use record::{CallAuth, CallRecord, Clause, Outcome, call_clause, presentation_action, witnessed_context};
pub use request::{Filled, RenderError, RunLengths, SlotFill, TemplateMismatch, check_template, esc, layout_blocks, render};
pub use wire::WireError;

/// Keccak-256 of `label ++ msg` (`PanZk.ToolCall.keccak`, pqtlsn's padding).
pub fn keccak(label: &[u8], msg: &[u8]) -> [u8; 32] {
    let mut h = dsig_field::keccak::Keccak256::new();
    h.update(label);
    h.update(msg);
    h.finalize()
}

/// The 64-bit index of a digest: its first eight bytes, little-endian (`PanZk.ToolCall.index`).
pub fn index(d: &[u8; 32]) -> u64 {
    u64::from_le_bytes(d[..8].try_into().expect("eight bytes"))
}

#[cfg(test)]
mod tests;
