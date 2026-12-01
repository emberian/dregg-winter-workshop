//! Guardrail receipt verification at broker admission.
//!
//! Every `Caveat::GuardrailPolicy` carried by a presented macaroon is evaluated
//! inside `Broker::prepare` before ticket creation, budget reservation,
//! `AuditEvent::Begin`, or any upstream network I/O. If a token carries one or
//! more `GuardrailPolicy` caveats and no verifier is configured, admission
//! fails closed with `Code::Denied`.

use keygate_core::macaroon::GuardrailPolicy;

/// Verifies that a request `body` is accompanied by a valid guardrail `receipt`
/// satisfying `policy`.
pub trait GuardrailVerifier: Send + Sync {
    fn verify(&self, policy: &GuardrailPolicy, body: &[u8], receipt: &[u8]) -> Result<(), String>;
}
