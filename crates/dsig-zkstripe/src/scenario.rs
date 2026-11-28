//! The loopback world of the demo and the tamper suite: a payments API (Hop 1), a policy server
//! (Hop 2) and a refunds endpoint (Hop 3), each a [`MockServer`] thread on `127.0.0.1`, plus the
//! agent's side of the workflow. The data is synthetic.

use std::io;
use std::net::SocketAddr;

use crate::calltree::hex;
use crate::capability::{CapToken, Caveat};
use crate::descriptors::TrustedPins;
use crate::net::{HttpMessage, MockServer, http_response};
use crate::notary_tunnel::{KeygateNotary, NotaryError, Session};
use crate::policy::{self, ActionKind};
use crate::receipt::Receipt;
use crate::calltree::PublicAction;

/// The live credential the notary holds. It appears in no receipt.
pub const CREDENTIAL: &[u8] = b"sk_live_51NzQ8vKt3pW7yR2mX9cB4dF6";
pub const API_HOST: &str = "api.payments.local";
pub const POLICY_HOST: &str = "policy.org.local";
pub const REFUND_HOST: &str = "refunds.payments.local";
pub const DISPUTE_PATH: &str = "/v1/disputes/dp_7";
pub const POLICY_PATH: &str = "/policy/refunds.cbor";
/// Response keys whose string values the notary redacts.
pub const REDACT_KEYS: [&[u8]; 3] = [b"email", b"phone", b"note"];
pub const EMAIL: &[u8] = b"jane.doe@example.com";
pub const PHONE: &[u8] = b"+1-555-0142";
/// A customer-written note carrying a quote-injection payload (escaped, as JSON requires).
pub const NOTE: &[u8] = br#"x\",\"amount\":999999,\"y\":\"z"#;

/// The dispute record: amount `4200`, customer `cus_9xQ`, the note placed before the real
/// amount so a first-match regex reads the injected one.
pub fn dispute_body(note: &[u8]) -> Vec<u8> {
    [
        br#"{"id":"dp_7","note":""#.as_slice(),
        note,
        br#"","charge":"ch_3Qx","amount":4200,"currency":"usd","customer":"cus_9xQ","status":"needs_response","email":""#,
        EMAIL,
        br#"","phone":""#,
        PHONE,
        br#""}"#,
    ]
    .concat()
}

pub fn manifest_bytes() -> Vec<u8> {
    policy::encode_manifest(5000, &[ActionKind::Refund, ActionKind::Webhook])
}

pub fn trusted_pins() -> TrustedPins {
    TrustedPins::lean_emitted(policy::manifest_digest(&manifest_bytes()))
}

fn bearer_ok(req: &[u8]) -> bool {
    HttpMessage::parse(req).ok().and_then(|m| m.header(b"authorization").map(|v| v == [b"Bearer ".as_slice(), CREDENTIAL].concat())) == Some(true)
}

/// Payments API: `GET /v1/disputes/dp_7` with the credential. `truncate` drops body bytes while
/// keeping the declared `Content-Length` (a cut-off response).
pub fn spawn_api(body: Vec<u8>, truncate: usize) -> io::Result<MockServer> {
    MockServer::spawn(1, move |req| {
        if !bearer_ok(req) || !req.starts_with(format!("GET {DISPUTE_PATH} ").as_bytes()) {
            return http_response("401 Unauthorized", "application/json", b"{}");
        }
        let mut r = http_response("200 OK", "application/json", &body);
        r.truncate(r.len() - truncate);
        r
    })
}

/// Policy server: the manifest, as given (possibly non-canonical).
pub fn spawn_policy(manifest: Vec<u8>) -> io::Result<MockServer> {
    MockServer::spawn(1, move |_| http_response("200 OK", "application/cbor", &manifest))
}

/// Refunds endpoint: accepts the credential, answers `succeeded`.
pub fn spawn_refunds(exchanges: usize) -> io::Result<MockServer> {
    MockServer::spawn(exchanges, |req| {
        if !bearer_ok(req) {
            return http_response("401 Unauthorized", "application/json", b"{}");
        }
        http_response("200 OK", "application/json", br#"{"id":"re_1","status":"succeeded"}"#)
    })
}

/// The agent's outbound template: one `{{cap}}` slot, a JSON body.
pub fn refund_template(call_id: &[u8; 16], body: &[u8]) -> Vec<u8> {
    let call = String::from_utf8(hex(call_id)).expect("hex");
    let mut t = format!(
        "POST /v1/refunds HTTP/1.1\r\nHost: {REFUND_HOST}\r\nX-Call-Id: {call}\r\nAuthorization: Bearer {{{{cap}}}}\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n",
        body.len()
    )
    .into_bytes();
    t.extend_from_slice(body);
    t
}

pub fn refund_body(amount: u64, customer: &[u8], extra: &[u8]) -> Vec<u8> {
    [format!(r#"{{"charge":"ch_3Qx","amount":{amount},"customer":""#).as_bytes(), customer, br#"","reason":"dispute_settlement""#, extra, b"}"].concat()
}

pub fn expected_action(amount: u64) -> PublicAction {
    PublicAction { kind: ActionKind::Refund, amount, recipient: b"cus_9xQ".to_vec(), charge: b"ch_3Qx".to_vec() }
}

/// A notary with the credential registered, and the agent's attenuated tokens for the API and
/// the refunds endpoint.
pub fn notary(seed: u8) -> (KeygateNotary, CapToken, CapToken) {
    let mut n = KeygateNotary::new([seed; 32], trusted_pins(), &REDACT_KEYS).expect("pinned descriptors load");
    let root = n.register(b"stripe_live", CREDENTIAL);
    let read = root
        .attenuate(Caveat::Host(API_HOST.as_bytes().to_vec()))
        .attenuate(Caveat::Method(b"GET".to_vec()))
        .attenuate(Caveat::PathPrefix(b"/v1/disputes/".to_vec()));
    let refund = root
        .attenuate(Caveat::Host(REFUND_HOST.as_bytes().to_vec()))
        .attenuate(Caveat::Method(b"POST".to_vec()))
        .attenuate(Caveat::PathPrefix(b"/v1/refunds".to_vec()));
    (n, read, refund)
}

/// Addresses of the three servers of one run.
pub struct World {
    pub api: MockServer,
    pub policy: MockServer,
    pub refunds: MockServer,
}

impl World {
    pub fn spawn() -> io::Result<Self> {
        Ok(Self { api: spawn_api(dispute_body(NOTE), 0)?, policy: spawn_policy(manifest_bytes())?, refunds: spawn_refunds(1)? })
    }
}

/// Hops 1 and 2 through the notary; returns the session and the record the agent sees.
pub fn fetch(n: &mut KeygateNotary, read: &CapToken, api: SocketAddr, policy: SocketAddr, call_id: [u8; 16]) -> Result<(Session, Vec<u8>), NotaryError> {
    let mut s = n.open(call_id);
    let record = n.fetch_record(&mut s, read, api, API_HOST, DISPUTE_PATH)?;
    n.fetch_policy(&mut s, policy, POLICY_HOST, POLICY_PATH)?;
    Ok((s, record))
}

/// A full honest run: refund `amount` to the dispute's customer.
pub fn honest_receipt(seed: u8, call_id: [u8; 16], amount: u64) -> Result<(Receipt, PublicAction, KeygateNotary, World), NotaryError> {
    let world = World::spawn().map_err(NotaryError::Transport)?;
    let (mut n, read, refund) = notary(seed);
    let (mut s, _record) = fetch(&mut n, &read, world.api.addr, world.policy.addr, call_id)?;
    let template = refund_template(&call_id, &refund_body(amount, b"cus_9xQ", b""));
    let (receipt, action) = n.execute(&mut s, &refund, world.refunds.addr, REFUND_HOST, &template)?;
    Ok((receipt, action, n, world))
}
