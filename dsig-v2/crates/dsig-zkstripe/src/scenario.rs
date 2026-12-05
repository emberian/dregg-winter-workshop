//! Synthetic loopback test harness for the demo and tamper suite: a payments API (Hop 1), a
//! policy server (Hop 2), and a refunds endpoint (Hop 3), each a [`MockServer`] thread on
//! `127.0.0.1`, wired to [`TranscriptSigner`] and [`crate::calltree::prove_calltree_receipt`].
//!
//! This module is strictly a test/demo loopback harness over synthetic data — not a credential
//! broker or capability system.

use std::io;
use std::net::SocketAddr;

use dsig_field::rng::XofRng;

use crate::calltree::{
    CallTreeWitness, PrivateOpening, PublicAction, ReceiptError, SignerError, TranscriptSigner, hex,
    prepare_calltree, prove_calltree_receipt,
};
use crate::descriptors::{CallTreeDescriptors, TrustedPins};
use crate::json::{self, DeltaRows, Hop1Error};
use crate::net::{self, HttpError, HttpMessage, MockServer, http_response};
use crate::policy::{self, ActionKind, Hop2Error};
use crate::receipt::{CREDENTIAL_SLOT, HopTranscript, Receipt, Role};

/// Synthetic bearer credential used by the loopback test servers. It appears in no receipt.
pub const CREDENTIAL: &[u8] = b"sk_live_51NzQ8vKt3pW7yR2mX9cB4dF6";
pub const API_HOST: &str = "api.payments.local";
pub const POLICY_HOST: &str = "policy.org.local";
pub const REFUND_HOST: &str = "refunds.payments.local";
pub const DISPUTE_PATH: &str = "/v1/disputes/dp_7";
pub const POLICY_PATH: &str = "/policy/refunds.cbor";
/// Response keys whose string values are redacted in Hop 1.
pub const REDACT_KEYS: [&[u8]; 3] = [b"email", b"phone", b"note"];
pub const EMAIL: &[u8] = b"jane.doe@example.com";
pub const PHONE: &[u8] = b"+1-555-0142";
/// A customer-written note carrying a quote-injection payload (escaped, as JSON requires).
pub const NOTE: &[u8] = br#"x\",\"amount\":999999,\"y\":\"z"#;

#[derive(Debug)]
pub enum HarnessError {
    Transport(io::Error),
    Http(HttpError),
    Signer(SignerError),
    Template(&'static str),
    Hop1(Hop1Error),
    Hop2(Hop2Error),
    Refused(ReceiptError),
}

impl core::fmt::Display for HarnessError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "loopback harness error: {self:?}")
    }
}

impl std::error::Error for HarnessError {}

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
    HttpMessage::parse(req)
        .ok()
        .and_then(|m| m.header(b"authorization").map(|v| v == [b"Bearer ".as_slice(), CREDENTIAL].concat()))
        == Some(true)
}

/// Payments API: `GET /v1/disputes/dp_7` with the synthetic credential. `truncate` drops body
/// bytes while keeping the declared `Content-Length` (a cut-off response).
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

/// Refunds endpoint: accepts the synthetic credential, answers `succeeded`.
pub fn spawn_refunds(exchanges: usize) -> io::Result<MockServer> {
    MockServer::spawn(exchanges, |req| {
        if !bearer_ok(req) {
            return http_response("401 Unauthorized", "application/json", b"{}");
        }
        http_response("200 OK", "application/json", br#"{"id":"re_1","status":"succeeded"}"#)
    })
}

/// The outbound request template: one `{{cap}}` slot and a JSON body.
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
    [
        format!(r#"{{"charge":"ch_3Qx","amount":{amount},"customer":""#).as_bytes(),
        customer,
        br#"","reason":"dispute_settlement""#,
        extra,
        b"}",
    ]
    .concat()
}

pub fn expected_action(amount: u64) -> PublicAction {
    PublicAction { kind: ActionKind::Refund, amount, recipient: b"cus_9xQ".to_vec(), charge: b"ch_3Qx".to_vec() }
}

/// Addresses of the three servers of one run.
pub struct World {
    pub api: MockServer,
    pub policy: MockServer,
    pub refunds: MockServer,
}

impl World {
    pub fn spawn() -> io::Result<Self> {
        Ok(Self {
            api: spawn_api(dispute_body(NOTE), 0)?,
            policy: spawn_policy(manifest_bytes())?,
            refunds: spawn_refunds(1)?,
        })
    }
}

fn exchange(addr: SocketAddr, req: &[u8]) -> Result<(HttpMessage, Vec<u8>), HarnessError> {
    let raw = net::exchange(addr, req).map_err(HarnessError::Transport)?;
    let msg = HttpMessage::parse(&raw).map_err(HarnessError::Http)?;
    Ok((msg, raw))
}

/// Recorded Hop 1 + Hop 2 transcript segments and private openings for one call.
pub struct RecordedFetch {
    pub call_id: [u8; 16],
    pub hop1: HopTranscript,
    pub hop2: HopTranscript,
    pub cred1: PrivateOpening,
    pub redacted: Vec<PrivateOpening>,
    pub raw_body1: Vec<u8>,
}

/// Record Hop 1 (API record fetch with credential injection and PII redaction) over loopback.
pub fn record_hop1(
    signer: &mut TranscriptSigner,
    delta: &DeltaRows,
    api: SocketAddr,
    call_id: [u8; 16],
) -> Result<(HopTranscript, PrivateOpening, Vec<PrivateOpening>, Vec<u8>), HarnessError> {
    let call_hex = String::from_utf8(hex(&call_id)).expect("hex");
    let pre = format!("GET {DISPUTE_PATH} HTTP/1.1\r\nHost: {API_HOST}\r\nX-Call-Id: {call_hex}\r\nAuthorization: Bearer ")
        .into_bytes();
    let suf = b"\r\n\r\n".to_vec();
    let wire_req = [pre.as_slice(), CREDENTIAL, suf.as_slice()].concat();
    let (msg, raw) = exchange(api, &wire_req)?;

    let spans = json::value_spans(delta, &msg.body, &REDACT_KEYS).map_err(HarnessError::Hop1)?;
    let mut segments = Vec::new();
    segments.push(signer.public_segment(Role::Request, pre));
    let (cred_seg, cred1) = signer.private_segment(Role::Request, CREDENTIAL);
    segments.push(cred_seg);
    segments.push(signer.public_segment(Role::Request, suf));
    segments.push(signer.public_segment(Role::Head, raw[..msg.body_at].to_vec()));

    let mut redacted = Vec::with_capacity(spans.len());
    let mut cursor = 0usize;
    for sp in &spans {
        if sp.start > cursor {
            segments.push(signer.public_segment(Role::Body, msg.body[cursor..sp.start].to_vec()));
        }
        let (seg, op) = signer.private_segment(Role::Body, &msg.body[sp.clone()]);
        segments.push(seg);
        redacted.push(op);
        cursor = sp.end;
    }
    if cursor < msg.body.len() {
        segments.push(signer.public_segment(Role::Body, msg.body[cursor..].to_vec()));
    }
    Ok((HopTranscript { segments }, cred1, redacted, msg.body))
}

/// Record Hop 2 (public canonical dCBOR policy manifest fetch) over loopback.
pub fn record_hop2(
    signer: &mut TranscriptSigner,
    desc: &CallTreeDescriptors,
    pins: &TrustedPins,
    policy_addr: SocketAddr,
    call_id: [u8; 16],
) -> Result<HopTranscript, HarnessError> {
    let call_hex = String::from_utf8(hex(&call_id)).expect("hex");
    let req = format!("GET {POLICY_PATH} HTTP/1.1\r\nHost: {POLICY_HOST}\r\nX-Call-Id: {call_hex}\r\n\r\n").into_bytes();
    let (msg, raw) = exchange(policy_addr, &req)?;
    let parsed = policy::decode_manifest(&msg.body).map_err(HarnessError::Hop2)?;
    if policy::manifest_digest(&msg.body) != pins.policy_manifest {
        return Err(HarnessError::Refused(ReceiptError::PolicyDigest));
    }
    policy::PolicyRun::honest(&desc.policy, policy::linearize(&parsed)).map_err(HarnessError::Hop2)?;
    let _ = policy::read_manifest(&parsed).map_err(HarnessError::Hop2)?;
    let segments = vec![
        signer.public_segment(Role::Request, req),
        signer.public_segment(Role::Head, raw[..msg.body_at].to_vec()),
        signer.public_segment(Role::Body, msg.body),
    ];
    Ok(HopTranscript { segments })
}

/// Record Hops 1 and 2 over loopback against `api` and `policy_addr`.
pub fn record_fetch(
    signer: &mut TranscriptSigner,
    desc: &CallTreeDescriptors,
    pins: &TrustedPins,
    api: SocketAddr,
    policy_addr: SocketAddr,
    call_id: [u8; 16],
) -> Result<RecordedFetch, HarnessError> {
    let delta = DeltaRows::of(&desc.json);
    let (hop1, cred1, redacted, raw_body1) = record_hop1(signer, &delta, api, call_id)?;
    let hop2 = record_hop2(signer, desc, pins, policy_addr, call_id)?;
    Ok(RecordedFetch { call_id, hop1, hop2, cred1, redacted, raw_body1 })
}

/// Check authorization & no-exfiltration BEFORE sending Hop 3, then send Hop 3 over loopback,
/// sign the completed 3-hop transcript with `signer`, and prove the 2-proof [`Receipt`].
pub fn execute_and_prove(
    signer: &mut TranscriptSigner,
    desc: &CallTreeDescriptors,
    pins: &TrustedPins,
    fetch: RecordedFetch,
    refunds: SocketAddr,
    template: &[u8],
    prover_rng: &mut XofRng,
) -> Result<(Receipt, PublicAction, CallTreeWitness), HarnessError> {
    let pos = template
        .windows(CREDENTIAL_SLOT.len())
        .position(|w| w == CREDENTIAL_SLOT)
        .ok_or(HarnessError::Template("missing credential slot"))?;
    let pre = &template[..pos];
    let suf = &template[pos + CREDENTIAL_SLOT.len()..];
    if suf.windows(CREDENTIAL_SLOT.len()).any(|w| w == CREDENTIAL_SLOT) {
        return Err(HarnessError::Template("duplicate credential slot"));
    }

    let mut hop3 = HopTranscript { segments: Vec::new() };
    hop3.segments.push(signer.public_segment(Role::Request, pre.to_vec()));
    let (cred3_seg, cred3) = signer.private_segment(Role::Request, CREDENTIAL);
    hop3.segments.push(cred3_seg);
    hop3.segments.push(signer.public_segment(Role::Request, suf.to_vec()));

    let witness = CallTreeWitness { cred1: fetch.cred1, redacted: fetch.redacted, cred3 };
    let pre_hops = [fetch.hop1, fetch.hop2, hop3];

    // Pre-send gate: refuse exfiltration or unauthorized actions BEFORE sending Hop 3 on the wire.
    let _ = prepare_calltree(desc, pins, &fetch.call_id, &pre_hops, &witness).map_err(HarnessError::Refused)?;

    // Send Hop 3 with credential injected and append response segments.
    let (msg, raw) = exchange(refunds, &[pre, CREDENTIAL, suf].concat())?;
    let [hop1, hop2, mut hop3] = pre_hops;
    hop3.segments.push(signer.public_segment(Role::Head, raw[..msg.body_at].to_vec()));
    if !msg.body.is_empty() {
        hop3.segments.push(signer.public_segment(Role::Body, msg.body));
    }
    let hops = [hop1, hop2, hop3];

    let pin_arr = [pins.json, pins.policy, pins.exfil];
    let sig = signer
        .sign_transcript(&fetch.call_id, &pin_arr, &pins.policy_manifest, &hops)
        .map_err(HarnessError::Signer)?;
    let (receipt, action) = prove_calltree_receipt(
        desc,
        pins,
        fetch.call_id,
        signer.public_key(),
        hops,
        sig,
        &witness,
        prover_rng,
    )
    .map_err(HarnessError::Refused)?;
    Ok((receipt, action, witness))
}

/// A full honest loopback run: refund `amount` to the dispute's customer.
pub fn honest_receipt(
    seed: u8,
    call_id: [u8; 16],
    amount: u64,
) -> Result<(Receipt, PublicAction, TranscriptSigner, CallTreeWitness, World), HarnessError> {
    let pins = trusted_pins();
    let desc = CallTreeDescriptors::load(&pins).expect("pinned descriptors load");
    let world = World::spawn().map_err(HarnessError::Transport)?;
    let mut signer = TranscriptSigner::new([seed; 32]);
    let mut prover_rng = XofRng::from_seed([seed.wrapping_add(128); 32]);
    let fetched = record_fetch(&mut signer, &desc, &pins, world.api.addr, world.policy.addr, call_id)?;
    let template = refund_template(&call_id, &refund_body(amount, b"cus_9xQ", b""));
    let (receipt, action, witness) =
        execute_and_prove(&mut signer, &desc, &pins, fetched, world.refunds.addr, &template, &mut prover_rng)?;
    Ok((receipt, action, signer, witness, world))
}
