//! The three-hop call tree: what a receipt states, how the notary proves it, and how a stranger
//! verifies it.
//!
//! The statement is computed from the receipt's public segments by one function,
//! [`Statement::of`], used by the notary before it signs and by the verifier after it checks the
//! signature, so the prover and the verifier cannot disagree about public inputs. Every proof's
//! Fiat–Shamir transcript starts with the call id, the notary key, the hop index and that hop's
//! segment root (the request root for Hop 3, whose proof precedes the request), so a proof
//! cannot be moved to another call, hop or transcript.

use dsig_agg::xmss::{self, XmssPublicKey};
use dsig_field::Transcript;
use dsig_field::keccak::Digest;
use dsig_field::rng::XofRng;
use dsig_piop::dcbor::Cbor;
use dsig_piop::{PiopDescriptor, PublicInputs, Witness, ZkPiopProof, ZkVerifyError, prove_zk, verify_zk};

use crate::datalog::{Facts, Value, authorization_program, missing_premises};
use crate::descriptors::{CallTreeDescriptors, TrustedPins};
use crate::exfil::{self, ExfilRun, Hop3Error};
use crate::json::{self, DeltaRows, FieldValue, Hop1Error, JsonRun, RedactedView};
use crate::policy::{self, ActionKind, Hop2Error, Manifest, PolicyRun};
use crate::receipt::{CREDENTIAL_SLOT, HopTranscript, MAX_RECEIPT_BYTES, Receipt, Role, Segment};

pub const HOP_JSON: u8 = 0;
pub const HOP_POLICY: u8 = 1;
pub const HOP_ACTION: u8 = 2;
const AUTH_PREFIX: &[u8] = b"Authorization: Bearer ";

/// The outbound action a verifier expects the receipt to authorize.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublicAction {
    pub kind: ActionKind,
    pub amount: u64,
    pub recipient: Vec<u8>,
    pub charge: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReceiptError {
    TooLarge { bytes: usize },
    Malformed,
    /// A descriptor pin in the receipt is not the caller's.
    PinMismatch { hop: u8 },
    /// The caller's pins do not load the embedded descriptors.
    Descriptor,
    PolicyDigest,
    NotaryKey,
    BadSignature,
    /// A hop's segments do not have the shape the call tree requires.
    Shape { hop: u8, what: &'static str },
    Hop1(Hop1Error),
    Hop2(Hop2Error),
    Hop3(Hop3Error),
    Proof { hop: u8, err: ZkVerifyError },
    /// The receipt's outbound request is not the caller's action.
    ActionMismatch,
    /// `authorized` is not derived; the premises that failed.
    NotAuthorized(Vec<&'static str>),
}

/// What [`verify_zkstripe_calltree_receipt`] establishes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedCallTree {
    pub call_id: [u8; 16],
    pub action: PublicAction,
    pub charge_amount: u64,
    pub manifest: Manifest,
    /// Number of redacted response spans and of guarded credential/PII bytes.
    pub redacted_spans: usize,
    pub guarded_bytes: usize,
    pub proof_bytes: [usize; 3],
}

pub fn hex(bytes: &[u8]) -> Vec<u8> {
    const D: &[u8; 16] = b"0123456789abcdef";
    bytes.iter().flat_map(|b| [D[(b >> 4) as usize], D[(b & 15) as usize]]).collect()
}

/// The Fiat–Shamir transcript of the proof of hop `hop`.
pub fn proof_transcript(call_id: &[u8; 16], pk: &XmssPublicKey, hop: u8, root: &Digest) -> Transcript {
    let mut t = Transcript::new(b"dsig-zkstripe/v1");
    t.absorb(b"call-id", call_id);
    t.absorb(b"notary", &pk.to_bytes());
    t.absorb(b"hop", &[hop]);
    t.absorb_digest(b"root", root);
    t
}

/// The root a hop's proof is bound to.
pub fn statement_root(hops: &[HopTranscript; 3], hop: u8) -> Digest {
    if hop == HOP_ACTION { hops[2].request_root(hop) } else { hops[hop as usize].root(hop) }
}

/// A credential-bearing request: `public prefix | private credential | public suffix`, the prefix
/// ending in `Authorization: Bearer ` and the suffix starting a new header line.
fn credential_request(hop: &HopTranscript, h: u8) -> Result<(Vec<u8>, usize, Vec<u8>), ReceiptError> {
    let req: Vec<&Segment> = hop.by_role(Role::Request).collect();
    let shape = |what| ReceiptError::Shape { hop: h, what };
    let [Segment::Public { bytes: pre, .. }, Segment::Private { len, .. }, Segment::Public { bytes: suf, .. }] = req.as_slice() else {
        return Err(shape("request is not prefix | credential | suffix"));
    };
    if !pre.ends_with(AUTH_PREFIX) || !suf.starts_with(b"\r\n") || *len == 0 {
        return Err(shape("credential outside the Authorization header"));
    }
    Ok((pre.clone(), *len, suf.clone()))
}

/// Everything public a receipt states, derived from its segments.
#[derive(Clone, Debug)]
pub struct Statement {
    /// Hop 1 response body as the stranger sees it.
    pub view: RedactedView,
    /// Lengths of the redacted body spans, in order.
    pub redacted: Vec<usize>,
    pub manifest_bytes: Vec<u8>,
    pub manifest: Cbor,
    /// Hop 3 request with the credential slot: the bytes the agent authored.
    pub template: Vec<u8>,
    /// Guarded secret lengths: Hop-1 credential, Hop-3 credential, redacted spans.
    pub secret_lengths: Vec<usize>,
    pub action: PublicAction,
}

impl Statement {
    pub fn of(hops: &[HopTranscript; 3], call_id: &[u8; 16], delta: &DeltaRows) -> Result<Self, ReceiptError> {
        // Every request names this call.
        let call_header = [b"\r\nX-Call-Id: ".as_slice(), &hex(call_id), b"\r\n"].concat();
        for (h, hop) in hops.iter().enumerate() {
            let req: Vec<u8> = hop
                .by_role(Role::Request)
                .flat_map(|s| match s {
                    Segment::Public { bytes, .. } => bytes.clone(),
                    Segment::Private { len, .. } => vec![0; *len],
                })
                .collect();
            if !req.windows(call_header.len()).any(|w| w == call_header) {
                return Err(ReceiptError::Shape { hop: h as u8, what: "call id header" });
            }
        }
        // Hop 1: credential request, public head, body of public and private pieces.
        let (_, cred1, _) = credential_request(&hops[0], HOP_JSON)?;
        let head1 = hops[0].public_bytes(Role::Head).ok_or(ReceiptError::Shape { hop: HOP_JSON, what: "private head" })?;
        if !head1.starts_with(b"HTTP/1.1 200 ") {
            return Err(ReceiptError::Shape { hop: HOP_JSON, what: "status" });
        }
        let mut body = Vec::new();
        let mut redacted = Vec::new();
        for s in hops[0].by_role(Role::Body) {
            match s {
                Segment::Public { bytes, .. } => body.extend(bytes.iter().map(|&b| Some(b))),
                Segment::Private { len, .. } => {
                    body.extend(core::iter::repeat_n(None, *len));
                    redacted.push(*len);
                }
            }
        }
        let view = RedactedView { bytes: body };
        // Hop 2: all public; the body is the manifest.
        if hops[1].segments.iter().any(|s| matches!(s, Segment::Private { .. })) {
            return Err(ReceiptError::Shape { hop: HOP_POLICY, what: "private segment" });
        }
        let manifest_bytes = hops[1].public_bytes(Role::Body).unwrap_or_default();
        let manifest = policy::decode_manifest(&manifest_bytes).map_err(ReceiptError::Hop2)?;
        // Hop 3: credential request; the template is the request with the slot in place.
        let (pre, cred3, suf) = credential_request(&hops[2], HOP_ACTION)?;
        let template = [pre.as_slice(), CREDENTIAL_SLOT, suf.as_slice()].concat();
        if template.windows(CREDENTIAL_SLOT.len()).filter(|w| *w == CREDENTIAL_SLOT).count() != 1 {
            return Err(ReceiptError::Shape { hop: HOP_ACTION, what: "credential slot count" });
        }
        let action = parse_action(&template, call_id, delta)?;
        let secret_lengths = [vec![cred1, cred3], redacted.clone()].concat();
        Ok(Self { view, redacted, manifest_bytes, manifest, template, secret_lengths, action })
    }
}

/// The action an outbound template performs: `POST /v1/refunds` or `POST /v1/webhooks` with the
/// call id header and a flat JSON body `{"charge": .., "amount": .., "customer": ..}`.
pub fn parse_action(template: &[u8], call_id: &[u8; 16], delta: &DeltaRows) -> Result<PublicAction, ReceiptError> {
    let shape = |what| ReceiptError::Shape { hop: HOP_ACTION, what };
    let kind = if template.starts_with(b"POST /v1/refunds HTTP/1.1\r\n") {
        ActionKind::Refund
    } else if template.starts_with(b"POST /v1/webhooks HTTP/1.1\r\n") {
        ActionKind::Webhook
    } else {
        return Err(shape("request line"));
    };
    let msg = crate::net::HttpMessage::parse(template).map_err(|_| shape("http"))?;
    if msg.header(b"x-call-id") != Some(hex(call_id).as_slice()) {
        return Err(shape("call id header"));
    }
    let view = RedactedView::new(&msg.body, &vec![false; msg.body.len()]);
    let fields = json::top_level_fields(delta, &view).map_err(ReceiptError::Hop1)?;
    let get = |k: &[u8]| fields.iter().find(|f| f.key == k).map(|f| &f.value);
    match (get(b"charge"), get(b"amount"), get(b"customer")) {
        (Some(FieldValue::Text(charge)), Some(FieldValue::Uint(amount)), Some(FieldValue::Text(recipient))) => {
            Ok(PublicAction { kind, amount: *amount, recipient: recipient.clone(), charge: charge.clone() })
        }
        _ => Err(shape("action body")),
    }
}

/// The EDB of the authorization program and its evaluation; `Ok` iff `authorized` holds for
/// the action.
pub fn authorize(
    fields: &[json::Field],
    manifest: &Manifest,
    action: &PublicAction,
    call_id: &[u8; 16],
    no_secret_window: bool,
) -> Result<(), ReceiptError> {
    let mut edb = Facts::new();
    let mut add = |p: &'static str, t: Vec<Value>| {
        edb.entry(p).or_default().insert(t);
    };
    for f in fields {
        match &f.value {
            FieldValue::Text(t) => add("resp_text", vec![Value::Text(f.key.clone()), Value::Text(t.clone())]),
            FieldValue::Uint(n) => add("resp_uint", vec![Value::Text(f.key.clone()), Value::Int(*n)]),
            FieldValue::Redacted { .. } | FieldValue::Other => {}
        }
    }
    add("policy_cap", vec![Value::Int(manifest.cap)]);
    for k in &manifest.kinds {
        add("policy_kind", vec![Value::Text(k.tag().to_vec())]);
    }
    let a = vec![
        Value::Text(action.kind.tag().to_vec()),
        Value::Int(action.amount),
        Value::Text(action.recipient.clone()),
        Value::Text(action.charge.clone()),
    ];
    add("action", a.clone());
    add("outbound", vec![Value::Text(hex(call_id))]);
    if no_secret_window {
        add("no_secret_window", vec![Value::Text(hex(call_id))]);
    }
    let model = authorization_program().evaluate(edb);
    if model.get("authorized").is_some_and(|s| s.contains(&a)) {
        Ok(())
    } else {
        let mut missing = missing_premises(&model);
        if missing.is_empty() {
            missing.push("customer = recipient and charge id agree");
        }
        Err(ReceiptError::NotAuthorized(missing))
    }
}

fn prove(w: &Witness, t: &mut Transcript, rng: &mut XofRng) -> Vec<u8> {
    let (proof, keccak) = prove_zk(w, rng, t).expect("complete witness");
    debug_assert!(keccak.is_empty());
    proof.to_bytes()
}

/// Hop-1 proof for a (possibly forged) run.
pub fn prove_json(desc: &PiopDescriptor, run: &JsonRun, t: &mut Transcript, rng: &mut XofRng) -> Result<Vec<u8>, ReceiptError> {
    let w = run.witness(desc).map_err(|e| ReceiptError::Hop1(Hop1Error::Witness(e)))?;
    Ok(prove(&w, t, rng))
}

/// Hop-2 proof.
pub fn prove_policy(desc: &PiopDescriptor, run: &PolicyRun, t: &mut Transcript, rng: &mut XofRng) -> Result<Vec<u8>, ReceiptError> {
    let w = run.witness(desc).map_err(|e| ReceiptError::Hop2(Hop2Error::Witness(e)))?;
    Ok(prove(&w, t, rng))
}

/// Hop-3 proof for a (possibly forged) run.
pub fn prove_exfil(desc: &PiopDescriptor, run: &ExfilRun, t: &mut Transcript, rng: &mut XofRng) -> Result<Vec<u8>, ReceiptError> {
    let w = run.witness(desc).map_err(ReceiptError::Hop3)?;
    Ok(prove(&w, t, rng))
}

fn check_proof(public: &PublicInputs, bytes: &[u8], mut t: Transcript, hop: u8) -> Result<(), ReceiptError> {
    let err = |err| ReceiptError::Proof { hop, err };
    let proof = ZkPiopProof::from_bytes(bytes).map_err(err)?;
    let keccak = verify_zk(public, &proof, &mut t).map_err(err)?;
    // The three descriptors declare no Keccak calls; an obligation here would be undischarged.
    if !keccak.is_empty() {
        return Err(err(ZkVerifyError::Shape));
    }
    Ok(())
}

/// The stranger's verifier. Takes the trusted pins, the notary's public key and the action it
/// expects, all from the caller; reads nothing it trusts from the receipt.
pub fn verify_zkstripe_calltree_receipt(
    trusted_pins: &TrustedPins,
    notary_pk: &XmssPublicKey,
    public_action: &PublicAction,
    receipt: &[u8],
) -> Result<VerifiedCallTree, ReceiptError> {
    if receipt.len() > MAX_RECEIPT_BYTES {
        return Err(ReceiptError::TooLarge { bytes: receipt.len() });
    }
    let r = Receipt::from_bytes(receipt).ok_or(ReceiptError::Malformed)?;
    let trusted = [trusted_pins.json, trusted_pins.policy, trusted_pins.exfil];
    for h in 0..3 {
        if r.pins[h] != trusted[h] {
            return Err(ReceiptError::PinMismatch { hop: h as u8 });
        }
    }
    let desc = CallTreeDescriptors::load(trusted_pins).map_err(|_| ReceiptError::Descriptor)?;
    if r.notary_pk != *notary_pk {
        return Err(ReceiptError::NotaryKey);
    }
    if r.policy_manifest != trusted_pins.policy_manifest {
        return Err(ReceiptError::PolicyDigest);
    }
    if !xmss::verify(notary_pk, &r.header_message(), &r.signature) {
        return Err(ReceiptError::BadSignature);
    }
    verify_statement(&desc, trusted_pins, &r, public_action)
}

/// Every check after the signature: the three proofs against the public statement, the parse,
/// the manifest and the authorization program.
pub fn verify_statement(
    desc: &CallTreeDescriptors,
    trusted_pins: &TrustedPins,
    r: &Receipt,
    public_action: &PublicAction,
) -> Result<VerifiedCallTree, ReceiptError> {
    let delta = DeltaRows::of(&desc.json);
    let st = Statement::of(&r.hops, &r.call_id, &delta)?;
    let t = |hop| proof_transcript(&r.call_id, &r.notary_pk, hop, &statement_root(&r.hops, hop));
    // Hop 1: the run, then the replayed fields.
    let pi = st.view.public_inputs(&desc.json).map_err(ReceiptError::Hop1)?;
    check_proof(&pi, &r.proofs[0], t(HOP_JSON), HOP_JSON)?;
    let fields = json::top_level_fields(&delta, &st.view).map_err(ReceiptError::Hop1)?;
    // Hop 2: pinned, canonical, accepted.
    if policy::manifest_digest(&st.manifest_bytes) != trusted_pins.policy_manifest {
        return Err(ReceiptError::PolicyDigest);
    }
    let pi = policy::public_inputs(&desc.policy, &st.manifest).map_err(ReceiptError::Hop2)?;
    check_proof(&pi, &r.proofs[1], t(HOP_POLICY), HOP_POLICY)?;
    let manifest = policy::read_manifest(&st.manifest).map_err(ReceiptError::Hop2)?;
    // Hop 3: no guarded chunk in the template.
    let pi = exfil::public_inputs(&desc.exfil, &st.template, &st.secret_lengths).map_err(ReceiptError::Hop3)?;
    check_proof(&pi, &r.proofs[2], t(HOP_ACTION), HOP_ACTION)?;
    if st.action != *public_action {
        return Err(ReceiptError::ActionMismatch);
    }
    authorize(&fields, &manifest, &st.action, &r.call_id, true)?;
    let charge_amount = fields
        .iter()
        .find_map(|f| match (&f.key[..], &f.value) {
            (b"amount", FieldValue::Uint(n)) => Some(*n),
            _ => None,
        })
        .ok_or(ReceiptError::NotAuthorized(vec!["charge_amount"]))?;
    Ok(VerifiedCallTree {
        call_id: r.call_id,
        action: st.action,
        charge_amount,
        manifest,
        redacted_spans: st.redacted.len(),
        guarded_bytes: st.secret_lengths.iter().sum(),
        proof_bytes: [r.proofs[0].len(), r.proofs[1].len(), r.proofs[2].len()],
    })
}

impl core::fmt::Display for ReceiptError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "call-tree receipt refused: {self:?}")
    }
}

impl std::error::Error for ReceiptError {}
