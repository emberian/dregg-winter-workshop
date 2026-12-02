//! The three-hop call tree: transcript signing, receipt proving, and stranger verification.
//!
//! **Separation of roles.**
//! * [`TranscriptSigner`] is the XMSS signing authority over 3-hop transcripts: it commits to
//!   public segments with 32-byte salts and private segments (credentials and redacted JSON spans)
//!   with hiding width-16 `Poseidon2` [`crate::commit::WordCommitment`]s, and signs the transcript
//!   header (`call_id`, `signer_pk`, `pins`, `policy_manifest`, and the three hop Merkle roots).
//!   It never needs to run a ZK prover, and the signature does not cover the proofs.
//! * [`prove_calltree_receipt`] is the receipt prover: given a signed transcript and its
//!   [`CallTreeWitness`] openings, it checks Hop 2 deterministically (zero ZK proof) and emits
//!   two HVZK proofs — Hop 1 (`zkstripe_json`) and Hop 3 (`zkstripe_exfil`) — each proving
//!   in-circuit that its committed private bytes hash to the exact signed `WordCommitment`s.
//! * [`verify_zkstripe_calltree_receipt`] is the stranger's verifier: it checks the XMSS header
//!   signature, verifies the two HVZK proofs against the signed commitments and Fiat–Shamir
//!   transcripts, checks Hop 2 deterministically via canonical dCBOR + digest + `zkPolicyAut`,
//!   and evaluates the Datalog authorization program.

use dsig_agg::xmss::{self, XMSS_LEAVES, XmssKey, XmssPublicKey, XmssSignature};
use dsig_field::Transcript;
use dsig_field::keccak::{Digest, turboshake256};
use dsig_field::rng::XofRng;
use dsig_field::dcbor::Cbor;
use dsig_piop::{PiopDescriptor, PublicInputs, Witness, ZkPiopProof, ZkVerifyError, prove_zk, verify_zk_closed};

use crate::ZKSTRIPE_DOMAIN;
use crate::commit::{CommitSpan, WordSalt, segment_commit};
use crate::datalog::{Facts, Value, authorization_program, missing_premises};
use crate::descriptors::{CallTreeDescriptors, TrustedPins};
use crate::exfil::{self, ExfilRun, Hop3Error, SecretSpec};
use crate::json::{self, DeltaRows, FieldValue, Hop1Error, JsonRun, RedactedView};
use crate::policy::{self, ActionKind, Hop2Error, Manifest, PolicyRun};
use crate::receipt::{
    CREDENTIAL_SLOT, HopTranscript, MAX_RECEIPT_BYTES, Receipt, Role, Segment, transcript_header_message,
};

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

/// Errors from [`TranscriptSigner`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SignerError {
    /// Every one-time XMSS leaf of this signer key has been used.
    LeavesExhausted,
}

impl core::fmt::Display for SignerError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "transcript signer error: {self:?}")
    }
}

impl std::error::Error for SignerError {}

fn derive_seed(seed: &[u8; 32], label: &[u8]) -> [u8; 32] {
    let mut input = label.to_vec();
    input.extend_from_slice(seed);
    let mut out = [0u8; 32];
    turboshake256(&input, ZKSTRIPE_DOMAIN, &mut out);
    out
}

/// Stateful XMSS transcript signing authority (commits to public/private segments and signs the
/// 3-hop transcript header; holds no credential vault and runs no ZK prover).
pub struct TranscriptSigner {
    key: XmssKey,
    next_leaf: u32,
    rng: XofRng,
}

impl TranscriptSigner {
    pub fn new(seed: [u8; 32]) -> Self {
        Self {
            key: XmssKey::generate(&derive_seed(&seed, b"dsig-zkstripe/signer/xmss"), 0),
            next_leaf: 0,
            rng: XofRng::from_seed(derive_seed(&seed, b"dsig-zkstripe/signer/rng")),
        }
    }

    pub fn public_key(&self) -> XmssPublicKey {
        self.key.public_key()
    }

    pub fn rng(&mut self) -> &mut XofRng {
        &mut self.rng
    }

    /// Commit to a public segment with a fresh 32-byte salt.
    pub fn public_segment(&mut self, role: Role, bytes: Vec<u8>) -> Segment {
        let mut salt = [0u8; 32];
        self.rng.fill(&mut salt);
        Segment::Public { role, bytes, salt }
    }

    /// Commit to a private segment with a fresh 4-limb (`244`-bit) blinding salt and hiding
    /// width-16 `Poseidon2` commitment, returning both the public [`Segment::Private`] and its
    /// [`PrivateOpening`] for the receipt prover.
    pub fn private_segment(&mut self, role: Role, bytes: &[u8]) -> (Segment, PrivateOpening) {
        let salt: WordSalt = core::array::from_fn(|_| self.rng.fp());
        let commitment = segment_commit(bytes, &salt);
        (
            Segment::Private { role, len: bytes.len(), commitment },
            PrivateOpening { bytes: bytes.to_vec(), salt },
        )
    }

    /// Sign a 3-hop transcript header with the next unused XMSS leaf.
    pub fn sign_transcript(
        &mut self,
        call_id: &[u8; 16],
        pins: &[[u8; 32]; 3],
        policy_manifest: &[u8; 32],
        hops: &[HopTranscript; 3],
    ) -> Result<XmssSignature, SignerError> {
        if self.next_leaf as usize >= XMSS_LEAVES {
            return Err(SignerError::LeavesExhausted);
        }
        let msg = transcript_header_message(call_id, &self.key.public_key(), pins, policy_manifest, hops);
        let sig = self.key.sign(self.next_leaf, &msg);
        self.next_leaf += 1;
        Ok(sig)
    }

    /// Re-sign an existing receipt's transcript header with the next unused XMSS leaf.
    pub fn sign_receipt(&mut self, receipt: &mut Receipt) -> Result<(), SignerError> {
        if self.next_leaf as usize >= XMSS_LEAVES {
            return Err(SignerError::LeavesExhausted);
        }
        receipt.signature = self.key.sign(self.next_leaf, &receipt.header_message());
        self.next_leaf += 1;
        Ok(())
    }
}

/// Private bytes and 4-limb `Poseidon2` blinding salt opening one [`Segment::Private`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrivateOpening {
    pub bytes: Vec<u8>,
    pub salt: WordSalt,
}

/// Private openings matching the private segments of a 3-hop transcript:
/// Hop-1 bearer credential, Hop-1 redacted response spans in order, and Hop-3 bearer credential.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallTreeWitness {
    pub cred1: PrivateOpening,
    pub redacted: Vec<PrivateOpening>,
    pub cred3: PrivateOpening,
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
    SignerKey,
    BadSignature,
    /// A hop's segments do not have the shape the call tree requires.
    Shape { hop: u8, what: &'static str },
    /// Prover witness openings do not match the signed private segment commitments.
    WitnessMismatch { what: &'static str },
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
    /// Serialized byte lengths of `[hop1_json_proof, hop3_exfil_proof]` (Hop 2 has no ZK proof).
    pub proof_bytes: [usize; 2],
}

pub fn hex(bytes: &[u8]) -> Vec<u8> {
    const D: &[u8; 16] = b"0123456789abcdef";
    bytes.iter().flat_map(|b| [D[(b >> 4) as usize], D[(b & 15) as usize]]).collect()
}

/// The Fiat–Shamir transcript of the proof of hop `hop`.
pub fn proof_transcript(call_id: &[u8; 16], pk: &XmssPublicKey, hop: u8, root: &Digest) -> Transcript {
    let mut t = Transcript::new(b"dsig-zkstripe/v2");
    t.absorb(b"call-id", call_id);
    t.absorb(b"signer", &pk.to_bytes());
    t.absorb(b"hop", &[hop]);
    t.absorb_digest(b"root", root);
    t
}

/// The root a hop's proof is bound to (`request_root` for Hop 3 so the proof can precede sending).
pub fn statement_root(hops: &[HopTranscript; 3], hop: u8) -> Digest {
    if hop == HOP_ACTION { hops[2].request_root(hop) } else { hops[hop as usize].root(hop) }
}

/// A credential-bearing request: `public prefix | private credential | public suffix`, the prefix
/// ending in `Authorization: Bearer ` and the suffix starting a new header line.
fn credential_request(hop: &HopTranscript, h: u8) -> Result<(Vec<u8>, SecretSpec, Vec<u8>), ReceiptError> {
    let req: Vec<&Segment> = hop.by_role(Role::Request).collect();
    let shape = |what| ReceiptError::Shape { hop: h, what };
    let [Segment::Public { bytes: pre, .. }, Segment::Private { len, commitment, .. }, Segment::Public { bytes: suf, .. }] =
        req.as_slice()
    else {
        return Err(shape("request is not prefix | credential | suffix"));
    };
    if !pre.ends_with(AUTH_PREFIX) || !suf.starts_with(b"\r\n") || *len == 0 {
        return Err(shape("credential outside the Authorization header"));
    }
    Ok((pre.clone(), SecretSpec { len: *len, commitment: *commitment }, suf.clone()))
}

/// Everything public a receipt states, derived from its signed segments.
#[derive(Clone, Debug)]
pub struct Statement {
    /// Hop 1 response body as the stranger sees it.
    pub view: RedactedView,
    /// Redacted body spans with their byte offsets, lengths, and signed `Poseidon2` commitments.
    pub redacted: Vec<CommitSpan>,
    pub manifest_bytes: Vec<u8>,
    pub manifest: Cbor,
    /// Hop 3 request with the credential slot: the bytes the agent authored.
    pub template: Vec<u8>,
    /// Guarded secrets: Hop-1 credential, Hop-3 credential, and Hop-1 redacted spans (each with
    /// its signed `Poseidon2` commitment).
    pub secrets: Vec<SecretSpec>,
    pub action: PublicAction,
}

impl Statement {
    pub fn of(hops: &[HopTranscript; 3], call_id: &[u8; 16], delta: &DeltaRows) -> Result<Self, ReceiptError> {
        // Private spans occupy few wire bytes but expand in the redacted body and circuit.
        let mut remaining = MAX_RECEIPT_BYTES;
        for (h, hop) in hops.iter().enumerate() {
            for segment in &hop.segments {
                remaining = remaining.checked_sub(segment.len()).ok_or(ReceiptError::Shape {
                    hop: h as u8, what: "expanded transcript exceeds receipt limit",
                })?;
            }
        }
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
                Segment::Private { len, commitment, .. } => {
                    if *len == 0 {
                        return Err(ReceiptError::Shape { hop: HOP_JSON, what: "empty private span" });
                    }
                    let start = body.len();
                    body.extend(core::iter::repeat_n(None, *len));
                    redacted.push(CommitSpan { start, len: *len, commitment: *commitment });
                }
            }
        }
        let view = RedactedView { bytes: body };
        // Hop 2: 100%-public; the body is the canonical dCBOR manifest.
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
        let mut secrets = Vec::with_capacity(2 + redacted.len());
        secrets.push(cred1);
        secrets.push(cred3);
        for sp in &redacted {
            secrets.push(SecretSpec { len: sp.len, commitment: sp.commitment });
        }
        Ok(Self { view, redacted, manifest_bytes, manifest, template, secrets, action })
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

/// Prepared circuit runs and parsed action before generating HVZK proofs (or before sending Hop 3).
pub struct PreparedCallTree {
    pub json_run: JsonRun,
    pub exfil_run: ExfilRun,
    pub action: PublicAction,
}

/// Validate the statement, openings, Hop-1 JSON run, Hop-2 deterministic policy automaton, Hop-3
/// no-exfiltration run, and Datalog authorization program.
pub fn prepare_calltree(
    desc: &CallTreeDescriptors,
    pins: &TrustedPins,
    call_id: &[u8; 16],
    hops: &[HopTranscript; 3],
    witness: &CallTreeWitness,
) -> Result<PreparedCallTree, ReceiptError> {
    let delta = DeltaRows::of(&desc.json);
    let st = Statement::of(hops, call_id, &delta)?;
    if witness.redacted.len() != st.redacted.len() {
        return Err(ReceiptError::WitnessMismatch { what: "redacted span count" });
    }
    let check_opening = |spec: SecretSpec, op: &PrivateOpening, what: &'static str| -> Result<(), ReceiptError> {
        if op.bytes.len() != spec.len || segment_commit(&op.bytes, &op.salt) != spec.commitment {
            return Err(ReceiptError::WitnessMismatch { what });
        }
        Ok(())
    };
    check_opening(st.secrets[0], &witness.cred1, "hop1 credential")?;
    check_opening(st.secrets[1], &witness.cred3, "hop3 credential")?;
    for (sp, op) in st.redacted.iter().zip(&witness.redacted) {
        check_opening(SecretSpec { len: sp.len, commitment: sp.commitment }, op, "hop1 redacted span")?;
    }

    // Reconstruct the full Hop-1 body from public bytes + private openings.
    let mut full_body = Vec::with_capacity(st.view.len());
    let mut red_iter = witness.redacted.iter();
    for seg in hops[0].by_role(Role::Body) {
        match seg {
            Segment::Public { bytes, .. } => full_body.extend_from_slice(bytes),
            Segment::Private { .. } => full_body.extend_from_slice(&red_iter.next().expect("checked len").bytes),
        }
    }
    let spans: Vec<core::ops::Range<usize>> = st.redacted.iter().map(|s| s.start..s.start + s.len).collect();
    let red_salts: Vec<WordSalt> = witness.redacted.iter().map(|o| o.salt).collect();
    let json_run = JsonRun::honest(&delta, &full_body, &spans, &red_salts).map_err(ReceiptError::Hop1)?;
    let fields = json::top_level_fields(&delta, &st.view).map_err(ReceiptError::Hop1)?;

    // Hop 2: deterministic canonical dCBOR + digest pin + Lean policy automaton.
    if policy::manifest_digest(&st.manifest_bytes) != pins.policy_manifest {
        return Err(ReceiptError::PolicyDigest);
    }
    PolicyRun::honest(&desc.policy, policy::linearize(&st.manifest)).map_err(ReceiptError::Hop2)?;
    let manifest = policy::read_manifest(&st.manifest).map_err(ReceiptError::Hop2)?;

    // Hop 3: no-exfiltration run bound to all guarded secrets (cred1, cred3, redacted spans).
    let mut secret_slices: Vec<&[u8]> = Vec::with_capacity(2 + witness.redacted.len());
    let mut secret_salts: Vec<WordSalt> = Vec::with_capacity(2 + witness.redacted.len());
    secret_slices.push(&witness.cred1.bytes);
    secret_salts.push(witness.cred1.salt);
    secret_slices.push(&witness.cred3.bytes);
    secret_salts.push(witness.cred3.salt);
    for op in &witness.redacted {
        secret_slices.push(&op.bytes);
        secret_salts.push(op.salt);
    }
    let exfil_run = ExfilRun::honest(&st.template, &secret_slices, &secret_salts).map_err(ReceiptError::Hop3)?;
    authorize(&fields, &manifest, &st.action, call_id, true)?;
    Ok(PreparedCallTree { json_run, exfil_run, action: st.action })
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

/// Hop-3 proof for a (possibly forged) run.
pub fn prove_exfil(desc: &PiopDescriptor, run: &ExfilRun, t: &mut Transcript, rng: &mut XofRng) -> Result<Vec<u8>, ReceiptError> {
    let w = run.witness(desc).map_err(ReceiptError::Hop3)?;
    Ok(prove(&w, t, rng))
}

/// Build the 2-proof call-tree [`Receipt`] (`[json_proof, exfil_proof]`; zero Hop-2 ZK proof)
/// from a signed 3-hop transcript and its [`CallTreeWitness`].
#[allow(clippy::too_many_arguments)]
pub fn prove_calltree_receipt(
    desc: &CallTreeDescriptors,
    pins: &TrustedPins,
    call_id: [u8; 16],
    signer_pk: XmssPublicKey,
    hops: [HopTranscript; 3],
    signature: XmssSignature,
    witness: &CallTreeWitness,
    rng: &mut XofRng,
) -> Result<(Receipt, PublicAction), ReceiptError> {
    let prepared = prepare_calltree(desc, pins, &call_id, &hops, witness)?;
    let mut t_json = proof_transcript(&call_id, &signer_pk, HOP_JSON, &statement_root(&hops, HOP_JSON));
    let mut t_exfil = proof_transcript(&call_id, &signer_pk, HOP_ACTION, &statement_root(&hops, HOP_ACTION));
    let proofs = [
        prove_json(&desc.json, &prepared.json_run, &mut t_json, rng)?,
        prove_exfil(&desc.exfil, &prepared.exfil_run, &mut t_exfil, rng)?,
    ];
    let receipt = Receipt {
        call_id,
        signer_pk,
        pins: [pins.json, pins.policy, pins.exfil],
        policy_manifest: pins.policy_manifest,
        hops,
        proofs,
        signature,
    };
    Ok((receipt, prepared.action))
}

fn check_proof(public: &PublicInputs, bytes: &[u8], mut t: Transcript, hop: u8) -> Result<(), ReceiptError> {
    let err = |err| ReceiptError::Proof { hop, err };
    let proof = ZkPiopProof::from_bytes(bytes).map_err(err)?;
    // The descriptors declare no Keccak calls; an obligation here would be undischarged.
    verify_zk_closed(public, &proof, &mut t).map_err(err)
}

/// The stranger's verifier. Takes the trusted pins, the transcript signer's public key, and the
/// expected action from the caller; reads nothing it trusts from the receipt.
pub fn verify_zkstripe_calltree_receipt(
    trusted_pins: &TrustedPins,
    signer_pk: &XmssPublicKey,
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
    if r.signer_pk != *signer_pk {
        return Err(ReceiptError::SignerKey);
    }
    if r.policy_manifest != trusted_pins.policy_manifest {
        return Err(ReceiptError::PolicyDigest);
    }
    if !xmss::verify(signer_pk, &r.header_message(), &r.signature) {
        return Err(ReceiptError::BadSignature);
    }
    verify_statement(&desc, trusted_pins, &r, public_action)
}

/// Every check after the XMSS transcript signature:
/// 1. Hop 1 HVZK proof bound in-circuit to every signed redacted span's `WordCommitment` + replay.
/// 2. Hop 2 deterministic canonical dCBOR + digest pin + Lean `zkPolicyAut` (`PolicyRun::honest`) + `read_manifest`.
/// 3. Hop 3 HVZK proof bound in-circuit to every signed credential & redacted span's `WordCommitment`.
/// 4. Action match + Datalog authorization program.
pub fn verify_statement(
    desc: &CallTreeDescriptors,
    trusted_pins: &TrustedPins,
    r: &Receipt,
    public_action: &PublicAction,
) -> Result<VerifiedCallTree, ReceiptError> {
    let delta = DeltaRows::of(&desc.json);
    let st = Statement::of(&r.hops, &r.call_id, &delta)?;
    let t = |hop| proof_transcript(&r.call_id, &r.signer_pk, hop, &statement_root(&r.hops, hop));
    // Hop 1: HVZK proof bound in-circuit to signed redacted commitments, then deterministic replay.
    let pi = st.view.public_inputs(&desc.json, &st.redacted).map_err(ReceiptError::Hop1)?;
    check_proof(&pi, &r.proofs[0], t(HOP_JSON), HOP_JSON)?;
    let fields = json::top_level_fields(&delta, &st.view).map_err(ReceiptError::Hop1)?;
    // Hop 2: 100%-public policy manifest verified deterministically (zero ZK proof bytes).
    if policy::manifest_digest(&st.manifest_bytes) != trusted_pins.policy_manifest {
        return Err(ReceiptError::PolicyDigest);
    }
    PolicyRun::honest(&desc.policy, policy::linearize(&st.manifest)).map_err(ReceiptError::Hop2)?;
    let manifest = policy::read_manifest(&st.manifest).map_err(ReceiptError::Hop2)?;
    // Hop 3: HVZK no-exfiltration proof bound in-circuit to all signed secret commitments.
    let pi = exfil::public_inputs(&desc.exfil, &st.template, &st.secrets).map_err(ReceiptError::Hop3)?;
    check_proof(&pi, &r.proofs[1], t(HOP_ACTION), HOP_ACTION)?;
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
        guarded_bytes: st.secrets.iter().map(|s| s.len).sum(),
        proof_bytes: [r.proofs[0].len(), r.proofs[1].len()],
    })
}

impl core::fmt::Display for ReceiptError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "call-tree receipt refused: {self:?}")
    }
}

impl std::error::Error for ReceiptError {}
