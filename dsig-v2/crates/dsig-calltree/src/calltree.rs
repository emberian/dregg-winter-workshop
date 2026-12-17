//! The three-hop call tree: transcript signing, receipt proving, and stranger verification.
//!
//! **Separation of roles.**
//! * [`TranscriptSigner`] is the XMSS signing authority over 3-hop transcripts: it commits to
//!   public segments with 32-byte salts and private segments (credentials and redacted JSON spans)
//!   with hiding `TurboSHAKE256` [`crate::commit::WordCommitment`]s, and signs the transcript
//!   header (`call_id`, `signer_pk`, `pins`, `policy_manifest`, and the three hop Merkle roots).
//!   It never needs to run a ZK prover, and the signature does not cover the proof.
//! * [`prepare_calltree`] is the pre-send gate: from the signed Hop-1 and Hop-2 transcripts and a
//!   requested [`ActionKind`] it checks Hop 2 deterministically, computes the outbound request
//!   with [`crate::synth::synthesize`] and evaluates the Datalog authorization program. The
//!   request to send is its output; no request bytes are an input.
//! * [`prove_calltree_receipt`] is the receipt prover: given a signed transcript and its
//!   [`CallTreeWitness`] openings, it requires the signed Hop-3 request to be the synthesized one
//!   and emits one HVZK proof, Hop 1 (`calltree_json`), proving in-circuit that the committed
//!   redacted bytes hash to the exact signed `WordCommitment`s.
//! * [`verify_calltree_receipt`] is the stranger's verifier: it checks the XMSS header
//!   signature, verifies the Hop-1 proof against the signed commitments and its Fiat–Shamir
//!   transcript, checks Hop 2 deterministically via canonical dCBOR + digest + `zkPolicyAut`,
//!   recomputes the Hop-3 request and compares it byte for byte with the signed one, and
//!   evaluates the Datalog authorization program.

use dsig_agg::xmss::{self, XMSS_LEAVES, XmssKey, XmssPublicKey, XmssSignature};
use dsig_field::Transcript;
use dsig_field::keccak::turboshake256;
use dsig_field::rng::XofRng;
use dsig_field::dcbor::Cbor;
use dsig_piop::{PiopDescriptor, PublicInputs, ZkPiopProof, ZkVerifyError, prove_zk, verify_zk_closed};

use crate::CALLTREE_DOMAIN;
use crate::commit::{CommitSpan, WordSalt, segment_commit};
use crate::datalog::{Facts, Value, authorization_program, missing_premises};
use crate::descriptors::{CallTreeDescriptors, TrustedPins};
use crate::json::{self, DeltaRows, FieldValue, Hop1Error, JsonRun, RedactedView};
use crate::policy::{self, ActionKind, Hop2Error, Manifest, PolicyRun};
use crate::receipt::{
    CREDENTIAL_SLOT, HopTranscript, MAX_RECEIPT_BYTES, Receipt, Role, Segment, transcript_header_message,
};
use crate::synth::{self, Declassified, Outbound, SynthError};

pub const HOP_JSON: u8 = 0;
pub const HOP_POLICY: u8 = 1;
pub const HOP_ACTION: u8 = 2;
pub(crate) const AUTH_PREFIX: &[u8] = b"Authorization: Bearer ";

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
    turboshake256(&input, CALLTREE_DOMAIN, &mut out);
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
            key: XmssKey::generate(&derive_seed(&seed, b"dsig-calltree/signer/xmss"), 0),
            next_leaf: 0,
            rng: XofRng::from_seed(derive_seed(&seed, b"dsig-calltree/signer/rng")),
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

    /// Commit to a private segment with a fresh 32-byte (`256`-bit) blinding salt and hiding
    /// `TurboSHAKE256` commitment, returning both the public [`Segment::Private`] and its
    /// [`PrivateOpening`] for the receipt prover.
    pub fn private_segment(&mut self, role: Role, bytes: &[u8]) -> (Segment, PrivateOpening) {
        let mut salt: WordSalt = [0u8; 32];
        self.rng.fill(&mut salt);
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
        pins: &[[u8; 32]; 2],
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

/// Private bytes and 32-byte `TurboSHAKE256` blinding salt opening one [`Segment::Private`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrivateOpening {
    pub bytes: Vec<u8>,
    pub salt: WordSalt,
}

/// The private openings the receipt prover needs: the Hop-1 redacted response spans, in order.
/// The credential segments are never opened; no proof is about them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallTreeWitness {
    pub redacted: Vec<PrivateOpening>,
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
    /// The Hop-1 record has no canonical outbound request.
    Hop3(SynthError),
    Proof { hop: u8, err: ZkVerifyError },
    /// The request synthesized from the receipt does not perform the caller's action.
    ActionMismatch,
    /// `authorized` is not derived; the premises that failed.
    NotAuthorized(Vec<&'static str>),
}

/// What [`verify_calltree_receipt`] establishes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedCallTree {
    /// Exact public bytes signed under the second hop, for application context binding.
    pub policy_request: Vec<u8>,
    pub call_id: [u8; 16],
    pub action: PublicAction,
    pub charge_amount: u64,
    pub manifest: Manifest,
    /// Number of redacted response spans.
    pub redacted_spans: usize,
    /// Serialized byte length of the Hop-1 proof, the only proof in the receipt.
    pub proof_bytes: usize,
}

pub fn hex(bytes: &[u8]) -> Vec<u8> {
    const D: &[u8; 16] = b"0123456789abcdef";
    bytes.iter().flat_map(|b| [D[(b >> 4) as usize], D[(b & 15) as usize]]).collect()
}

/// The Fiat–Shamir transcript of the Hop-1 proof, bound to the call, the signer and the signed
/// Hop-1 root.
pub fn hop1_transcript(call_id: &[u8; 16], pk: &XmssPublicKey, hop1: &HopTranscript) -> Transcript {
    let mut t = Transcript::new(b"dsig-calltree/v2");
    t.absorb(b"call-id", call_id);
    t.absorb(b"signer", &pk.to_bytes());
    t.absorb(b"hop", &[HOP_JSON]);
    t.absorb_digest(b"root", &hop1.root(HOP_JSON));
    t
}

/// A credential-bearing request: `public prefix | private credential | public suffix`, the prefix
/// ending in `Authorization: Bearer ` and the suffix starting a new header line. Returns the
/// prefix and the suffix.
fn credential_request(hop: &HopTranscript, h: u8) -> Result<(Vec<u8>, Vec<u8>), ReceiptError> {
    let req: Vec<&Segment> = hop.by_role(Role::Request).collect();
    let shape = |what| ReceiptError::Shape { hop: h, what };
    let [Segment::Public { bytes: pre, .. }, Segment::Private { len, .. }, Segment::Public { bytes: suf, .. }] =
        req.as_slice()
    else {
        return Err(shape("request is not prefix | credential | suffix"));
    };
    if !pre.ends_with(AUTH_PREFIX) || !suf.starts_with(b"\r\n") || *len == 0 {
        return Err(shape("credential outside the Authorization header"));
    }
    Ok((pre.clone(), suf.clone()))
}

/// Everything public Hops 1 and 2 of a receipt state, derived from their signed segments.
#[derive(Clone, Debug)]
pub struct Statement {
    /// Hop 1 response body as the stranger sees it.
    pub view: RedactedView,
    /// Redacted body spans with their byte offsets, lengths, and signed `TurboSHAKE256` commitments.
    pub redacted: Vec<CommitSpan>,
    pub manifest_bytes: Vec<u8>,
    pub manifest: Cbor,
}

impl Statement {
    pub fn of(hop1: &HopTranscript, hop2: &HopTranscript, call_id: &[u8; 16]) -> Result<Self, ReceiptError> {
        // Private spans occupy few wire bytes but expand in the redacted body and circuit.
        let mut remaining = MAX_RECEIPT_BYTES;
        for (h, hop) in [hop1, hop2].into_iter().enumerate() {
            for segment in &hop.segments {
                remaining = remaining.checked_sub(segment.len()).ok_or(ReceiptError::Shape {
                    hop: h as u8, what: "expanded transcript exceeds receipt limit",
                })?;
            }
        }
        // Both fetches name this call.
        let call_header = [b"\r\nX-Call-Id: ".as_slice(), &hex(call_id), b"\r\n"].concat();
        for (h, hop) in [hop1, hop2].into_iter().enumerate() {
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
        credential_request(hop1, HOP_JSON)?;
        let head1 = hop1.public_bytes(Role::Head).ok_or(ReceiptError::Shape { hop: HOP_JSON, what: "private head" })?;
        if !head1.starts_with(b"HTTP/1.1 200 ") {
            return Err(ReceiptError::Shape { hop: HOP_JSON, what: "status" });
        }
        let mut body = Vec::new();
        let mut redacted = Vec::new();
        for s in hop1.by_role(Role::Body) {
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
        if hop2.segments.iter().any(|s| matches!(s, Segment::Private { .. })) {
            return Err(ReceiptError::Shape { hop: HOP_POLICY, what: "private segment" });
        }
        let manifest_bytes = hop2.public_bytes(Role::Body).unwrap_or_default();
        let manifest = policy::decode_manifest(&manifest_bytes).map_err(ReceiptError::Hop2)?;
        Ok(Self { view, redacted, manifest_bytes, manifest })
    }
}

/// The signed Hop-3 request with [`CREDENTIAL_SLOT`] standing in for its private credential
/// segment: `prefix ‖ {{cap}} ‖ suffix`.
pub fn outbound_template(hop3: &HopTranscript) -> Result<Vec<u8>, ReceiptError> {
    let (pre, suf) = credential_request(hop3, HOP_ACTION)?;
    Ok([pre.as_slice(), CREDENTIAL_SLOT, suf.as_slice()].concat())
}

/// Hop 2, deterministically: the digest pin, the Lean policy automaton, and the manifest values.
fn checked_manifest(desc: &CallTreeDescriptors, pins: &TrustedPins, st: &Statement) -> Result<Manifest, ReceiptError> {
    if policy::manifest_digest(&st.manifest_bytes) != pins.policy_manifest {
        return Err(ReceiptError::PolicyDigest);
    }
    PolicyRun::honest(&desc.policy, policy::linearize(&st.manifest)).map_err(ReceiptError::Hop2)?;
    policy::read_manifest(&st.manifest).map_err(ReceiptError::Hop2)
}

/// The one outbound request of `kind` this record, manifest and call have.
fn canonical_outbound(
    kind: ActionKind,
    fields: &[json::Field],
    manifest: &Manifest,
    call_id: &[u8; 16],
) -> Result<Outbound, ReceiptError> {
    let declassified = Declassified::of(fields).map_err(ReceiptError::Hop3)?;
    synth::synthesize(kind, &declassified, manifest, call_id).map_err(ReceiptError::Hop3)
}

/// The EDB of the authorization program and its evaluation; `Ok` iff `authorized` holds for
/// the action. `synthesized` is whether the Hop-3 request is byte-for-byte the canonical one.
pub fn authorize(
    fields: &[json::Field],
    manifest: &Manifest,
    action: &PublicAction,
    call_id: &[u8; 16],
    synthesized: bool,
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
    if synthesized {
        add("synthesized", vec![Value::Text(hex(call_id))]);
    }
    let model = authorization_program().evaluate(edb);
    if model.get("authorized").is_some_and(|s| s.contains(&a)) {
        Ok(())
    } else {
        let mut missing = missing_premises(&model);
        if missing.is_empty() {
            missing.push("action kind is allowed; recipient and charge match the record");
        }
        Err(ReceiptError::NotAuthorized(missing))
    }
}

/// The Hop-1 circuit run and the request to send as Hop 3.
pub struct PreparedCallTree {
    pub json_run: JsonRun,
    pub outbound: Outbound,
}

/// The pre-send gate. Validates the Hop-1 and Hop-2 statement, the openings, the Hop-1 JSON run
/// and the Hop-2 policy automaton, synthesizes the outbound request of `kind`, and evaluates the
/// Datalog authorization program for it.
pub fn prepare_calltree(
    desc: &CallTreeDescriptors,
    pins: &TrustedPins,
    call_id: &[u8; 16],
    hop1: &HopTranscript,
    hop2: &HopTranscript,
    witness: &CallTreeWitness,
    kind: ActionKind,
) -> Result<PreparedCallTree, ReceiptError> {
    let delta = DeltaRows::of(&desc.json);
    let st = Statement::of(hop1, hop2, call_id)?;
    if witness.redacted.len() != st.redacted.len() {
        return Err(ReceiptError::WitnessMismatch { what: "redacted span count" });
    }
    for (sp, op) in st.redacted.iter().zip(&witness.redacted) {
        if op.bytes.len() != sp.len || segment_commit(&op.bytes, &op.salt) != sp.commitment {
            return Err(ReceiptError::WitnessMismatch { what: "hop1 redacted span" });
        }
    }

    // Reconstruct the full Hop-1 body from public bytes + private openings.
    let mut full_body = Vec::with_capacity(st.view.len());
    let mut red_iter = witness.redacted.iter();
    for seg in hop1.by_role(Role::Body) {
        match seg {
            Segment::Public { bytes, .. } => full_body.extend_from_slice(bytes),
            Segment::Private { .. } => full_body.extend_from_slice(&red_iter.next().expect("checked len").bytes),
        }
    }
    let spans: Vec<core::ops::Range<usize>> = st.redacted.iter().map(|s| s.start..s.start + s.len).collect();
    let red_salts: Vec<WordSalt> = witness.redacted.iter().map(|o| o.salt).collect();
    let json_run = JsonRun::honest(&delta, &full_body, &spans, &red_salts).map_err(ReceiptError::Hop1)?;
    let fields = json::top_level_fields(&delta, &st.view).map_err(ReceiptError::Hop1)?;

    let manifest = checked_manifest(desc, pins, &st)?;

    // Hop 3 is the synthesis itself, so `synthesized` holds by construction.
    let outbound = canonical_outbound(kind, &fields, &manifest, call_id)?;
    authorize(&fields, &manifest, &outbound.action, call_id, true)?;
    Ok(PreparedCallTree { json_run, outbound })
}

/// Hop-1 proof for a (possibly forged) run.
pub fn prove_json(desc: &PiopDescriptor, run: &JsonRun, t: &mut Transcript, rng: &mut XofRng) -> Result<Vec<u8>, ReceiptError> {
    let w = run.witness(desc).map_err(|e| ReceiptError::Hop1(Hop1Error::Witness(e)))?;
    let (proof, keccak) = prove_zk(&w, rng, t).expect("complete witness");
    debug_assert!(keccak.is_empty());
    Ok(proof.to_bytes())
}

/// Build the call-tree [`Receipt`] (one Hop-1 proof; Hops 2 and 3 carry no proof) from a signed
/// 3-hop transcript and its [`CallTreeWitness`]. Refuses a transcript whose Hop-3 request is not
/// the synthesized request of `kind`.
#[allow(clippy::too_many_arguments)]
pub fn prove_calltree_receipt(
    desc: &CallTreeDescriptors,
    pins: &TrustedPins,
    call_id: [u8; 16],
    signer_pk: XmssPublicKey,
    hops: [HopTranscript; 3],
    signature: XmssSignature,
    witness: &CallTreeWitness,
    kind: ActionKind,
    rng: &mut XofRng,
) -> Result<(Receipt, PublicAction), ReceiptError> {
    let prepared = prepare_calltree(desc, pins, &call_id, &hops[0], &hops[1], witness, kind)?;
    if outbound_template(&hops[2])? != prepared.outbound.template() {
        return Err(ReceiptError::NotAuthorized(vec!["synthesized"]));
    }
    let mut t = hop1_transcript(&call_id, &signer_pk, &hops[0]);
    let proof = prove_json(&desc.json, &prepared.json_run, &mut t, rng)?;
    let receipt = Receipt {
        call_id,
        signer_pk,
        pins: [pins.json, pins.policy],
        policy_manifest: pins.policy_manifest,
        hops,
        proof,
        signature,
    };
    Ok((receipt, prepared.outbound.action))
}

fn check_proof(public: &PublicInputs, bytes: &[u8], mut t: Transcript) -> Result<(), ReceiptError> {
    let err = |err| ReceiptError::Proof { hop: HOP_JSON, err };
    let proof = ZkPiopProof::from_bytes(bytes).map_err(err)?;
    // The descriptor declares no Keccak calls; an obligation here would be undischarged.
    verify_zk_closed(public, &proof, &mut t).map_err(err)
}

/// The stranger's verifier. Takes the trusted pins, the transcript signer's public key, and the
/// expected action from the caller; reads nothing it trusts from the receipt.
pub fn verify_calltree_receipt(
    trusted_pins: &TrustedPins,
    signer_pk: &XmssPublicKey,
    public_action: &PublicAction,
    receipt: &[u8],
) -> Result<VerifiedCallTree, ReceiptError> {
    if receipt.len() > MAX_RECEIPT_BYTES {
        return Err(ReceiptError::TooLarge { bytes: receipt.len() });
    }
    let r = Receipt::from_bytes(receipt).ok_or(ReceiptError::Malformed)?;
    verify_decoded(trusted_pins, signer_pk, public_action, &r)
}

/// Shared verification after the caller has bounded and canonically decoded one receipt.
pub(crate) fn verify_decoded(
    trusted_pins: &TrustedPins,
    signer_pk: &XmssPublicKey,
    public_action: &PublicAction,
    r: &Receipt,
) -> Result<VerifiedCallTree, ReceiptError> {
    let trusted = [trusted_pins.json, trusted_pins.policy];
    for h in 0..2 {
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
    verify_statement(&desc, trusted_pins, r, public_action)
}

/// Every check after the XMSS transcript signature:
/// 1. Hop 1 HVZK proof bound in-circuit to every signed redacted span's `WordCommitment` + replay.
/// 2. Hop 2 deterministic canonical dCBOR + digest pin + Lean `zkPolicyAut` (`PolicyRun::honest`) + `read_manifest`.
/// 3. Hop 3 recomputed by [`crate::synth::synthesize`] from the Hop-1 fields, the Hop-2 manifest,
///    the call id and the caller's action kind, and compared byte for byte with the signed request.
/// 4. Action match + Datalog authorization program, whose `synthesized` premise is that comparison.
pub fn verify_statement(
    desc: &CallTreeDescriptors,
    trusted_pins: &TrustedPins,
    r: &Receipt,
    public_action: &PublicAction,
) -> Result<VerifiedCallTree, ReceiptError> {
    let delta = DeltaRows::of(&desc.json);
    let st = Statement::of(&r.hops[0], &r.hops[1], &r.call_id)?;
    let template = outbound_template(&r.hops[2])?;
    // Hop 1: HVZK proof bound in-circuit to signed redacted commitments, then deterministic replay.
    let pi = st.view.public_inputs(&desc.json, &st.redacted).map_err(ReceiptError::Hop1)?;
    check_proof(&pi, &r.proof, hop1_transcript(&r.call_id, &r.signer_pk, &r.hops[0]))?;
    let fields = json::top_level_fields(&delta, &st.view).map_err(ReceiptError::Hop1)?;
    // Hop 2: 100%-public policy manifest verified deterministically (zero ZK proof bytes).
    let manifest = checked_manifest(desc, trusted_pins, &st)?;
    // Hop 3: compared with the canonical request, not parsed.
    let outbound = canonical_outbound(public_action.kind, &fields, &manifest, &r.call_id)?;
    if outbound.action != *public_action {
        return Err(ReceiptError::ActionMismatch);
    }
    authorize(&fields, &manifest, &outbound.action, &r.call_id, template == outbound.template())?;
    let charge_amount = fields
        .iter()
        .find_map(|f| match (&f.key[..], &f.value) {
            (b"amount", FieldValue::Uint(n)) => Some(*n),
            _ => None,
        })
        .ok_or(ReceiptError::NotAuthorized(vec!["charge_amount"]))?;
    Ok(VerifiedCallTree {
        policy_request: r.hops[1].public_bytes(Role::Request)
            .ok_or(ReceiptError::Shape { hop: HOP_POLICY, what: "private policy request" })?,
        call_id: r.call_id,
        action: outbound.action,
        charge_amount,
        manifest,
        redacted_spans: st.redacted.len(),
        proof_bytes: r.proof.len(),
    })
}

impl core::fmt::Display for ReceiptError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "call-tree receipt refused: {self:?}")
    }
}

impl std::error::Error for ReceiptError {}
