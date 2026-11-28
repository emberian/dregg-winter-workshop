//! `KeygateNotary`: the credential broker and transcript notary of the call tree.
//!
//! The agent holds attenuated [`CapToken`]s and request templates; the notary holds the
//! credentials (vault), checks each token's MAC chain and caveats, injects the credential into
//! the `Authorization` header of the outbound bytes, relays the exchange over record-framed
//! loopback TCP, and commits to the transcript in salted segments (the credential and the
//! redacted response spans as private segments). Before the Hop-3 request leaves, the notary
//! proves all three hops and evaluates the authorization program; a request that would leak a
//! guarded chunk, exceed the policy, or address another customer is never sent. Each receipt
//! takes the next leaf of the notary's stateful XMSS key; a key never signs two headers with one
//! leaf.

use std::net::SocketAddr;

use dsig_agg::sphincs::{N, V};
use dsig_agg::xmss::{XMSS_HEIGHT, XMSS_LEAVES, XmssKey, XmssPublicKey, XmssSignature};
use dsig_field::keccak::turboshake256;
use dsig_field::rng::XofRng;

use crate::ZKSTRIPE_DOMAIN;
use crate::calltree::{
    HOP_ACTION, HOP_JSON, HOP_POLICY, PublicAction, ReceiptError, Statement, authorize, hex, proof_transcript, prove_exfil,
    prove_json, prove_policy, statement_root,
};
use crate::capability::CapToken;
use crate::descriptors::{CallTreeDescriptors, TrustedPins};
use crate::exfil::ExfilRun;
use crate::json::{self, DeltaRows, Hop1Error};
use crate::net::{self, HttpError, HttpMessage};
use crate::policy::{self, Hop2Error, PolicyRun};
use crate::receipt::{CREDENTIAL_SLOT, HopTranscript, Receipt, Role, Segment, leaf_digest};

#[derive(Debug)]
pub enum NotaryError {
    /// The token's MAC chain fails or a caveat refuses the request.
    Capability,
    UnknownCapability,
    Transport(std::io::Error),
    Http(HttpError),
    Status(Vec<u8>),
    /// The outbound template is not a single-slot request.
    Template(&'static str),
    PolicyDigest,
    /// Calls out of order (fetch the record and the policy before executing).
    Sequence,
    LeavesExhausted,
    Hop1(Hop1Error),
    Hop2(Hop2Error),
    /// Refused before sending: the statement, the exfiltration check or the authorization program.
    Refused(ReceiptError),
}

struct VaultEntry {
    cap_id: Vec<u8>,
    secret: Vec<u8>,
}

/// The notarized Hop-1 exchange: transcript, clear body, redaction mask, injected credential.
#[derive(Clone)]
struct Hop1Record {
    transcript: HopTranscript,
    body: Vec<u8>,
    red: Vec<bool>,
    credential: Vec<u8>,
}

/// One workflow in progress.
pub struct Session {
    pub call_id: [u8; 16],
    hop1: Option<Hop1Record>,
    hop2: Option<HopTranscript>,
}

pub struct KeygateNotary {
    root_key: [u8; 32],
    vault: Vec<VaultEntry>,
    key: XmssKey,
    next_leaf: u32,
    pins: TrustedPins,
    desc: CallTreeDescriptors,
    delta: DeltaRows,
    rng: XofRng,
    redact_keys: Vec<Vec<u8>>,
}

fn derive(seed: &[u8; 32], label: &[u8]) -> [u8; 32] {
    let mut input = label.to_vec();
    input.extend_from_slice(seed);
    let mut out = [0u8; 32];
    turboshake256(&input, ZKSTRIPE_DOMAIN, &mut out);
    out
}

impl KeygateNotary {
    /// A notary whose keys and salts derive from `seed`, accepting the policy manifest `pins`
    /// names, redacting the string values of `redact_keys` in Hop-1 responses.
    pub fn new(seed: [u8; 32], pins: TrustedPins, redact_keys: &[&[u8]]) -> Result<Self, dsig_piop::DescriptorError> {
        let desc = CallTreeDescriptors::load(&pins)?;
        let delta = DeltaRows::of(&desc.json);
        Ok(Self {
            root_key: derive(&seed, b"dsig-zkstripe/notary/macaroon-root"),
            vault: Vec::new(),
            key: XmssKey::generate(&derive(&seed, b"dsig-zkstripe/notary/xmss"), 0),
            next_leaf: 0,
            pins,
            desc,
            delta,
            rng: XofRng::from_seed(derive(&seed, b"dsig-zkstripe/notary/rng")),
            redact_keys: redact_keys.iter().map(|k| k.to_vec()).collect(),
        })
    }

    pub fn public_key(&self) -> XmssPublicKey {
        self.key.public_key()
    }

    /// Operator: store a credential and mint the root capability for it.
    pub fn register(&mut self, cap_id: &[u8], secret: &[u8]) -> CapToken {
        self.vault.retain(|e| e.cap_id != cap_id);
        self.vault.push(VaultEntry { cap_id: cap_id.to_vec(), secret: secret.to_vec() });
        CapToken::mint(&self.root_key, cap_id)
    }

    pub fn open(&mut self, call_id: [u8; 16]) -> Session {
        Session { call_id, hop1: None, hop2: None }
    }

    fn salt(&mut self) -> [u8; 32] {
        let mut s = [0u8; 32];
        self.rng.fill(&mut s);
        s
    }

    fn public(&mut self, role: Role, bytes: &[u8]) -> Segment {
        Segment::Public { role, bytes: bytes.to_vec(), salt: self.salt() }
    }

    fn private(&mut self, hop: u8, index: usize, role: Role, bytes: &[u8]) -> Segment {
        let salt = self.salt();
        Segment::Private { role, len: bytes.len(), leaf: leaf_digest(hop, role, index, bytes, &salt) }
    }

    fn credential(&self, cap: &CapToken, host: &[u8], method: &[u8], path: &[u8]) -> Result<Vec<u8>, NotaryError> {
        if !cap.admits(&self.root_key, host, method, path) {
            return Err(NotaryError::Capability);
        }
        self.vault.iter().find(|e| e.cap_id == cap.cap_id).map(|e| e.secret.clone()).ok_or(NotaryError::UnknownCapability)
    }

    /// Segments of `pre | credential | suf` followed by the response head and body; the body is
    /// split at `redact` into public and private pieces.
    fn transcript(
        &mut self,
        hop: u8,
        request: (&[u8], Option<&[u8]>, &[u8]),
        response: &HttpMessage,
        raw: &[u8],
        redact: &[core::ops::Range<usize>],
    ) -> HopTranscript {
        let mut segs = Vec::new();
        let (pre, cred, suf) = request;
        match cred {
            Some(c) => {
                segs.push(self.public(Role::Request, pre));
                let s = self.private(hop, 1, Role::Request, c);
                segs.push(s);
                segs.push(self.public(Role::Request, suf));
            }
            None => segs.push(self.public(Role::Request, &[pre, suf].concat())),
        }
        segs.push(self.public(Role::Head, &raw[..response.body_at]));
        let body = &response.body;
        let mut at = 0;
        for r in redact {
            if at < r.start {
                segs.push(self.public(Role::Body, &body[at..r.start]));
            }
            let index = segs.len();
            let s = self.private(hop, index, Role::Body, &body[r.clone()]);
            segs.push(s);
            at = r.end;
        }
        if at < body.len() {
            segs.push(self.public(Role::Body, &body[at..]));
        }
        HopTranscript { segments: segs }
    }

    fn get(addr: SocketAddr, request: &[u8]) -> Result<(HttpMessage, Vec<u8>), NotaryError> {
        let raw = net::exchange(addr, request).map_err(NotaryError::Transport)?;
        let msg = HttpMessage::parse(&raw).map_err(NotaryError::Http)?;
        if !msg.start.starts_with(b"HTTP/1.1 200 ") {
            return Err(NotaryError::Status(msg.start));
        }
        Ok((msg, raw))
    }

    /// Hop 1: `GET path` on `host` with the credential `cap` grants. Returns the response body to
    /// the agent (PII included; never the credential).
    pub fn fetch_record(&mut self, s: &mut Session, cap: &CapToken, addr: SocketAddr, host: &str, path: &str) -> Result<Vec<u8>, NotaryError> {
        let secret = self.credential(cap, host.as_bytes(), b"GET", path.as_bytes())?;
        let call = String::from_utf8(hex(&s.call_id)).expect("hex");
        let pre = format!("GET {path} HTTP/1.1\r\nHost: {host}\r\nX-Call-Id: {call}\r\nAuthorization: Bearer ").into_bytes();
        let suf = b"\r\n\r\n".to_vec();
        let (msg, raw) = Self::get(addr, &[pre.as_slice(), &secret, &suf].concat())?;
        let keys: Vec<&[u8]> = self.redact_keys.iter().map(|k| k.as_slice()).collect();
        let spans = json::value_spans(&self.delta, &msg.body, &keys).map_err(NotaryError::Hop1)?;
        let red = json::redaction_mask(msg.body.len(), &spans).map_err(NotaryError::Hop1)?;
        let hop = self.transcript(HOP_JSON, (&pre, Some(&secret), &suf), &msg, &raw, &spans);
        let body = msg.body.clone();
        s.hop1 = Some(Hop1Record { transcript: hop, body: msg.body, red, credential: secret });
        Ok(body)
    }

    /// Hop 2: the pinned policy manifest (no credential).
    pub fn fetch_policy(&mut self, s: &mut Session, addr: SocketAddr, host: &str, path: &str) -> Result<Vec<u8>, NotaryError> {
        let call = String::from_utf8(hex(&s.call_id)).expect("hex");
        let req = format!("GET {path} HTTP/1.1\r\nHost: {host}\r\nX-Call-Id: {call}\r\n\r\n").into_bytes();
        let (msg, raw) = Self::get(addr, &req)?;
        policy::decode_manifest(&msg.body).map_err(NotaryError::Hop2)?;
        if policy::manifest_digest(&msg.body) != self.pins.policy_manifest {
            return Err(NotaryError::PolicyDigest);
        }
        let hop = self.transcript(HOP_POLICY, (&req, None, &[]), &msg, &raw, &[]);
        let body = msg.body.clone();
        s.hop2 = Some(hop);
        Ok(body)
    }

    /// Hop 3: prove, authorize, then send `template` (one `{{cap}}` slot in the `Authorization`
    /// header) to `host` with the credential `cap` grants, and sign the receipt.
    pub fn execute(
        &mut self,
        s: &mut Session,
        cap: &CapToken,
        addr: SocketAddr,
        host: &str,
        template: &[u8],
    ) -> Result<(Receipt, PublicAction), NotaryError> {
        let (Some(Hop1Record { transcript: hop1, body: body1, red: red1, credential: secret1 }), Some(hop2)) =
            (s.hop1.clone(), s.hop2.clone())
        else {
            return Err(NotaryError::Sequence);
        };
        let slot = template.windows(CREDENTIAL_SLOT.len()).position(|w| w == CREDENTIAL_SLOT).ok_or(NotaryError::Template("no slot"))?;
        let (pre, suf) = (&template[..slot], &template[slot + CREDENTIAL_SLOT.len()..]);
        if suf.windows(2).any(|w| w == b"{{") || pre.windows(2).any(|w| w == b"{{") {
            return Err(NotaryError::Template("more than one placeholder"));
        }
        let start_line = template.split(|&b| b == b'\r').next().unwrap_or_default();
        let mut parts = start_line.split(|&b| b == b' ');
        let (method, path) = (parts.next().unwrap_or_default(), parts.next().unwrap_or_default());
        let host_line = [b"\r\nHost: ".as_slice(), host.as_bytes(), b"\r\n"].concat();
        if !template.windows(host_line.len()).any(|w| w == host_line) {
            return Err(NotaryError::Template("host header"));
        }
        let secret3 = self.credential(cap, host.as_bytes(), method, path)?;
        // The Hop-3 request segments exist before sending; the statement is computed from the
        // same segments the receipt will carry.
        let mut hop3 = HopTranscript { segments: Vec::new() };
        hop3.segments.push(self.public(Role::Request, pre));
        let cred = self.private(HOP_ACTION, 1, Role::Request, &secret3);
        hop3.segments.push(cred);
        hop3.segments.push(self.public(Role::Request, suf));
        let hops = [hop1, hop2, hop3];
        let st = Statement::of(&hops, &s.call_id, &self.delta).map_err(NotaryError::Refused)?;
        // Guarded secrets in `Statement::secret_lengths` order.
        let spans = json::value_spans(&self.delta, &body1, &self.redact_keys.iter().map(|k| k.as_slice()).collect::<Vec<_>>())
            .map_err(NotaryError::Hop1)?;
        let mut secrets: Vec<&[u8]> = vec![&secret1, &secret3];
        secrets.extend(spans.iter().map(|r| &body1[r.clone()]));
        // `no_secret_window` holds exactly when a mismatch witness exists for every window.
        let exfil = ExfilRun::honest(&st.template, &secrets).map_err(|e| NotaryError::Refused(ReceiptError::Hop3(e)))?;
        let fields = json::top_level_fields(&self.delta, &st.view).map_err(NotaryError::Hop1)?;
        let manifest = policy::read_manifest(&st.manifest).map_err(NotaryError::Hop2)?;
        authorize(&fields, &manifest, &st.action, &s.call_id, true).map_err(NotaryError::Refused)?;
        // Proofs.
        let json_run = json::JsonRun::honest(&self.delta, &body1, &red1).map_err(NotaryError::Hop1)?;
        let policy_run = PolicyRun::honest(&self.desc.policy, policy::linearize(&st.manifest)).map_err(NotaryError::Hop2)?;
        let pk = self.public_key();
        let t = |h| proof_transcript(&s.call_id, &pk, h, &statement_root(&hops, h));
        let refuse = NotaryError::Refused;
        let proofs = [
            prove_json(&self.desc.json, &json_run, &mut t(HOP_JSON), &mut self.rng).map_err(refuse)?,
            prove_policy(&self.desc.policy, &policy_run, &mut t(HOP_POLICY), &mut self.rng).map_err(refuse)?,
            prove_exfil(&self.desc.exfil, &exfil, &mut t(HOP_ACTION), &mut self.rng).map_err(refuse)?,
        ];
        // Send with the credential in place; commit to the response.
        let (msg, raw) = Self::get(addr, &[pre, &secret3, suf].concat())?;
        let [hop1, hop2, mut hop3] = hops;
        let head = self.public(Role::Head, &raw[..msg.body_at]);
        hop3.segments.push(head);
        if !msg.body.is_empty() {
            let b = self.public(Role::Body, &msg.body);
            hop3.segments.push(b);
        }
        let mut receipt = Receipt {
            call_id: s.call_id,
            notary_pk: pk,
            pins: [self.pins.json, self.pins.policy, self.pins.exfil],
            policy_manifest: self.pins.policy_manifest,
            hops: [hop1, hop2, hop3],
            proofs,
            signature: placeholder_signature(),
        };
        self.sign(&mut receipt)?;
        // One action per session: the transcripts are spent.
        s.hop1 = None;
        s.hop2 = None;
        Ok((receipt, st.action))
    }

    /// Sign a receipt header with the next unused leaf.
    pub fn sign(&mut self, receipt: &mut Receipt) -> Result<(), NotaryError> {
        if self.next_leaf as usize >= XMSS_LEAVES {
            return Err(NotaryError::LeavesExhausted);
        }
        receipt.signature = self.key.sign(self.next_leaf, &receipt.header_message());
        self.next_leaf += 1;
        Ok(())
    }

    pub fn descriptors(&self) -> &CallTreeDescriptors {
        &self.desc
    }

    pub fn rng(&mut self) -> &mut XofRng {
        &mut self.rng
    }
}

/// A signature value that verifies under no key (replaced by [`KeygateNotary::sign`]).
pub fn placeholder_signature() -> XmssSignature {
    XmssSignature { leaf: u32::MAX, counter: 0, wots: [[0; N]; V], path: [[0; N]; XMSS_HEIGHT] }
}

impl core::fmt::Display for NotaryError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            NotaryError::Transport(e) => write!(f, "notary transport: {e}"),
            NotaryError::Refused(r) => write!(f, "notary refused: {r}"),
            other => write!(f, "notary: {other:?}"),
        }
    }
}

impl std::error::Error for NotaryError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            NotaryError::Transport(e) => Some(e),
            NotaryError::Refused(r) => Some(r),
            _ => None,
        }
    }
}
