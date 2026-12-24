//! Zero-knowledge presentations of credentials whose issuer does nothing new: an SD-JWT (RFC 9901)
//! or an ISO/IEC 18013-5 mDL, signed by the issuer with ES256 as they are today.
//!
//! The circuit, its statement and what a satisfying trace establishes are Lean
//! (`PanZk.Passkey.StandardVc`, `StandardVcSound.core_sound`); `standard-vc-emit` writes it for the
//! two formats (`vc_sdjwt`, `vc_mdl`) with the order its rows define the witness in, so nothing here
//! computes a witness: [`StandardVcCircuit::present`] gives the circuit its inputs and runs it.
//! This module builds the public words from a [`Profile`] and a [`Request`], ties the trace to two
//! hidden ES256 signatures and carries the proofs.
//!
//! * **[`Profile`]**: how one issuer writes one credential type, as a template ([`Template`]): the
//!   literal bytes of the signed document and its holes. It is data the verifier gets from the issuer's
//!   published type metadata or a sample credential. The verifier learns the holes' lengths, and
//!   which profile was used.
//! * **[`Request`]**: which claims to open, the ranges their numbers must lie in, the validity
//!   window, the scope of the pseudonym, and the bus port, as in [`crate::uniform_blind_vc`].
//! * **Signatures**: the issuer's on the message digest, and the holder's on a digest the verifier
//!   computes from the request's challenge ([`HolderMessage`]: a key-binding JWT, a WebAuthn
//!   assertion, or an mdoc `DeviceAuthentication`). Each is a `dsig-sidecar` proof
//!   ([`dsig_sidecar::p256::P256Linked`]) whose key and digest stay in it, tied to the trace by a MAC under
//!   challenges drawn after both commitments.
//!
//! The pseudonym is per credential, not per person: copies of one credential that an issuer hands out in
//! a batch have different salts and keys, and so different pseudonyms.

use std::sync::OnceLock;

use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::keccak::turboshake256;
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::{compress, sha256};
use dsig_sidecar::CircleP256Profile;
use dsig_sidecar::mac_link::{MAC_BITS, REPS, SHARED_BITS, mac_challenges, mac_positions};
use dsig_sidecar::p256::{P256Linked, P256LinkedPhase2, P256LinkedProof};
use dsig_slab::linear_bits::LinearBitsCo;
use dsig_slab::slab_circuit::{
    LinkProof, LoadedSlabCircuit, SlabCircuitError, SlabCircuitPlan, SlabCircuitProof, prove_slab_circuit_linked,
    verify_slab_circuit_linked,
};

use crate::uniform_blind_vc::{UNIFORM_VC_ATTRS, vc_attr_leaf, vc_bus_port_commit, vc_scope_nullifier};

/// Opened claims, numbers read from the document, and places a digest may stand.
pub const ITEMS: usize = 2;
pub const DOC_NUMS: usize = 3;
pub const SLOTS: usize = 64;
/// Bytes a number is read from.
pub const NUM_WINDOW: usize = 20;

const LINEAR_LABELS: [&[u8]; 3] = [b"panzk-zkvm/standard-vc/link", b"panzk-zkvm/standard-vc/link/round", b"panzk-zkvm/standard-vc/link/value"];
const CHALLENGE_TAG: &[u8] = b"panzk-zkvm/standard-vc/holder-challenge/v1";
const CONTEXT_TAG: &[u8] = b"panzk-zkvm/standard-vc/context/v1";
/// Lean `credSecretTag`.
const CRED_SECRET_TAG: &[u8] = b"DRGVC/CSEC/v1";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StandardVcError {
    /// The credential, a disclosure or a signature does not fit the profile or the request.
    Credential(&'static str),
    /// The statement is outside what the circuit takes.
    Statement(&'static str),
    Descriptor(&'static str),
    Entropy,
    Prove(String),
    Rejected(&'static str, String),
}

fn cred<T>(v: Option<T>, why: &'static str) -> Result<T, StandardVcError> {
    v.ok_or(StandardVcError::Credential(why))
}

// ------------------------------------------------------------------------------------------------
// base64url
// ------------------------------------------------------------------------------------------------

const B64: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";

/// RFC 4648 §5 without padding (Lean `base64url`).
pub fn base64url(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len().div_ceil(3) * 4);
    for c in bytes.chunks(3) {
        let n = c.iter().fold(0u32, |n, &b| n << 8 | b as u32) << (8 * (3 - c.len()));
        for k in 0..=c.len() {
            out.push(B64[(n >> (18 - 6 * k)) as usize & 63] as char);
        }
    }
    out
}

/// The bytes `text` is the canonical encoding of.
pub fn base64url_decode(text: &[u8]) -> Option<Vec<u8>> {
    let mut out = Vec::with_capacity(text.len() / 4 * 3 + 2);
    for c in text.chunks(4) {
        let mut n = 0u32;
        for &b in c {
            n = n << 6 | B64.iter().position(|&x| x == b)? as u32;
        }
        n <<= 6 * (4 - c.len());
        out.extend_from_slice(&n.to_be_bytes()[1..c.len().max(1)]);
    }
    (base64url(&out).as_bytes() == text).then_some(out)
}

// ------------------------------------------------------------------------------------------------
// Templates
// ------------------------------------------------------------------------------------------------

/// What a hole of a template holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Hole {
    /// Characters inside a JSON string: printable ASCII other than `"` and `\` (Lean `Plain`), checked in
    /// the circuit, so a value cannot close its string.
    Plain,
    /// Any bytes: a CBOR byte or text string of the hole's length, or a decimal numeral that the request
    /// reads as a number.
    Raw,
}

/// The bytes of a document as an issuer writes it, with its holes.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Template {
    /// Per byte, a literal or a hole's kind.
    bytes: Vec<Result<u8, Hole>>,
    holes: Vec<(String, usize, usize)>,
}

impl Template {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn lit(mut self, bytes: impl AsRef<[u8]>) -> Self {
        self.bytes.extend(bytes.as_ref().iter().map(|&b| Ok(b)));
        self
    }

    /// A hole of `len` bytes, found again by its name.
    pub fn hole(mut self, name: impl Into<String>, len: usize, kind: Hole) -> Self {
        self.holes.push((name.into(), self.bytes.len(), len));
        self.bytes.extend(core::iter::repeat_n(Err(kind), len));
        self
    }

    pub fn len(&self) -> usize {
        self.bytes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    /// Where a hole starts, and its length.
    pub fn find(&self, name: &str) -> Option<(usize, usize)> {
        self.holes.iter().find(|h| h.0 == name).map(|h| (h.1, h.2))
    }

    /// Whether `doc` is this template with its holes filled.
    pub fn fits(&self, doc: &[u8]) -> bool {
        doc.len() == self.bytes.len()
            && doc.iter().zip(&self.bytes).all(|(&d, t)| match t {
                Ok(b) => *b == d,
                Err(Hole::Plain) => (32..128).contains(&d) && d != b'"' && d != b'\\',
                Err(Hole::Raw) => true,
            })
    }
}

/// How one issuer writes one credential type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Profile {
    pub format: Format,
    /// The issuer's P-256 key.
    pub issuer: ([u8; 32], [u8; 32]),
    /// What is hashed before the signed text: a JWT's `base64url(header) || "."`, or the CBOR of
    /// `Sig_structure` up to the security object.
    pub header: Vec<u8>,
    /// The signed document: the JWT's payload, or the mobile security object.
    pub doc: Template,
    /// Holes of `doc` that hold disclosure digests, and the holder key's coordinates.
    pub digests: Vec<String>,
    pub key_x: String,
    pub key_y: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Format {
    /// RFC 9901: payload and disclosures are base64url of JSON, digests are their base64url.
    SdJwt,
    /// ISO/IEC 18013-5: the security object and the signed items are CBOR, digests are raw.
    Mdl,
}

impl Profile {
    /// A 32-byte name of the issuer's key, as `issuer_pk_digest` of the outputs.
    pub fn issuer_pk_digest(&self) -> [u8; 32] {
        let mut m = Vec::with_capacity(80);
        m.extend_from_slice(b"DRGVC/ES256/v1");
        m.extend_from_slice(&self.issuer.0);
        m.extend_from_slice(&self.issuer.1);
        shake32(&m)
    }

    /// The schema of the outputs: this profile and the template of the first opened claim, whose salt seeds the
    /// pseudonym. Two requests that open different first claims have different pseudonyms, so a scope's
    /// policy must fix this value.
    pub fn schema_id(&self, first: &Template) -> u64 {
        let mut m = b"DRGVC/SCHEMA/v1".to_vec();
        m.push(self.format as u8);
        m.extend_from_slice(&self.issuer_pk_digest());
        for t in [&self.doc, first] {
            m.extend_from_slice(&(t.len() as u64).to_le_bytes());
            for b in &t.bytes {
                m.extend_from_slice(&match b {
                    Ok(b) => [0, *b],
                    Err(k) => [1 + *k as u8, 0],
                });
            }
        }
        m.extend_from_slice(&self.header);
        u64::from_le_bytes(shake32(&m)[..8].try_into().unwrap())
    }
}

fn shake32(m: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    turboshake256(m, 0x1F, &mut out);
    out
}

/// A number read from up to [`NUM_WINDOW`] bytes of a document, and its range.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Num {
    pub off: usize,
    /// Which bytes from `off` are its digits.
    pub digits: Vec<bool>,
    pub lo: u64,
    pub hi: u64,
}

impl Num {
    /// No number: the value is zero.
    pub fn none() -> Self {
        Self { off: 0, digits: Vec::new(), lo: 0, hi: 0 }
    }

    /// The digits of a hole that is a decimal numeral.
    pub fn numeral(t: &Template, hole: &str, lo: u64, hi: u64) -> Option<Self> {
        let (off, len) = t.find(hole)?;
        (len <= 19).then(|| Self { off, digits: vec![true; len], lo, hi })
    }

    /// A date or time in a hole (`1990-05-17`, `2026-12-23T18:00:00Z`) read as its digits in order.
    pub fn date(t: &Template, hole: &str, lo: u64, hi: u64) -> Option<Self> {
        let (off, len) = t.find(hole)?;
        let digits: Vec<bool> = b"0000-00-00T00:00:00Z".iter().take(len).map(|&b| b == b'0').collect();
        (len == 10 || len == 20).then_some(Self { off, digits, lo, hi })
    }

    fn act(&self, p: usize) -> bool {
        self.digits.get(p).copied().unwrap_or(false)
    }

    /// The number in `doc` (Lean `digits`).
    fn read(&self, doc: &[u8]) -> Option<u64> {
        let mut v = 0u64;
        for p in (0..NUM_WINDOW).filter(|&p| self.act(p)) {
            let d = doc.get(self.off + p).filter(|d| d.is_ascii_digit())?;
            v = v.wrapping_mul(10).wrapping_add((d - b'0') as u64);
        }
        (self.lo <= v && v <= self.hi).then_some(v)
    }

    fn words(&self) -> [u64; 3] {
        [self.off as u64, self.lo, self.hi]
    }
}

/// A claim to open: the template of its disclosure and the range of its number. A claim whose value is
/// revealed, or must equal a given one, has it as a literal of the template.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim {
    pub template: Template,
    pub num: Num,
}

/// What a verifier asks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Request {
    pub claims: [Claim; ITEMS],
    /// Numbers of the document: expiry, start of validity, issue time.
    pub nums: [Num; DOC_NUMS],
    /// The hole of the first claim's template with the issuer's salt; its first 32 bytes from there seed
    /// the pseudonym.
    pub salt: String,
    pub issuer_epoch: u64,
    pub scope: [u8; 32],
    /// Whom the presentation is for: a party the holder names, an account.
    pub leaf_holder: [u8; 32],
    pub eff_budget: u64,
    pub eff_ops: u64,
    pub bus_schema: u64,
    /// Bound by the holder's signature and by the proof.
    pub context: Vec<u8>,
}

/// The outputs a presentation publishes, the same as [`crate::uniform_blind_vc`]'s.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Outputs {
    pub issuer_pk_digest: [u8; 32],
    pub schema_id: u64,
    pub issuer_epoch: u64,
    pub scope: [u8; 32],
    pub scope_tag: [u8; 32],
    pub leaf_holder: [u8; 32],
    pub eff_budget: u64,
    pub eff_ops: u64,
    pub bus_schema: u64,
    pub bus_port_commit: [u8; 32],
}

/// What the holder's device signs for a presentation. The verifier rebuilds the signed bytes from
/// the challenge; none of it names the credential.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HolderMessage {
    /// A key-binding JWT (`typ: kb+jwt`) with the challenge as its `nonce` and `sd_hash`.
    KeyBindingJwt { aud: String, iat: u64 },
    /// A WebAuthn assertion of a passkey whose key is the credential's: the authenticator data and client data as
    /// the authenticator returned them.
    WebAuthn { rp_id: String, origin: String, authenticator_data: Vec<u8>, client_data_json: Vec<u8> },
    /// An mdoc `DeviceAuthentication` whose session transcript is the challenge.
    MdocDevice { doc_type: String },
}

impl HolderMessage {
    /// The SHA-256 digest the device signs for `challenge`, or `None` when the message does not
    /// carry it.
    pub fn digest(&self, challenge: &[u8; 32]) -> Option<[u8; 32]> {
        let nonce = base64url(challenge);
        match self {
            Self::KeyBindingJwt { aud, iat } => {
                if !aud.bytes().all(|b| (32..127).contains(&b) && b != b'"' && b != b'\\') {
                    return None;
                }
                let header = base64url(br#"{"alg":"ES256","typ":"kb+jwt"}"#);
                let payload = base64url(format!(r#"{{"nonce":"{nonce}","aud":"{aud}","iat":{iat},"sd_hash":"{nonce}"}}"#).as_bytes());
                Some(sha256(format!("{header}.{payload}").as_bytes()))
            }
            Self::WebAuthn { rp_id, origin, authenticator_data, client_data_json } => {
                // WebAuthn L3 §7.2 steps 10 to 18, on the limited-verification prefix of §5.8.1.1.
                let prefix = format!(r#"{{"type":"webauthn.get","challenge":"{nonce}","origin":"{origin}","crossOrigin":false"#);
                let rest = client_data_json.strip_prefix(prefix.as_bytes())?;
                if !(rest == b"}" || rest.starts_with(b",")) || authenticator_data.len() != 37 {
                    return None;
                }
                let flags = authenticator_data[32];
                if authenticator_data[..32] != sha256(rp_id.as_bytes()) || flags & 1 == 0 || flags & 0xC0 != 0 {
                    return None;
                }
                Some(sha256(&[&authenticator_data[..], &sha256(client_data_json)].concat()))
            }
            Self::MdocDevice { doc_type } => {
                // DeviceAuthentication = ["DeviceAuthentication", SessionTranscript, DocType, #6.24(h'A0')]
                let mut da = vec![0x84];
                cbor_text(&mut da, "DeviceAuthentication");
                da.push(0x81);
                cbor_head(&mut da, 2, 32);
                da.extend_from_slice(challenge);
                cbor_text(&mut da, doc_type);
                da.extend_from_slice(&[0xD8, 0x18, 0x41, 0xA0]);
                let mut tagged = vec![0xD8, 0x18];
                cbor_head(&mut tagged, 2, da.len());
                tagged.extend_from_slice(&da);
                Some(sha256(&sig_structure(&tagged)))
            }
        }
    }
}

/// A CBOR head in shortest form.
pub fn cbor_head(out: &mut Vec<u8>, major: u8, n: usize) {
    match n {
        0..24 => out.push(major << 5 | n as u8),
        24..256 => out.extend_from_slice(&[major << 5 | 24, n as u8]),
        _ => {
            out.push(major << 5 | 25);
            out.extend_from_slice(&u16::try_from(n).expect("a length below 2^16").to_be_bytes());
        }
    }
}

pub fn cbor_text(out: &mut Vec<u8>, s: &str) {
    cbor_head(out, 3, s.len());
    out.extend_from_slice(s.as_bytes());
}

/// COSE `Sig_structure` (RFC 9052 §4.4) of an ES256 `COSE_Sign1` over `payload` with no external data.
pub fn sig_structure(payload: &[u8]) -> Vec<u8> {
    let mut out = sig_structure_head(payload.len());
    out.extend_from_slice(payload);
    out
}

fn sig_structure_head(len: usize) -> Vec<u8> {
    let mut out = vec![0x84];
    cbor_text(&mut out, "Signature1");
    out.extend_from_slice(&[0x43, 0xA1, 0x01, 0x26, 0x40]);
    cbor_head(&mut out, 2, len);
    out
}

/// The bytes hashed before a mobile security object of `len` bytes: the `Sig_structure` head and the
/// tag-24 byte string around it.
pub fn mso_header(len: usize) -> Vec<u8> {
    let mut wrap = vec![0xD8, 0x18];
    cbor_head(&mut wrap, 2, len);
    let mut out = sig_structure_head(wrap.len() + len);
    out.extend_from_slice(&wrap);
    out
}

// ------------------------------------------------------------------------------------------------
// The circuit
// ------------------------------------------------------------------------------------------------

/// The Lean `Size` and the places `standard-vc-emit` wrote (`.map`).
#[derive(Clone, Debug, PartialEq, Eq)]
struct Map {
    b64: bool,
    k: usize,
    q: usize,
    ki: usize,
    qi: usize,
    words: usize,
    regions: Vec<usize>,
    e: usize,
    x: usize,
    y: usize,
    macs: usize,
    inputs: usize,
}

impl Map {
    fn parse(text: &str) -> Option<Self> {
        let line = |n: &str| -> Option<Vec<usize>> {
            let l = text.lines().find_map(|l| l.strip_prefix(n)?.strip_prefix(' '))?;
            l.split(' ').map(|v| v.parse().ok()).collect()
        };
        let size = line("size")?;
        let one = |n: &str| line(n)?.first().copied();
        Some(Self {
            b64: *size.first()? == 1,
            k: *size.get(1)?,
            q: *size.get(2)?,
            ki: *size.get(3)?,
            qi: *size.get(4)?,
            words: one("words")?,
            regions: line("regions")?,
            e: one("e")?,
            x: one("x")?,
            y: one("y")?,
            macs: one("macs")?,
            inputs: one("inputs")?,
        })
    }

    /// Where public region `k` starts (Lean `R`).
    fn region(&self, k: usize) -> usize {
        self.regions[..k].iter().sum()
    }

    fn text_words(&self, q: usize) -> usize {
        if self.b64 { 4 * q } else { 3 * q }
    }
}

/// A pinned credential circuit.
pub struct StandardVcCircuit {
    circuit: LoadedSlabCircuit,
    run: &'static [u8],
    map: Map,
}

impl StandardVcCircuit {
    pub fn get(format: Format) -> Result<&'static Self, StandardVcError> {
        static SD: OnceLock<Result<StandardVcCircuit, StandardVcError>> = OnceLock::new();
        static MDL: OnceLock<Result<StandardVcCircuit, StandardVcError>> = OnceLock::new();
        match format {
            Format::SdJwt => SD.get_or_init(|| {
                Self::load(
                    include_bytes!("../descriptors/vc_sdjwt.slcl"),
                    include_bytes!("../descriptors/vc_sdjwt.slrn"),
                    include_str!("../descriptors/vc_sdjwt.map"),
                )
            }),
            Format::Mdl => MDL.get_or_init(|| {
                Self::load(
                    include_bytes!("../descriptors/vc_mdl.slcl"),
                    include_bytes!("../descriptors/vc_mdl.slrn"),
                    include_str!("../descriptors/vc_mdl.map"),
                )
            }),
        }
        .as_ref()
        .map_err(Clone::clone)
    }

    fn load(slcl: &[u8], run: &'static [u8], map: &str) -> Result<Self, StandardVcError> {
        let circuit = LoadedSlabCircuit::from_slcl_bytes(slcl).map_err(|_| StandardVcError::Descriptor("not a slab circuit"))?;
        let map = Map::parse(map).ok_or(StandardVcError::Descriptor("not a map"))?;
        if map.regions.len() != REGIONS || circuit.num_words() != map.words || circuit.pub_io_len() != map.region(REGIONS) {
            return Err(StandardVcError::Descriptor("the map is not this circuit's"));
        }
        Ok(Self { circuit, run, map })
    }

    pub fn circuit(&self) -> &LoadedSlabCircuit {
        &self.circuit
    }
}

/// The public regions of Lean `Stmt.regions`.
const REGIONS: usize = 38;

/// The bytes of one hashed text and SHA-256's padding, as template bytes.
fn padded(prefix: &[u8], text: usize, hashed_before: usize, blocks: usize) -> Option<(Vec<Option<u8>>, usize)> {
    let len = prefix.len() + text;
    let total = hashed_before + len;
    let end = (total + 8) / 64 + 1;
    let own = end - hashed_before / 64;
    if own > blocks {
        return None;
    }
    let mut out: Vec<Option<u8>> = prefix.iter().map(|&b| Some(b)).collect();
    out.resize(len, None);
    out.push(Some(0x80));
    out.resize(64 * own - 8, Some(0));
    out.extend((8 * total as u64).to_be_bytes().map(Some));
    out.resize(64 * blocks, None);
    Some((out, own))
}

fn be32(bytes: impl Iterator<Item = u8>) -> impl Iterator<Item = u64> {
    let v: Vec<u8> = bytes.collect();
    (0..v.len() / 4).map(move |j| u32::from_be_bytes(v[4 * j..4 * j + 4].try_into().unwrap()) as u64)
}

/// Lean `packLits`.
fn pack_lits(l: &[Option<u8>], words: usize) -> Vec<u64> {
    let at = |p: usize| l.get(p).copied().flatten();
    let lo = be32((0..4 * words).map(|p| at(p).unwrap_or(0)));
    let hi = be32((0..4 * words).map(|p| if at(p).is_some() { 255 } else { 0 }));
    lo.zip(hi).map(|(l, h)| l | h << 32).collect()
}

/// Lean `packMask`.
fn pack_mask(words: usize, act: impl Fn(usize) -> bool) -> Vec<u64> {
    be32((0..4 * words).map(|p| if act(p) { 255 } else { 0 })).collect()
}

/// A document template's literal bytes; past its end, zeros when the text is base64url (Lean `LenOk.zero`).
fn doc_lits(t: &Template, words: usize, b64: bool) -> Vec<Option<u8>> {
    let mut l: Vec<Option<u8>> = t.bytes.iter().map(|b| b.ok()).collect();
    l.resize(4 * words, b64.then_some(0));
    l
}

fn text_len(b64: bool, len: usize) -> usize {
    if b64 { (4 * len + 2) / 3 } else { len }
}

fn words32(b: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
}

impl StandardVcCircuit {
    /// The public words of a statement (Lean `Stmt.pubIo`), after the checks of Lean `StmtOk`.
    fn pub_io(&self, p: &Profile, r: &Request, o: &Outputs, holder_digest: &[u8; 32]) -> Result<Vec<u64>, StandardVcError> {
        let m = &self.map;
        let bad = StandardVcError::Statement;
        let before = p.header.len() / 64 * 64;
        let (outside, head) = p.header.split_at(before);
        let (w, wi) = (3 * m.q, 3 * m.qi);
        let text = text_len(m.b64, p.doc.len());
        if p.doc.len() > 4 * w {
            return Err(bad("the document is longer than the circuit's"));
        }
        let (msg, own) = padded(head, text, before, m.k).ok_or(bad("the signed message is longer than the circuit's"))?;
        let mut h = dsig_realcrypto::sha256::H0;
        for b in outside.chunks_exact(64) {
            compress(&mut h, b.try_into().unwrap());
        }
        let offset = |t: &Template, name: &str, len: usize, why: &'static str| {
            t.find(name).filter(|f| f.1 >= len && f.0 < 4096).map(|f| f.0).ok_or(bad(why))
        };
        let written = if m.b64 { 43 } else { 32 };
        if p.digests.is_empty() || p.digests.len() > SLOTS {
            return Err(bad("between 1 and 64 digest places"));
        }
        let mut slots = Vec::with_capacity(SLOTS);
        for d in &p.digests {
            slots.push(offset(&p.doc, d, written, "a digest hole")? as u64);
        }
        slots.resize(SLOTS, slots[0]);
        let num = |n: &Num, cap: usize| {
            if n.digits.len() > NUM_WINDOW || n.digits.iter().filter(|&&d| d).count() > 19 || n.off >= cap || n.lo > n.hi {
                return Err(bad("a number's window or range"));
            }
            Ok((n.words().to_vec(), pack_mask(NUM_WINDOW / 4, |p| n.act(p))))
        };
        let one_hot = |j: usize, n: usize| (0..n).map(|i| if i == j { u64::MAX } else { 0 }).collect::<Vec<_>>();
        let salt = offset(&r.claims[0].template, &r.salt, 1, "the salt's hole")?;
        if salt + 32 > r.claims[0].template.len() || salt >= 256 {
            return Err(bad("32 bytes from the salt on"));
        }
        let nc = m.text_words(m.q);
        let mut regions: Vec<Vec<u64>> = vec![
            pack_lits(&msg, 16 * m.k),
            one_hot(own - 1, m.k),
            pack_mask(nc, |p| p < text),
            pack_lits(&doc_lits(&p.doc, w, m.b64), w),
            pack_mask(w, |q| p.doc.bytes.get(q) == Some(&Err(Hole::Plain))),
            slots,
            h.iter().map(|&x| x as u64).collect(),
            vec![
                head.len() as u64,
                offset(&p.doc, &p.key_x, written, "the key's x hole")? as u64,
                offset(&p.doc, &p.key_y, written, "the key's y hole")? as u64,
                salt as u64,
            ],
        ];
        for n in &r.nums {
            let (a, b) = num(n, 4096)?;
            regions.extend([a, b]);
        }
        for c in &r.claims {
            let len = text_len(m.b64, c.template.len());
            if c.template.len() > 4 * wi {
                return Err(bad("a disclosure is longer than the circuit's"));
            }
            let (msg, own) = padded(&[], len, 0, m.ki).ok_or(bad("a disclosure is longer than the circuit's"))?;
            let (a, b) = num(&c.num, 256)?;
            regions.extend([
                pack_lits(&msg, 16 * m.ki),
                one_hot(own - 1, m.ki),
                pack_mask(m.text_words(m.qi), |p| p < len),
                pack_lits(&doc_lits(&c.template, wi, m.b64), wi),
                pack_mask(wi, |q| c.template.bytes.get(q) == Some(&Err(Hole::Plain))),
                a,
                b,
            ]);
        }
        regions.extend([
            words32(&o.issuer_pk_digest).to_vec(),
            vec![o.schema_id, o.issuer_epoch],
            words32(&o.scope).to_vec(),
            words32(&o.scope_tag).to_vec(),
            words32(&o.leaf_holder).to_vec(),
            vec![o.eff_budget, o.eff_ops, o.bus_schema],
            words32(&o.bus_port_commit).to_vec(),
            be32(p.issuer.0.into_iter()).collect(),
            be32(p.issuer.1.into_iter()).collect(),
            be32(holder_digest.iter().copied()).collect(),
        ]);
        if regions.iter().map(Vec::len).ne(m.regions.iter().copied()) {
            return Err(StandardVcError::Descriptor("the regions are not this circuit's"));
        }
        Ok(regions.concat())
    }

    /// The equations of both links, at the table positions of `plan`.
    fn link(&self, plan: &SlabCircuitPlan<'_>, links: &[([u8; 40], [u128; REPS]); 2]) -> LinearBitsCo {
        let m = &self.map;
        // Bit `k` of a 32-byte big-endian number held four bytes to a word from `base`.
        let number = |base: usize| (0..256).map(move |k| (base + 7 - k / 32, k % 32));
        let sides = [[m.region(35), m.region(36), m.e], [m.x, m.y, m.region(37)]];
        let (mut forms, mut header) = (Vec::new(), Vec::new());
        for (l, ((challenge, macs), side)) in links.iter().zip(sides).enumerate() {
            let shared: Vec<usize> = side.into_iter().flat_map(number).map(|(w, b)| plan.bit_position(w, b)).collect();
            let mask: Vec<usize> = (0..MAC_BITS).map(|b| plan.bit_position(m.macs + 6 * l + b / 64, b % 64)).collect();
            debug_assert_eq!(shared.len(), SHARED_BITS);
            let positions = mac_positions(&mac_challenges(challenge), &shared, &mask);
            forms.extend(positions.into_iter().enumerate().map(|(i, p)| (p, (macs[i / 128] >> (i % 128)) & 1 == 1)));
            header.push(challenge.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect());
            header.extend(macs.iter().map(|&t| vec![t as u64, (t >> 64) as u64]));
        }
        LinearBitsCo { labels: LINEAR_LABELS, fixed: Vec::new(), forms, header }
    }
}

// ------------------------------------------------------------------------------------------------
// Presentations
// ------------------------------------------------------------------------------------------------

/// A credential as its holder has it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Credential {
    /// The signed document: the JWT's payload bytes, or the mobile security object.
    pub doc: Vec<u8>,
    pub signature: [u8; 64],
    /// The hashed texts of the claims the request opens, in its order: `~`-separated disclosures of
    /// the SD-JWT, or `IssuerSignedItemBytes`.
    pub disclosures: [Vec<u8>; ITEMS],
}

/// The profile tiers of both proof systems.
fn p256_tier(p: BinZkProfile) -> CircleP256Profile {
    match p {
        BinZkProfile::Everyday80 => CircleP256Profile::Everyday80,
        _ => CircleP256Profile::Standard128,
    }
}

/// One proved presentation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Presentation {
    pub tier: BinZkProfile,
    pub scope_tag: [u8; 32],
    pub bus_port_commit: [u8; 32],
    pub holder: HolderMessage,
    pub proof: SlabCircuitProof,
    pub link: LinkProof,
    /// The issuer's signature, then the holder's.
    pub signatures: [P256LinkedProof; 2],
    pub macs: [[u128; REPS]; 2],
}

impl Presentation {
    /// Proof bytes: the binary proof, the link and the two signature proofs with their MACs.
    pub fn proof_bytes(&self) -> usize {
        self.proof.byte_len()
            + self.link.wire_len()
            + self.signatures.iter().map(P256LinkedProof::byte_len).sum::<usize>()
            + 2 * 16 * REPS
    }
}

/// A presentation waiting for the holder's signature on [`Pending::challenge`].
pub struct Pending<'a> {
    circuit: &'static StandardVcCircuit,
    profile: &'a Profile,
    request: &'a Request,
    credential: &'a Credential,
    pub outputs: Outputs,
    bus_salt: [u8; 32],
    items: [Vec<u8>; ITEMS],
    slots: [usize; ITEMS],
    key: ([u8; 32], [u8; 32]),
    e: [u8; 32],
}

/// What the holder's device signs over: the profile, the request and the outputs.
fn holder_challenge(p: &Profile, r: &Request, o: &Outputs) -> [u8; 32] {
    let mut m = CHALLENGE_TAG.to_vec();
    m.extend_from_slice(&o.issuer_pk_digest);
    m.extend_from_slice(&p.schema_id(&r.claims[0].template).to_le_bytes());
    m.extend_from_slice(&p.schema_id(&r.claims[1].template).to_le_bytes());
    for n in r.nums.iter().chain(r.claims.iter().map(|c| &c.num)) {
        for w in n.words() {
            m.extend_from_slice(&w.to_le_bytes());
        }
        m.extend((0..NUM_WINDOW).map(|p| n.act(p) as u8));
    }
    for w in [o.schema_id, o.issuer_epoch, o.eff_budget, o.eff_ops, o.bus_schema] {
        m.extend_from_slice(&w.to_le_bytes());
    }
    for b in [&o.scope, &o.scope_tag, &o.leaf_holder, &o.bus_port_commit] {
        m.extend_from_slice(b);
    }
    m.extend_from_slice(&r.context);
    shake32(&m)
}

impl Request {
    fn outputs(&self, p: &Profile, scope_tag: [u8; 32], bus_port_commit: [u8; 32]) -> Outputs {
        Outputs {
            issuer_pk_digest: p.issuer_pk_digest(),
            schema_id: p.schema_id(&self.claims[0].template),
            issuer_epoch: self.issuer_epoch,
            scope: self.scope,
            scope_tag,
            leaf_holder: self.leaf_holder,
            eff_budget: self.eff_budget,
            eff_ops: self.eff_ops,
            bus_schema: self.bus_schema,
            bus_port_commit,
        }
    }

    fn proof_context(&self) -> Vec<u8> {
        [CONTEXT_TAG, &self.context].concat()
    }
}

/// Lean `credBlind`.
fn cred_blind(salt: &[u8], x: &[u8; 32], y: &[u8; 32]) -> [u64; 3] {
    let mut m = CRED_SECRET_TAG.to_vec();
    for part in [salt, x, y] {
        for w in part.chunks_exact(8) {
            m.extend(w.iter().rev());
        }
    }
    let h = words32(&shake32(&m));
    [h[0], h[1], h[2]]
}

impl<'a> Pending<'a> {
    /// Check a credential against a profile and a request and compute what its presentation publishes.
    pub fn new(profile: &'a Profile, request: &'a Request, credential: &'a Credential, rng: &mut XofRng) -> Result<Self, StandardVcError> {
        let circuit = StandardVcCircuit::get(profile.format)?;
        let b64 = circuit.map.b64;
        let doc = &credential.doc;
        if !profile.doc.fits(doc) {
            return Err(StandardVcError::Credential("the signed document does not fit the profile"));
        }
        let read32 = |off: usize| -> Option<[u8; 32]> {
            if b64 { base64url_decode(doc.get(off..off + 43)?)?.try_into().ok() } else { doc.get(off..off + 32)?.try_into().ok() }
        };
        let place = |name: &str| profile.doc.find(name).map(|h| h.0);
        let digests: Vec<Option<[u8; 32]>> = profile.digests.iter().map(|d| place(d).and_then(read32)).collect();
        let mut items: [Vec<u8>; ITEMS] = Default::default();
        let mut slots = [0usize; ITEMS];
        let mut attrs = [0u64; UNIFORM_VC_ATTRS];
        for (i, (text, claim)) in credential.disclosures.iter().zip(&request.claims).enumerate() {
            let d = sha256(text);
            slots[i] = cred(digests.iter().position(|x| *x == Some(d)), "a disclosure's digest is not in the document")?;
            items[i] = if b64 { cred(base64url_decode(text), "a disclosure is not base64url")? } else { text.clone() };
            if !claim.template.fits(&items[i]) {
                return Err(StandardVcError::Credential("a disclosure does not fit the request"));
            }
            attrs[i] = cred(claim.num.read(&items[i]), "a claim is out of its range")?;
        }
        for (i, n) in request.nums.iter().enumerate() {
            attrs[ITEMS + i] = cred(n.read(doc), "the credential is outside the validity the request asks")?;
        }
        let x = cred(place(&profile.key_x).and_then(read32), "the holder key's x")?;
        let y = cred(place(&profile.key_y).and_then(read32), "the holder key's y")?;
        let salt = cred(request.claims[0].template.find(&request.salt), "the salt's hole")?.0;
        let salt = cred(items[0].get(salt..salt + 32), "32 bytes from the salt on")?;
        let blind = cred_blind(salt, &x, &y);
        let mut bus_salt = [0u8; 32];
        rng.fill(&mut bus_salt);
        let text = if b64 { base64url(doc).into_bytes() } else { doc.clone() };
        let e = sha256(&[&profile.header[..], &text].concat());
        let mut outputs = request.outputs(profile, [0; 32], [0; 32]);
        let leaf = vc_attr_leaf(outputs.schema_id, outputs.issuer_epoch, &outputs.issuer_pk_digest, &attrs, &blind);
        outputs.scope_tag = vc_scope_nullifier(outputs.schema_id, &blind, &outputs.scope);
        outputs.bus_port_commit =
            vc_bus_port_commit(outputs.bus_schema, &leaf, &outputs.leaf_holder, outputs.eff_budget, outputs.eff_ops, &bus_salt);
        Ok(Self { circuit, profile, request, credential, outputs, bus_salt, items, slots, key: (x, y), e })
    }

    /// What the holder's device signs, wrapped as a [`HolderMessage`].
    pub fn challenge(&self) -> [u8; 32] {
        holder_challenge(self.profile, self.request, &self.outputs)
    }

    /// Prove, with the device's signature on `holder`.
    pub fn prove(self, holder: HolderMessage, signature: &[u8; 64], tier: BinZkProfile, rng: &mut XofRng) -> Result<Presentation, StandardVcError> {
        let digest = cred(holder.digest(&self.challenge()), "the holder's message does not carry the challenge")?;
        let (c, m) = (self.circuit, &self.circuit.map);
        let pub_io = c.pub_io(self.profile, self.request, &self.outputs, &digest)?;
        let masks: [[u128; REPS]; 2] = core::array::from_fn(|_| {
            core::array::from_fn(|_| {
                let mut b = [0u8; 16];
                rng.fill(&mut b);
                u128::from_le_bytes(b)
            })
        });
        // The inputs, in the order of Lean `inputs`.
        let mut values = pub_io.clone();
        let text = |b: &[u8]| if m.b64 { base64url(b).into_bytes() } else { b.to_vec() };
        let before = self.profile.header.len() / 64 * 64;
        let message = |hashed: Vec<u8>, before: usize, blocks: usize| {
            let total = before + hashed.len();
            let mut b = hashed;
            b.push(0x80);
            while (before + b.len()) % 64 != 56 {
                b.push(0);
            }
            b.extend((8 * total as u64).to_be_bytes());
            b.resize(64 * blocks, 0);
            be32(b.into_iter())
        };
        values.extend(message([&self.profile.header[before..], &text(&self.credential.doc)].concat(), before, m.k));
        values.extend(words32(&self.bus_salt));
        values.extend(masks.iter().flatten().flat_map(|&b| [b as u64, (b >> 64) as u64]));
        let slot_base = m.region(5);
        for i in 0..ITEMS {
            values.extend(message(text(&self.items[i]), 0, m.ki));
            values.extend([self.slots[i] as u64, pub_io[slot_base + self.slots[i]]]);
        }
        if values.len() != pub_io.len() + m.inputs {
            return Err(StandardVcError::Descriptor("the inputs are not this circuit's"));
        }
        let prove_err = |e: SlabCircuitError| StandardVcError::Prove(format!("{e:?}"));
        let witness = c.circuit.run(c.run, &values).map_err(prove_err)?;
        let split = |s: &[u8; 64]| -> ([u8; 32], [u8; 32]) { (s[..32].try_into().unwrap(), s[32..].try_into().unwrap()) };
        let sigs = [split(&self.credential.signature), split(signature)];
        let sides = [(self.profile.issuer.0, self.profile.issuer.1, self.e), (self.key.0, self.key.1, digest)];
        let p256 = p256_tier(tier);
        let mut second: Option<[P256LinkedPhase2; 2]> = None;
        let mut sig_rng = XofRng::from_seed({
            let mut s = [0u8; 32];
            rng.fill(&mut s);
            s
        });
        let (proof, link) = prove_slab_circuit_linked(
            &c.circuit,
            &pub_io,
            &witness,
            &self.request.proof_context(),
            tier,
            Destination::Offchain,
            rng,
            |plan, root| {
                let mut phase2 = Vec::with_capacity(2);
                for (i, why) in ["the issuer's signature does not verify", "the holder's signature does not verify"].into_iter().enumerate() {
                    let ((qx, qy, e), (r, s)) = (&sides[i], &sigs[i]);
                    let committed = P256Linked::commit(qx, qy, e, r, s, &masks[i], p256, &mut sig_rng)
                        .map_err(|_| StandardVcError::Credential(why))?;
                    phase2.push(committed.draw_phase2(root));
                }
                let phase2: [P256LinkedPhase2; 2] = phase2.try_into().ok().expect("two signatures");
                let links = [0, 1].map(|i| (phase2[i].link_challenge(), *phase2[i].macs()));
                second = Some(phase2);
                Ok(c.link(plan, &links))
            },
        )
        .map_err(prove_err)??;
        let phase2 = second.expect("the link was made");
        let macs = [*phase2[0].macs(), *phase2[1].macs()];
        let [a, b] = phase2;
        let (a, b) = dsig_field::par::join(|| a.finish(), || b.finish());
        let sig_err = |e| StandardVcError::Prove(format!("signature: {e:?}"));
        Ok(Presentation {
            tier,
            scope_tag: self.outputs.scope_tag,
            bus_port_commit: self.outputs.bus_port_commit,
            holder,
            proof,
            link,
            signatures: [a.map_err(sig_err)?, b.map_err(sig_err)?],
            macs,
        })
    }
}

/// Verify a presentation of a credential of `profile` for `request` at `tier`, and return its outputs.
pub fn verify(profile: &Profile, request: &Request, tier: BinZkProfile, p: &Presentation) -> Result<Outputs, StandardVcError> {
    let c = StandardVcCircuit::get(profile.format)?;
    if p.tier != tier {
        return Err(StandardVcError::Rejected("tier", "not the tier asked for".into()));
    }
    let outputs = request.outputs(profile, p.scope_tag, p.bus_port_commit);
    let digest = p
        .holder
        .digest(&holder_challenge(profile, request, &outputs))
        .ok_or(StandardVcError::Rejected("holder", "the message does not carry the challenge".into()))?;
    let pub_io = c.pub_io(profile, request, &outputs, &digest)?;
    let root = p.proof.opening.commitment_root();
    let mut links = [([0u8; 40], [0u128; REPS]); 2];
    for (i, side) in ["issuer signature", "holder signature"].into_iter().enumerate() {
        let challenge = P256Linked::verify(root, &p.macs[i], p256_tier(tier), &p.signatures[i])
            .map_err(|e| StandardVcError::Rejected(side, format!("{e:?}")))?;
        links[i] = (challenge, p.macs[i]);
    }
    verify_slab_circuit_linked(&c.circuit, &pub_io, &request.proof_context(), tier, Destination::Offchain, &p.proof, &p.link, |plan| {
        Ok::<_, StandardVcError>(c.link(plan, &links))
    })
    .map_err(|e| StandardVcError::Rejected("circuit", format!("{e:?}")))??;
    Ok(outputs)
}
