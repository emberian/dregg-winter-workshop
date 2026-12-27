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
//! * **[`Profile`]**: how one issuer writes one credential type, as a [`Form`]: the literal bytes of the
//!   signed document and a cell for each value. It is data the verifier gets from the issuer's
//!   published type metadata or a sample credential. A value of a hidden length has a cell that is wide
//!   enough, and the statement has the cell's width: the verifier learns which profile was used, and no
//!   length (Lean `StandardVcMeaning.lengths_hidden`).
//! * **[`Request`]**: which claims to open, the ranges their numbers must lie in, the validity
//!   window, the scope of the pseudonym, and the bus port, as in [`crate::uniform_blind_vc`].
//! * **Signatures**: the issuer's on the message digest, and the holder's on a digest the verifier
//!   computes from the request's challenge ([`HolderMessage`]: a key-binding JWT, a WebAuthn
//!   assertion, or an mdoc `DeviceAuthentication`, also as a phone's wallet signs them for a page that asks through the browser). Each is a `dsig-sidecar` proof
//!   ([`dsig_sidecar::p256::P256Linked`]) whose key and digest stay in it, tied to the trace by a MAC under
//!   challenges drawn after both commitments.
//!
//! The pseudonym is per credential, not per person: copies of one credential that an issuer hands out in
//! a batch have different salts and keys, and so different pseudonyms.

use std::borrow::Cow;
use std::sync::{Arc, OnceLock};

use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::keccak::turboshake256;
use dsig_field::rng::XofRng;
use dsig_realcrypto::mldsa65_dovetail::{
    DovetailLinked, DovetailLinkedProof, DovetailPhase2, DovetailZkBlindLinked, DovetailZkError, DovetailZkPhase2,
    DovetailZkProof, KeyData as MlDsaKeyData, SecurityTier,
};
use dsig_realcrypto::sha256::{compress, sha256};
use dsig_sidecar::CircleP256Profile;
use dsig_sidecar::mac_link::{MAC_BITS, REPS, SHARED_BITS, mac_challenges, mac_positions};
use dsig_sidecar::p256::{P256Linked, P256LinkedPhase2, P256LinkedProof};
use dsig_slab::linear_bits::LinearBitsCo;
use dsig_slab::slab_circuit::{
    LinkProof, LoadedSlabCircuit, SlabCircuitError, SlabCircuitPlan, SlabCircuitProof, prove_slab_circuit_linked,
    verify_slab_circuit_linked,
};

use zeroize::Zeroize;

use crate::uniform_blind_vc::{UNIFORM_VC_ATTRS, vc_attr_leaf, vc_bus_port_commit, vc_scope_nullifier};
use crate::wire::{WireError, WireReader, WireWriter};

/// Opened claims, numbers read from the document, and places a digest may stand.
pub const ITEMS: usize = 2;
pub const DOC_NUMS: usize = 3;
pub const SLOTS: usize = 64;
/// Bytes a number is read from.
pub const NUM_WINDOW: usize = 20;

const LINEAR_LABELS: [&[u8]; 3] = [b"panzk-zkvm/standard-vc/link", b"panzk-zkvm/standard-vc/link/round", b"panzk-zkvm/standard-vc/link/value"];
const CHALLENGE_TAG: &[u8] = b"panzk-zkvm/standard-vc/holder-challenge/v2";
const CONTEXT_TAG: &[u8] = b"panzk-zkvm/standard-vc/context/v1";
/// Lean `credSecretTag`.
const CRED_SECRET_TAG: &[u8] = b"DRGVC/CSEC/v1";
/// FIPS 204 `ML-DSA-65` context string for post-quantum Dovetail credential issuer signatures.
pub const MLDSA_VC_CTX: &[u8] = b"DRGVC/MLDSA65/v1";
const MLDSA_ISSUER_PAIR_TAG: &[u8] = b"DRGVC/MLDSA65-PAIR/v1";

/// Derive the 64-byte `(issuer.0, issuer.1)` public interface pair pinned in `Profile.issuer`
/// (statement regions `38` and `39` of `vc_sdjwt` / `vc_mdl`) from an `ML-DSA-65` public key.
pub fn mldsa65_issuer_pair(pk: &[u8]) -> ([u8; 32], [u8; 32]) {
    let mut m = Vec::with_capacity(MLDSA_ISSUER_PAIR_TAG.len() + pk.len());
    m.extend_from_slice(MLDSA_ISSUER_PAIR_TAG);
    m.extend_from_slice(pk);
    let mut out = [0u8; 64];
    turboshake256(&m, 0x1F, &mut out);
    (out[..32].try_into().unwrap(), out[32..].try_into().unwrap())
}

fn dovetail_tier(p: BinZkProfile) -> SecurityTier {
    match p {
        BinZkProfile::Everyday80 => SecurityTier::Everyday80,
        _ => SecurityTier::Standard128,
    }
}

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
// Forms
// ------------------------------------------------------------------------------------------------

/// A part of a document as its issuer writes it (Lean `Cell`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cell {
    /// A byte that is the same in every credential.
    Lit(u8),
    /// The inside of a JSON string or a part of it: `width` bytes, or at most `width` when `any`. The circuit checks that it cannot
    /// end its string.
    Text { width: usize, any: bool },
    /// The digits of a JSON number, likewise. The request reads them as a number.
    Digits { width: usize, any: bool },
    /// Bytes of a CBOR item whose head is literal, or the length byte of the byte string around it.
    Raw { width: usize },
    /// A CBOR text with its head, of at most `width` bytes together.
    CborText { width: usize },
}

/// What stands at one place of a padded text (Lean `Pad`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Pad {
    Lit(u8),
    Text,
    Digits,
    Raw,
}

/// The character fillers are made of.
const FILL: u8 = b'0';

impl Cell {
    fn width(self) -> usize {
        match self {
            Cell::Lit(_) => 1,
            Cell::Text { width, .. } | Cell::Digits { width, .. } | Cell::Raw { width } | Cell::CborText { width } => width,
        }
    }

    /// The longest filler of a cell whose value has a hidden length.
    fn most(self) -> Option<usize> {
        match self {
            Cell::Text { width, any: true } => Some(width),
            Cell::Digits { width, any: true } | Cell::CborText { width } => Some(width.saturating_sub(1)),
            _ => None,
        }
    }

    fn pad(self) -> Pad {
        match self {
            Cell::Lit(b) => Pad::Lit(b),
            Cell::Text { .. } => Pad::Text,
            Cell::Digits { .. } => Pad::Digits,
            Cell::Raw { .. } | Cell::CborText { .. } => Pad::Raw,
        }
    }
}

/// How many bytes of `b` are inside a JSON string that began before it: up to its first quote that no backslash takes. `None` when it does not
/// end, or has a control byte.
fn string_len(b: &[u8]) -> Option<usize> {
    let mut open = false;
    for (i, &c) in b.iter().enumerate() {
        match c {
            b'"' if !open => return Some(i),
            0..32 => return None,
            _ => open = c == b'\\' && !open,
        }
    }
    None
}

/// A document as its issuer writes it, each part with its name if it has one.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Form {
    cells: Vec<(Cell, Option<String>)>,
}

/// A document put into a form: every value at the right end of its cell.
struct Filled {
    padded: Vec<u8>,
    /// The fillers' lengths.
    gaps: Vec<usize>,
}

impl Form {
    pub fn new() -> Self {
        Self::default()
    }

    fn cell(mut self, name: impl Into<String>, cell: Cell) -> Self {
        self.cells.push((cell, Some(name.into())));
        self
    }

    pub fn lit(mut self, bytes: impl AsRef<[u8]>) -> Self {
        self.cells.extend(bytes.as_ref().iter().map(|&b| (Cell::Lit(b), None)));
        self
    }

    /// `width` bytes inside a string.
    pub fn text(self, name: impl Into<String>, width: usize) -> Self {
        self.cell(name, Cell::Text { width, any: false })
    }

    /// Any number of bytes inside a string, up to `width`.
    pub fn text_up_to(self, name: impl Into<String>, width: usize) -> Self {
        self.cell(name, Cell::Text { width, any: true })
    }

    pub fn digits(self, name: impl Into<String>, width: usize) -> Self {
        self.cell(name, Cell::Digits { width, any: false })
    }

    pub fn digits_up_to(self, name: impl Into<String>, width: usize) -> Self {
        self.cell(name, Cell::Digits { width, any: true })
    }

    pub fn raw(self, name: impl Into<String>, width: usize) -> Self {
        self.cell(name, Cell::Raw { width })
    }

    /// A CBOR text of up to `width` bytes with its head.
    pub fn cbor_text_up_to(self, name: impl Into<String>, width: usize) -> Self {
        self.cell(name, Cell::CborText { width })
    }

    /// The length of the padded text.
    pub fn len(&self) -> usize {
        self.cells.iter().map(|c| c.0.width()).sum()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Each cell with its place in the padded text.
    fn placed(&self) -> impl Iterator<Item = (usize, Cell)> + '_ {
        self.cells.iter().scan(0, |at, c| {
            let here = *at;
            *at += c.0.width();
            Some((here, c.0))
        })
    }

    /// Where a cell is in the padded text, and its width.
    pub fn find(&self, name: &str) -> Option<(usize, usize)> {
        let i = self.cells.iter().position(|c| c.1.as_deref() == Some(name))?;
        self.placed().nth(i).map(|(at, c)| (at, c.width()))
    }

    fn pads(&self) -> Vec<Pad> {
        self.cells.iter().flat_map(|c| core::iter::repeat_n(c.0.pad(), c.0.width())).collect()
    }

    /// The cells of values of hidden lengths: place and longest filler (Lean `Form.gapsFrom`).
    fn gaps(&self) -> Vec<(usize, usize)> {
        self.placed().filter_map(|(at, c)| c.most().map(|m| (at, m))).collect()
    }

    /// The place and width of the text of a hidden length in a CBOR item (Lean `Form.cborCell`).
    fn cbor_cell(&self) -> Option<(usize, usize)> {
        self.placed().find_map(|(at, c)| if let Cell::CborText { width } = c { Some((at, width)) } else { None })
    }

    /// `doc` in the cells of this form, if it is of it.
    fn fill(&self, mut doc: &[u8]) -> Option<Filled> {
        let (mut padded, mut gaps) = (Vec::with_capacity(self.len()), Vec::new());
        for &(cell, _) in &self.cells {
            let len = match cell {
                Cell::Text { any: true, .. } => string_len(doc)?,
                Cell::Digits { any: true, .. } => doc.iter().take_while(|b| b.is_ascii_digit()).count(),
                Cell::CborText { .. } => match *doc.first()? {
                    b @ 0x60..0x78 => 1 + (b - 0x60) as usize,
                    0x78 => 2 + usize::from(*doc.get(1).filter(|n| **n >= 24)?),
                    _ => return None,
                },
                _ => cell.width(),
            };
            let (value, rest) = doc.split_at_checked(len)?;
            let ok = match cell {
                Cell::Lit(b) => value == [b],
                Cell::Text { .. } => string_len(&[value, b"\""].concat()) == Some(len),
                Cell::Digits { .. } => len > 0 && value.iter().all(u8::is_ascii_digit),
                Cell::Raw { .. } | Cell::CborText { .. } => true,
            };
            let gap = cell.width().checked_sub(len).filter(|_| ok)?;
            if cell.most().is_some() {
                gaps.push(gap);
            }
            padded.resize(padded.len() + gap, FILL);
            padded.extend_from_slice(value);
            doc = rest;
        }
        doc.is_empty().then_some(Filled { padded, gaps })
    }

    /// What a verifier checks of a JSON form (Lean `JsonOk`, `Form.Once`, and that `JsonText.lex` takes it): a string's cell is inside a string and
    /// a number's is outside; no two strings' cells touch; a value of a hidden length ends at a byte it cannot have; and the digits of each number's cell
    /// are read by one of `nums`.
    fn json_ok(&self, nums: &[&Num]) -> bool {
        // `None` outside a string, and in one whether a backslash is open.
        let mut string: Option<bool> = None;
        let mut before = None;
        for (i, (at, cell)) in self.placed().enumerate() {
            let next = match self.cells.get(i + 1) {
                Some((Cell::Lit(b), _)) => Some(*b),
                _ => None,
            };
            let ok = match cell {
                Cell::Lit(b) => {
                    string = match (string, b) {
                        (None, b'"') => Some(false),
                        (None, _) => None,
                        (Some(false), b'"') => None,
                        (Some(open), _) => Some(b == b'\\' && !open),
                    };
                    b >= 32 || string.is_none()
                }
                Cell::Text { any, .. } => string == Some(false) && !matches!(before, Some(Cell::Text { .. })) && next.is_some_and(|b| !any || b == b'"'),
                Cell::Digits { width, any } => {
                    string.is_none()
                        && width > 0
                        && (!any || next.is_some_and(|b| !b.is_ascii_digit()))
                        && nums.iter().any(|n| n.off <= at && at + width <= n.off + NUM_WINDOW && (0..width).all(|j| n.act(at + j - n.off)))
                }
                Cell::Raw { .. } | Cell::CborText { .. } => false,
            };
            if !ok {
                return false;
            }
            before = Some(cell);
        }
        string.is_none()
    }

    /// What a verifier checks of the form of a CBOR document; of a signed item, that it is `D8 18 58`, its length, and an item in which at most one
    /// text is of a hidden length (Lean `Form.Cbor`, `ItemForm`, `CborOk`).
    fn cbor_ok(&self, item: bool) -> bool {
        let cells: Vec<Cell> = self.cells.iter().map(|c| c.0).collect();
        let texts = cells.iter().filter(|c| matches!(c, Cell::CborText { .. })).count();
        let kinds = cells.iter().all(|c| matches!(c, Cell::Lit(_) | Cell::Raw { .. } | Cell::CborText { width: 1..256 }));
        let head = [Cell::Lit(0xD8), Cell::Lit(0x18), Cell::Lit(0x58), Cell::Raw { width: 1 }];
        kinds && texts <= usize::from(item) && (!item || cells.starts_with(&head) && self.len() <= 256 && self.gaps().iter().all(|g| 4 + g.1 <= self.len()))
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
    pub doc: Form,
    /// Cells of `doc` that hold disclosure digests, and the holder key's coordinates.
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
    /// All profile fields, including disclosure names, holder coordinates and named form cells.
    pub fn digest(&self) -> [u8; 32] {
        let mut w = WireWriter::new();
        w.raw(b"DRGVC/PROFILE/v1");
        self.put_wire(&mut w);
        shake32(&w.finish())
    }

    /// A 32-byte name of the issuer's key, as `issuer_pk_digest` of the outputs.
    pub fn issuer_pk_digest(&self) -> [u8; 32] {
        let mut m = Vec::with_capacity(80);
        m.extend_from_slice(b"DRGVC/ES256/v1");
        m.extend_from_slice(&self.issuer.0);
        m.extend_from_slice(&self.issuer.1);
        shake32(&m)
    }

    /// The schema of the outputs: this profile and the form of the first opened claim, whose salt seeds the
    /// pseudonym. Two requests that open different first claims have different pseudonyms, so a scope's
    /// policy must fix this value.
    pub fn schema_id(&self, first: &Form) -> u64 {
        let mut m = b"DRGVC/SCHEMA/v2".to_vec();
        m.push(self.format as u8);
        m.extend_from_slice(&self.issuer_pk_digest());
        for t in [&self.doc, first] {
            m.extend_from_slice(&(t.cells.len() as u64).to_le_bytes());
            for (c, _) in &t.cells {
                let (kind, value) = match *c {
                    Cell::Lit(b) => (0, b as u32),
                    Cell::Text { width, any } => (1 + any as u8, width as u32),
                    Cell::Digits { width, any } => (3 + any as u8, width as u32),
                    Cell::Raw { width } => (5, width as u32),
                    Cell::CborText { width } => (6, width as u32),
                };
                m.push(kind);
                m.extend_from_slice(&value.to_le_bytes());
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

/// A number read from up to [`NUM_WINDOW`] bytes of a padded document, and its range.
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

    /// The digits of a cell that is a decimal numeral. Where its length is hidden, the filler reads as leading zeros.
    pub fn numeral(t: &Form, cell: &str, lo: u64, hi: u64) -> Option<Self> {
        let (off, len) = t.find(cell)?;
        (len <= 19).then(|| Self { off, digits: vec![true; len], lo, hi })
    }

    /// A date or time in a cell (`1990-05-17`, `2026-12-23T18:00:00Z`) read as its digits in order.
    pub fn date(t: &Form, cell: &str, lo: u64, hi: u64) -> Option<Self> {
        let (off, len) = t.find(cell)?;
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

/// A claim to open: the form of its disclosure and the range of its number. A claim whose value is
/// revealed, or must equal a given one, has it as literals of the form.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Claim {
    pub form: Form,
    pub num: Num,
}

/// What a verifier asks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Request {
    pub claims: [Claim; ITEMS],
    /// Numbers of the document: expiry, start of validity, issue time.
    pub nums: [Num; DOC_NUMS],
    /// The cell of the first claim's form with the issuer's salt; its first 32 bytes from there seed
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
    /// The `DeviceAuthentication` that a phone's wallet signs when a page at `origin` asks it through the Digital Credentials API. Its nonce is
    /// [`session_challenge`], for the page asks before it has the credential.
    DcApiMdoc { origin: String, handover: Handover, doc_type: String },
    /// The key-binding JWT of an SD-JWT that a wallet gave a page at `origin` by OpenID4VP over that API: its header and payload as signed. The wallet
    /// writes `sd_hash` into it, a digest of the credential: **whoever sees two of these can tell that they are of one, and its issuer whose**. So no
    /// presentation in the scope of zeros takes it.
    DcApiSdJwt { origin: String, signed: String },
    /// A trade shows only the KB-JWT template. The circuit hashes the actual
    /// signed bytes and links that private digest to the holder signature.
    PrivateSdJwt { origin: String, template: String },
}

/// How a page asked for an mdoc through the Digital Credentials API, and the P-256 key it asked to have the answer encrypted to. Both are in what the device signs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Handover {
    /// `openid4vp-v1-unsigned` and its signed kinds (OpenID4VP 1.0, B.2.6.2), with the RFC 7638 thumbprint of the key. None for an answer in the clear (`dc_api`).
    OpenId4Vp { thumbprint: Option<[u8; 32]> },
    /// `org-iso-mdoc` (ISO/IEC 18013-7, Annex C), whose answer is always encrypted.
    IsoMdoc { x: [u8; 32], y: [u8; 32] },
}

impl Handover {
    /// `SessionTranscript` for `nonce` and a page at `origin`.
    pub fn session_transcript(&self, origin: &str, nonce: &[u8; 32]) -> Vec<u8> {
        let mut info = Vec::new();
        let name = match self {
            Self::OpenId4Vp { thumbprint } => {
                info.push(0x83);
                cbor_text(&mut info, origin);
                cbor_text(&mut info, &base64url(nonce));
                match thumbprint {
                    Some(t) => cbor_bytes(&mut info, t),
                    None => info.push(0xF6),
                }
                "OpenID4VPDCAPIHandover"
            }
            Self::IsoMdoc { x, y } => {
                info.push(0x82);
                cbor_text(&mut info, &base64url(&encryption_info(nonce, x, y)));
                cbor_text(&mut info, origin);
                "dcapi"
            }
        };
        let mut out = vec![0x83, 0xF6, 0xF6, 0x82];
        cbor_text(&mut out, name);
        cbor_bytes(&mut out, &sha256(&info));
        out
    }
}

/// `EncryptionInfo` of a request by `org-iso-mdoc`: the nonce and the COSE key that the answer is encrypted to.
pub fn encryption_info(nonce: &[u8; 32], x: &[u8; 32], y: &[u8; 32]) -> Vec<u8> {
    let mut out = vec![0x82];
    cbor_text(&mut out, "dcapi");
    out.push(0xA2);
    cbor_text(&mut out, "nonce");
    cbor_bytes(&mut out, nonce);
    cbor_text(&mut out, "recipientPublicKey");
    out.extend_from_slice(&[0xA4, 0x01, 0x02, 0x20, 0x01, 0x21]);
    cbor_bytes(&mut out, x);
    out.push(0x22);
    cbor_bytes(&mut out, y);
    out
}

/// The digest that an mdoc's device signs: `DeviceAuthentication = ["DeviceAuthentication", SessionTranscript, DocType, #6.24(h'A0')]`, for a device that adds no element of its own.
fn device_digest(transcript: &[u8], doc_type: &str) -> [u8; 32] {
    let mut da = vec![0x84];
    cbor_text(&mut da, "DeviceAuthentication");
    da.extend_from_slice(transcript);
    cbor_text(&mut da, doc_type);
    da.extend_from_slice(&[0xD8, 0x18, 0x41, 0xA0]);
    let mut tagged = vec![0xD8, 0x18];
    cbor_bytes(&mut tagged, &da);
    sha256(&sig_structure(&tagged))
}

/// An origin as a browser writes it: a scheme and a host, with nothing after them.
fn is_origin(o: &str) -> bool {
    let host = o.strip_prefix("https://").or_else(|| o.strip_prefix("http://").filter(|h| *h == "localhost" || h.starts_with("localhost:")));
    host.is_some_and(|h| !h.is_empty() && h.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b"-._:[]".contains(&b)))
}

/// The members of a JSON object of strings and numbers, each name once: `None` for the value of a number. Anything else is not read: an escape other than `\/`,
/// an object inside, a member twice.
fn flat_json(b: &[u8]) -> Option<Vec<(String, Option<String>)>> {
    fn skip(b: &mut &[u8]) {
        while let [b' ' | b'\t' | b'\n' | b'\r', rest @ ..] = b {
            *b = rest;
        }
    }
    fn eat(b: &mut &[u8], c: u8) -> Option<()> {
        skip(b);
        *b = b.strip_prefix(&[c])?;
        Some(())
    }
    fn string(b: &mut &[u8]) -> Option<String> {
        eat(b, b'"')?;
        let n = string_len(b)?;
        let s = std::str::from_utf8(&b[..n]).ok()?.replace("\\/", "/");
        *b = &b[n + 1..];
        (!s.contains('\\')).then_some(s)
    }
    let (mut b, mut out) = (b, Vec::<(String, Option<String>)>::new());
    eat(&mut b, b'{')?;
    loop {
        let name = string(&mut b)?;
        eat(&mut b, b':')?;
        skip(&mut b);
        let value = if b.first() == Some(&b'"') {
            Some(string(&mut b)?)
        } else {
            let n = b.iter().take_while(|c| c.is_ascii_digit() || **c == b'.').count();
            b = b.get(n..).filter(|_| n > 0)?;
            None
        };
        if out.iter().any(|m| m.0 == name) {
            return None;
        }
        out.push((name, value));
        skip(&mut b);
        match b.split_first()? {
            (b',', rest) => b = rest,
            (b'}', rest) => {
                b = rest;
                skip(&mut b);
                return b.is_empty().then_some(out);
            }
            _ => return None,
        }
    }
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
                let mut transcript = vec![0x81];
                cbor_bytes(&mut transcript, challenge);
                Some(device_digest(&transcript, doc_type))
            }
            Self::DcApiMdoc { origin, handover, doc_type } => {
                is_origin(origin).then(|| device_digest(&handover.session_transcript(origin, challenge), doc_type))
            }
            Self::PrivateSdJwt { .. } => None,
            Self::DcApiSdJwt { origin, signed } => {
                // RFC 9901 §4.3 and OpenID4VP 1.0 B.3.6: whom it is for is the page's origin. That specification writes it with and without a slash at its end.
                let (header, payload) = signed.split_once('.')?;
                let part = |t: &str| flat_json(&base64url_decode(t.as_bytes())?);
                let (header, payload) = (part(header)?, part(payload)?);
                let has = |of: &[(String, Option<String>)], name: &str| of.iter().find(|m| m.0 == name).and_then(|m| m.1.clone());
                let aud = has(&payload, "aud")?;
                let ok = is_origin(origin)
                    && has(&header, "alg")? == "ES256"
                    && has(&header, "typ")? == "kb+jwt"
                    && has(&payload, "nonce")? == nonce
                    && aud.strip_suffix('/').unwrap_or(&aud).strip_prefix("origin:") == Some(origin)
                    && has(&payload, "sd_hash")?.len() == 43
                    && payload.iter().any(|m| m.0 == "iat");
                ok.then(|| sha256(signed.as_bytes()))
            }
        }
    }

    /// Enforce unlinkability constraints for zero-scope (`scope == [0; 32]`) presentations:
    /// `DcApiSdJwt` embeds a static credential-identifying `sd_hash`, and `WebAuthn` broadcasts
    /// plaintext `authenticator_data` (including monotonic `signCount`) on the wire.
    pub fn check_scope(&self, scope: &[u8; 32]) -> Result<(), StandardVcError> {
        if *scope != [0; 32] && matches!(self, Self::PrivateSdJwt { .. }) {
            return Err(StandardVcError::Statement("a private key binding requires zero scope"));
        }
        if *scope == [0; 32] {
            match self {
                Self::DcApiSdJwt { .. } => {
                    return Err(StandardVcError::Statement(
                        "a key-binding JWT names its credential, and this scope says that nothing does",
                    ));
                }
                Self::WebAuthn { .. } => {
                    return Err(StandardVcError::Statement(
                        "a WebAuthn assertion carries authenticator data and sign count, and this scope requires unlinkability",
                    ));
                }
                Self::KeyBindingJwt { .. } | Self::MdocDevice { .. } | Self::DcApiMdoc { .. } | Self::PrivateSdJwt { .. } => {}
            }
        }
        Ok(())
    }

    /// The challenge that this message is to carry in a presentation with the outputs `o`.
    fn challenge(&self, p: &Profile, r: &Request, o: &Outputs) -> Result<[u8; 32], StandardVcError> {
        self.check_scope(&r.scope)?;
        match self {
            Self::DcApiMdoc { .. } | Self::DcApiSdJwt { .. } => Ok(session_challenge(p, r)),
            _ => Ok(holder_challenge(p, r, o)),
        }
    }
}

const SESSION_TAG: &[u8] = b"panzk-zkvm/standard-vc/session/v1";

/// The nonce of a page's request through the Digital Credentials API. The page asks before it has a credential, so this is of the profile and the request alone, whose
/// context has to be the verifier's for one use: what is presented twice for one context is one device's answer. The proof binds the outputs.
pub fn session_challenge(p: &Profile, r: &Request) -> [u8; 32] {
    let part = |put: &dyn Fn(&mut WireWriter)| {
        let mut w = WireWriter::new();
        put(&mut w);
        w.finish()
    };
    let mut w = WireWriter::new();
    w.raw(SESSION_TAG);
    w.blob(&part(&|w| p.put_wire(w)));
    w.blob(&part(&|w| r.put_wire(w)));
    sha256(&w.finish())
}

fn cbor_bytes(out: &mut Vec<u8>, b: &[u8]) {
    cbor_head(out, 2, b.len());
    out.extend_from_slice(b);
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

/// The capacity for one text (Lean `Shape`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Shape {
    k: usize,
    q: usize,
    r: usize,
    v: usize,
    gb: usize,
}

impl Shape {
    /// Words of a document.
    fn w(self) -> usize {
        3 * self.q
    }

    /// Words of a set of places in it.
    fn bw(self) -> usize {
        self.w().div_ceil(16)
    }
}

/// The Lean `Size` and the places `standard-vc-emit` wrote (`.map`).
#[derive(Clone, Debug, PartialEq, Eq)]
struct Map {
    b64: bool,
    doc: Shape,
    item: Shape,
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
        let shape = |i: usize| match size.get(i..i + 5)? {
            &[k, q, r, v, gb] => Some(Shape { k, q, r, v, gb }),
            _ => None,
        };
        let one = |n: &str| line(n)?.first().copied();
        Some(Self {
            b64: *size.first()? == 1,
            doc: shape(1)?,
            item: shape(6)?,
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
}

/// Remove `drop_range` from the public word indices in an `SLCL` v1 circuit.
/// Lean `PanZk.Passkey.StandardVc.ofCons` makes the first `p` words public. For a trade,
/// the loader omits the scope tag from that list and leaves the constraints intact.
pub fn project_slcl_pub_io(slcl: &[u8], drop_range: core::ops::Range<u32>) -> Result<Vec<u8>, StandardVcError> {
    let bad = || StandardVcError::Descriptor("not a slab circuit");
    let u32_at = |b: &[u8], off: usize| -> Result<u32, StandardVcError> {
        Ok(u32::from_le_bytes(b.get(off..off + 4).ok_or_else(bad)?.try_into().unwrap()))
    };
    if slcl.get(0..4) != Some(b"SLCL") || u32_at(slcl, 4)? != 1 {
        return Err(bad());
    }
    let slbc_len = u32_at(slcl, 8)? as usize;
    let slbc_end = 12usize.checked_add(slbc_len).filter(|&e| e <= slcl.len()).ok_or_else(bad)?;
    let slbc = &slcl[12..slbc_end];
    if slbc.get(0..4) != Some(b"SLBC") {
        return Err(bad());
    }
    let version = u32_at(slbc, 4)?;
    let pub_off: usize = match version {
        1 => 32,
        2 => 36,
        4 => 40,
        _ => return Err(bad()),
    };
    let n_pub = u32_at(slbc, 12)? as usize;
    let pub_end = pub_off.checked_add(n_pub.checked_mul(4).ok_or_else(bad)?).filter(|&e| e <= slbc.len()).ok_or_else(bad)?;
    let mut kept = Vec::with_capacity(n_pub);
    for chunk in slbc[pub_off..pub_end].chunks_exact(4) {
        let w = u32::from_le_bytes(chunk.try_into().unwrap());
        if !drop_range.contains(&w) {
            kept.push(w);
        }
    }
    let dropped = n_pub - kept.len();
    let new_slbc_len = u32::try_from(slbc_len - 4 * dropped).map_err(|_| bad())?;
    let new_n_pub = u32::try_from(kept.len()).map_err(|_| bad())?;
    let mut out = Vec::with_capacity(slcl.len() - 4 * dropped);
    out.extend_from_slice(b"SLCL");
    out.extend_from_slice(&1u32.to_le_bytes());
    out.extend_from_slice(&new_slbc_len.to_le_bytes());
    out.extend_from_slice(&slbc[0..12]);
    out.extend_from_slice(&new_n_pub.to_le_bytes());
    out.extend_from_slice(&slbc[16..pub_off]);
    for w in kept {
        out.extend_from_slice(&w.to_le_bytes());
    }
    out.extend_from_slice(&slbc[pub_end..]);
    out.extend_from_slice(&slcl[slbc_end..]);
    Ok(out)
}

// The private holder statement fixes all of the signed text except the
// base64url SHA-256 value. The verifier builds the same form independently.
// In particular the prover cannot move the hole over the nonce or audience.
const KB: Shape = Shape { k: 8, q: 24, r: 9, v: 0, gb: 0 };
const KB_HOLE: &str = "###########################################";
const KB_WORDS: usize = 16 + 72 + 5 + 3 + 1;

struct KeyBinding {
    header: Vec<u8>,
    form: Form,
    offset: usize,
    payload: Vec<u8>,
}

impl Drop for KeyBinding {
    fn drop(&mut self) {
        self.payload.zeroize();
    }
}

impl KeyBinding {
    fn parse(origin: &str, signed: &str, nonce: &[u8; 32], private: bool) -> Option<Self> {
        let (head, body) = signed.split_once('.')?;
        let header = format!("{head}.").into_bytes();
        let payload = base64url_decode(body.as_bytes())?;
        let fields = flat_json(&payload)?;
        if header.len() >= 64 || flat_json(&base64url_decode(head.as_bytes())?)?.len() != 2
            || fields.len() != 4 || !fields.iter().any(|(k, v)| k == "iat" && v.is_none())
        {
            return None;
        }
        let msg = HolderMessage::DcApiSdJwt { origin: origin.into(), signed: signed.into() };
        msg.digest(nonce)?;
        let value = fields.iter().find(|(k, _)| k == "sd_hash")?.1.as_ref()?;
        if private {
            if value != KB_HOLE { return None; }
        } else if base64url_decode(value.as_bytes())?.len() != 32 {
            return None;
        }
        let needle = format!(r#""{value}""#);
        let mut occurrences = payload.windows(needle.len()).enumerate().filter(|(_, w)| *w == needle.as_bytes());
        let offset = occurrences.next()?.0 + 1;
        if occurrences.next().is_some() { return None; }
        let form = Form::new().lit(&payload[..offset]).text("sd_hash", 43).lit(&payload[offset + 43..]);
        Some(Self { header, form, offset, payload })
    }

    fn showing(&self, origin: &str, profile: &Profile, credential: &Credential) -> Result<HolderMessage, StandardVcError> {
        // RFC 9901 §4.3.1 hashes the exact disclosure order, including
        // the last tilde. The two requested claims may be the same claim.
        let jwt = [&profile.header[..], base64url(&credential.doc).as_bytes(), b".", base64url(&credential.signature).as_bytes(), b"~"].concat();
        let [a, b] = &credential.disclosures;
        let matches = |a: &[u8], b: &[u8]| {
            let mut shown = jwt.clone();
            shown.extend(a);
            shown.push(b'~');
            if a != b { shown.extend(b); shown.push(b'~'); }
            base64url(&sha256(&shown)).as_bytes() == &self.payload[self.offset..self.offset + 43]
        };
        if !matches(a, b) && !matches(b, a) {
            return Err(StandardVcError::Statement("the key binding names another credential or disclosure"));
        }
        let mut body = self.payload.clone();
        body[self.offset..self.offset + 43].copy_from_slice(KB_HOLE.as_bytes());
        let template = format!("{}{}", std::str::from_utf8(&self.header).unwrap(), base64url(&body));
        Ok(HolderMessage::PrivateSdJwt { origin: origin.into(), template })
    }

    fn sheet(&self, c: &StandardVcCircuit) -> Result<Vec<u64>, StandardVcError> {
        let mut words = pack_lits(&self.header.iter().copied().map(Some).collect::<Vec<_>>(), 16);
        words.extend(c.sheet(KB, &self.form, self.header.len(), 0)?.concat());
        words.push(self.offset as u64);
        Ok(words)
    }

    fn project(&self, c: &StandardVcCircuit, io: &mut Vec<u64>) -> Result<(), StandardVcError> {
        io.truncate(io.len() - 8); // R 40, still linked to the holder signature
        io.extend(self.sheet(c)?);
        Ok(())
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
        Self::for_scope(format, false)
    }

    /// Pre-initialize the cached credential circuit for `(format, trade)`.
    pub fn prewarm(format: Format, trade: bool) -> Result<(), StandardVcError> {
        let _ = Self::for_scope(format, trade)?;
        Ok(())
    }

    fn for_scope(format: Format, trade: bool) -> Result<&'static Self, StandardVcError> {
        Self::select(format, trade, false)
    }

    fn select(format: Format, trade: bool, kb: bool) -> Result<&'static Self, StandardVcError> {
        // The standalone browser prover packs its private copy in build.rs.
        // Both loaders supply precisely the same SLCL and SLRN to Self::load.
        macro_rules! descriptor {
            ($file:literal) => {{
                #[cfg(feature = "full")]
                { include_bytes!(concat!("../../panzk-zkvm/descriptors/", $file)) as &[u8] }
                #[cfg(not(feature = "full"))]
                {
                    static BYTES: OnceLock<Vec<u8>> = OnceLock::new();
                    BYTES.get_or_init(|| crate::descriptor::unpack(include_bytes!(concat!(env!("OUT_DIR"), "/", $file)), $file)).as_slice()
                }
            }};
        }
        if kb {
            if !trade || format != Format::SdJwt {
                return Err(StandardVcError::Statement("private key binding requires an SD-JWT trade"));
            }
            static BOUND: OnceLock<Result<StandardVcCircuit, StandardVcError>> = OnceLock::new();
            return BOUND.get_or_init(|| {
                let map = Self::for_scope(format, true)?.map.clone();
                let circuit = LoadedSlabCircuit::from_slcl_bytes(descriptor!("vc_sdjwt_kb.slcl"))
                    .map_err(|_| StandardVcError::Descriptor("private SD-JWT holder circuit"))?;
                let visible = (0..map.region(34)).chain(map.region(35)..map.region(40)).chain(map.words..map.words + KB_WORDS);
                if circuit.pub_io_words().iter().copied().ne(visible) {
                    return Err(StandardVcError::Descriptor("unexpected private holder words"));
                }
                Ok(Self { circuit, run: descriptor!("vc_sdjwt_kb.slrn"), map })
            }).as_ref().map_err(Clone::clone);
        }
        static SD_TRADE: OnceLock<Result<StandardVcCircuit, StandardVcError>> = OnceLock::new();
        static MDL_TRADE: OnceLock<Result<StandardVcCircuit, StandardVcError>> = OnceLock::new();
        static SD: OnceLock<Result<StandardVcCircuit, StandardVcError>> = OnceLock::new();
        static MDL: OnceLock<Result<StandardVcCircuit, StandardVcError>> = OnceLock::new();
        match format {
            Format::SdJwt => (if trade { &SD_TRADE } else { &SD }).get_or_init(|| {
                Self::load(
                    descriptor!("vc_sdjwt.slcl"),
                    descriptor!("vc_sdjwt.slrn"),
                    include_str!("../../panzk-zkvm/descriptors/vc_sdjwt.map"),
                    trade,
                )
            }),
            Format::Mdl => (if trade { &MDL_TRADE } else { &MDL }).get_or_init(|| {
                Self::load(
                    descriptor!("vc_mdl.slcl"),
                    descriptor!("vc_mdl.slrn"),
                    include_str!("../../panzk-zkvm/descriptors/vc_mdl.map"),
                    trade,
                )
            }),
        }
        .as_ref()
        .map_err(Clone::clone)
    }

    fn load(slcl: &[u8], run: &'static [u8], map: &str, trade: bool) -> Result<Self, StandardVcError> {
        let map = Map::parse(map).ok_or(StandardVcError::Descriptor("not a map"))?;
        if map.regions.len() != REGIONS {
            return Err(StandardVcError::Descriptor("the map is not this circuit's"));
        }
        let tag = map.region(34)..map.region(35);
        if tag.len() != 4 {
            return Err(StandardVcError::Descriptor("unexpected public credential words"));
        }
        let projected;
        let slcl_bytes = if trade {
            projected = project_slcl_pub_io(slcl, tag.start as u32..tag.end as u32)?;
            projected.as_slice()
        } else {
            slcl
        };
        let circuit = LoadedSlabCircuit::from_slcl_bytes(slcl_bytes).map_err(|_| StandardVcError::Descriptor("not a slab circuit"))?;
        if circuit.num_words() != map.words {
            return Err(StandardVcError::Descriptor("the map is not this circuit's"));
        }
        let visible = (0..map.region(REGIONS)).filter(|i| !trade || !tag.contains(i));
        if circuit.pub_io_words().iter().copied().ne(visible) {
            return Err(StandardVcError::Descriptor("unexpected public credential words"));
        }
        Ok(Self { circuit, run, map })
    }

    fn presentation_words(&self, outputs: &Outputs, words: &mut Vec<u64>) -> Result<(), StandardVcError> {
        if outputs.scope == [0; 32] {
            if outputs.scope_tag != [0; 32] { return Err(StandardVcError::Statement("a trade cannot publish a credential tag")); }
            words.drain(self.map.region(34)..self.map.region(35));
        }
        Ok(())
    }

    pub fn circuit(&self) -> &LoadedSlabCircuit {
        &self.circuit
    }
}

/// The public regions of Lean `Stmt.regions`.
const REGIONS: usize = 41;

/// A hashed text with SHA-256's padding, to `blocks` blocks. `before` bytes were hashed outside.
fn message(mut b: Vec<u8>, before: usize, blocks: usize) -> impl Iterator<Item = u64> {
    let total = before + b.len();
    b.push(0x80);
    while (before + b.len()) % 64 != 56 {
        b.push(0);
    }
    b.extend((8 * total as u64).to_be_bytes());
    b.resize(64 * blocks, 0);
    be32(b.into_iter())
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

/// Lean `packBits`.
fn pack_bits(words: usize, f: impl Fn(usize) -> bool) -> Vec<u64> {
    (0..words).map(|j| (0..64).filter(|i| f(64 * j + i)).fold(0, |w, i| w | 1 << i)).collect()
}

fn text_len(b64: bool, len: usize) -> usize {
    if b64 { (4 * len + 2) / 3 } else { len }
}

fn words32(b: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
}

impl StandardVcCircuit {
    /// The public words of a form whose text starts `start` bytes into a block, after `before` bytes (Lean `sheetRegions`), after the checks of Lean `FormOk`.
    fn sheet(&self, h: Shape, f: &Form, start: usize, before: usize) -> Result<Vec<Vec<u64>>, StandardVcError> {
        let bad = StandardVcError::Statement;
        let (len, gaps, pads) = (f.len(), f.gaps(), f.pads());
        let text = start + text_len(self.map.b64, len);
        if len > 4 * h.w() || (text + 8) / 64 + 1 > h.k || text >= 1 << h.r || before + text >= 1 << 16 {
            return Err(bad("a document is longer than the circuit's"));
        }
        if gaps.len() > h.v || gaps.iter().any(|g| g.1 >= 1 << h.gb) {
            return Err(bad("more or wider values of hidden lengths than the circuit's"));
        }
        let gap = |v: usize| gaps.get(v).copied().unwrap_or((len, 0));
        let mut lits: Vec<Option<u8>> = pads.iter().map(|p| if let Pad::Lit(b) = p { Some(*b) } else { None }).collect();
        lits.resize(4 * h.w(), Some(0));
        Ok(vec![
            pack_lits(&lits, h.w()),
            pack_bits(h.bw(), |p| pads.get(p) == Some(&Pad::Text)),
            (0..h.v).map(|v| gap(v).1 as u64).collect(),
            (0..h.v).flat_map(|v| pack_bits(h.bw(), move |p| gap(v).0 <= p)).collect(),
            vec![len as u64, start as u64, 8 * before as u64],
        ])
    }

    /// The public words of a statement (Lean `Stmt.pubIo`), after the checks of Lean `StmtOk` and `Readable`. They are a function of the profile, the
    /// request and the outputs.
    fn pub_io(&self, p: &Profile, r: &Request, o: &Outputs, holder_digest: &[u8; 32]) -> Result<Vec<u64>, StandardVcError> {
        let m = &self.map;
        let bad = StandardVcError::Statement;
        let first = &r.claims[0].form;
        let readable = if m.b64 {
            p.doc.json_ok(&r.nums.each_ref()) && r.claims.iter().all(|c| c.form.json_ok(&[&c.num]))
        } else {
            p.doc.cbor_ok(false) && r.claims.iter().all(|c| c.form.cbor_ok(true))
        };
        if !readable {
            return Err(bad("a form that is no JSON or CBOR with its cells inside values"));
        }
        let before = p.header.len() / 64 * 64;
        let (outside, head) = p.header.split_at(before);
        let mut h = dsig_realcrypto::sha256::H0;
        for b in outside.chunks_exact(64) {
            compress(&mut h, b.try_into().unwrap());
        }
        let offset = |t: &Form, name: &str, len: usize, why: &'static str| t.find(name).filter(|f| f.1 >= len && f.0 < 4096).map(|f| f.0).ok_or(bad(why));
        let written = if m.b64 { 43 } else { 32 };
        if p.digests.is_empty() || p.digests.len() > SLOTS {
            return Err(bad("between 1 and 64 digest places"));
        }
        let mut slots = Vec::with_capacity(SLOTS);
        for d in &p.digests {
            slots.push(offset(&p.doc, d, written, "a digest's cell")? as u64);
        }
        slots.resize(SLOTS, slots[0]);
        let num = |n: &Num, cap: usize| {
            if n.digits.len() > NUM_WINDOW || n.digits.iter().filter(|&&d| d).count() > 19 || n.off >= cap || n.lo > n.hi {
                return Err(bad("a number's window or range"));
            }
            Ok([n.words().to_vec(), pack_mask(NUM_WINDOW / 4, |p| n.act(p))])
        };
        let salt = offset(first, &r.salt, 1, "the salt's cell")?;
        // The salt's bytes are at the same places in every opening, whatever the lengths around them (Lean `blind_once`).
        if salt + 32 > first.len() || salt >= 256 {
            return Err(bad("32 bytes from the salt on"));
        }
        let (x, y) = (offset(&p.doc, &p.key_x, written, "the key's x cell")?, offset(&p.doc, &p.key_y, written, "the key's y cell")?);
        if x.max(y) + 43 > p.doc.len() {
            return Err(bad("the key at the very end of the document"));
        }
        let head_lits: Vec<Option<u8>> = head.iter().map(|&b| Some(b)).collect();
        let mut regions = vec![pack_lits(&head_lits, 16)];
        regions.extend(self.sheet(m.doc, &p.doc, head.len(), before)?);
        regions.extend([slots, h.iter().map(|&x| x as u64).collect(), vec![x as u64, y as u64, salt as u64]]);
        for n in &r.nums {
            regions.extend(num(n, 4096)?);
        }
        for c in &r.claims {
            regions.extend(self.sheet(m.item, &c.form, 0, 0)?);
            regions.extend(num(&c.num, 256)?);
            regions.push(c.form.cbor_cell().map_or(vec![0; 3], |(at, width)| vec![u64::MAX, at as u64, width as u64]));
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

    /// The prover's words of one text, in the order of Lean `TextOut.inputs`: `doc` is what `f` was filled with, `before` how many bytes were hashed outside
    /// and `head` those between them and the text.
    fn text_inputs(&self, h: Shape, form: &Form, f: &Filled, doc: &[u8], before: usize, head: &[u8]) -> Vec<u64> {
        let b64 = self.map.b64;
        let text = if b64 { base64url(doc).into_bytes() } else { doc.to_vec() };
        let mut out: Vec<u64> = message([head, &text].concat(), before, h.k).collect();
        let mut padded = f.padded.clone();
        padded.resize(4 * h.w(), 0);
        out.extend(be32(padded.iter().copied()));
        // Where a backslash is open in a string (Lean `strCheck`).
        let (pads, mut open) = (form.pads(), false);
        let esc: Vec<u8> = padded
            .iter()
            .enumerate()
            .map(|(p, &c)| {
                open = pads.get(p) == Some(&Pad::Text) && c == b'\\' && !open;
                (open as u8) << 7
            })
            .collect();
        out.extend(be32(esc.into_iter()));
        out.extend((0..h.v).map(|v| f.gaps.get(v).copied().unwrap_or(0) as u64));
        out.push(doc.len() as u64);
        if b64 {
            // `3 t + r = 4 L + 2`.
            let n = 4 * doc.len() as u64 + 2;
            out.extend([n / 3, n % 3]);
        }
        out
    }

    /// The equations of both links, at the table positions of `plan`.
    fn link(&self, plan: &SlabCircuitPlan<'_>, links: &[([u8; 40], [u128; REPS]); 2]) -> LinearBitsCo {
        let m = &self.map;
        // Bit `k` of a 32-byte big-endian number held four bytes to a word from `base`.
        let number = |base: usize| (0..256).map(move |k| (base + 7 - k / 32, k % 32));
        let sides = [[m.region(38), m.region(39), m.e], [m.x, m.y, m.region(40)]];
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

impl Credential {
    /// Wipe credential payload, issuer signature and disclosure buffers in place.
    pub fn zeroize_secrets(&mut self) {
        self.doc.zeroize();
        self.signature.zeroize();
        for d in &mut self.disclosures {
            d.zeroize();
        }
    }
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

    const MAGIC: &'static [u8; 4] = b"SVP1";

    /// `SVP1`, the tier, the holder's message, the four proofs each after its length, and the MACs. The outputs are not in it: whoever carries
    /// it has them beside it.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = WireWriter::new();
        w.raw(Self::MAGIC);
        w.u8(self.tier.id());
        self.holder.put_wire(&mut w);
        w.blob(&self.proof.to_bytes());
        w.blob(&self.link.to_bytes());
        w.blob(&self.signatures[0].to_bytes());
        w.blob(&self.signatures[1].to_bytes());
        self.macs.iter().flatten().for_each(|m| w.u128(*m));
        w.finish()
    }

    pub fn from_bytes(b: &[u8], scope_tag: [u8; 32], bus_port_commit: [u8; 32]) -> Result<Self, WireError> {
        const PROOF: usize = 1 << 21;
        let bad = WireError::Invalid;
        let mut r = WireReader::new(b.strip_prefix(Self::MAGIC).ok_or(bad("a standard presentation"))?)?;
        let tier = BinZkProfile::from_id(r.u8()?).ok_or(bad("a proof profile"))?;
        let holder = HolderMessage::get_wire(&mut r)?;
        let proof = SlabCircuitProof::from_bytes(r.blob(PROOF)?).ok_or(bad("a circuit's proof"))?;
        let link = LinkProof::from_bytes(r.blob(PROOF)?).ok_or(bad("a link's proof"))?;
        let mut signature = || P256LinkedProof::from_bytes(r.blob(PROOF)?).ok_or(bad("a signature's proof"));
        let signatures = [signature()?, signature()?];
        let mut macs = [[0u128; REPS]; 2];
        for m in macs.iter_mut().flatten() {
            *m = u128::from_le_bytes(r.arr()?);
        }
        r.end()?;
        Ok(Self { tier, scope_tag, bus_port_commit, holder, proof, link, signatures, macs })
    }
}

/// A presentation waiting for the holder's signature on [`Pending::challenge`].
pub struct Pending<'a> {
    circuit: &'static StandardVcCircuit,
    profile: Cow<'a, Profile>,
    request: Cow<'a, Request>,
    credential: Cow<'a, Credential>,
    pub outputs: Outputs,
    bus_salt: [u8; 32],
    witness_tag: [u8; 32],
    /// The document and the opened claims in their forms, and the claims' bytes.
    filled: Filled,
    items: [(Vec<u8>, Filled); ITEMS],
    slots: [usize; ITEMS],
    key: ([u8; 32], [u8; 32]),
    e: [u8; 32],
}

impl Drop for Pending<'_> {
    fn drop(&mut self) {
        if let Cow::Owned(c) = &mut self.credential {
            c.zeroize_secrets();
        }
        self.bus_salt.zeroize();
        self.witness_tag.zeroize();
        self.filled.padded.zeroize();
        for (bytes, item) in &mut self.items {
            bytes.zeroize();
            item.padded.zeroize();
        }
        self.key.0.zeroize();
        self.key.1.zeroize();
        self.e.zeroize();
    }
}

/// What the holder's device signs over: the profile, the request and the outputs.
fn holder_challenge(p: &Profile, r: &Request, o: &Outputs) -> [u8; 32] {
    let mut m = CHALLENGE_TAG.to_vec();
    m.extend_from_slice(&o.issuer_pk_digest);
    // The session covers the complete profile and request, including the venue in context.
    m.extend_from_slice(&session_challenge(p, r));
    for w in [o.schema_id, o.issuer_epoch, o.eff_budget, o.eff_ops, o.bus_schema] {
        m.extend_from_slice(&w.to_le_bytes());
    }
    for b in [&o.scope, &o.scope_tag, &o.leaf_holder, &o.bus_port_commit] {
        m.extend_from_slice(b);
    }
    shake32(&m)
}

impl Request {
    fn outputs(&self, p: &Profile, scope_tag: [u8; 32], bus_port_commit: [u8; 32]) -> Outputs {
        Outputs {
            issuer_pk_digest: p.issuer_pk_digest(),
            schema_id: p.schema_id(&self.claims[0].form),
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
        Self::build(Cow::Borrowed(profile), Cow::Borrowed(request), Cow::Borrowed(credential), rng)
    }

    /// Owned variant of [`Self::new`] for caching across multi-step worker handshakes.
    pub fn new_owned(profile: Profile, request: Request, credential: Credential, rng: &mut XofRng) -> Result<Pending<'static>, StandardVcError> {
        Pending::build(Cow::Owned(profile), Cow::Owned(request), Cow::Owned(credential), rng)
    }

    pub fn profile(&self) -> &Profile {
        self.profile.as_ref()
    }

    pub fn request(&self) -> &Request {
        self.request.as_ref()
    }

    fn build(
        profile: Cow<'a, Profile>,
        request: Cow<'a, Request>,
        credential: Cow<'a, Credential>,
        rng: &mut XofRng,
    ) -> Result<Self, StandardVcError> {
        let circuit = StandardVcCircuit::for_scope(profile.format, request.scope == [0; 32])?;
        let b64 = circuit.map.b64;
        let doc = &credential.doc;
        let filled = cred(profile.doc.fill(doc), "the signed document is not of the profile's form")?;
        let padded = &filled.padded;
        let read32 = |off: usize| -> Option<[u8; 32]> {
            if b64 { base64url_decode(padded.get(off..off + 43)?)?.try_into().ok() } else { padded.get(off..off + 32)?.try_into().ok() }
        };
        let place = |name: &str| profile.doc.find(name).map(|h| h.0);
        let digests: Vec<Option<[u8; 32]>> = profile.digests.iter().map(|d| place(d).and_then(read32)).collect();
        let mut items = Vec::with_capacity(ITEMS);
        let mut slots = [0usize; ITEMS];
        let mut attrs = [0u64; UNIFORM_VC_ATTRS];
        for (i, (text, claim)) in credential.disclosures.iter().zip(&request.claims).enumerate() {
            let d = sha256(text);
            slots[i] = cred(digests.iter().position(|x| *x == Some(d)), "a disclosure's digest is not in the document")?;
            let bytes = if b64 { cred(base64url_decode(text), "a disclosure is not base64url")? } else { text.clone() };
            let item = cred(claim.form.fill(&bytes), "a disclosure is not of the request's form")?;
            attrs[i] = cred(claim.num.read(&item.padded), "a claim is out of its range")?;
            items.push((bytes, item));
        }
        for (i, n) in request.nums.iter().enumerate() {
            attrs[ITEMS + i] = cred(n.read(&filled.padded), "the credential is outside the validity the request asks")?;
        }
        let x = cred(place(&profile.key_x).and_then(read32), "the holder key's x")?;
        let y = cred(place(&profile.key_y).and_then(read32), "the holder key's y")?;
        let items: [(Vec<u8>, Filled); ITEMS] = items.try_into().ok().expect("as many claims");
        let salt = cred(request.claims[0].form.find(&request.salt), "the salt's cell")?.0;
        let salt = cred(items[0].1.padded.get(salt..salt + 32), "32 bytes from the salt on")?;
        let blind = cred_blind(salt, &x, &y);
        let mut bus_salt = [0u8; 32];
        rng.fill(&mut bus_salt);
        let text = if b64 { base64url(doc).into_bytes() } else { doc.clone() };
        let e = sha256(&[&profile.header[..], &text].concat());
        let mut outputs = request.outputs(profile.as_ref(), [0; 32], [0; 32]);
        let leaf = vc_attr_leaf(outputs.schema_id, outputs.issuer_epoch, &outputs.issuer_pk_digest, &attrs, &blind);
        let witness_tag = vc_scope_nullifier(outputs.schema_id, &blind, &outputs.scope);
        if request.scope != [0; 32] { outputs.scope_tag = witness_tag; }
        outputs.bus_port_commit =
            vc_bus_port_commit(outputs.bus_schema, &leaf, &outputs.leaf_holder, outputs.eff_budget, outputs.eff_ops, &bus_salt);
        Ok(Self { circuit, profile, request, credential, outputs, bus_salt, witness_tag, filled, items, slots, key: (x, y), e })
    }

    /// What the holder's device signs, wrapped as a [`HolderMessage`].
    pub fn challenge(&self) -> [u8; 32] {
        holder_challenge(self.profile.as_ref(), self.request.as_ref(), &self.outputs)
    }

    /// Prove, with the device's signature on `holder`.
    pub fn prove(self, holder: HolderMessage, signature: &[u8; 64], tier: BinZkProfile, rng: &mut XofRng) -> Result<Presentation, StandardVcError> {
        let (holder, digest, binding) = match holder {
            HolderMessage::DcApiSdJwt { origin, signed } if self.request.scope == [0; 32] => {
                let nonce = session_challenge(&self.profile, &self.request);
                let kb = KeyBinding::parse(&origin, &signed, &nonce, false)
                    .ok_or(StandardVcError::Statement("invalid private SD-JWT key binding"))?;
                (kb.showing(&origin, &self.profile, &self.credential)?, sha256(signed.as_bytes()), Some(kb))
            }
            _ => {
                let challenge = holder.challenge(&self.profile, &self.request, &self.outputs)?;
                let digest = cred(holder.digest(&challenge), "the holder's message does not carry the challenge")?;
                (holder, digest, None)
            }
        };
        let c = if binding.is_some() { StandardVcCircuit::select(self.profile.format, true, true)? } else { self.circuit };
        let m = &c.map;
        let mut pub_io = c.pub_io(self.profile.as_ref(), self.request.as_ref(), &self.outputs, &digest)?;
        let masks: [[u128; REPS]; 2] = core::array::from_fn(|_| {
            core::array::from_fn(|_| {
                let mut b = [0u8; 16];
                rng.fill(&mut b);
                u128::from_le_bytes(b)
            })
        });
        // The inputs, in the order of Lean `inputs`.
        let mut values = pub_io.clone();
        values[m.region(34)..m.region(35)].copy_from_slice(&words32(&self.witness_tag));
        values.extend(words32(&self.bus_salt));
        values.extend(masks.iter().flatten().flat_map(|&b| [b as u64, (b >> 64) as u64]));
        let before = self.profile.header.len() / 64 * 64;
        values.extend(c.text_inputs(m.doc, &self.profile.doc, &self.filled, &self.credential.doc, before, &self.profile.header[before..]));
        let slot_base = m.region(6);
        for (i, (bytes, item)) in self.items.iter().enumerate() {
            let form = &self.request.claims[i].form;
            values.extend(c.text_inputs(m.item, form, item, bytes, 0, &[]));
            values.extend([self.slots[i] as u64, pub_io[slot_base + self.slots[i]]]);
            if !m.b64 {
                values.push(form.cbor_cell().map_or(0, |(_, width)| (width - item.gaps[0]) as u64));
            }
        }
        if values.len() != pub_io.len() + m.inputs {
            return Err(StandardVcError::Descriptor("the inputs are not this circuit's"));
        }
        if let Some(kb) = &binding {
            values.extend(kb.sheet(c)?);
            let filled = cred(kb.form.fill(&kb.payload), "private binding form")?;
            values.extend(c.text_inputs(KB, &kb.form, &filled, &kb.payload, 0, &kb.header));
        }
        let prove_err = |e: SlabCircuitError| StandardVcError::Prove(format!("{e:?}"));
        let witness = c.circuit.run(c.run, &values).map_err(prove_err)?;
        c.presentation_words(&self.outputs, &mut pub_io)?;
        if let Some(kb) = &binding { kb.project(c, &mut pub_io)?; }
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
        let sig_seeds: [[u8; 32]; 2] = core::array::from_fn(|_| {
            let mut s = [0u8; 32];
            sig_rng.fill(&mut s);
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
                let (c0, c1) = dsig_field::par::join(
                    || {
                        let ((qx, qy, e), (r, s)) = (&sides[0], &sigs[0]);
                        let mut r0 = XofRng::from_seed(sig_seeds[0]);
                        P256Linked::commit(qx, qy, e, r, s, &masks[0], p256, &mut r0)
                            .map_err(|_| StandardVcError::Credential("the issuer's signature does not verify"))
                    },
                    || {
                        let ((qx, qy, e), (r, s)) = (&sides[1], &sigs[1]);
                        let mut r1 = XofRng::from_seed(sig_seeds[1]);
                        P256Linked::commit(qx, qy, e, r, s, &masks[1], p256, &mut r1)
                            .map_err(|_| StandardVcError::Credential("the holder's signature does not verify"))
                    },
                );
                let phase2 = [c0?.draw_phase2(root), c1?.draw_phase2(root)];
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
    p.holder.check_scope(&request.scope)?;
    let binding = if let HolderMessage::PrivateSdJwt { origin, template } = &p.holder {
        Some(KeyBinding::parse(origin, template, &session_challenge(profile, request), true)
            .ok_or(StandardVcError::Statement("invalid private SD-JWT template"))?)
    } else { None };
    let c = StandardVcCircuit::select(profile.format, request.scope == [0; 32], binding.is_some())?;
    if p.tier != tier {
        return Err(StandardVcError::Rejected("tier", "not the tier asked for".into()));
    }
    let outputs = request.outputs(profile, p.scope_tag, p.bus_port_commit);
    let digest = if binding.is_some() {
        [0; 32] // the private digest is projected out below
    } else {
        p.holder.digest(&p.holder.challenge(profile, request, &outputs)?)
            .ok_or(StandardVcError::Rejected("holder", "the message does not carry the challenge".into()))?
    };
    let mut pub_io = c.pub_io(profile, request, &outputs, &digest)?;
    c.presentation_words(&outputs, &mut pub_io)?;
    if let Some(kb) = &binding { kb.project(c, &mut pub_io)?; }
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

// ------------------------------------------------------------------------------------------------
// Post-Quantum Dovetail `ML-DSA-65` Issuer Presentations (`SVP2`)
// ------------------------------------------------------------------------------------------------

/// One proved presentation whose issuer signed the document digest `e` with FIPS 204 `ML-DSA-65`
/// (verified via binary-tower Keccak GKR + `OuterLab71` bit-lifted [`DovetailLinked`])
/// and whose holder signed the session challenge with their hardware device key (`P256Linked`),
/// welded directly into `DRGLINK/BUS/v1` `vc_bus_port_commit` and `vc_scope_nullifier`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DovetailPresentation {
    pub tier: BinZkProfile,
    pub scope_tag: [u8; 32],
    pub bus_port_commit: [u8; 32],
    pub holder: HolderMessage,
    pub proof: SlabCircuitProof,
    pub link: LinkProof,
    pub issuer_sig: DovetailLinkedProof,
    pub holder_sig: P256LinkedProof,
    pub macs: [[u128; REPS]; 2],
}

impl DovetailPresentation {
    const MAGIC: &'static [u8; 4] = b"SVP2";

    pub fn proof_bytes(&self) -> usize {
        self.proof.byte_len()
            + self.link.wire_len()
            + self.issuer_sig.to_bytes().len()
            + self.holder_sig.byte_len()
            + 2 * 16 * REPS
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = WireWriter::new();
        w.raw(Self::MAGIC);
        w.u8(self.tier.id());
        self.holder.put_wire(&mut w);
        w.blob(&self.proof.to_bytes());
        w.blob(&self.link.to_bytes());
        w.blob(&self.issuer_sig.to_bytes());
        w.blob(&self.holder_sig.to_bytes());
        self.macs.iter().flatten().for_each(|m| w.u128(*m));
        w.finish()
    }

    pub fn from_bytes(b: &[u8], scope_tag: [u8; 32], bus_port_commit: [u8; 32]) -> Result<Self, WireError> {
        const PROOF: usize = 1 << 21;
        let bad = WireError::Invalid;
        let mut r = WireReader::new(b.strip_prefix(Self::MAGIC).ok_or(bad("a dovetail presentation"))?)?;
        let tier = BinZkProfile::from_id(r.u8()?).ok_or(bad("a proof profile"))?;
        let holder = HolderMessage::get_wire(&mut r)?;
        let proof = SlabCircuitProof::from_bytes(r.blob(PROOF)?).ok_or(bad("a circuit's proof"))?;
        let link = LinkProof::from_bytes(r.blob(PROOF)?).ok_or(bad("a link's proof"))?;
        let issuer_sig = DovetailLinkedProof::from_bytes(dovetail_tier(tier), r.blob(PROOF)?)
            .ok_or(bad("an ML-DSA-65 dovetail proof"))?;
        let holder_sig = P256LinkedProof::from_bytes(r.blob(PROOF)?).ok_or(bad("a holder signature's proof"))?;
        let mut macs = [[0u128; REPS]; 2];
        for m in macs.iter_mut().flatten() {
            *m = u128::from_le_bytes(r.arr()?);
        }
        r.end()?;
        Ok(Self { tier, scope_tag, bus_port_commit, holder, proof, link, issuer_sig, holder_sig, macs })
    }
}

impl<'a> Pending<'a> {
    /// Prove a credential signed by a post-quantum `ML-DSA-65` issuer (`issuer_key`, `issuer_sig`
    /// under [`MLDSA_VC_CTX`]) via [`DovetailLinked`], with holder device signature
    /// `holder_signature` on `holder`.
    pub fn prove_dovetail(
        self,
        issuer_key: &Arc<MlDsaKeyData>,
        issuer_sig: &[u8],
        holder: HolderMessage,
        holder_signature: &[u8; 64],
        tier: BinZkProfile,
        rng: &mut XofRng,
    ) -> Result<DovetailPresentation, StandardVcError> {
        if self.request.scope == [0; 32] {
            return Err(StandardVcError::Statement("SVP2 carries a stable issuer signature field and requires a scoped presentation"));
        }
        holder.check_scope(&self.request.scope)?;
        if self.profile.issuer != mldsa65_issuer_pair(&issuer_key.pk.bytes) {
            return Err(StandardVcError::Credential("the profile's issuer pair does not match the ML-DSA-65 key"));
        }
        let digest = cred(holder.digest(&holder.challenge(self.profile.as_ref(), self.request.as_ref(), &self.outputs)?), "the holder's message does not carry the challenge")?;
        let (c, m) = (self.circuit, &self.circuit.map);
        let mut pub_io = c.pub_io(self.profile.as_ref(), self.request.as_ref(), &self.outputs, &digest)?;
        let masks: [[u128; REPS]; 2] = core::array::from_fn(|_| {
            core::array::from_fn(|_| {
                let mut b = [0u8; 16];
                rng.fill(&mut b);
                u128::from_le_bytes(b)
            })
        });
        let mut values = pub_io.clone();
        values[m.region(34)..m.region(35)].copy_from_slice(&words32(&self.witness_tag));
        values.extend(words32(&self.bus_salt));
        values.extend(masks.iter().flatten().flat_map(|&b| [b as u64, (b >> 64) as u64]));
        let before = self.profile.header.len() / 64 * 64;
        values.extend(c.text_inputs(
            m.doc,
            &self.profile.doc,
            &self.filled,
            &self.credential.doc,
            before,
            &self.profile.header[before..],
        ));
        let slot_base = m.region(6);
        for (i, (bytes, item)) in self.items.iter().enumerate() {
            let form = &self.request.claims[i].form;
            values.extend(c.text_inputs(m.item, form, item, bytes, 0, &[]));
            values.extend([self.slots[i] as u64, pub_io[slot_base + self.slots[i]]]);
            if !m.b64 {
                values.push(form.cbor_cell().map_or(0, |(_, width)| (width - item.gaps[0]) as u64));
            }
        }
        if values.len() != pub_io.len() + m.inputs {
            return Err(StandardVcError::Descriptor("the inputs are not this circuit's"));
        }
        let prove_err = |e: SlabCircuitError| StandardVcError::Prove(format!("{e:?}"));
        let witness = c.circuit.run(c.run, &values).map_err(prove_err)?;
        c.presentation_words(&self.outputs, &mut pub_io)?;
        let (h_r, h_s): ([u8; 32], [u8; 32]) = (
            holder_signature[..32].try_into().unwrap(),
            holder_signature[32..].try_into().unwrap(),
        );
        let dt_tier = dovetail_tier(tier);
        let p256 = p256_tier(tier);
        let mut blinder_seed = [0u8; 32];
        rng.fill(&mut blinder_seed);
        let mut holder_sig_seed = [0u8; 32];
        rng.fill(&mut holder_sig_seed);
        let issuer_pair = self.profile.issuer;
        let doc_e = self.e;
        let holder_xy = self.key;
        let mut second: Option<(DovetailPhase2, P256LinkedPhase2)> = None;
        let (proof, link) = prove_slab_circuit_linked(
            &c.circuit,
            &pub_io,
            &witness,
            &self.request.proof_context(),
            tier,
            Destination::Offchain,
            rng,
            |plan, root| {
                let (dt_c, p256_c) = dsig_field::par::join(
                    || {
                        DovetailLinked::commit_digest32(
                            dt_tier,
                            issuer_key,
                            MLDSA_VC_CTX,
                            &issuer_pair,
                            &doc_e,
                            issuer_sig,
                            &masks[0],
                            blinder_seed,
                        )
                        .map_err(|_| StandardVcError::Credential("the issuer's ML-DSA-65 signature does not verify"))
                    },
                    || {
                        let mut sig_rng = XofRng::from_seed(holder_sig_seed);
                        P256Linked::commit(
                            &holder_xy.0,
                            &holder_xy.1,
                            &digest,
                            &h_r,
                            &h_s,
                            &masks[1],
                            p256,
                            &mut sig_rng,
                        )
                        .map_err(|_| StandardVcError::Credential("the holder's signature does not verify"))
                    },
                );
                let p2_dt = dt_c?.draw_phase2(root);
                let p2_holder = p256_c?.draw_phase2(root);
                let links = [
                    (p2_dt.link_challenge(), *p2_dt.macs()),
                    (p2_holder.link_challenge(), *p2_holder.macs()),
                ];
                second = Some((p2_dt, p2_holder));
                Ok(c.link(plan, &links))
            },
        )
        .map_err(prove_err)??;
        let (p2_dt, p2_holder) = second.expect("the link was made");
        let macs = [*p2_dt.macs(), *p2_holder.macs()];
        let (dt_res, holder_res) = dsig_field::par::join(|| p2_dt.finish(), || p2_holder.finish());
        Ok(DovetailPresentation {
            tier,
            scope_tag: self.outputs.scope_tag,
            bus_port_commit: self.outputs.bus_port_commit,
            holder,
            proof,
            link,
            issuer_sig: dt_res.map_err(|e| StandardVcError::Prove(format!("mldsa65-dovetail: {e:?}")))?,
            holder_sig: holder_res.map_err(|e| StandardVcError::Prove(format!("holder signature: {e:?}")))?,
            macs,
        })
    }
}

/// Verify a post-quantum [`DovetailPresentation`] against `profile`, `issuer_key`, `request` and `tier`.
pub fn verify_dovetail(
    profile: &Profile,
    issuer_key: &Arc<MlDsaKeyData>,
    request: &Request,
    tier: BinZkProfile,
    p: &DovetailPresentation,
) -> Result<Outputs, StandardVcError> {
    if request.scope == [0; 32] {
        return Err(StandardVcError::Statement("SVP2 requires a scoped presentation"));
    }
    p.holder.check_scope(&request.scope)?;
    if profile.issuer != mldsa65_issuer_pair(&issuer_key.pk.bytes) {
        return Err(StandardVcError::Rejected("issuer", "profile issuer pair does not match ML-DSA-65 key".into()));
    }
    let c = StandardVcCircuit::for_scope(profile.format, request.scope == [0; 32])?;
    if p.tier != tier {
        return Err(StandardVcError::Rejected("tier", "not the tier asked for".into()));
    }
    let outputs = request.outputs(profile, p.scope_tag, p.bus_port_commit);
    let digest = p
        .holder
        .digest(&p.holder.challenge(profile, request, &outputs)?)
        .ok_or(StandardVcError::Rejected("holder", "the message does not carry the challenge".into()))?;
    let mut pub_io = c.pub_io(profile, request, &outputs, &digest)?;
    c.presentation_words(&outputs, &mut pub_io)?;
    let root = p.proof.opening.commitment_root();
    let ch0 = DovetailLinked::verify_digest32(
        dovetail_tier(tier),
        issuer_key,
        MLDSA_VC_CTX,
        &profile.issuer,
        root,
        &p.macs[0],
        &p.issuer_sig,
    )
    .map_err(|e| StandardVcError::Rejected("issuer mldsa65-dovetail", format!("{e:?}")))?;
    let ch1 = P256Linked::verify(root, &p.macs[1], p256_tier(tier), &p.holder_sig)
        .map_err(|e| StandardVcError::Rejected("holder signature", format!("{e:?}")))?;
    let links = [(ch0, p.macs[0]), (ch1, p.macs[1])];
    verify_slab_circuit_linked(
        &c.circuit,
        &pub_io,
        &request.proof_context(),
        tier,
        Destination::Offchain,
        &p.proof,
        &p.link,
        |plan| Ok::<_, StandardVcError>(c.link(plan, &links)),
    )
    .map_err(|e| StandardVcError::Rejected("circuit", format!("{e:?}")))??;
    Ok(outputs)
}

// ------------------------------------------------------------------------------------------------
// Post-Quantum Blinded-Challenge Dovetail `ML-DSA-65` Issuer Presentations (`SVP3`)
// ------------------------------------------------------------------------------------------------

/// How often a holder starts an `SVP3` showing again. A showing stops, before it has sent
/// anything, when one of its masked integers leaves its window: with probability below `2^-15`,
/// whatever the credential is ([`DovetailZkError::Restart`]).
const SVP3_ATTEMPTS: usize = 8;

/// One proved presentation whose issuer signed the document digest `e` with FIPS 204 `ML-DSA-65`
/// via [`DovetailZkBlindLinked`] (`MLDZ1`) and whose holder signed the session challenge with their
/// hardware device key (`P256Linked`).
///
/// The signature, `c_tilde` and `c = SampleInBall(c_tilde)` are cells of a hidden table, and every
/// message of the issuer proof is under a mask committed for that showing alone: it carries no
/// weight, projection or evaluation of the table. Two showings of one credential therefore share
/// nothing, and the presentation is admitted at every scope, `[0; 32]` (no tag) included.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DovetailBlindPresentation {
    pub tier: BinZkProfile,
    pub scope_tag: [u8; 32],
    pub bus_port_commit: [u8; 32],
    pub holder: HolderMessage,
    pub proof: SlabCircuitProof,
    pub link: LinkProof,
    pub issuer_sig: DovetailZkProof,
    pub holder_sig: P256LinkedProof,
    pub macs: [[u128; REPS]; 2],
}

impl DovetailBlindPresentation {
    const MAGIC: &'static [u8; 4] = b"SVP3";

    pub fn proof_bytes(&self) -> usize {
        self.proof.byte_len()
            + self.link.wire_len()
            + self.issuer_sig.to_bytes().len()
            + self.holder_sig.byte_len()
            + 2 * 16 * REPS
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = WireWriter::new();
        w.raw(Self::MAGIC);
        w.u8(self.tier.id());
        self.holder.put_wire(&mut w);
        w.blob(&self.proof.to_bytes());
        w.blob(&self.link.to_bytes());
        w.blob(&self.issuer_sig.to_bytes());
        w.blob(&self.holder_sig.to_bytes());
        self.macs.iter().flatten().for_each(|m| w.u128(*m));
        w.finish()
    }

    pub fn from_bytes(b: &[u8], scope_tag: [u8; 32], bus_port_commit: [u8; 32]) -> Result<Self, WireError> {
        const PROOF: usize = 1 << 21;
        let bad = WireError::Invalid;
        let mut r = WireReader::new(b.strip_prefix(Self::MAGIC).ok_or(bad("a blinded dovetail presentation"))?)?;
        let tier = BinZkProfile::from_id(r.u8()?).ok_or(bad("a proof profile"))?;
        let holder = HolderMessage::get_wire(&mut r)?;
        let proof = SlabCircuitProof::from_bytes(r.blob(PROOF)?).ok_or(bad("a circuit's proof"))?;
        let link = LinkProof::from_bytes(r.blob(PROOF)?).ok_or(bad("a link's proof"))?;
        let issuer_sig = DovetailZkProof::from_bytes(dovetail_tier(tier), r.blob(PROOF)?)
            .ok_or(bad("a blinded ML-DSA-65 dovetail proof"))?;
        let holder_sig = P256LinkedProof::from_bytes(r.blob(PROOF)?).ok_or(bad("a holder signature's proof"))?;
        let mut macs = [[0u128; REPS]; 2];
        for m in macs.iter_mut().flatten() {
            *m = u128::from_le_bytes(r.arr()?);
        }
        r.end()?;
        Ok(Self { tier, scope_tag, bus_port_commit, holder, proof, link, issuer_sig, holder_sig, macs })
    }
}

impl<'a> Pending<'a> {
    /// Prove a credential signed by a post-quantum `ML-DSA-65` issuer (`issuer_key`, `issuer_sig`
    /// under [`MLDSA_VC_CTX`]) via [`DovetailZkBlindLinked`] (`SVP3`) in zero knowledge, at any
    /// scope. `rng` is the showing's randomness and must be fresh for every showing.
    pub fn prove_dovetail_blind(
        self,
        issuer_key: &Arc<MlDsaKeyData>,
        issuer_sig: &[u8],
        holder: HolderMessage,
        holder_signature: &[u8; 64],
        tier: BinZkProfile,
        rng: &mut XofRng,
    ) -> Result<DovetailBlindPresentation, StandardVcError> {
        holder.check_scope(&self.request.scope)?;
        if self.profile.issuer != mldsa65_issuer_pair(&issuer_key.pk.bytes) {
            return Err(StandardVcError::Credential("the profile's issuer pair does not match the ML-DSA-65 key"));
        }
        let digest = cred(
            holder.digest(&holder.challenge(self.profile.as_ref(), self.request.as_ref(), &self.outputs)?),
            "the holder's message does not carry the challenge",
        )?;
        let (c, m) = (self.circuit, &self.circuit.map);
        let mut pub_io = c.pub_io(self.profile.as_ref(), self.request.as_ref(), &self.outputs, &digest)?;
        let masks: [[u128; REPS]; 2] = core::array::from_fn(|_| {
            core::array::from_fn(|_| {
                let mut b = [0u8; 16];
                rng.fill(&mut b);
                u128::from_le_bytes(b)
            })
        });
        let mut values = pub_io.clone();
        values[m.region(34)..m.region(35)].copy_from_slice(&words32(&self.witness_tag));
        values.extend(words32(&self.bus_salt));
        values.extend(masks.iter().flatten().flat_map(|&b| [b as u64, (b >> 64) as u64]));
        let before = self.profile.header.len() / 64 * 64;
        values.extend(c.text_inputs(
            m.doc,
            &self.profile.doc,
            &self.filled,
            &self.credential.doc,
            before,
            &self.profile.header[before..],
        ));
        let slot_base = m.region(6);
        for (i, (bytes, item)) in self.items.iter().enumerate() {
            let form = &self.request.claims[i].form;
            values.extend(c.text_inputs(m.item, form, item, bytes, 0, &[]));
            values.extend([self.slots[i] as u64, pub_io[slot_base + self.slots[i]]]);
            if !m.b64 {
                values.push(form.cbor_cell().map_or(0, |(_, width)| (width - item.gaps[0]) as u64));
            }
        }
        if values.len() != pub_io.len() + m.inputs {
            return Err(StandardVcError::Descriptor("the inputs are not this circuit's"));
        }
        let prove_err = |e: SlabCircuitError| StandardVcError::Prove(format!("{e:?}"));
        let witness = c.circuit.run(c.run, &values).map_err(prove_err)?;
        c.presentation_words(&self.outputs, &mut pub_io)?;
        let (h_r, h_s): ([u8; 32], [u8; 32]) = (
            holder_signature[..32].try_into().unwrap(),
            holder_signature[32..].try_into().unwrap(),
        );
        let dt_tier = dovetail_tier(tier);
        let p256 = p256_tier(tier);
        let issuer_pair = self.profile.issuer;
        let doc_e = self.e;
        let holder_xy = self.key;
        for _ in 0..SVP3_ATTEMPTS {
            let mut blinder_seed = [0u8; 32];
            rng.fill(&mut blinder_seed);
            let mut holder_sig_seed = [0u8; 32];
            rng.fill(&mut holder_sig_seed);
            let mut second: Option<(DovetailZkPhase2, P256LinkedPhase2)> = None;
            let (proof, link) = prove_slab_circuit_linked(
                &c.circuit,
                &pub_io,
                &witness,
                &self.request.proof_context(),
                tier,
                Destination::Offchain,
                rng,
                |plan, root| {
                    let (dt_c, p256_c) = dsig_field::par::join(
                        || {
                            DovetailZkBlindLinked::commit_digest32(
                                dt_tier,
                                issuer_key,
                                MLDSA_VC_CTX,
                                &issuer_pair,
                                &doc_e,
                                issuer_sig,
                                &masks[0],
                                blinder_seed,
                            )
                            .map_err(|_| StandardVcError::Credential("the issuer's ML-DSA-65 signature does not verify"))
                        },
                        || {
                            let mut sig_rng = XofRng::from_seed(holder_sig_seed);
                            P256Linked::commit(
                                &holder_xy.0,
                                &holder_xy.1,
                                &digest,
                                &h_r,
                                &h_s,
                                &masks[1],
                                p256,
                                &mut sig_rng,
                            )
                            .map_err(|_| StandardVcError::Credential("the holder's signature does not verify"))
                        },
                    );
                    let p2_dt = dt_c?.draw_phase2(root);
                    let p2_holder = p256_c?.draw_phase2(root);
                    let links = [
                        (p2_dt.link_challenge(), *p2_dt.macs()),
                        (p2_holder.link_challenge(), *p2_holder.macs()),
                    ];
                    second = Some((p2_dt, p2_holder));
                    Ok(c.link(plan, &links))
                },
            )
            .map_err(prove_err)??;
            let (p2_dt, p2_holder) = second.expect("the link was made");
            let macs = [*p2_dt.macs(), *p2_holder.macs()];
            let (dt_res, holder_res) = dsig_field::par::join(|| p2_dt.finish(), || p2_holder.finish());
            let issuer_sig = match dt_res {
                Ok(proof) => proof,
                // Nothing of this showing has left the prover: start it again with fresh randomness.
                Err(DovetailZkError::Restart) => continue,
                Err(e) => return Err(StandardVcError::Prove(format!("mldsa65-dovetail-zk: {e:?}"))),
            };
            return Ok(DovetailBlindPresentation {
                tier,
                scope_tag: self.outputs.scope_tag,
                bus_port_commit: self.outputs.bus_port_commit,
                holder,
                proof,
                link,
                issuer_sig,
                holder_sig: holder_res.map_err(|e| StandardVcError::Prove(format!("holder signature: {e:?}")))?,
                macs,
            });
        }
        Err(StandardVcError::Prove("mldsa65-dovetail-zk: every attempt stopped at a mask window".into()))
    }
}

/// Verify a post-quantum blinded-challenge [`DovetailBlindPresentation`] (`SVP3`) against
/// `profile`, `issuer_key`, `request` and `tier`.
pub fn verify_dovetail_blind(
    profile: &Profile,
    issuer_key: &Arc<MlDsaKeyData>,
    request: &Request,
    tier: BinZkProfile,
    p: &DovetailBlindPresentation,
) -> Result<Outputs, StandardVcError> {
    p.holder.check_scope(&request.scope)?;
    if profile.issuer != mldsa65_issuer_pair(&issuer_key.pk.bytes) {
        return Err(StandardVcError::Rejected("issuer", "profile issuer pair does not match ML-DSA-65 key".into()));
    }
    let c = StandardVcCircuit::for_scope(profile.format, request.scope == [0; 32])?;
    if p.tier != tier {
        return Err(StandardVcError::Rejected("tier", "not the tier asked for".into()));
    }
    let outputs = request.outputs(profile, p.scope_tag, p.bus_port_commit);
    let digest = p
        .holder
        .digest(&p.holder.challenge(profile, request, &outputs)?)
        .ok_or(StandardVcError::Rejected("holder", "the message does not carry the challenge".into()))?;
    let mut pub_io = c.pub_io(profile, request, &outputs, &digest)?;
    c.presentation_words(&outputs, &mut pub_io)?;
    let root = p.proof.opening.commitment_root();
    let ch0 = DovetailZkBlindLinked::verify_digest32(
        dovetail_tier(tier),
        issuer_key,
        MLDSA_VC_CTX,
        &profile.issuer,
        root,
        &p.macs[0],
        &p.issuer_sig,
    )
    .map_err(|e| StandardVcError::Rejected("issuer mldsa65-dovetail-zk", format!("{e:?}")))?;
    let ch1 = P256Linked::verify(root, &p.macs[1], p256_tier(tier), &p.holder_sig)
        .map_err(|e| StandardVcError::Rejected("holder signature", format!("{e:?}")))?;
    let links = [(ch0, p.macs[0]), (ch1, p.macs[1])];
    verify_slab_circuit_linked(
        &c.circuit,
        &pub_io,
        &request.proof_context(),
        tier,
        Destination::Offchain,
        &p.proof,
        &p.link,
        |plan| Ok::<_, StandardVcError>(c.link(plan, &links)),
    )
    .map_err(|e| StandardVcError::Rejected("circuit", format!("{e:?}")))??;
    Ok(outputs)
}

// ------------------------------------------------------------------------------------------------
// Wire Codecs for Worker / WASM Prover Jobs
// ------------------------------------------------------------------------------------------------

impl HolderMessage {
    pub fn put_wire(&self, w: &mut WireWriter) {
        match self {
            HolderMessage::KeyBindingJwt { aud, iat } => {
                w.u8(0);
                w.blob(aud.as_bytes());
                w.u64(*iat);
            }
            HolderMessage::WebAuthn { rp_id, origin, authenticator_data, client_data_json } => {
                w.u8(1);
                for b in [rp_id.as_bytes(), origin.as_bytes(), authenticator_data, client_data_json] {
                    w.blob(b);
                }
            }
            HolderMessage::MdocDevice { doc_type } => {
                w.u8(2);
                w.blob(doc_type.as_bytes());
            }
            HolderMessage::DcApiMdoc { origin, handover, doc_type } => {
                w.u8(3);
                w.blob(origin.as_bytes());
                match handover {
                    Handover::OpenId4Vp { thumbprint: None } => w.u8(0),
                    Handover::OpenId4Vp { thumbprint: Some(t) } => {
                        w.u8(1);
                        w.raw(t);
                    }
                    Handover::IsoMdoc { x, y } => {
                        w.u8(2);
                        w.raw(x);
                        w.raw(y);
                    }
                }
                w.blob(doc_type.as_bytes());
            }
            HolderMessage::PrivateSdJwt { origin, template } => {
                w.u8(5);
                w.blob(origin.as_bytes());
                w.blob(template.as_bytes());
            }
            HolderMessage::DcApiSdJwt { origin, signed } => {
                w.u8(4);
                w.blob(origin.as_bytes());
                w.blob(signed.as_bytes());
            }
        }
    }

    pub fn get_wire(r: &mut WireReader<'_>) -> Result<Self, WireError> {
        const TEXT: usize = 1 << 12;
        let bad = WireError::Invalid;
        let text = |r: &mut WireReader<'_>| String::from_utf8(r.blob(TEXT)?.to_vec()).map_err(|_| bad("a text"));
        match r.u8()? {
            0 => Ok(HolderMessage::KeyBindingJwt { aud: text(r)?, iat: r.u64()? }),
            1 => Ok(HolderMessage::WebAuthn {
                rp_id: text(r)?,
                origin: text(r)?,
                authenticator_data: r.blob(TEXT)?.to_vec(),
                client_data_json: r.blob(TEXT)?.to_vec(),
            }),
            2 => Ok(HolderMessage::MdocDevice { doc_type: text(r)? }),
            3 => {
                let origin = text(r)?;
                let handover = match r.u8()? {
                    0 => Handover::OpenId4Vp { thumbprint: None },
                    1 => Handover::OpenId4Vp { thumbprint: Some(r.arr()?) },
                    2 => Handover::IsoMdoc { x: r.arr()?, y: r.arr()? },
                    _ => return Err(bad("a handover")),
                };
                Ok(HolderMessage::DcApiMdoc { origin, handover, doc_type: text(r)? })
            }
            5 => Ok(HolderMessage::PrivateSdJwt { origin: text(r)?, template: text(r)? }),
            4 => Ok(HolderMessage::DcApiSdJwt { origin: text(r)?, signed: text(r)? }),
            _ => Err(bad("a holder's message")),
        }
    }
}

impl Form {
    pub fn put_wire(&self, w: &mut WireWriter) {
        w.u32(self.cells.len() as u32);
        for (c, name) in &self.cells {
            match *c {
                Cell::Lit(b) => {
                    w.u8(0);
                    w.u8(b);
                }
                Cell::Text { width, any } => {
                    w.u8(1 + u8::from(any));
                    w.u32(width as u32);
                }
                Cell::Digits { width, any } => {
                    w.u8(3 + u8::from(any));
                    w.u32(width as u32);
                }
                Cell::Raw { width } => {
                    w.u8(5);
                    w.u32(width as u32);
                }
                Cell::CborText { width } => {
                    w.u8(6);
                    w.u32(width as u32);
                }
            }
            w.flag(name.is_some());
            if let Some(n) = name {
                w.blob(n.as_bytes());
            }
        }
    }

    pub fn get_wire(r: &mut WireReader<'_>) -> Result<Self, WireError> {
        let count = r.count(2, 1 << 14)?;
        let mut cells = Vec::with_capacity(count);
        let mut width = 0usize;
        for _ in 0..count {
            let cell = match r.u8()? {
                0 => Cell::Lit(r.u8()?),
                1 => Cell::Text { width: r.u32()? as usize, any: false },
                2 => Cell::Text { width: r.u32()? as usize, any: true },
                3 => Cell::Digits { width: r.u32()? as usize, any: false },
                4 => Cell::Digits { width: r.u32()? as usize, any: true },
                5 => Cell::Raw { width: r.u32()? as usize },
                6 => Cell::CborText { width: r.u32()? as usize },
                _ => return Err(WireError::Invalid("a form cell")),
            };
            width = width.checked_add(cell.width()).filter(|&n| n <= 4096).ok_or(WireError::Limit("padded form width"))?;
            let name = if r.flag()? {
                Some(String::from_utf8(r.blob(256)?.to_vec()).map_err(|_| WireError::Invalid("a cell name"))?)
            } else {
                None
            };
            cells.push((cell, name));
        }
        Ok(Form { cells })
    }
}

impl Num {
    pub fn put_wire(&self, w: &mut WireWriter) {
        w.u32(self.off as u32);
        w.u64(self.lo);
        w.u64(self.hi);
        w.u32(self.digits.len() as u32);
        for &d in &self.digits {
            w.u8(u8::from(d));
        }
    }

    pub fn get_wire(r: &mut WireReader<'_>) -> Result<Self, WireError> {
        let off = r.u32()? as usize;
        let (lo, hi) = (r.u64()?, r.u64()?);
        let n = r.count(1, NUM_WINDOW)?;
        let mut digits = Vec::with_capacity(n);
        for _ in 0..n {
            digits.push(r.u8()? != 0);
        }
        Ok(Num { off, digits, lo, hi })
    }
}

impl Profile {
    pub fn put_wire(&self, w: &mut WireWriter) {
        w.u8(match self.format {
            Format::SdJwt => 0,
            Format::Mdl => 1,
        });
        w.raw(&self.issuer.0);
        w.raw(&self.issuer.1);
        w.blob(&self.header);
        self.doc.put_wire(w);
        w.u32(self.digests.len() as u32);
        for d in &self.digests {
            w.blob(d.as_bytes());
        }
        w.blob(self.key_x.as_bytes());
        w.blob(self.key_y.as_bytes());
    }

    pub fn get_wire(r: &mut WireReader<'_>) -> Result<Self, WireError> {
        let format = match r.u8()? {
            0 => Format::SdJwt,
            1 => Format::Mdl,
            _ => return Err(WireError::Invalid("a standard credential format")),
        };
        let issuer = (r.arr()?, r.arr()?);
        let header = r.blob(1 << 14)?.to_vec();
        let doc = Form::get_wire(r)?;
        let n = r.count(4, SLOTS)?;
        let text = |r: &mut WireReader<'_>| {
            String::from_utf8(r.blob(256)?.to_vec()).map_err(|_| WireError::Invalid("a cell name"))
        };
        let mut digests = Vec::with_capacity(n);
        for _ in 0..n {
            digests.push(text(r)?);
        }
        let key_x = text(r)?;
        let key_y = text(r)?;
        Ok(Profile { format, issuer, header, doc, digests, key_x, key_y })
    }
}

impl Request {
    pub fn put_wire(&self, w: &mut WireWriter) {
        for c in &self.claims {
            c.form.put_wire(w);
            c.num.put_wire(w);
        }
        for n in &self.nums {
            n.put_wire(w);
        }
        w.blob(self.salt.as_bytes());
        w.u64(self.issuer_epoch);
        w.raw(&self.scope);
        w.raw(&self.leaf_holder);
        w.u64(self.eff_budget);
        w.u64(self.eff_ops);
        w.u64(self.bus_schema);
        w.blob(&self.context);
    }

    pub fn get_wire(r: &mut WireReader<'_>) -> Result<Self, WireError> {
        let claim = |r: &mut WireReader<'_>| Ok(Claim { form: Form::get_wire(r)?, num: Num::get_wire(r)? });
        let claims = [claim(r)?, claim(r)?];
        let nums = [Num::get_wire(r)?, Num::get_wire(r)?, Num::get_wire(r)?];
        let salt = String::from_utf8(r.blob(256)?.to_vec()).map_err(|_| WireError::Invalid("a salt cell"))?;
        let issuer_epoch = r.u64()?;
        let scope = r.arr()?;
        let leaf_holder = r.arr()?;
        let (eff_budget, eff_ops, bus_schema) = (r.u64()?, r.u64()?, r.u64()?);
        let context = r.blob(1 << 14)?.to_vec();
        Ok(Request {
            claims,
            nums,
            salt,
            issuer_epoch,
            scope,
            leaf_holder,
            eff_budget,
            eff_ops,
            bus_schema,
            context,
        })
    }
}
