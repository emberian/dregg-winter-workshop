//! The TLS 1.3 key schedule (RFC 8446 §7.1) for `TLS_CHACHA20_POLY1305_SHA256`, as far as a
//! record proof needs it, and the opening of the server's handshake flight.
//!
//! A record's key and IV are not the prover's to choose. They are
//!
//! ```text
//! handshake_secret
//!   ├─ Derive-Secret(., "s hs traffic", H(ClientHello..ServerHello))      = SHTS   (opened)
//!   └─ Derive-Secret(., "derived", H(""))
//!        └─ HKDF-Extract(salt = ., ikm = 0^32)                            = master_secret
//!             └─ Derive-Secret(., "{c,s} ap traffic", H(ClientHello..server Finished))
//!                  ├─ HKDF-Expand-Label(., "key", "", 32)                 = write_key
//!                  └─ HKDF-Expand-Label(., "iv", "", 12)                  = write_iv
//! nonce(seq) = write_iv XOR (0^4 || be64(seq))
//! ```
//!
//! and [`crate::schedule_circuit`] proves exactly this chain, twenty SHA-256 compressions, inside
//! the record's proof with `handshake_secret` as the only hidden input. The public anchor is the
//! server handshake traffic secret (`SHTS`). It protects nothing the client sends and nothing the
//! application sends: it keys only the server's `EncryptedExtensions`, `Certificate`,
//! `CertificateVerify` and `Finished`. Opening it lets a notary read that flight and check the
//! certificate and both MACs natively ([`open_server_handshake_flight`]), with no constraint
//! spent on X.509.
//!
//! What the chain gives. `SHTS` is `HMAC-SHA256(handshake_secret, label)`, so a second
//! `handshake_secret` for the same `SHTS` is a second preimage of `HMAC-SHA256`. Given `SHTS` and
//! the two transcript hashes, the write key, the IV and every record nonce are therefore fixed
//! before the prover sees a ciphertext: there is no second key to search for and no nonce to
//! choose. What it does not give: the client knows the derived keys, so once the handshake is
//! done it can encrypt records of its own. That a record was on the wire from the server is
//! still the notary's word ([`crate::session`]).

use dsig_realcrypto::sha256::{hmac_sha256, sha256};

use crate::ZkTlsError;
use crate::aead::{chacha20_poly1305_encrypt, chacha20_xor};

/// `TLS_CHACHA20_POLY1305_SHA256` (RFC 8446 §B.4), the one cipher suite proved here.
pub const TLS13_CHACHA20_POLY1305_SHA256: u16 = 0x1303;

/// The `ServerHello.random` that marks a `HelloRetryRequest` (RFC 8446 §4.1.3).
const HELLO_RETRY_REQUEST_RANDOM: [u8; 32] = [
    0xCF, 0x21, 0xAD, 0x74, 0xE5, 0x9A, 0x61, 0x11, 0xBE, 0x1D, 0x8C, 0x02, 0x1E, 0x65, 0xB8, 0x91, 0xC2, 0xA2, 0x11,
    0x16, 0x7A, 0xBB, 0x8C, 0x5E, 0x07, 0x9E, 0x09, 0xE2, 0xC8, 0xA8, 0x33, 0x9C,
];

const HS_CLIENT_HELLO: u8 = 1;
const HS_SERVER_HELLO: u8 = 2;
const HS_ENCRYPTED_EXTENSIONS: u8 = 8;
const HS_CERTIFICATE: u8 = 11;
const HS_CERTIFICATE_VERIFY: u8 = 15;
const HS_FINISHED: u8 = 20;
const CONTENT_TYPE_HANDSHAKE: u8 = 0x16;

fn handshake<T>(why: &str) -> Result<T, ZkTlsError> {
    Err(ZkTlsError::Handshake(why.into()))
}

/// Whose application records a key belongs to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tls13Direction {
    /// `client_application_traffic_secret_0`: the request.
    Client,
    /// `server_application_traffic_secret_0`: the response.
    Server,
}

impl Tls13Direction {
    pub(crate) fn application_label(self) -> &'static [u8] {
        match self {
            Tls13Direction::Client => b"c ap traffic",
            Tls13Direction::Server => b"s ap traffic",
        }
    }

    pub(crate) fn tag(self) -> u8 {
        match self {
            Tls13Direction::Client => 0,
            Tls13Direction::Server => 1,
        }
    }
}

/// The public facts that fix one record's key and nonce.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tls13KeyBinding {
    pub direction: Tls13Direction,
    /// `Transcript-Hash(ClientHello..ServerHello)`.
    pub hello_hash: [u8; 32],
    /// `Transcript-Hash(ClientHello..server Finished)`.
    pub handshake_hash: [u8; 32],
    /// The opened `server_handshake_traffic_secret`.
    pub server_handshake_traffic_secret: [u8; 32],
    /// The record's sequence number under its application traffic key.
    pub record_seq: u64,
}

impl Tls13KeyBinding {
    /// The binding's bytes in a proof statement.
    pub(crate) fn statement_bytes(&self) -> [u8; 105] {
        let mut out = [0u8; 105];
        out[0] = self.direction.tag();
        out[1..33].copy_from_slice(&self.hello_hash);
        out[33..65].copy_from_slice(&self.handshake_hash);
        out[65..97].copy_from_slice(&self.server_handshake_traffic_secret);
        out[97..105].copy_from_slice(&self.record_seq.to_le_bytes());
        out
    }
}

/// The `HkdfLabel` of RFC 8446 §7.1 followed by the `0x01` block counter of a one-block
/// `HKDF-Expand`: the message whose `HMAC` under the secret is the first 32 output bytes.
pub(crate) fn hkdf_label_message(out_len: u16, label: &[u8], context: &[u8]) -> Vec<u8> {
    let mut m = Vec::with_capacity(11 + label.len() + context.len());
    m.extend_from_slice(&out_len.to_be_bytes());
    m.push((6 + label.len()) as u8);
    m.extend_from_slice(b"tls13 ");
    m.extend_from_slice(label);
    m.push(context.len() as u8);
    m.extend_from_slice(context);
    m.push(0x01);
    m
}

/// `HKDF-Expand-Label(secret, label, context, out_len)` for `out_len <= 32`: the whole first
/// block; the caller truncates.
pub fn hkdf_expand_label(secret: &[u8; 32], label: &[u8], context: &[u8], out_len: u16) -> [u8; 32] {
    assert!(out_len <= 32 && label.len() <= 249 && context.len() <= 255);
    hmac_sha256(secret, &hkdf_label_message(out_len, label, context))
}

/// `server_handshake_traffic_secret` from the handshake secret and the hello transcript hash.
pub fn server_handshake_traffic_secret(handshake_secret: &[u8; 32], hello_hash: &[u8; 32]) -> [u8; 32] {
    hkdf_expand_label(handshake_secret, b"s hs traffic", hello_hash, 32)
}

/// `{client,server}_application_traffic_secret_0`.
pub fn application_traffic_secret(
    handshake_secret: &[u8; 32],
    direction: Tls13Direction,
    handshake_hash: &[u8; 32],
) -> [u8; 32] {
    let derived = hkdf_expand_label(handshake_secret, b"derived", &sha256(b""), 32);
    let master_secret = hmac_sha256(&derived, &[0u8; 32]);
    hkdf_expand_label(&master_secret, direction.application_label(), handshake_hash, 32)
}

/// The `ChaCha20-Poly1305` write key and IV of a traffic secret (RFC 8446 §7.3).
pub fn traffic_key_and_iv(traffic_secret: &[u8; 32]) -> ([u8; 32], [u8; 12]) {
    let key = hkdf_expand_label(traffic_secret, b"key", b"", 32);
    let iv = hkdf_expand_label(traffic_secret, b"iv", b"", 12);
    (key, iv[..12].try_into().unwrap())
}

/// The per-record nonce of RFC 8446 §5.3: the IV XOR the big-endian sequence number.
pub fn record_nonce(write_iv: &[u8; 12], record_seq: u64) -> [u8; 12] {
    let mut nonce = *write_iv;
    for (n, s) in nonce[4..].iter_mut().zip(record_seq.to_be_bytes()) {
        *n ^= s;
    }
    nonce
}

/// The key and nonce a binding fixes, for the holder of the handshake secret.
pub fn derive_record_key_and_nonce(
    handshake_secret: &[u8; 32],
    binding: &Tls13KeyBinding,
) -> Result<([u8; 32], [u8; 12]), ZkTlsError> {
    if server_handshake_traffic_secret(handshake_secret, &binding.hello_hash) != binding.server_handshake_traffic_secret {
        return Err(ZkTlsError::Witness(
            "the handshake secret does not derive the opened server handshake traffic secret".into(),
        ));
    }
    let secret = application_traffic_secret(handshake_secret, binding.direction, &binding.handshake_hash);
    let (key, iv) = traffic_key_and_iv(&secret);
    Ok((key, record_nonce(&iv, binding.record_seq)))
}

/// One `TLSCiphertext` of the server's handshake flight as it crossed the wire: the five-byte
/// record header's length is implied, `ciphertext` excludes the tag.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WireRecord {
    pub ciphertext: Vec<u8>,
    pub tag: [u8; 16],
}

/// What a certificate verifier needs to decide whether the server's flight is by the named host:
/// the chain as sent, and the `CertificateVerify` signature with the exact bytes it covers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ServerCertificateEvidence {
    /// The server name the `ClientHello` asked for.
    pub sni_hostname: Vec<u8>,
    /// The DER certificates of the `Certificate` message, leaf first.
    pub certificate_chain: Vec<Vec<u8>>,
    /// The `SignatureScheme` of `CertificateVerify` (RFC 8446 §4.2.3).
    pub signature_scheme: u16,
    pub signature: Vec<u8>,
    /// `0x20 * 64 || "TLS 1.3, server CertificateVerify" || 0x00 || Transcript-Hash(ClientHello..Certificate)`:
    /// what the leaf key must have signed.
    pub signed_content: Vec<u8>,
}

/// The result of opening a server handshake flight under `SHTS`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ServerHandshakeOpening {
    pub hello_hash: [u8; 32],
    pub handshake_hash: [u8; 32],
    /// Still to be checked by the caller against its trust anchors, the clock and the host name.
    pub certificate: ServerCertificateEvidence,
}

struct Cursor<'a> {
    bytes: &'a [u8],
}

impl<'a> Cursor<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], ZkTlsError> {
        if self.bytes.len() < n {
            return handshake("a handshake message is truncated");
        }
        let (head, rest) = self.bytes.split_at(n);
        self.bytes = rest;
        Ok(head)
    }

    fn u8(&mut self) -> Result<usize, ZkTlsError> {
        Ok(self.take(1)?[0] as usize)
    }

    fn u16(&mut self) -> Result<usize, ZkTlsError> {
        let b = self.take(2)?;
        Ok(((b[0] as usize) << 8) | b[1] as usize)
    }

    fn u24(&mut self) -> Result<usize, ZkTlsError> {
        let b = self.take(3)?;
        Ok(((b[0] as usize) << 16) | ((b[1] as usize) << 8) | b[2] as usize)
    }

    fn vec8(&mut self) -> Result<&'a [u8], ZkTlsError> {
        let n = self.u8()?;
        self.take(n)
    }

    fn vec16(&mut self) -> Result<&'a [u8], ZkTlsError> {
        let n = self.u16()?;
        self.take(n)
    }

    fn vec24(&mut self) -> Result<&'a [u8], ZkTlsError> {
        let n = self.u24()?;
        self.take(n)
    }

    fn done(&self) -> bool {
        self.bytes.is_empty()
    }
}

/// The body of one whole handshake message of the given type, with nothing after it.
fn sole_handshake_body(message: &[u8], msg_type: u8) -> Result<&[u8], ZkTlsError> {
    let mut c = Cursor { bytes: message };
    if c.u8()? != msg_type as usize {
        return handshake("a handshake message is not of the expected type");
    }
    let body = c.vec24()?;
    if !c.done() {
        return handshake("bytes follow a handshake message");
    }
    Ok(body)
}

/// The one extension of the given type in an extension block; duplicates are refused.
fn find_extension<'a>(mut extensions: Cursor<'a>, wanted: usize) -> Result<Option<&'a [u8]>, ZkTlsError> {
    let mut found = None;
    let mut seen = Vec::new();
    while !extensions.done() {
        let ty = extensions.u16()?;
        let body = extensions.vec16()?;
        if seen.contains(&ty) {
            return handshake("a hello repeats an extension");
        }
        seen.push(ty);
        if ty == wanted {
            found = Some(body);
        }
    }
    Ok(found)
}

/// The `server_name` a `ClientHello` handshake message asks for (RFC 6066 §3).
pub fn client_hello_server_name(client_hello: &[u8]) -> Result<Vec<u8>, ZkTlsError> {
    let mut c = Cursor { bytes: sole_handshake_body(client_hello, HS_CLIENT_HELLO)? };
    c.take(2 + 32)?;
    c.vec8()?;
    c.vec16()?;
    c.vec8()?;
    let extensions = Cursor { bytes: c.vec16()? };
    if !c.done() {
        return handshake("bytes follow the ClientHello extensions");
    }
    let Some(body) = find_extension(extensions, 0)? else {
        return handshake("the ClientHello names no server");
    };
    let mut list = Cursor { bytes: body };
    let mut names = Cursor { bytes: list.vec16()? };
    if !list.done() || names.u8()? != 0 {
        return handshake("the server_name extension is not one host_name");
    }
    let name = names.vec16()?;
    if !names.done() || name.is_empty() {
        return handshake("the server_name extension is not one host_name");
    }
    Ok(name.to_vec())
}

/// Check that a `ServerHello` handshake message selects TLS 1.3 with
/// `TLS_CHACHA20_POLY1305_SHA256`, is not a `HelloRetryRequest`, and resumes no pre-shared key.
pub fn check_server_hello(server_hello: &[u8]) -> Result<(), ZkTlsError> {
    let mut c = Cursor { bytes: sole_handshake_body(server_hello, HS_SERVER_HELLO)? };
    c.take(2)?;
    if c.take(32)? == HELLO_RETRY_REQUEST_RANDOM {
        return handshake("a HelloRetryRequest handshake is not supported");
    }
    c.vec8()?;
    if c.u16()? != TLS13_CHACHA20_POLY1305_SHA256 as usize {
        return handshake("the server did not select TLS_CHACHA20_POLY1305_SHA256");
    }
    if c.u8()? != 0 {
        return handshake("the ServerHello selects a compression method");
    }
    let extensions = c.vec16()?;
    if !c.done() {
        return handshake("bytes follow the ServerHello extensions");
    }
    if find_extension(Cursor { bytes: extensions }, 43)? != Some(&[0x03, 0x04][..]) {
        return handshake("the ServerHello does not select TLS 1.3");
    }
    if find_extension(Cursor { bytes: extensions }, 41)?.is_some() {
        return handshake("a pre-shared-key handshake carries no certificate");
    }
    Ok(())
}

/// The `key_share` a `ServerHello` handshake message carries (RFC 8446 §4.2.8): the named group
/// and the server's key exchange value.
pub fn server_hello_key_share(server_hello: &[u8]) -> Result<(u16, Vec<u8>), ZkTlsError> {
    check_server_hello(server_hello)?;
    let mut c = Cursor { bytes: sole_handshake_body(server_hello, HS_SERVER_HELLO)? };
    c.take(2 + 32)?;
    c.vec8()?;
    c.take(3)?;
    let Some(body) = find_extension(Cursor { bytes: c.vec16()? }, 51)? else {
        return handshake("the ServerHello carries no key share");
    };
    let mut share = Cursor { bytes: body };
    let group = share.u16()? as u16;
    let key_exchange = share.vec16()?;
    if !share.done() {
        return handshake("bytes follow the ServerHello key share");
    }
    Ok((group, key_exchange.to_vec()))
}

/// Remove the RFC 8446 §5.4 padding of a record's inner plaintext: the zero bytes after the
/// content type. Returns the content and its type.
pub fn split_inner_plaintext(inner_plaintext: &[u8]) -> Result<(&[u8], u8), ZkTlsError> {
    match inner_plaintext.iter().rposition(|&b| b != 0) {
        Some(at) => Ok((&inner_plaintext[..at], inner_plaintext[at])),
        None => handshake("a record's inner plaintext carries no content type"),
    }
}

/// The next message of a flight of `total` bytes, which must be of type `expected`: its end
/// offset in the flight and its body.
fn next_flight_message<'a>(c: &mut Cursor<'a>, total: usize, expected: u8) -> Result<(usize, &'a [u8]), ZkTlsError> {
    if c.u8()? != expected as usize {
        return handshake("the server flight is not EncryptedExtensions, Certificate, CertificateVerify, Finished");
    }
    let body = c.vec24()?;
    Ok((total - c.bytes.len(), body))
}

/// Open the server's encrypted handshake flight under the opened `server_handshake_traffic_secret`
/// and check everything about it that needs no trust anchor:
///
/// * `client_hello` and `server_hello` (whole handshake messages, as on the wire) select TLS 1.3
///   with `TLS_CHACHA20_POLY1305_SHA256`, without `HelloRetryRequest` or a pre-shared key;
/// * every record of `flight` authenticates under the handshake key and nonce that `SHTS` derives
///   and carries handshake content;
/// * the flight is exactly `EncryptedExtensions`, `Certificate`, `CertificateVerify`, `Finished`
///   (no client-certificate request, no compressed certificate);
/// * the server's `Finished` is the `HMAC` of the transcript under `SHTS`'s finished key.
///
/// Returns both transcript hashes and the certificate evidence. The caller must still verify the
/// chain for the host name and the `CertificateVerify` signature over `signed_content`; until it
/// has, the flight is authenticated by nobody.
pub fn open_server_handshake_flight(
    client_hello: &[u8],
    server_hello: &[u8],
    flight: &[WireRecord],
    shts: &[u8; 32],
) -> Result<ServerHandshakeOpening, ZkTlsError> {
    let sni_hostname = client_hello_server_name(client_hello)?;
    check_server_hello(server_hello)?;
    let mut transcript = Vec::with_capacity(client_hello.len() + server_hello.len() + 4096);
    transcript.extend_from_slice(client_hello);
    transcript.extend_from_slice(server_hello);
    let hello_hash = sha256(&transcript);

    let (key, iv) = traffic_key_and_iv(shts);
    let mut messages = Vec::new();
    for (seq, record) in flight.iter().enumerate() {
        let aad = crate::tls13_record_aad(record.ciphertext.len())?;
        let nonce = record_nonce(&iv, seq as u64);
        let inner = chacha20_xor(&key, 1, &nonce, &record.ciphertext);
        let (ciphertext, tag) = chacha20_poly1305_encrypt(&key, &nonce, &aad, &inner);
        if ciphertext != record.ciphertext || tag != record.tag {
            return handshake("a handshake record does not authenticate under the opened secret");
        }
        let (content, content_type) = split_inner_plaintext(&inner)?;
        if content_type != CONTENT_TYPE_HANDSHAKE {
            return handshake("a record of the server flight is not handshake content");
        }
        messages.extend_from_slice(content);
    }

    let mut c = Cursor { bytes: &messages };
    next_flight_message(&mut c, messages.len(), HS_ENCRYPTED_EXTENSIONS)?;
    let (certificate_end, certificate) = next_flight_message(&mut c, messages.len(), HS_CERTIFICATE)?;
    let (verify_end, verify) = next_flight_message(&mut c, messages.len(), HS_CERTIFICATE_VERIFY)?;
    let (finished_end, finished) = next_flight_message(&mut c, messages.len(), HS_FINISHED)?;
    if finished_end != messages.len() {
        return handshake("bytes follow the server Finished");
    }

    let mut cert = Cursor { bytes: certificate };
    if !cert.vec8()?.is_empty() {
        return handshake("a server Certificate carries a request context");
    }
    let mut entries = Cursor { bytes: cert.vec24()? };
    if !cert.done() {
        return handshake("bytes follow the certificate list");
    }
    let mut certificate_chain = Vec::new();
    while !entries.done() {
        certificate_chain.push(entries.vec24()?.to_vec());
        entries.vec16()?;
    }
    if certificate_chain.is_empty() || certificate_chain[0].is_empty() {
        return handshake("the server sent no certificate");
    }

    let mut cv = Cursor { bytes: verify };
    let signature_scheme = cv.u16()? as u16;
    let signature = cv.vec16()?.to_vec();
    if !cv.done() {
        return handshake("bytes follow the CertificateVerify signature");
    }

    let hash_through = |end: usize| {
        let mut t = transcript.clone();
        t.extend_from_slice(&messages[..end]);
        sha256(&t)
    };
    let mut signed_content = vec![0x20u8; 64];
    signed_content.extend_from_slice(b"TLS 1.3, server CertificateVerify");
    signed_content.push(0);
    signed_content.extend_from_slice(&hash_through(certificate_end));

    let finished_key = hkdf_expand_label(shts, b"finished", b"", 32);
    if finished != hmac_sha256(&finished_key, &hash_through(verify_end)) {
        return handshake("the server Finished does not match the transcript");
    }
    Ok(ServerHandshakeOpening {
        hello_hash,
        handshake_hash: hash_through(finished_end),
        certificate: ServerCertificateEvidence { sni_hostname, certificate_chain, signature_scheme, signature, signed_content },
    })
}

/// `ecdsa_secp256r1_sha256` (RFC 8446 §4.2.3).
pub const SIG_ECDSA_SECP256R1_SHA256: u16 = 0x0403;
/// `ecdsa_secp384r1_sha384`.
pub const SIG_ECDSA_SECP384R1_SHA384: u16 = 0x0503;
/// `rsa_pss_rsae_sha256`, `rsa_pss_rsae_sha384`, `rsa_pss_rsae_sha512`.
pub const SIG_RSA_PSS_RSAE_SHA256: u16 = 0x0804;
pub const SIG_RSA_PSS_RSAE_SHA384: u16 = 0x0805;
pub const SIG_RSA_PSS_RSAE_SHA512: u16 = 0x0806;
/// `ed25519`.
pub const SIG_ED25519: u16 = 0x0807;

const OID_EC_PUBLIC_KEY: &str = "1.2.840.10045.2.1";
const OID_RSA_ENCRYPTION: &str = "1.2.840.113549.1.1.1";
const OID_ED25519: &str = "1.3.101.112";
/// Smallest RSA modulus a `CertificateVerify` is accepted under (2048 bits).
const MIN_RSA_MODULUS_BYTES: usize = 256;

/// What a notary trusts a server's certificate chain to: its root certificates, and its clock.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ServerTrust {
    /// DER root certificates. A chain is accepted when some prefix of it ends in one of them, or
    /// when one of them issued the last certificate of that prefix.
    pub anchors: Vec<Vec<u8>>,
    /// Every certificate of the chain must be valid at this time.
    pub now_unix_s: i64,
}

/// The one certificate policy a notary entry point accepts.
///
/// The variants are private and every constructor is a real verifier, so no production caller
/// can hand a notary an accept-anything predicate (`|_| true` does not type-check where a
/// `CertPinPolicy` is expected). Both checks run at the time the caller supplies, which for a
/// notary is its own clock.
///
/// * [`CertPinPolicy::pinned_webpki_roots`]: the full WebPKI server-authentication check of
///   [`verify_server_certificate`] against pinned DER roots.
/// * [`CertPinPolicy::pinned_spki_sha256`]: the leaf's `SubjectPublicKeyInfo` (DER) hashes under
///   SHA-256 to a pinned value. The key is trusted directly, so no chain is built; everything
///   else about the leaf is checked as for the WebPKI (validity, no CA, `digitalSignature`,
///   `serverAuth`, no unhandled critical extension, a `subjectAltName` for the server name, and
///   the `CertificateVerify` signature under that key).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CertPinPolicy(CertPin);

#[derive(Clone, Debug, PartialEq, Eq)]
enum CertPin {
    WebPkiRoots(Vec<Vec<u8>>),
    SpkiSha256(Vec<[u8; 32]>),
}

impl CertPinPolicy {
    /// Pin these DER root certificates. Refuses an empty set and any root that does not parse.
    pub fn pinned_webpki_roots(anchors: Vec<Vec<u8>>) -> Result<Self, ZkTlsError> {
        if anchors.is_empty() {
            return certificate("a WebPKI pin policy needs at least one root");
        }
        for anchor in &anchors {
            tee_verify_core::x509_chain::parse_cert(anchor)
                .map_err(|e| ZkTlsError::Handshake(format!("a pinned root does not parse: {e}")))?;
        }
        Ok(Self(CertPin::WebPkiRoots(anchors)))
    }

    /// Pin these SHA-256 hashes of leaf `SubjectPublicKeyInfo` DER. Refuses an empty set.
    pub fn pinned_spki_sha256(pins: Vec<[u8; 32]>) -> Result<Self, ZkTlsError> {
        if pins.is_empty() {
            return certificate("an SPKI pin policy needs at least one pin");
        }
        Ok(Self(CertPin::SpkiSha256(pins)))
    }

    /// Check the server's certificate evidence under this policy at `now_unix_s`.
    pub fn verify(&self, evidence: &ServerCertificateEvidence, now_unix_s: i64) -> Result<(), ZkTlsError> {
        match &self.0 {
            CertPin::WebPkiRoots(anchors) => {
                verify_server_certificate(evidence, &ServerTrust { anchors: anchors.clone(), now_unix_s })
            }
            CertPin::SpkiSha256(pins) => verify_spki_pinned_certificate(evidence, pins, now_unix_s),
        }
    }
}

/// SHA-256 of a DER `SubjectPublicKeyInfo`, the value [`CertPinPolicy::pinned_spki_sha256`] pins.
pub fn spki_sha256(spki_der: &[u8]) -> [u8; 32] {
    sha256(spki_der)
}

/// A fixed TLS server identity for tests across the workspace: a P-256 root (`pathLen 0`) and an
/// Ed25519 leaf it issued for `api.oracle.example`, `price.oracle.example` and
/// `*.cdn.oracle.example` (`serverAuth`, `digitalSignature`, valid 1975..4096). The leaf's
/// private key is public, so this identity authenticates nothing outside a test; it exists so
/// that tests run the real [`CertPinPolicy`] path instead of a predicate. Ed25519 makes the
/// `CertificateVerify` deterministic, so equal transcripts stay equal.
#[cfg(any(test, feature = "test-fixtures"))]
pub mod test_server {
    use super::{CertPinPolicy, HS_CERTIFICATE, HS_CERTIFICATE_VERIFY, SIG_ED25519, sha256};

    const ROOT_DER_HEX: &str = concat!(
        "3082018f30820135a0030201020214263d623d2cee9c5b8b9bb435fba2336f01e68f81300a06082a8648ce3d04030230",
        "233121301f06035504030c1870616e7a6b2d7a6b746c73206669787475726520726f6f743020170d3735303130313030",
        "303030305a180f34303936303130313030303030305a30233121301f06035504030c1870616e7a6b2d7a6b746c732066",
        "69787475726520726f6f743059301306072a8648ce3d020106082a8648ce3d0301070342000426ee2475acb5b8a9e8c6",
        "5092dc287711a12d8dc4beee79fd39bd9ed9694515aac19529040f183a4fcc3d41b01457ef4024ee0c46f53217dd4382",
        "fb6b3b847a74a3453043300e0603551d0f0101ff040403020106301d0603551d0e041604146a3a8814812e0eb564ac48",
        "2cad45199bc891e01830120603551d130101ff040830060101ff020100300a06082a8648ce3d04030203480030450221",
        "00e66c4b57486c9245d12f940d253893f879929d61feac95f734e7fbaf255731c602200326c6ceb5f2d45bd6216fb5ed",
        "500665c774551df8703ed7d5e7a370e2bbb6c7",
    );
    const LEAF_DER_HEX: &str = concat!(
        "3082018e30820135a00302010202140b81c862681b712b3541770fcae748a931d6ef3c300a06082a8648ce3d04030230",
        "233121301f06035504030c1870616e7a6b2d7a6b746c73206669787475726520726f6f743020170d3735303130313030",
        "303030305a180f34303936303130313030303030305a30253123302106035504030c1a70616e7a6b2d7a6b746c732066",
        "69787475726520736572766572302a300506032b65700321008146640f02493af4fbc54fe33388e75dc2c937ae0b7727",
        "cc2b2afb1b75199a3ea372307030490603551d110442304082126170692e6f7261636c652e6578616d706c6582147072",
        "6963652e6f7261636c652e6578616d706c6582142a2e63646e2e6f7261636c652e6578616d706c65300e0603551d0f01",
        "01ff04040302078030130603551d25040c300a06082b06010505070301300a06082a8648ce3d04030203470030440220",
        "6fbedaf583f8b99b3947ecb330ba01a7d4169a5e0367c304f781c19afdc0c9b902201bf9f194c87520dea83b4795585a",
        "1c9e529eaa44df8af9cd012f503757cdb10e",
    );
    /// The leaf's Ed25519 seed (RFC 8032 secret key).
    pub const LEAF_ED25519_SEED: [u8; 32] = [0x5E; 32];

    fn unhex(s: &str) -> Vec<u8> {
        (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("fixture hex")).collect()
    }

    /// The root certificate (DER).
    pub fn root_der() -> Vec<u8> {
        unhex(ROOT_DER_HEX)
    }

    /// The leaf certificate (DER).
    pub fn leaf_der() -> Vec<u8> {
        unhex(LEAF_DER_HEX)
    }

    /// The policy pinning [`root_der`] as the one WebPKI root.
    pub fn pin_policy() -> CertPinPolicy {
        CertPinPolicy::pinned_webpki_roots(vec![root_der()]).expect("fixture root parses")
    }

    fn handshake_message(ty: u8, body: &[u8]) -> Vec<u8> {
        let mut m = vec![ty, (body.len() >> 16) as u8, (body.len() >> 8) as u8, body.len() as u8];
        m.extend_from_slice(body);
        m
    }

    /// The server's `Certificate` (the leaf alone) and `CertificateVerify` (Ed25519 by the leaf
    /// key) handshake messages, following `transcript_before_certificate` (`ClientHello ||
    /// ServerHello || EncryptedExtensions`, whole messages).
    pub fn certificate_messages(transcript_before_certificate: &[u8]) -> Vec<u8> {
        let leaf = leaf_der();
        let mut entry = Vec::with_capacity(leaf.len() + 5);
        entry.extend_from_slice(&(leaf.len() as u32).to_be_bytes()[1..]);
        entry.extend_from_slice(&leaf);
        entry.extend_from_slice(&[0, 0]);
        let mut body = vec![0u8];
        body.extend_from_slice(&(entry.len() as u32).to_be_bytes()[1..]);
        body.extend_from_slice(&entry);
        let certificate = handshake_message(HS_CERTIFICATE, &body);

        let mut transcript = transcript_before_certificate.to_vec();
        transcript.extend_from_slice(&certificate);
        let mut content = vec![0x20u8; 64];
        content.extend_from_slice(b"TLS 1.3, server CertificateVerify");
        content.push(0);
        content.extend_from_slice(&sha256(&transcript));
        use ed25519_dalek::Signer;
        let signature = ed25519_dalek::SigningKey::from_bytes(&LEAF_ED25519_SEED).sign(&content).to_bytes();
        let mut verify = SIG_ED25519.to_be_bytes().to_vec();
        verify.extend_from_slice(&(signature.len() as u16).to_be_bytes());
        verify.extend_from_slice(&signature);

        let mut out = certificate;
        out.extend_from_slice(&handshake_message(HS_CERTIFICATE_VERIFY, &verify));
        out
    }
}

fn certificate<T>(why: impl Into<String>) -> Result<T, ZkTlsError> {
    Err(ZkTlsError::Handshake(why.into()))
}

/// RFC 6125 §6.4 matching of one `dNSName` against the canonical lowercase server name: equal
/// ASCII-case-insensitively, or a `*.` wildcard standing for exactly the leftmost label.
fn dns_name_matches(pattern: &str, sni_hostname: &[u8]) -> bool {
    let pattern = pattern.as_bytes();
    if let Some(suffix) = pattern.strip_prefix(b"*.") {
        let Some(dot) = sni_hostname.iter().position(|&b| b == b'.') else {
            return false;
        };
        // The wildcard is the whole leftmost label and covers one non-empty label; the suffix
        // must itself have two labels so `*.com` names no host.
        return dot > 0
            && suffix.contains(&b'.')
            && !suffix.contains(&b'*')
            && sni_hostname[dot + 1..].eq_ignore_ascii_case(suffix);
    }
    !pattern.contains(&b'*') && pattern.eq_ignore_ascii_case(sni_hostname)
}

/// The leaf is an end-entity signing certificate (no CA, `digitalSignature` permitted if it
/// says) with a `subjectAltName` `dNSName` matching `server_name` (no common-name fallback).
pub(crate) fn check_leaf_for_server_name(
    leaf: &x509_parser::certificate::X509Certificate<'_>,
    server_name: &[u8],
) -> Result<(), ZkTlsError> {
    tee_verify_core::x509_chain::check_end_entity_signing_leaf(leaf).map_err(ZkTlsError::Handshake)?;
    let names = match leaf.subject_alternative_name() {
        Ok(Some(san)) => san.value.general_names.clone(),
        Ok(None) => return certificate("the leaf names no subjectAltName"),
        Err(e) => return certificate(format!("a malformed leaf subjectAltName: {e}")),
    };
    let named = names.iter().any(|name| match name {
        x509_parser::extensions::GeneralName::DNSName(dns) => dns_name_matches(dns, server_name),
        _ => false,
    });
    if !named {
        return certificate("no subjectAltName of the leaf matches the server name");
    }
    Ok(())
}

/// Check the server's chain and `CertificateVerify` natively, as a notary does before it signs
/// anything about the session:
///
/// * a path from the chain the server sent (leaf first) to one of `trust.anchors` verifies
///   link by link, every certificate valid at `trust.now_unix_s`, every issuer a CA within its
///   path length, and every RSA-PSS link under the hash, MGF1 and salt its `RSASSA-PSS-params`
///   name (validated, never assumed); a prefix ending at or issued by an anchor is enough, so a
///   trailing cross-certificate toward an unknown root does not refuse a good path
///   ([`tee_verify_core::x509_chain::verify_server_auth_chain`]);
/// * on that path the WebPKI server-authentication policy holds: the leaf **and every
///   intermediate** that names extended key usages names `serverAuth` (or
///   `anyExtendedKeyUsage`), every CA's `nameConstraints` hold for every certificate below it
///   (`dNSName`/`iPAddress` subtrees evaluated, other forms fail closed), and no certificate
///   below the anchor carries a critical extension the verifier does not evaluate;
/// * the leaf is no CA, permits `digitalSignature` if it says, and carries a `subjectAltName`
///   `dNSName` matching the server name (no common-name fallback);
/// * the `CertificateVerify` signature verifies under the leaf key over `signed_content`, which
///   [`open_server_handshake_flight`] built from the transcript, for `ecdsa_secp256r1_sha256`,
///   `ecdsa_secp384r1_sha384`, `rsa_pss_rsae_sha{256,384,512}` (modulus at least 2048 bits,
///   MGF1 over the scheme's hash, salt as long as the hash) or `ed25519`. Any other scheme is
///   refused.
///
/// Revocation is not checked: a notary that fetched OCSP or CRLs per session would reveal the
/// server name it is notarizing to the CA, and a relying party that needs revocation pins a
/// fresh-enough `now_unix_s` window instead.
pub fn verify_server_certificate(evidence: &ServerCertificateEvidence, trust: &ServerTrust) -> Result<(), ZkTlsError> {
    use tee_verify_core::x509_chain::{parse_cert, verify_server_auth_chain};

    let chain: Vec<&[u8]> = evidence.certificate_chain.iter().map(Vec::as_slice).collect();
    if chain.is_empty() {
        return certificate("the server sent no certificate");
    }
    verify_server_auth_chain(&chain, &trust.anchors, trust.now_unix_s).map_err(|e| {
        ZkTlsError::Handshake(format!("the server's chain does not verify to a trust anchor at the notary's time: {e}"))
    })?;
    let leaf = parse_cert(chain[0]).map_err(ZkTlsError::Handshake)?;
    verify_leaf_for_server(&leaf, evidence)
}

/// [`CertPinPolicy::pinned_spki_sha256`]: the leaf key itself is trusted, so the leaf is checked
/// on its own at `now_unix_s` (validity, the end-entity and server-authentication rules, no
/// unhandled critical extension) and then exactly as [`verify_server_certificate`] checks it.
fn verify_spki_pinned_certificate(
    evidence: &ServerCertificateEvidence,
    pins: &[[u8; 32]],
    now_unix_s: i64,
) -> Result<(), ZkTlsError> {
    use tee_verify_core::x509_chain::{check_server_auth_path, parse_cert};

    let Some(leaf_der) = evidence.certificate_chain.first() else {
        return certificate("the server sent no certificate");
    };
    let leaf = parse_cert(leaf_der).map_err(ZkTlsError::Handshake)?;
    let digest = spki_sha256(leaf.public_key().raw);
    if !pins.iter().any(|pin| *pin == digest) {
        return certificate("the leaf's SubjectPublicKeyInfo matches no pinned SHA-256");
    }
    let at = x509_parser::time::ASN1Time::from_timestamp(now_unix_s)
        .map_err(|e| ZkTlsError::Handshake(format!("verification time: {e}")))?;
    if !leaf.validity().is_valid_at(at) {
        return certificate("the pinned leaf is not valid at the notary's time");
    }
    check_server_auth_path(core::slice::from_ref(&leaf)).map_err(ZkTlsError::Handshake)?;
    verify_leaf_for_server(&leaf, evidence)
}

/// The leaf rules both pin policies share: no CA, `digitalSignature` when `KeyUsage` speaks,
/// a `subjectAltName` `dNSName` for the server name, and the `CertificateVerify` signature.
fn verify_leaf_for_server(
    leaf: &x509_parser::certificate::X509Certificate<'_>,
    evidence: &ServerCertificateEvidence,
) -> Result<(), ZkTlsError> {
    use tee_verify_core::x509_chain::{PssHash, verify_rsa_pss};

    check_leaf_for_server_name(leaf, &evidence.sni_hostname)?;

    let spki = leaf.public_key();
    let algorithm = spki.algorithm.algorithm.to_id_string();
    let key = spki.subject_public_key.data.as_ref();
    let message = evidence.signed_content.as_slice();
    let signature = evidence.signature.as_slice();
    let verified = match evidence.signature_scheme {
        SIG_ECDSA_SECP256R1_SHA256 if algorithm == OID_EC_PUBLIC_KEY => {
            use p256::ecdsa::signature::Verifier;
            let key = p256::ecdsa::VerifyingKey::from_sec1_bytes(key).map_err(|e| ZkTlsError::Handshake(format!("P-256 leaf key: {e}")))?;
            p256::ecdsa::Signature::from_der(signature).is_ok_and(|sig| key.verify(message, &sig).is_ok())
        }
        SIG_ECDSA_SECP384R1_SHA384 if algorithm == OID_EC_PUBLIC_KEY => {
            use p384::ecdsa::signature::Verifier;
            let key = p384::ecdsa::VerifyingKey::from_sec1_bytes(key).map_err(|e| ZkTlsError::Handshake(format!("P-384 leaf key: {e}")))?;
            p384::ecdsa::Signature::from_der(signature).is_ok_and(|sig| key.verify(message, &sig).is_ok())
        }
        scheme @ (SIG_RSA_PSS_RSAE_SHA256 | SIG_RSA_PSS_RSAE_SHA384 | SIG_RSA_PSS_RSAE_SHA512)
            if algorithm == OID_RSA_ENCRYPTION =>
        {
            // RFC 8446 §4.2.3: `rsa_pss_rsae_*` fixes the hash, MGF1 over that hash, and a salt
            // as long as the digest; the modulus floor is the verifier's.
            let hash = match scheme {
                SIG_RSA_PSS_RSAE_SHA256 => PssHash::Sha256,
                SIG_RSA_PSS_RSAE_SHA384 => PssHash::Sha384,
                _ => PssHash::Sha512,
            };
            {
                use rsa::pkcs1::DecodeRsaPublicKey;
                use rsa::traits::PublicKeyParts;
                let parsed = rsa::RsaPublicKey::from_pkcs1_der(key)
                    .map_err(|e| ZkTlsError::Handshake(format!("RSA leaf key: {e}")))?;
                if parsed.size() < MIN_RSA_MODULUS_BYTES {
                    return certificate("the leaf's RSA modulus is below 2048 bits");
                }
            }
            verify_rsa_pss(hash, key, message, signature).is_ok()
        }
        SIG_ED25519 if algorithm == OID_ED25519 => {
            let (Ok(key), Ok(sig)) = (<&[u8; 32]>::try_from(key), <&[u8; 64]>::try_from(signature)) else {
                return certificate("an Ed25519 key or signature of the wrong length");
            };
            ed25519_dalek::VerifyingKey::from_bytes(key)
                .is_ok_and(|key| key.verify_strict(message, &ed25519_dalek::Signature::from_bytes(sig)).is_ok())
        }
        _ => return certificate("the CertificateVerify scheme is unsupported or does not match the leaf key"),
    };
    if !verified {
        return certificate("the CertificateVerify signature does not verify under the leaf key");
    }
    Ok(())
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    fn hex(s: &str) -> Vec<u8> {
        let s: String = s.chars().filter(|c| !c.is_whitespace()).collect();
        (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
    }

    fn arr32(s: &str) -> [u8; 32] {
        hex(s).try_into().unwrap()
    }

    /// RFC 8448 §3 (simple 1-RTT handshake). Its cipher suite is `TLS_AES_128_GCM_SHA256`, so the
    /// secrets are the RFC's and the 32-byte ChaCha20 key is checked against `HKDF` computed
    /// independently below.
    #[test]
    fn rfc8448_secrets_follow_from_the_handshake_secret() {
        let handshake_secret = arr32("1dc826e93606aa6fdc0aadc12f741b01046aa6b99f691ed221a9f0ca043fbeac");
        let hello_hash = arr32("860c06edc07858ee8e78f0e7428c58edd6b43f2ca3e6e95f02ed063cf0e1cad8");
        let handshake_hash = arr32("9608102a0f1ccc6db6250b7b7e417b1a000eaada3daae4777a7686c9ff83df13");
        assert_eq!(
            server_handshake_traffic_secret(&handshake_secret, &hello_hash),
            arr32("b67b7d690cc16c4e75e54213cb2d37b4e9c912bcded9105d42befd59d391ad38")
        );
        assert_eq!(
            application_traffic_secret(&handshake_secret, Tls13Direction::Client, &handshake_hash),
            arr32("9e40646ce79a7f9dc05af8889bce6552875afa0b06df0087f792ebb7c17504a5")
        );
        let sats = application_traffic_secret(&handshake_secret, Tls13Direction::Server, &handshake_hash);
        assert_eq!(sats, arr32("a11af9f05531f856ad47116b45a950328204b4f44bfb6b3a4b4f1f3fcb631643"));
        // The RFC's server write IV; its AES-128 key is the first 16 bytes of the 16-byte expansion,
        // a different `HkdfLabel` length, so only the IV is comparable.
        let (_, iv) = traffic_key_and_iv(&sats);
        assert_eq!(iv.to_vec(), hex("cf782b88dd83549aadf1e984"));
        assert_eq!(record_nonce(&iv, 0), iv);
        assert_eq!(record_nonce(&iv, 1)[11], iv[11] ^ 1);
        assert_eq!(record_nonce(&iv, 1 << 56)[4], iv[4] ^ 1);
    }

    #[test]
    fn a_wrong_handshake_secret_is_refused_before_proving() {
        let hs = [7u8; 32];
        let binding = Tls13KeyBinding {
            direction: Tls13Direction::Server,
            hello_hash: [1; 32],
            handshake_hash: [2; 32],
            server_handshake_traffic_secret: server_handshake_traffic_secret(&hs, &[1; 32]),
            record_seq: 3,
        };
        assert!(derive_record_key_and_nonce(&hs, &binding).is_ok());
        assert!(derive_record_key_and_nonce(&[8u8; 32], &binding).is_err());
    }

    fn msg(ty: u8, body: &[u8]) -> Vec<u8> {
        let mut m = vec![ty, (body.len() >> 16) as u8, (body.len() >> 8) as u8, body.len() as u8];
        m.extend_from_slice(body);
        m
    }

    fn client_hello(sni: &[u8]) -> Vec<u8> {
        let mut name = vec![0u8, (sni.len() >> 8) as u8, sni.len() as u8];
        name.extend_from_slice(sni);
        let mut ext = vec![0, 0, 0, (name.len() + 2) as u8, 0, name.len() as u8];
        ext.extend_from_slice(&name);
        let mut body = vec![3, 3];
        body.extend_from_slice(&[0x11; 32]);
        body.push(0);
        body.extend_from_slice(&[0, 2, 0x13, 0x03, 1, 0]);
        body.extend_from_slice(&(ext.len() as u16).to_be_bytes());
        body.extend_from_slice(&ext);
        msg(HS_CLIENT_HELLO, &body)
    }

    fn server_hello(suite: u16) -> Vec<u8> {
        let mut body = vec![3, 3];
        body.extend_from_slice(&[0x22; 32]);
        body.push(0);
        body.extend_from_slice(&suite.to_be_bytes());
        body.push(0);
        body.extend_from_slice(&[0, 6, 0, 43, 0, 2, 3, 4]);
        msg(HS_SERVER_HELLO, &body)
    }

    /// A server flight under `shts`, split into two records, the first padded.
    fn flight(ch: &[u8], sh: &[u8], shts: &[u8; 32], with_request: bool) -> Vec<WireRecord> {
        let mut plain = msg(HS_ENCRYPTED_EXTENSIONS, &[0, 0]);
        if with_request {
            plain.extend_from_slice(&msg(13, &[0, 0, 0]));
        }
        let mut cert_body = vec![0u8, 0, 0, 8, 0, 0, 3, 0xAA, 0xBB, 0xCC, 0, 0];
        cert_body[3] = 8;
        plain.extend_from_slice(&msg(HS_CERTIFICATE, &cert_body));
        plain.extend_from_slice(&msg(HS_CERTIFICATE_VERIFY, &[0x08, 0x04, 0, 2, 0xDE, 0xAD]));
        let mut t = [ch, sh].concat();
        t.extend_from_slice(&plain);
        let finished_key = hkdf_expand_label(shts, b"finished", b"", 32);
        plain.extend_from_slice(&msg(HS_FINISHED, &hmac_sha256(&finished_key, &sha256(&t))));
        let (key, iv) = traffic_key_and_iv(shts);
        let split = plain.len() / 2;
        [(&plain[..split], 3usize), (&plain[split..], 0)]
            .iter()
            .enumerate()
            .map(|(seq, (content, pad))| {
                let mut inner = content.to_vec();
                inner.push(CONTENT_TYPE_HANDSHAKE);
                inner.extend(core::iter::repeat_n(0u8, *pad));
                let aad = crate::tls13_record_aad(inner.len()).unwrap();
                let (ciphertext, tag) = chacha20_poly1305_encrypt(&key, &record_nonce(&iv, seq as u64), &aad, &inner);
                WireRecord { ciphertext, tag }
            })
            .collect()
    }

    #[test]
    fn a_server_flight_opens_and_yields_the_certificate_evidence() {
        let (ch, sh) = (client_hello(b"api.oracle.example"), server_hello(TLS13_CHACHA20_POLY1305_SHA256));
        let shts = [0x5A; 32];
        let records = flight(&ch, &sh, &shts, false);
        let opening = open_server_handshake_flight(&ch, &sh, &records, &shts).unwrap();
        assert_eq!(opening.hello_hash, sha256(&[ch.clone(), sh.clone()].concat()));
        assert_eq!(opening.certificate.sni_hostname, b"api.oracle.example");
        assert_eq!(opening.certificate.certificate_chain, vec![vec![0xAA, 0xBB, 0xCC]]);
        assert_eq!(opening.certificate.signature_scheme, 0x0804);
        assert_eq!(opening.certificate.signature, vec![0xDE, 0xAD]);
        assert_eq!(opening.certificate.signed_content.len(), 64 + 33 + 1 + 32);
    }

    #[test]
    fn a_flight_under_another_secret_or_shape_is_refused() {
        let (ch, sh) = (client_hello(b"api.oracle.example"), server_hello(TLS13_CHACHA20_POLY1305_SHA256));
        let shts = [0x5A; 32];
        let records = flight(&ch, &sh, &shts, false);
        // Another secret: the records do not authenticate.
        assert!(open_server_handshake_flight(&ch, &sh, &records, &[0x5B; 32]).is_err());
        // A flipped ciphertext bit.
        let mut bent = records.clone();
        bent[1].ciphertext[0] ^= 1;
        assert!(open_server_handshake_flight(&ch, &sh, &bent, &shts).is_err());
        // A dropped record: the flight no longer ends in Finished.
        assert!(open_server_handshake_flight(&ch, &sh, &records[..1], &shts).is_err());
        // Another ClientHello: the Finished MAC covers the transcript.
        let other = client_hello(b"evil.oracle.example");
        assert!(open_server_handshake_flight(&other, &sh, &records, &shts).is_err());
        // A client-certificate request in the flight.
        let with_request = flight(&ch, &sh, &shts, true);
        assert!(open_server_handshake_flight(&ch, &sh, &with_request, &shts).is_err());
        // Another cipher suite.
        let aes = server_hello(0x1301);
        assert!(open_server_handshake_flight(&ch, &aes, &flight(&ch, &aes, &shts, false), &shts).is_err());
    }

    /// A P-256 root, and a leaf for `names` it issued, with the leaf's key.
    pub(crate) struct TestPki {
        pub(crate) root_der: Vec<u8>,
        pub(crate) leaf_der: Vec<u8>,
        pub(crate) leaf_key: rcgen::KeyPair,
    }

    pub(crate) fn test_pki(names: &[&str], leaf_is_ca: bool) -> TestPki {
        use rcgen::{BasicConstraints, CertificateParams, IsCa, Issuer, KeyPair, KeyUsagePurpose, PKCS_ECDSA_P256_SHA256};
        let root_key = KeyPair::generate_for(&PKCS_ECDSA_P256_SHA256).unwrap();
        let mut root_params = CertificateParams::new(Vec::<String>::new()).unwrap();
        root_params.distinguished_name.push(rcgen::DnType::CommonName, "zktls test root");
        root_params.is_ca = IsCa::Ca(BasicConstraints::Unconstrained);
        root_params.key_usages = vec![KeyUsagePurpose::KeyCertSign, KeyUsagePurpose::CrlSign];
        let root_der = root_params.self_signed(&root_key).unwrap().der().to_vec();
        let leaf_key = KeyPair::generate_for(&PKCS_ECDSA_P256_SHA256).unwrap();
        let mut leaf_params = CertificateParams::new(names.iter().map(|n| n.to_string()).collect::<Vec<_>>()).unwrap();
        leaf_params.distinguished_name.push(rcgen::DnType::CommonName, "zktls test leaf");
        if leaf_is_ca {
            leaf_params.is_ca = IsCa::Ca(BasicConstraints::Unconstrained);
        }
        let leaf_der = leaf_params.signed_by(&leaf_key, &Issuer::from_params(&root_params, &root_key)).unwrap().der().to_vec();
        TestPki { root_der, leaf_der, leaf_key }
    }

    pub(crate) fn certificate_verify_content(transcript_hash: &[u8; 32]) -> Vec<u8> {
        let mut content = vec![0x20u8; 64];
        content.extend_from_slice(b"TLS 1.3, server CertificateVerify");
        content.push(0);
        content.extend_from_slice(transcript_hash);
        content
    }

    fn evidence(pki: &TestPki, sni: &[u8]) -> ServerCertificateEvidence {
        use rcgen::SigningKey;
        let signed_content = certificate_verify_content(&[0x3C; 32]);
        ServerCertificateEvidence {
            sni_hostname: sni.to_vec(),
            certificate_chain: vec![pki.leaf_der.clone()],
            signature_scheme: SIG_ECDSA_SECP256R1_SHA256,
            signature: pki.leaf_key.sign(&signed_content).unwrap(),
            signed_content,
        }
    }

    const NOW: i64 = 1_765_152_000;

    #[test]
    fn a_real_p256_chain_and_certificate_verify_are_accepted_for_the_named_host() {
        let pki = test_pki(&["api.oracle.example", "*.cdn.oracle.example"], false);
        let trust = ServerTrust { anchors: vec![pki.root_der.clone()], now_unix_s: NOW };
        assert_eq!(verify_server_certificate(&evidence(&pki, b"api.oracle.example"), &trust), Ok(()));
        assert_eq!(verify_server_certificate(&evidence(&pki, b"eu.cdn.oracle.example"), &trust), Ok(()));
        // The root sent along is accepted too.
        let mut with_root = evidence(&pki, b"api.oracle.example");
        with_root.certificate_chain.push(pki.root_der.clone());
        assert_eq!(verify_server_certificate(&with_root, &trust), Ok(()));
    }

    #[test]
    fn a_chain_or_certificate_verify_not_for_this_host_is_refused() {
        let pki = test_pki(&["api.oracle.example", "*.cdn.oracle.example"], false);
        let trust = ServerTrust { anchors: vec![pki.root_der.clone()], now_unix_s: NOW };
        // Another host, a wildcard over two labels, the wildcard's own parent.
        for sni in [&b"evil.oracle.example"[..], b"a.b.cdn.oracle.example", b"cdn.oracle.example"] {
            assert!(verify_server_certificate(&evidence(&pki, sni), &trust).is_err());
        }
        // A signature over other content, another scheme, a flipped signature byte.
        let mut other = evidence(&pki, b"api.oracle.example");
        other.signed_content[64] ^= 1;
        assert!(verify_server_certificate(&other, &trust).is_err());
        let mut scheme = evidence(&pki, b"api.oracle.example");
        scheme.signature_scheme = SIG_ED25519;
        assert!(verify_server_certificate(&scheme, &trust).is_err());
        let mut bent = evidence(&pki, b"api.oracle.example");
        let last = bent.signature.len() - 1;
        bent.signature[last] ^= 1;
        assert!(verify_server_certificate(&bent, &trust).is_err());
        // Another root, no anchors, a clock outside the validity window.
        let stranger = test_pki(&["api.oracle.example"], false);
        let foreign = ServerTrust { anchors: vec![stranger.root_der], now_unix_s: NOW };
        assert!(verify_server_certificate(&evidence(&pki, b"api.oracle.example"), &foreign).is_err());
        let empty = ServerTrust { anchors: vec![], now_unix_s: NOW };
        assert!(verify_server_certificate(&evidence(&pki, b"api.oracle.example"), &empty).is_err());
        let late = ServerTrust { anchors: vec![pki.root_der.clone()], now_unix_s: 4_200_000_000_000 };
        assert!(verify_server_certificate(&evidence(&pki, b"api.oracle.example"), &late).is_err());
        // A CA certificate as the leaf.
        let ca_leaf = test_pki(&["api.oracle.example"], true);
        let ca_trust = ServerTrust { anchors: vec![ca_leaf.root_der.clone()], now_unix_s: NOW };
        assert!(verify_server_certificate(&evidence(&ca_leaf, b"api.oracle.example"), &ca_trust).is_err());
    }

    #[test]
    fn wildcards_cover_exactly_one_leftmost_label() {
        assert!(dns_name_matches("API.Oracle.Example", b"api.oracle.example"));
        assert!(dns_name_matches("*.oracle.example", b"api.oracle.example"));
        assert!(!dns_name_matches("*.oracle.example", b"oracle.example"));
        assert!(!dns_name_matches("*.oracle.example", b"a.api.oracle.example"));
        assert!(!dns_name_matches("*.example", b"oracle.example"));
        assert!(!dns_name_matches("a*.oracle.example", b"api.oracle.example"));
        assert!(!dns_name_matches("*.*.example", b"a.b.example"));
    }

    /// A root, an intermediate it issued (shaped by `intermediate`), and a leaf for `names` the
    /// intermediate issued (shaped by `leaf`), with the leaf's key.
    struct ThreeTier {
        root_der: Vec<u8>,
        intermediate_der: Vec<u8>,
        leaf_der: Vec<u8>,
        leaf_key: rcgen::KeyPair,
    }

    fn three_tier(
        names: &[&str],
        intermediate: impl FnOnce(&mut rcgen::CertificateParams),
        leaf: impl FnOnce(&mut rcgen::CertificateParams),
    ) -> ThreeTier {
        use rcgen::{BasicConstraints, CertificateParams, IsCa, Issuer, KeyPair, KeyUsagePurpose, PKCS_ECDSA_P256_SHA256};
        let root_key = KeyPair::generate_for(&PKCS_ECDSA_P256_SHA256).unwrap();
        let mut root_params = CertificateParams::new(Vec::<String>::new()).unwrap();
        root_params.distinguished_name.push(rcgen::DnType::CommonName, "zktls test root");
        root_params.is_ca = IsCa::Ca(BasicConstraints::Unconstrained);
        root_params.key_usages = vec![KeyUsagePurpose::KeyCertSign, KeyUsagePurpose::CrlSign];
        let root_der = root_params.self_signed(&root_key).unwrap().der().to_vec();
        let inter_key = KeyPair::generate_for(&PKCS_ECDSA_P256_SHA256).unwrap();
        let mut inter_params = CertificateParams::new(Vec::<String>::new()).unwrap();
        inter_params.distinguished_name.push(rcgen::DnType::CommonName, "zktls test intermediate");
        inter_params.is_ca = IsCa::Ca(BasicConstraints::Unconstrained);
        inter_params.key_usages = vec![KeyUsagePurpose::KeyCertSign, KeyUsagePurpose::CrlSign];
        intermediate(&mut inter_params);
        let intermediate_der =
            inter_params.signed_by(&inter_key, &Issuer::from_params(&root_params, &root_key)).unwrap().der().to_vec();
        let leaf_key = KeyPair::generate_for(&PKCS_ECDSA_P256_SHA256).unwrap();
        let mut leaf_params = CertificateParams::new(names.iter().map(|n| n.to_string()).collect::<Vec<_>>()).unwrap();
        leaf_params.distinguished_name.push(rcgen::DnType::CommonName, "zktls test leaf");
        leaf(&mut leaf_params);
        let leaf_der =
            leaf_params.signed_by(&leaf_key, &Issuer::from_params(&inter_params, &inter_key)).unwrap().der().to_vec();
        ThreeTier { root_der, intermediate_der, leaf_der, leaf_key }
    }

    impl ThreeTier {
        fn evidence(&self, sni: &[u8]) -> ServerCertificateEvidence {
            use rcgen::SigningKey;
            let signed_content = certificate_verify_content(&[0x3C; 32]);
            ServerCertificateEvidence {
                sni_hostname: sni.to_vec(),
                certificate_chain: vec![self.leaf_der.clone(), self.intermediate_der.clone()],
                signature_scheme: SIG_ECDSA_SECP256R1_SHA256,
                signature: self.leaf_key.sign(&signed_content).unwrap(),
                signed_content,
            }
        }

        fn verify(&self, sni: &[u8]) -> Result<(), ZkTlsError> {
            verify_server_certificate(&self.evidence(sni), &ServerTrust { anchors: vec![self.root_der.clone()], now_unix_s: NOW })
        }
    }

    const HOST: &[u8] = b"api.oracle.example";

    #[test]
    fn an_intermediate_whose_eku_excludes_server_auth_cannot_vouch_for_a_server() {
        use rcgen::ExtendedKeyUsagePurpose as Eku;
        // The leaf names no EKU (accepted on its own), but its issuer is restricted to clientAuth.
        let client_only = three_tier(&["api.oracle.example"], |i| i.extended_key_usages = vec![Eku::ClientAuth], |_| {});
        let refused = client_only.verify(HOST).unwrap_err();
        assert!(format!("{refused:?}").contains("serverAuth"), "{refused:?}");
        // Code signing and email protection alone are refused too.
        let other = three_tier(&["api.oracle.example"], |i| i.extended_key_usages = vec![Eku::CodeSigning, Eku::EmailProtection], |_| {});
        assert!(other.verify(HOST).is_err());
        // serverAuth, anyExtendedKeyUsage, or no EKU at all on the intermediate are accepted.
        for intermediate_eku in [vec![Eku::ServerAuth, Eku::ClientAuth], vec![Eku::Any], vec![]] {
            let pki = three_tier(&["api.oracle.example"], |i| i.extended_key_usages = intermediate_eku, |_| {});
            assert_eq!(pki.verify(HOST), Ok(()));
        }
        // A leaf whose own EKU is clientAuth is refused under a serverAuth intermediate.
        let leaf_client = three_tier(&["api.oracle.example"], |_| {}, |l| l.extended_key_usages = vec![Eku::ClientAuth]);
        assert!(leaf_client.verify(HOST).is_err());
    }

    #[test]
    fn name_constraints_on_a_ca_bind_every_name_below_it() {
        use rcgen::{GeneralSubtree, NameConstraints};
        let constrained = |permitted: Vec<GeneralSubtree>, excluded: Vec<GeneralSubtree>| {
            move |i: &mut rcgen::CertificateParams| {
                i.name_constraints = Some(NameConstraints { permitted_subtrees: permitted, excluded_subtrees: excluded });
            }
        };
        let dns = |d: &str| GeneralSubtree::DnsName(d.to_string());
        // Excluded subtree covering the host: refused, although the chain itself verifies.
        let excluded = three_tier(&["api.oracle.example"], constrained(vec![], vec![dns("oracle.example")]), |_| {});
        let refused = excluded.verify(HOST).unwrap_err();
        assert!(format!("{refused:?}").contains("excluded"), "{refused:?}");
        // Permitted subtree elsewhere: refused. Inside: accepted.
        let elsewhere = three_tier(&["api.oracle.example"], constrained(vec![dns("bank.example")], vec![]), |_| {});
        assert!(elsewhere.verify(HOST).is_err());
        let inside = three_tier(&["api.oracle.example"], constrained(vec![dns("oracle.example")], vec![]), |_| {});
        assert_eq!(inside.verify(HOST), Ok(()));
        // Every SAN counts, not only the one matching the server name: a second name outside the
        // permitted subtree refuses the certificate for its in-subtree name too.
        let smuggled =
            three_tier(&["api.oracle.example", "login.bank.example"], constrained(vec![dns("oracle.example")], vec![]), |_| {});
        assert!(smuggled.verify(HOST).is_err());
        // A wildcard that could stand for an excluded host, or for a host outside a narrower
        // permitted subtree, is refused.
        let wild_excluded =
            three_tier(&["*.cdn.oracle.example"], constrained(vec![], vec![dns("eu.cdn.oracle.example")]), |_| {});
        assert!(wild_excluded.verify(b"us.cdn.oracle.example").is_err());
        let wild_narrow =
            three_tier(&["*.cdn.oracle.example"], constrained(vec![dns("eu.cdn.oracle.example")], vec![]), |_| {});
        assert!(wild_narrow.verify(b"eu.cdn.oracle.example").is_err());
        // A directoryName constraint is not evaluated, so it fails closed.
        let mut dn = rcgen::DistinguishedName::new();
        dn.push(rcgen::DnType::OrganizationName, "Oracle Example");
        let directory = three_tier(&["api.oracle.example"], constrained(vec![GeneralSubtree::DirectoryName(dn)], vec![]), |_| {});
        assert!(directory.verify(HOST).is_err());
    }

    #[test]
    fn an_unhandled_critical_extension_fails_closed() {
        let critical = three_tier(&["api.oracle.example"], |_| {}, |l| {
            let mut ext = rcgen::CustomExtension::from_oid_content(&[1, 3, 6, 1, 4, 1, 55555, 1], vec![0x05, 0x00]);
            ext.set_criticality(true);
            l.custom_extensions.push(ext);
        });
        assert!(critical.verify(HOST).is_err());
        let noncritical = three_tier(&["api.oracle.example"], |_| {}, |l| {
            l.custom_extensions.push(rcgen::CustomExtension::from_oid_content(&[1, 3, 6, 1, 4, 1, 55555, 1], vec![0x05, 0x00]));
        });
        assert_eq!(noncritical.verify(HOST), Ok(()));
    }

    #[test]
    fn a_trailing_cross_certificate_toward_an_unknown_root_does_not_refuse_a_good_path() {
        use rcgen::{BasicConstraints, CertificateParams, IsCa, Issuer, KeyPair, KeyUsagePurpose, PKCS_ECDSA_P256_SHA256};
        let pki = three_tier(&["api.oracle.example"], |_| {}, |_| {});
        // An old root nobody pins cross-signs a certificate with the trusted root's subject.
        let old_key = KeyPair::generate_for(&PKCS_ECDSA_P256_SHA256).unwrap();
        let mut old = CertificateParams::new(Vec::<String>::new()).unwrap();
        old.distinguished_name.push(rcgen::DnType::CommonName, "zktls retired root");
        old.is_ca = IsCa::Ca(BasicConstraints::Unconstrained);
        old.key_usages = vec![KeyUsagePurpose::KeyCertSign];
        let cross_key = KeyPair::generate_for(&PKCS_ECDSA_P256_SHA256).unwrap();
        let mut cross = CertificateParams::new(Vec::<String>::new()).unwrap();
        cross.distinguished_name.push(rcgen::DnType::CommonName, "zktls test root");
        cross.is_ca = IsCa::Ca(BasicConstraints::Unconstrained);
        cross.key_usages = vec![KeyUsagePurpose::KeyCertSign];
        let cross_der = cross.signed_by(&cross_key, &Issuer::from_params(&old, &old_key)).unwrap().der().to_vec();
        let mut evidence = pki.evidence(HOST);
        evidence.certificate_chain.push(cross_der);
        let trust = ServerTrust { anchors: vec![pki.root_der.clone()], now_unix_s: NOW };
        assert_eq!(verify_server_certificate(&evidence, &trust), Ok(()));
        // The EKU and name rules still hold on the path that was found.
        let restricted = three_tier(&["api.oracle.example"], |i| i.extended_key_usages = vec![rcgen::ExtendedKeyUsagePurpose::ClientAuth], |_| {});
        let mut evidence = restricted.evidence(HOST);
        evidence.certificate_chain.push(restricted.root_der.clone());
        let trust = ServerTrust { anchors: vec![restricted.root_der.clone()], now_unix_s: NOW };
        assert!(verify_server_certificate(&evidence, &trust).is_err());
    }

    #[test]
    fn a_cert_pin_policy_is_a_real_verifier_and_refuses_what_it_does_not_pin() {
        let pki = three_tier(&["api.oracle.example"], |_| {}, |_| {});
        let evidence = pki.evidence(HOST);
        // Constructors refuse empty pin sets and unparsable roots.
        assert!(CertPinPolicy::pinned_webpki_roots(vec![]).is_err());
        assert!(CertPinPolicy::pinned_webpki_roots(vec![vec![0x30, 0x00]]).is_err());
        assert!(CertPinPolicy::pinned_spki_sha256(vec![]).is_err());
        // Pinned WebPKI roots: the full chain policy, at the caller's time.
        let roots = CertPinPolicy::pinned_webpki_roots(vec![pki.root_der.clone()]).unwrap();
        assert_eq!(roots.verify(&evidence, NOW), Ok(()));
        assert!(roots.verify(&evidence, 4_200_000_000_000).is_err());
        assert!(roots.verify(&pki.evidence(b"evil.oracle.example"), NOW).is_err());
        let stranger = CertPinPolicy::pinned_webpki_roots(vec![test_pki(&["api.oracle.example"], false).root_der]).unwrap();
        assert!(stranger.verify(&evidence, NOW).is_err());
        // Pinned SPKI: the leaf key is trusted directly, every leaf rule still applies.
        let leaf = tee_verify_core::x509_chain::parse_cert(&pki.leaf_der).unwrap();
        let pin = spki_sha256(leaf.public_key().raw);
        let spki = CertPinPolicy::pinned_spki_sha256(vec![[0xAB; 32], pin]).unwrap();
        assert_eq!(spki.verify(&evidence, NOW), Ok(()));
        assert!(spki.verify(&pki.evidence(b"evil.oracle.example"), NOW).is_err());
        assert!(spki.verify(&evidence, 4_200_000_000_000).is_err());
        let mut forged = evidence.clone();
        forged.signed_content[70] ^= 1;
        assert!(spki.verify(&forged, NOW).is_err());
        let other = CertPinPolicy::pinned_spki_sha256(vec![[0xAB; 32]]).unwrap();
        assert!(other.verify(&evidence, NOW).is_err());
    }

    #[test]
    fn the_fixture_server_identity_passes_the_real_policy() {
        let transcript = b"ClientHello||ServerHello||EncryptedExtensions";
        let messages = test_server::certificate_messages(transcript);
        let mut c = Cursor { bytes: &messages };
        let (cert_end, _) = next_flight_message(&mut c, messages.len(), HS_CERTIFICATE).unwrap();
        let (_, verify) = next_flight_message(&mut c, messages.len(), HS_CERTIFICATE_VERIFY).unwrap();
        let mut signed_content = certificate_verify_content(&sha256(&[&transcript[..], &messages[..cert_end]].concat()));
        let evidence = ServerCertificateEvidence {
            sni_hostname: HOST.to_vec(),
            certificate_chain: vec![test_server::leaf_der()],
            signature_scheme: SIG_ED25519,
            signature: verify[4..].to_vec(),
            signed_content: signed_content.clone(),
        };
        assert_eq!(test_server::pin_policy().verify(&evidence, NOW), Ok(()));
        signed_content[64] ^= 1;
        assert!(test_server::pin_policy().verify(&ServerCertificateEvidence { signed_content, ..evidence }, NOW).is_err());
    }
}
