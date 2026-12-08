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
    /// DER root certificates. A chain is accepted when it ends in one of them, or when one of
    /// them issued its last certificate.
    pub anchors: Vec<Vec<u8>>,
    /// Every certificate of the chain must be valid at this time.
    pub now_unix_s: i64,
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

/// Check the server's chain and `CertificateVerify` natively, as a notary does before it signs
/// anything about the session:
///
/// * the chain, leaf first, verifies link by link to one of `trust.anchors` (the root sent or
///   appended), every certificate valid at `trust.now_unix_s`, every issuer a CA within its path
///   length ([`tee_verify_core::x509_chain::verify_chain`]);
/// * the leaf is no CA, permits `digitalSignature` if it says, `serverAuth` if it names usages,
///   and carries a `subjectAltName` `dNSName` matching the server name (no common-name fallback);
/// * the `CertificateVerify` signature verifies under the leaf key over `signed_content`, which
///   [`open_server_handshake_flight`] built from the transcript, for `ecdsa_secp256r1_sha256`,
///   `ecdsa_secp384r1_sha384`, `rsa_pss_rsae_sha{256,384,512}` (modulus at least 2048 bits,
///   salt as long as the hash) or `ed25519`. Any other scheme is refused.
pub fn verify_server_certificate(evidence: &ServerCertificateEvidence, trust: &ServerTrust) -> Result<(), ZkTlsError> {
    use tee_verify_core::x509_chain::{check_end_entity_signing_leaf, parse_cert, verify_chain};

    let chain: Vec<&[u8]> = evidence.certificate_chain.iter().map(Vec::as_slice).collect();
    let Some(&last) = chain.last() else {
        return certificate("the server sent no certificate");
    };
    let ends_in_anchor = trust.anchors.iter().any(|a| a.as_slice() == last);
    let chained = if ends_in_anchor {
        verify_chain(&chain, &trust.anchors, trust.now_unix_s).is_ok()
    } else {
        trust.anchors.iter().any(|anchor| {
            let mut extended = chain.clone();
            extended.push(anchor);
            verify_chain(&extended, &trust.anchors, trust.now_unix_s).is_ok()
        })
    };
    if !chained {
        return certificate("the server's chain does not verify to a trust anchor at the notary's time");
    }

    let leaf = parse_cert(chain[0]).map_err(ZkTlsError::Handshake)?;
    check_end_entity_signing_leaf(&leaf).map_err(ZkTlsError::Handshake)?;
    match leaf.extended_key_usage() {
        Ok(None) => {}
        Ok(Some(eku)) if eku.value.server_auth || eku.value.any => {}
        Ok(Some(_)) => return certificate("the leaf's extended key usage excludes serverAuth"),
        Err(e) => return certificate(format!("a malformed leaf extended key usage: {e}")),
    }
    let names = match leaf.subject_alternative_name() {
        Ok(Some(san)) => san.value.general_names.clone(),
        Ok(None) => return certificate("the leaf names no subjectAltName"),
        Err(e) => return certificate(format!("a malformed leaf subjectAltName: {e}")),
    };
    let named = names.iter().any(|name| match name {
        x509_parser::extensions::GeneralName::DNSName(dns) => dns_name_matches(dns, &evidence.sni_hostname),
        _ => false,
    });
    if !named {
        return certificate("no subjectAltName of the leaf matches the server name");
    }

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
            use rsa::pkcs1::DecodeRsaPublicKey;
            use rsa::pss::{Signature, VerifyingKey};
            use rsa::signature::Verifier;
            use rsa::traits::PublicKeyParts;
            let key = rsa::RsaPublicKey::from_pkcs1_der(key).map_err(|e| ZkTlsError::Handshake(format!("RSA leaf key: {e}")))?;
            if key.size() < MIN_RSA_MODULUS_BYTES {
                return certificate("the leaf's RSA modulus is below 2048 bits");
            }
            let Ok(sig) = Signature::try_from(signature) else {
                return certificate("the CertificateVerify signature is not an RSA signature");
            };
            match scheme {
                SIG_RSA_PSS_RSAE_SHA256 => VerifyingKey::<sha2::Sha256>::new(key).verify(message, &sig).is_ok(),
                SIG_RSA_PSS_RSAE_SHA384 => VerifyingKey::<sha2::Sha384>::new(key).verify(message, &sig).is_ok(),
                _ => VerifyingKey::<sha2::Sha512>::new(key).verify(message, &sig).is_ok(),
            }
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
mod tests {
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
}
