//! A `(t, n)` threshold deferred-decryption notary: the application keys of a TLS 1.3 session
//! exist nowhere until `t` notaries have signed the ciphertexts that crossed the wire.
//!
//! Why. A record proof under [`crate::RecordKeying::Tls13`] fixes the key and nonce, but a
//! notary's word that a server record "arrived" is only as good as who could have produced it.
//! If the client knows `server_application_traffic_secret_0` while the response is in flight, an
//! on-path accomplice can inject a record the client sealed itself and an honest notary relays it
//! as the server's ([`crate::session`]'s limit). Replaying a stateful `POST` across `n` separate
//! connections does not help either: each connection is another exchange. So the key must not
//! exist on the client's side until the wire is fixed.
//!
//! The protocol, for any `1 <= t <= n` and a committee of distinct pinned `ML-DSA-44` keys
//! ([`NotaryCommittee`]):
//!
//! 1. The handshake is run with the committee so that the RFC 8446 handshake secret ends up
//!    Shamir-shared over `GF(2^8)`, byte by byte, at the points `1..=n` ([`deal_handshake_secret`]
//!    stands in for that output). Member `i` holds `(share_i, blinding_i)`; every member holds the
//!    vector of commitments `H(i, share_i, blinding_i)`. The client receives `SHTS` (it keys only
//!    the server's handshake flight) and the client application keys it needs to send its request.
//!    It never holds the handshake secret, so it cannot derive the server's application key.
//! 2. Every member relays the connection. It opens the server flight under `SHTS`, has the
//!    certificate chain and `CertificateVerify` checked for the server name
//!    ([`crate::key_schedule::verify_server_certificate`]), and signs
//!
//!    ```text
//!    "PZKTLS/THSESSION/v1" || t || n || H(committee) || H(share commitments) || len16(sni) || sni
//!        || timestamp || hello_hash || handshake_hash || SHTS
//!        || request_seq || H(request record) || response_seq || H(response record)
//!    ```
//!
//!    ([`SessionExchangeTranscript::signing_message`]) over the records it relayed itself
//!    ([`ThresholdNotary::sign_exchange`]). Nothing runs on the response bytes but a digest: the
//!    response streams at wire speed with no multi-party computation.
//! 3. A member releases its share only for a transcript it signed itself and only once `t`
//!    distinct pinned members have signed that same transcript ([`ThresholdNotary::release_share`]).
//!    The release is signed, and must open the member's commitment.
//! 4. The client reconstructs the handshake secret from any `t` good shares
//!    ([`reconstruct_handshake_secret`]); a share that fails its commitment, or lies off the
//!    polynomial the others agree on with `SHTS`, is named. It then proves both records under the
//!    key schedule ([`crate::session::prove_session_exchange`]).
//!
//! The statement. Let fewer than `t` members be corrupt. A verifier that accepts `t` signatures
//! of distinct pinned members over a transcript holds at least one honest member's signature. That
//! member signed only records it relayed, and released its share only after the quorum, so when it
//! relayed the response no coalition of the client and the corrupt members held `t` shares: the
//! server was the only party holding the key the record opens under. With the record proof
//! ([`crate::session`]) the response's plaintext is the server's, up to a forged `ML-DSA-44`
//! signature, a digest collision, a second preimage of `HMAC-SHA256` or an unsound proof. The
//! formal model is `PanZk.Bushel.ZkTlsProvenance.Threshold`.
//!
//! Limits. The distributed handshake itself (the shared `ECDHE` and the derivation of the client
//! keys and `SHTS` from the shared handshake secret) is not implemented here; [`deal_handshake_secret`]
//! is its trusted-dealer stand-in, and with it the dealer knows the secret. Shamir sharing hides
//! the secret from `t - 1` shares unconditionally; the commitments hide it computationally.

use dreggference_wire::mldsa44::{MLDSA44_PK_LEN, MLDSA44_SIG_LEN, mldsa44_verify};
use dsig_field::keccak::digest50_framed as digest50;
use dsig_field::rng::XofRng;

use crate::ZkTlsError;
use crate::key_schedule::{
    ServerCertificateEvidence, Tls13Direction, Tls13KeyBinding, WireRecord, open_server_handshake_flight,
    server_handshake_traffic_secret,
};
use crate::provenance::{Digest50, proxy_key_hash, sni_is_canonical};
use crate::session::session_record_digest;
use crate::tls13_record_aad;

/// Domain of the transcript a committee member signs, and its `ML-DSA` context string.
pub const THRESHOLD_SESSION_DOMAIN: &[u8] = b"PZKTLS/THSESSION/v1";
/// Domain of a member's signed share release, and its `ML-DSA` context string.
pub const THRESHOLD_SHARE_DOMAIN: &[u8] = b"PZKTLS/THSHARE/v1";
/// Largest committee: the Shamir points are the nonzero elements `1..=n` of `GF(2^8)`.
pub const MAX_COMMITTEE_SIZE: usize = 255;
/// How many `t`-subsets of committed shares [`reconstruct_handshake_secret`] tries before it
/// gives up on finding the polynomial through a lying share.
pub const MAX_RECONSTRUCTION_SUBSETS: usize = 1 << 16;

fn provenance<T>(why: impl Into<String>) -> Result<T, ZkTlsError> {
    Err(ZkTlsError::Provenance(why.into()))
}

// ---------------------------------------------------------------------------------------------
// Shamir sharing over GF(2^8), byte by byte.
// ---------------------------------------------------------------------------------------------

/// Multiplication in `GF(2^8)` modulo `x^8 + x^4 + x^3 + x + 1`.
fn gf_mul(mut a: u8, mut b: u8) -> u8 {
    let mut product = 0u8;
    while b != 0 {
        if b & 1 != 0 {
            product ^= a;
        }
        let carry = a & 0x80;
        a <<= 1;
        if carry != 0 {
            a ^= 0x1B;
        }
        b >>= 1;
    }
    product
}

/// The inverse of a nonzero element: `a^254`.
fn gf_inv(a: u8) -> u8 {
    debug_assert_ne!(a, 0);
    let mut result = 1u8;
    let mut base = a;
    let mut exponent = 254u8;
    while exponent != 0 {
        if exponent & 1 != 0 {
            result = gf_mul(result, base);
        }
        base = gf_mul(base, base);
        exponent >>= 1;
    }
    result
}

/// The value at `x` of the polynomial of degree below `points.len()` through `points` (distinct,
/// nonzero `x`), byte by byte.
fn interpolate_at(points: &[(u8, [u8; 32])], x: u8) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (j, &(xj, yj)) in points.iter().enumerate() {
        // Lagrange basis l_j(x) = prod_{m != j} (x - x_m) / (x_j - x_m); subtraction is XOR.
        let mut numerator = 1u8;
        let mut denominator = 1u8;
        for (m, &(xm, _)) in points.iter().enumerate() {
            if m != j {
                numerator = gf_mul(numerator, x ^ xm);
                denominator = gf_mul(denominator, xj ^ xm);
            }
        }
        let basis = gf_mul(numerator, gf_inv(denominator));
        for (o, &y) in out.iter_mut().zip(yj.iter()) {
            *o ^= gf_mul(basis, y);
        }
    }
    out
}

/// Split `secret` into `n` shares at the points `1..=n`, any `t` of which determine it.
fn shamir_split(secret: &[u8; 32], t: usize, n: usize, rng: &mut XofRng) -> Vec<[u8; 32]> {
    let mut coefficients = vec![*secret];
    for _ in 1..t {
        let mut c = [0u8; 32];
        rng.fill(&mut c);
        coefficients.push(c);
    }
    (1..=n as u8)
        .map(|x| {
            // Horner, highest coefficient first.
            let mut y = [0u8; 32];
            for c in coefficients.iter().rev() {
                for (yb, &cb) in y.iter_mut().zip(c.iter()) {
                    *yb = gf_mul(*yb, x) ^ cb;
                }
            }
            y
        })
        .collect()
}

// ---------------------------------------------------------------------------------------------
// The committee and the dealing.
// ---------------------------------------------------------------------------------------------

/// `n` distinct pinned notary keys, by [`proxy_key_hash`], of which `t` must sign. Member `i`
/// (from zero) holds the share at the point `i + 1`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NotaryCommittee {
    threshold: usize,
    member_key_hashes: Vec<Digest50>,
}

impl NotaryCommittee {
    /// A committee of `member_key_hashes`, in share order, with threshold `threshold`.
    pub fn new(threshold: usize, member_key_hashes: Vec<Digest50>) -> Result<Self, ZkTlsError> {
        let n = member_key_hashes.len();
        if threshold == 0 || threshold > n || n > MAX_COMMITTEE_SIZE {
            return provenance(format!("a ({threshold}, {n}) committee is not 1 <= t <= n <= {MAX_COMMITTEE_SIZE}"));
        }
        for (i, hash) in member_key_hashes.iter().enumerate() {
            if member_key_hashes[..i].contains(hash) {
                return provenance("a committee names one notary key twice");
            }
        }
        Ok(Self { threshold, member_key_hashes })
    }

    pub fn threshold(&self) -> usize {
        self.threshold
    }

    pub fn size(&self) -> usize {
        self.member_key_hashes.len()
    }

    pub fn member_key_hashes(&self) -> &[Digest50] {
        &self.member_key_hashes
    }

    /// The member whose key hashes to `key_hash`.
    pub fn member_of(&self, key_hash: &Digest50) -> Option<usize> {
        self.member_key_hashes.iter().position(|h| h == key_hash)
    }

    /// The committee's digest: its threshold and its keys in share order.
    pub fn digest(&self) -> Digest50 {
        let t = (self.threshold as u16).to_le_bytes();
        let n = (self.size() as u16).to_le_bytes();
        let mut parts: Vec<&[u8]> = vec![&t, &n];
        parts.extend(self.member_key_hashes.iter().map(|h| h.as_slice()));
        digest50(b"PZKTLS/THSESSION/v1/committee", &parts)
    }

    fn check_member(&self, member: usize, public_key: &[u8]) -> Result<(), ZkTlsError> {
        if public_key.len() != MLDSA44_PK_LEN {
            return provenance("a member key is not ML-DSA-44 sized");
        }
        if self.member_key_hashes.get(member) != Some(&proxy_key_hash(public_key)) {
            return provenance(format!("the key of member {member} is not the committee's pinned key"));
        }
        Ok(())
    }
}

/// One member's share of the handshake secret: the value at the point `member + 1` and the
/// blinding of its commitment. Secret until released.
#[derive(Clone, PartialEq, Eq)]
pub struct NotaryShare {
    pub member: usize,
    pub share: [u8; 32],
    pub blinding: [u8; 32],
}

impl core::fmt::Debug for NotaryShare {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("NotaryShare").field("member", &self.member).finish_non_exhaustive()
    }
}

/// The commitment to a member's share: hiding under the blinding, binding by the digest.
pub fn share_commitment(member: usize, share: &[u8; 32], blinding: &[u8; 32]) -> Digest50 {
    digest50(b"PZKTLS/THSHARE/v1/commit", &[&(member as u16).to_le_bytes(), share, blinding])
}

/// What sharing the handshake secret yields: each member's share and everyone's commitments.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HandshakeSecretDealing {
    pub shares: Vec<NotaryShare>,
    pub commitments: Vec<Digest50>,
}

/// Share `handshake_secret` `(t, n)` across `committee`. This is the trusted-dealer stand-in for
/// the distributed handshake, whose output has exactly this form.
pub fn deal_handshake_secret(
    handshake_secret: &[u8; 32],
    committee: &NotaryCommittee,
    rng: &mut XofRng,
) -> HandshakeSecretDealing {
    let values = shamir_split(handshake_secret, committee.threshold, committee.size(), rng);
    let shares: Vec<NotaryShare> = values
        .into_iter()
        .enumerate()
        .map(|(member, share)| {
            let mut blinding = [0u8; 32];
            rng.fill(&mut blinding);
            NotaryShare { member, share, blinding }
        })
        .collect();
    let commitments = shares.iter().map(|s| share_commitment(s.member, &s.share, &s.blinding)).collect();
    HandshakeSecretDealing { shares, commitments }
}

fn share_commitments_digest(commitments: &[Digest50]) -> Digest50 {
    let parts: Vec<&[u8]> = commitments.iter().map(|c| c.as_slice()).collect();
    digest50(b"PZKTLS/THSHARE/v1/commitments", &parts)
}

// ---------------------------------------------------------------------------------------------
// The transcript a quorum signs.
// ---------------------------------------------------------------------------------------------

/// The two records of one exchange as they crossed the wire, each with its sequence number
/// under its direction's application traffic key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExchangeWire {
    pub request_seq: u64,
    pub request: WireRecord,
    pub response_seq: u64,
    pub response: WireRecord,
}

impl ExchangeWire {
    /// `H(aad, ciphertext, tag)` of the request and of the response.
    pub fn record_digests(&self) -> Result<(Digest50, Digest50), ZkTlsError> {
        let digest = |r: &WireRecord| -> Result<Digest50, ZkTlsError> {
            Ok(session_record_digest(&tls13_record_aad(r.ciphertext.len())?, &r.ciphertext, &r.tag))
        };
        Ok((digest(&self.request)?, digest(&self.response)?))
    }
}

/// Everything a committee member signs about one exchange of one session.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SessionExchangeTranscript {
    pub threshold: usize,
    pub committee_size: usize,
    pub committee_digest: Digest50,
    /// The commitment to every member's share, in member order.
    pub share_commitments: Vec<Digest50>,
    /// The server name of the `ClientHello`, which the certificate was verified for.
    pub sni_hostname: Vec<u8>,
    pub timestamp_unix_s: u64,
    pub hello_hash: [u8; 32],
    pub handshake_hash: [u8; 32],
    pub server_handshake_traffic_secret: [u8; 32],
    pub request_seq: u64,
    pub request_digest: Digest50,
    pub response_seq: u64,
    pub response_digest: Digest50,
}

impl SessionExchangeTranscript {
    /// The exact bytes every member signs.
    pub fn signing_message(&self) -> Vec<u8> {
        let mut m = Vec::with_capacity(THRESHOLD_SESSION_DOMAIN.len() + 4 + 100 + 2 + self.sni_hostname.len() + 8 + 96 + 116);
        m.extend_from_slice(THRESHOLD_SESSION_DOMAIN);
        m.extend_from_slice(&(self.threshold as u16).to_le_bytes());
        m.extend_from_slice(&(self.committee_size as u16).to_le_bytes());
        m.extend_from_slice(&self.committee_digest);
        m.extend_from_slice(&share_commitments_digest(&self.share_commitments));
        m.extend_from_slice(&(self.sni_hostname.len() as u16).to_le_bytes());
        m.extend_from_slice(&self.sni_hostname);
        m.extend_from_slice(&self.timestamp_unix_s.to_le_bytes());
        m.extend_from_slice(&self.hello_hash);
        m.extend_from_slice(&self.handshake_hash);
        m.extend_from_slice(&self.server_handshake_traffic_secret);
        m.extend_from_slice(&self.request_seq.to_le_bytes());
        m.extend_from_slice(&self.request_digest);
        m.extend_from_slice(&self.response_seq.to_le_bytes());
        m.extend_from_slice(&self.response_digest);
        m
    }

    /// The digest of the signed message: what a record proof binds into its statement.
    pub fn digest(&self) -> Digest50 {
        digest50(b"PZKTLS/THSESSION/v1/transcript", &[&self.signing_message()])
    }

    /// The facts fixing the key and nonce of the request (`Client`) or response (`Server`) record.
    pub fn binding(&self, direction: Tls13Direction) -> Tls13KeyBinding {
        Tls13KeyBinding {
            direction,
            hello_hash: self.hello_hash,
            handshake_hash: self.handshake_hash,
            server_handshake_traffic_secret: self.server_handshake_traffic_secret,
            record_seq: match direction {
                Tls13Direction::Client => self.request_seq,
                Tls13Direction::Server => self.response_seq,
            },
        }
    }

    /// Whether this transcript is about `committee` and exactly the records of `wire`.
    pub fn check(&self, committee: &NotaryCommittee, wire: &ExchangeWire) -> Result<(), ZkTlsError> {
        if self.threshold != committee.threshold()
            || self.committee_size != committee.size()
            || self.committee_digest != committee.digest()
            || self.share_commitments.len() != committee.size()
        {
            return provenance("the transcript is not about the pinned committee");
        }
        if !sni_is_canonical(&self.sni_hostname) {
            return provenance("the server name is not a canonical lowercase hostname");
        }
        let (request_digest, response_digest) = wire.record_digests()?;
        if self.request_seq != wire.request_seq
            || self.response_seq != wire.response_seq
            || self.request_digest != request_digest
            || self.response_digest != response_digest
        {
            return provenance("the transcript is not about these wire records");
        }
        Ok(())
    }
}

/// One member's signature over a transcript.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NotarySignature {
    pub member: usize,
    pub public_key: Vec<u8>,
    pub signature: Vec<u8>,
}

/// A transcript with the signatures of distinct committee members, in increasing member order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ThresholdSessionAttestation {
    pub transcript: SessionExchangeTranscript,
    pub signatures: Vec<NotarySignature>,
}

impl ThresholdSessionAttestation {
    /// Gather signatures into an attestation; they are sorted by member, not checked.
    pub fn assemble(transcript: SessionExchangeTranscript, mut signatures: Vec<NotarySignature>) -> Self {
        signatures.sort_by_key(|s| s.member);
        Self { transcript, signatures }
    }

    /// Check that at least `t` distinct pinned members of `committee` signed this transcript about
    /// exactly `wire`, and return the transcript's digest.
    pub fn verify(&self, committee: &NotaryCommittee, wire: &ExchangeWire) -> Result<Digest50, ZkTlsError> {
        self.transcript.check(committee, wire)?;
        self.verify_quorum(committee)
    }

    /// The signature half of [`Self::verify`].
    fn verify_quorum(&self, committee: &NotaryCommittee) -> Result<Digest50, ZkTlsError> {
        if self.signatures.len() < committee.threshold() {
            return provenance(format!(
                "{} signatures are fewer than the committee's threshold {}",
                self.signatures.len(),
                committee.threshold()
            ));
        }
        let message = self.transcript.signing_message();
        let mut previous = None;
        for s in &self.signatures {
            if previous.is_some_and(|p| s.member <= p) {
                return provenance("the signers are not distinct members in increasing order");
            }
            previous = Some(s.member);
            committee.check_member(s.member, &s.public_key)?;
            if s.signature.len() != MLDSA44_SIG_LEN
                || !mldsa44_verify(&s.public_key, &message, THRESHOLD_SESSION_DOMAIN, &s.signature)
            {
                return provenance(format!("member {} did not sign this transcript", s.member));
            }
        }
        Ok(self.transcript.digest())
    }
}

// ---------------------------------------------------------------------------------------------
// A committee member.
// ---------------------------------------------------------------------------------------------

/// What one member saw of a session on the wire.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NotaryObservation {
    /// `ClientHello` and `ServerHello` as whole handshake messages.
    pub client_hello: Vec<u8>,
    pub server_hello: Vec<u8>,
    /// The server's encrypted handshake records, in order.
    pub flight: Vec<WireRecord>,
    pub wire: ExchangeWire,
}

/// A committee member: its key, its share, and the one transcript it has signed.
pub struct ThresholdNotary {
    member: usize,
    public_key: Vec<u8>,
    share: NotaryShare,
    signed: Option<SessionExchangeTranscript>,
}

impl ThresholdNotary {
    /// Member `share.member` with `ML-DSA-44` key `public_key`.
    pub fn new(public_key: Vec<u8>, share: NotaryShare) -> Self {
        Self { member: share.member, public_key, share, signed: None }
    }

    pub fn member(&self) -> usize {
        self.member
    }

    /// The transcript this member signed, from which signatures are assembled into a
    /// [`ThresholdSessionAttestation`].
    pub fn signed_transcript(&self) -> Option<&SessionExchangeTranscript> {
        self.signed.as_ref()
    }

    /// Sign the exchange this member relayed. The member checks: it is the committee's member
    /// `self.member`, the dealt commitments hold its own share's at its place, the server flight
    /// opens under `shts` and `verify_certificate` accepts its chain and `CertificateVerify` for
    /// the server name, and `timestamp_unix_s` is within `max_skew_s` of its own clock `now_unix_s`.
    /// The records signed are the ones in `observation`, digested by the member itself.
    ///
    /// A member signs one transcript per session: a second, different one is refused.
    #[allow(clippy::too_many_arguments)]
    pub fn sign_exchange(
        &mut self,
        committee: &NotaryCommittee,
        share_commitments: &[Digest50],
        observation: &NotaryObservation,
        shts: &[u8; 32],
        timestamp_unix_s: u64,
        now_unix_s: u64,
        max_skew_s: u64,
        verify_certificate: impl FnOnce(&ServerCertificateEvidence) -> bool,
        sign: impl FnOnce(&[u8], &[u8]) -> Option<Vec<u8>>,
    ) -> Result<NotarySignature, ZkTlsError> {
        committee.check_member(self.member, &self.public_key)?;
        if share_commitments.len() != committee.size()
            || share_commitments[self.member] != share_commitment(self.member, &self.share.share, &self.share.blinding)
        {
            return provenance("the dealt commitments do not hold this member's share");
        }
        if timestamp_unix_s.abs_diff(now_unix_s) > max_skew_s {
            return provenance("the proposed timestamp is outside this member's clock skew");
        }
        let opening = open_server_handshake_flight(&observation.client_hello, &observation.server_hello, &observation.flight, shts)?;
        if !sni_is_canonical(&opening.certificate.sni_hostname) {
            return provenance("the server name is not a canonical lowercase hostname");
        }
        if !verify_certificate(&opening.certificate) {
            return provenance("the certificate verifier refused the server's chain or its CertificateVerify");
        }
        let (request_digest, response_digest) = observation.wire.record_digests()?;
        let transcript = SessionExchangeTranscript {
            threshold: committee.threshold(),
            committee_size: committee.size(),
            committee_digest: committee.digest(),
            share_commitments: share_commitments.to_vec(),
            sni_hostname: opening.certificate.sni_hostname,
            timestamp_unix_s,
            hello_hash: opening.hello_hash,
            handshake_hash: opening.handshake_hash,
            server_handshake_traffic_secret: *shts,
            request_seq: observation.wire.request_seq,
            request_digest,
            response_seq: observation.wire.response_seq,
            response_digest,
        };
        if self.signed.as_ref().is_some_and(|signed| *signed != transcript) {
            return provenance("this member already signed another transcript of the session");
        }
        let Some(signature) = sign(&transcript.signing_message(), THRESHOLD_SESSION_DOMAIN) else {
            return provenance("the member's signer refused the transcript");
        };
        self.signed = Some(transcript);
        Ok(NotarySignature { member: self.member, public_key: self.public_key.clone(), signature })
    }

    /// Release this member's share, signed, once `attestation` carries `t` valid signatures of
    /// distinct pinned members over the very transcript this member signed. Before that, or for
    /// any other transcript, nothing is released.
    pub fn release_share(
        &self,
        committee: &NotaryCommittee,
        attestation: &ThresholdSessionAttestation,
        sign: impl FnOnce(&[u8], &[u8]) -> Option<Vec<u8>>,
    ) -> Result<ShareRelease, ZkTlsError> {
        let Some(signed) = &self.signed else {
            return provenance("this member has signed no transcript to release a share for");
        };
        if attestation.transcript != *signed {
            return provenance("the quorum signed another transcript than this member");
        }
        let transcript_digest = attestation.verify_quorum(committee)?;
        let message = share_release_message(&transcript_digest, &self.share);
        let Some(signature) = sign(&message, THRESHOLD_SHARE_DOMAIN) else {
            return provenance("the member's signer refused the release");
        };
        Ok(ShareRelease { share: self.share.clone(), public_key: self.public_key.clone(), signature })
    }
}

fn share_release_message(transcript_digest: &Digest50, share: &NotaryShare) -> Vec<u8> {
    let mut m = Vec::with_capacity(THRESHOLD_SHARE_DOMAIN.len() + 50 + 2 + 64);
    m.extend_from_slice(THRESHOLD_SHARE_DOMAIN);
    m.extend_from_slice(transcript_digest);
    m.extend_from_slice(&(share.member as u16).to_le_bytes());
    m.extend_from_slice(&share.share);
    m.extend_from_slice(&share.blinding);
    m
}

/// A member's released share, signed for the transcript it was released for: a lying share is
/// the member's signed word.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShareRelease {
    pub share: NotaryShare,
    pub public_key: Vec<u8>,
    pub signature: Vec<u8>,
}

/// The handshake secret, and the members whose releases were bad.
#[derive(Clone, PartialEq, Eq)]
pub struct Reconstruction {
    pub handshake_secret: [u8; 32],
    /// Members whose release was unsigned, failed its commitment, or lies off the polynomial
    /// that derives the transcript's `SHTS`. In increasing order.
    pub faulty_members: Vec<usize>,
}

impl core::fmt::Debug for Reconstruction {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Reconstruction").field("faulty_members", &self.faulty_members).finish_non_exhaustive()
    }
}

/// The next `t`-subset of `0..m` in lexicographic order, in place.
fn next_subset(subset: &mut [usize], m: usize) -> bool {
    let t = subset.len();
    for i in (0..t).rev() {
        if subset[i] < m - t + i {
            subset[i] += 1;
            for j in i + 1..t {
                subset[j] = subset[j - 1] + 1;
            }
            return true;
        }
    }
    false
}

/// Reconstruct the handshake secret behind `transcript` from member releases.
///
/// A release counts if its member is pinned, it is signed for this transcript, and it opens the
/// member's commitment in the transcript. Among those, the first `t` that interpolate to a secret
/// deriving the transcript's `SHTS` fix the polynomial; any other counted share off it is faulty.
/// Fewer than `t` good shares is an error naming the faulty members.
pub fn reconstruct_handshake_secret(
    committee: &NotaryCommittee,
    transcript: &SessionExchangeTranscript,
    releases: &[ShareRelease],
) -> Result<Reconstruction, ZkTlsError> {
    if transcript.committee_digest != committee.digest() || transcript.share_commitments.len() != committee.size() {
        return provenance("the transcript is not about the pinned committee");
    }
    let transcript_digest = transcript.digest();
    let mut seen = vec![false; committee.size()];
    let mut faulty = Vec::new();
    let mut committed: Vec<(usize, [u8; 32])> = Vec::new();
    for release in releases {
        let member = release.share.member;
        if member >= committee.size() || seen[member] {
            return provenance("a release names no member, or one member twice");
        }
        seen[member] = true;
        let signed = committee.check_member(member, &release.public_key).is_ok()
            && release.signature.len() == MLDSA44_SIG_LEN
            && mldsa44_verify(
                &release.public_key,
                &share_release_message(&transcript_digest, &release.share),
                THRESHOLD_SHARE_DOMAIN,
                &release.signature,
            );
        let opens = share_commitment(member, &release.share.share, &release.share.blinding)
            == transcript.share_commitments[member];
        if signed && opens {
            committed.push((member, release.share.share));
        } else {
            faulty.push(member);
        }
    }
    let t = committee.threshold();
    let point = |member: usize| (member + 1) as u8;
    if committed.len() >= t {
        let mut subset: Vec<usize> = (0..t).collect();
        for _ in 0..MAX_RECONSTRUCTION_SUBSETS {
            let points: Vec<(u8, [u8; 32])> = subset.iter().map(|&i| (point(committed[i].0), committed[i].1)).collect();
            let secret = interpolate_at(&points, 0);
            if server_handshake_traffic_secret(&secret, &transcript.hello_hash) == transcript.server_handshake_traffic_secret {
                for &(member, share) in &committed {
                    if interpolate_at(&points, point(member)) != share {
                        faulty.push(member);
                    }
                }
                faulty.sort_unstable();
                return Ok(Reconstruction { handshake_secret: secret, faulty_members: faulty });
            }
            if !next_subset(&mut subset, committed.len()) {
                break;
            }
        }
    }
    faulty.sort_unstable();
    provenance(format!(
        "no {t} released shares reconstruct a handshake secret deriving the signed SHTS; faulty members {faulty:?}"
    ))
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::aead::chacha20_poly1305_encrypt;
    use crate::key_schedule::{application_traffic_secret, hkdf_expand_label, record_nonce, traffic_key_and_iv};
    use dsig_realcrypto::sha256::{hmac_sha256, sha256};
    use qsag_cred::{MlDsaLevel, MlDsaSigningKey, ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic};

    pub(crate) const SNI: &[u8] = b"api.oracle.example";
    pub(crate) const NOW: u64 = 1_765_152_000;

    fn msg(ty: u8, body: &[u8]) -> Vec<u8> {
        let mut m = vec![ty, (body.len() >> 16) as u8, (body.len() >> 8) as u8, body.len() as u8];
        m.extend_from_slice(body);
        m
    }

    pub(crate) fn seal(secret: &[u8; 32], seq: u64, inner: &[u8]) -> WireRecord {
        let (key, iv) = traffic_key_and_iv(secret);
        let aad = tls13_record_aad(inner.len()).unwrap();
        let (ciphertext, tag) = chacha20_poly1305_encrypt(&key, &record_nonce(&iv, seq), &aad, inner);
        WireRecord { ciphertext, tag }
    }

    /// One TLS 1.3 session with one request and one response, as the server and the wire see it.
    pub(crate) struct Session {
        pub(crate) handshake_secret: [u8; 32],
        pub(crate) shts: [u8; 32],
        pub(crate) client_hello: Vec<u8>,
        pub(crate) server_hello: Vec<u8>,
        pub(crate) flight: Vec<WireRecord>,
        pub(crate) handshake_hash: [u8; 32],
        pub(crate) request_plaintext: Vec<u8>,
        pub(crate) response_plaintext: Vec<u8>,
        pub(crate) wire: ExchangeWire,
    }

    impl Session {
        pub(crate) fn new(handshake_secret: [u8; 32], request: &[u8], response: &[u8]) -> Self {
            let mut name = vec![0u8, 0, SNI.len() as u8];
            name.extend_from_slice(SNI);
            let mut ext = vec![0, 0, 0, (name.len() + 2) as u8, 0, name.len() as u8];
            ext.extend_from_slice(&name);
            let mut ch = vec![3, 3];
            ch.extend_from_slice(&[0x11; 32]);
            ch.extend_from_slice(&[0, 0, 2, 0x13, 0x03, 1, 0, 0, ext.len() as u8]);
            ch.extend_from_slice(&ext);
            let client_hello = msg(1, &ch);
            let mut sh = vec![3, 3];
            sh.extend_from_slice(&[0x22; 32]);
            sh.extend_from_slice(&[0, 0x13, 0x03, 0, 0, 6, 0, 43, 0, 2, 3, 4]);
            let server_hello = msg(2, &sh);
            let hello_hash = sha256(&[client_hello.clone(), server_hello.clone()].concat());
            let shts = server_handshake_traffic_secret(&handshake_secret, &hello_hash);
            let mut plain = msg(8, &[0, 0]);
            plain.extend_from_slice(&msg(11, &[0, 0, 0, 8, 0, 0, 3, 0xAA, 0xBB, 0xCC, 0, 0]));
            plain.extend_from_slice(&msg(15, &[0x04, 0x03, 0, 2, 0xDE, 0xAD]));
            let mut transcript = [client_hello.clone(), server_hello.clone()].concat();
            transcript.extend_from_slice(&plain);
            let finished_key = hkdf_expand_label(&shts, b"finished", b"", 32);
            plain.extend_from_slice(&msg(20, &hmac_sha256(&finished_key, &sha256(&transcript))));
            transcript.extend_from_slice(&plain[plain.len() - 36..]);
            let handshake_hash = sha256(&transcript);
            plain.push(0x16);
            let flight = vec![seal(&shts, 0, &plain)];

            let mut request_plaintext = request.to_vec();
            request_plaintext.push(crate::TLS13_APP_DATA_CONTENT_TYPE);
            let mut response_plaintext = response.to_vec();
            response_plaintext.push(crate::TLS13_APP_DATA_CONTENT_TYPE);
            let cats = application_traffic_secret(&handshake_secret, Tls13Direction::Client, &handshake_hash);
            let sats = application_traffic_secret(&handshake_secret, Tls13Direction::Server, &handshake_hash);
            let wire = ExchangeWire {
                request_seq: 0,
                request: seal(&cats, 0, &request_plaintext),
                response_seq: 0,
                response: seal(&sats, 0, &response_plaintext),
            };
            Self {
                handshake_secret,
                shts,
                client_hello,
                server_hello,
                flight,
                handshake_hash,
                request_plaintext,
                response_plaintext,
                wire,
            }
        }

        pub(crate) fn observation(&self) -> NotaryObservation {
            NotaryObservation {
                client_hello: self.client_hello.clone(),
                server_hello: self.server_hello.clone(),
                flight: self.flight.clone(),
                wire: self.wire.clone(),
            }
        }
    }

    pub(crate) struct Member {
        pub(crate) notary: ThresholdNotary,
        signing_key: MlDsaSigningKey,
    }

    impl Member {
        pub(crate) fn sign(&self) -> impl Fn(&[u8], &[u8]) -> Option<Vec<u8>> + '_ {
            |message, context| ml_dsa_sign_deterministic(&self.signing_key, message, context)
        }
    }

    /// A `(t, n)` committee over a session's handshake secret, with each member's share.
    pub(crate) struct Committee {
        pub(crate) committee: NotaryCommittee,
        pub(crate) members: Vec<Member>,
        pub(crate) commitments: Vec<Digest50>,
    }

    pub(crate) fn committee(t: usize, n: usize, handshake_secret: &[u8; 32]) -> Committee {
        let keys: Vec<(Vec<u8>, MlDsaSigningKey)> =
            (0..n).map(|i| ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[0x40 + i as u8; 32])).collect();
        let committee = NotaryCommittee::new(t, keys.iter().map(|(pk, _)| proxy_key_hash(pk)).collect()).unwrap();
        let dealing = deal_handshake_secret(handshake_secret, &committee, &mut XofRng::from_seed([0x5D; 32]));
        let members = keys
            .into_iter()
            .zip(dealing.shares)
            .map(|((public_key, signing_key), share)| Member { notary: ThresholdNotary::new(public_key, share), signing_key })
            .collect();
        Committee { committee, members, commitments: dealing.commitments }
    }

    impl Committee {
        /// Member `i` signs the observation it made.
        pub(crate) fn sign(&mut self, i: usize, s: &Session, observation: &NotaryObservation) -> Result<NotarySignature, ZkTlsError> {
            let Committee { committee, members, commitments } = self;
            let member = &mut members[i];
            let signer = |m: &[u8], c: &[u8]| ml_dsa_sign_deterministic(&member.signing_key, m, c);
            member.notary.sign_exchange(
                committee,
                commitments,
                observation,
                &s.shts,
                NOW,
                NOW + 1,
                30,
                |evidence| evidence.sni_hostname == SNI,
                signer,
            )
        }

        /// Members `signers` sign the honest wire, and the signatures become an attestation.
        pub(crate) fn attest(&mut self, s: &Session, signers: &[usize]) -> ThresholdSessionAttestation {
            let observation = s.observation();
            let signatures = signers.iter().map(|&i| self.sign(i, s, &observation).unwrap()).collect();
            let transcript = self.members[signers[0]].notary.signed_transcript().unwrap().clone();
            ThresholdSessionAttestation::assemble(transcript, signatures)
        }

        pub(crate) fn release(&self, i: usize, attestation: &ThresholdSessionAttestation) -> Result<ShareRelease, ZkTlsError> {
            self.members[i].notary.release_share(&self.committee, attestation, self.members[i].sign())
        }
    }

    const REQUEST: &[u8] = b"GET /v1/price HTTP/1.1\r\nHost: api.oracle.example\r\nContent-Length: 0\r\n\r\n";
    const RESPONSE: &[u8] = b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\n{}";

    #[test]
    fn shamir_over_gf256_any_t_shares_reconstruct_and_fewer_do_not() {
        assert_eq!(gf_mul(0x57, 0x83), 0xC1);
        for a in 1..=255u8 {
            assert_eq!(gf_mul(a, gf_inv(a)), 1);
        }
        let secret = [0xA5; 32];
        for (t, n) in [(1, 1), (1, 4), (2, 3), (3, 5), (5, 5), (4, 9)] {
            let shares = shamir_split(&secret, t, n, &mut XofRng::from_seed([t as u8; 32]));
            let points: Vec<(u8, [u8; 32])> = shares.iter().enumerate().map(|(i, s)| ((i + 1) as u8, *s)).collect();
            // Every window of t shares reconstructs.
            for start in 0..=n - t {
                assert_eq!(interpolate_at(&points[start..start + t], 0), secret, "({t}, {n}) from {start}");
            }
            // t - 1 shares interpolate to something else (a degree t - 2 polynomial).
            if t >= 2 {
                assert_ne!(interpolate_at(&points[..t - 1], 0), secret);
            }
        }
    }

    #[test]
    fn a_committee_must_be_distinct_with_one_le_t_le_n() {
        let h = |b: u8| [b; 50];
        assert!(NotaryCommittee::new(0, vec![h(1)]).is_err());
        assert!(NotaryCommittee::new(3, vec![h(1), h(2)]).is_err());
        assert!(NotaryCommittee::new(2, vec![h(1), h(1), h(2)]).is_err());
        assert!(NotaryCommittee::new(1, vec![]).is_err());
        let a = NotaryCommittee::new(2, vec![h(1), h(2), h(3)]).unwrap();
        let b = NotaryCommittee::new(3, vec![h(1), h(2), h(3)]).unwrap();
        assert_ne!(a.digest(), b.digest());
    }

    #[test]
    fn a_quorum_of_t_distinct_members_attests_and_releases_for_several_t_and_n() {
        for (t, n) in [(1, 1), (2, 3), (3, 5)] {
            let s = Session::new([0x42; 32], REQUEST, RESPONSE);
            let mut c = committee(t, n, &s.handshake_secret);
            let signers: Vec<usize> = (n - t..n).collect();
            let attestation = c.attest(&s, &signers);
            assert!(attestation.verify(&c.committee, &s.wire).is_ok());
            let releases: Vec<ShareRelease> = signers.iter().map(|&i| c.release(i, &attestation).unwrap()).collect();
            let reconstruction = reconstruct_handshake_secret(&c.committee, &attestation.transcript, &releases).unwrap();
            assert_eq!(reconstruction.handshake_secret, s.handshake_secret);
            assert!(reconstruction.faulty_members.is_empty());
            // The reconstructed secret derives the server key the response was sealed under.
            let sats = application_traffic_secret(&reconstruction.handshake_secret, Tls13Direction::Server, &s.handshake_hash);
            assert_eq!(seal(&sats, 0, &s.response_plaintext), s.wire.response);
        }
    }

    #[test]
    fn fewer_than_t_signatures_or_unpinned_or_repeated_signers_are_refused() {
        let s = Session::new([0x42; 32], REQUEST, RESPONSE);
        let mut c = committee(3, 5, &s.handshake_secret);
        let full = c.attest(&s, &[0, 2, 4]);
        assert!(full.verify(&c.committee, &s.wire).is_ok());
        let mut short = full.clone();
        short.signatures.pop();
        assert!(short.verify(&c.committee, &s.wire).is_err());
        // The same member counted twice.
        let mut doubled = short.clone();
        doubled.signatures.push(short.signatures[1].clone());
        assert!(doubled.verify(&c.committee, &s.wire).is_err());
        // A signature under a key the committee does not pin, presented as member 1.
        let (outsider_pk, outsider_sk) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[0x99; 32]);
        let mut forged = short.clone();
        forged.signatures.insert(
            1,
            NotarySignature {
                member: 1,
                public_key: outsider_pk,
                signature: ml_dsa_sign_deterministic(&outsider_sk, &full.transcript.signing_message(), THRESHOLD_SESSION_DOMAIN)
                    .unwrap(),
            },
        );
        assert!(forged.verify(&c.committee, &s.wire).is_err());
        // A different committee threshold over the same keys.
        let lax = NotaryCommittee::new(2, c.committee.member_key_hashes().to_vec()).unwrap();
        assert!(full.verify(&lax, &s.wire).is_err());
    }

    #[test]
    fn a_tampered_request_or_response_record_is_not_what_the_quorum_signed() {
        let s = Session::new([0x42; 32], REQUEST, RESPONSE);
        let mut c = committee(2, 3, &s.handshake_secret);
        let attestation = c.attest(&s, &[0, 1]);
        for flip in [0, 1] {
            let mut wire = s.wire.clone();
            let record = if flip == 0 { &mut wire.request } else { &mut wire.response };
            record.ciphertext[3] ^= 1;
            assert!(attestation.verify(&c.committee, &wire).is_err());
        }
        let mut reseq = s.wire.clone();
        reseq.response_seq = 1;
        assert!(attestation.verify(&c.committee, &reseq).is_err());
    }

    #[test]
    fn no_share_is_released_before_a_quorum_signed_the_members_own_transcript() {
        let s = Session::new([0x42; 32], REQUEST, RESPONSE);
        let mut c = committee(3, 5, &s.handshake_secret);
        // A member that has signed nothing releases nothing.
        let quorum = c.attest(&s, &[0, 1, 2]);
        assert!(c.release(3, &quorum).is_err());
        // Two of three signatures: no member releases, not even a signer.
        let mut short = quorum.clone();
        short.signatures.pop();
        assert!(c.release(0, &short).is_err());
        // A quorum over another response: member 0 signed the honest one and refuses.
        let mut other_observation = s.observation();
        other_observation.wire.response.ciphertext[0] ^= 1;
        let mut other_c = committee(3, 5, &s.handshake_secret);
        let other: Vec<NotarySignature> = [1, 2, 3].iter().map(|&i| other_c.sign(i, &s, &other_observation).unwrap()).collect();
        let other_transcript = other_c.members[1].notary.signed_transcript().unwrap().clone();
        let other_quorum = ThresholdSessionAttestation::assemble(other_transcript, other);
        assert!(c.release(0, &other_quorum).is_err());
        // And a member does not sign a second, different transcript of the session.
        assert!(c.sign(0, &s, &other_observation).is_err());
        assert!(c.release(0, &quorum).is_ok());
    }

    #[test]
    fn a_member_refuses_a_flight_it_cannot_authenticate_or_a_skewed_clock() {
        let s = Session::new([0x42; 32], REQUEST, RESPONSE);
        let mut c = committee(2, 3, &s.handshake_secret);
        let observation = s.observation();
        let Committee { committee, members, commitments } = &mut c;
        let Member { notary, signing_key } = &mut members[0];
        let key: &MlDsaSigningKey = signing_key;
        let signer = |m: &[u8], ctx: &[u8]| ml_dsa_sign_deterministic(key, m, ctx);
        assert!(notary.sign_exchange(committee, commitments, &observation, &s.shts, NOW, NOW, 30, |_| false, signer).is_err());
        assert!(notary.sign_exchange(committee, commitments, &observation, &[0x99; 32], NOW, NOW, 30, |_| true, signer).is_err());
        assert!(notary.sign_exchange(committee, commitments, &observation, &s.shts, NOW, NOW + 31, 30, |_| true, signer).is_err());
        let mut swapped = commitments.clone();
        swapped.swap(0, 1);
        assert!(notary.sign_exchange(committee, &swapped, &observation, &s.shts, NOW, NOW, 30, |_| true, signer).is_err());
        assert!(notary.sign_exchange(committee, commitments, &observation, &s.shts, NOW, NOW, 30, |_| true, signer).is_ok());
    }

    #[test]
    fn a_lying_share_is_localized_and_the_honest_ones_still_reconstruct() {
        let s = Session::new([0x42; 32], REQUEST, RESPONSE);
        let mut c = committee(2, 4, &s.handshake_secret);
        let attestation = c.attest(&s, &[0, 1, 2, 3]);
        let mut releases: Vec<ShareRelease> = (0..4).map(|i| c.release(i, &attestation).unwrap()).collect();
        // Member 1 releases another share than it committed to, and signs it.
        let mut lie = releases[1].share.clone();
        lie.share[0] ^= 0x80;
        let digest = attestation.transcript.digest();
        releases[1] = ShareRelease {
            signature: ml_dsa_sign_deterministic(&c.members[1].signing_key, &share_release_message(&digest, &lie), THRESHOLD_SHARE_DOMAIN)
                .unwrap(),
            share: lie,
            public_key: releases[1].public_key.clone(),
        };
        // Member 3's release carries a bad signature.
        releases[3].signature[0] ^= 1;
        let reconstruction = reconstruct_handshake_secret(&c.committee, &attestation.transcript, &releases).unwrap();
        assert_eq!(reconstruction.handshake_secret, s.handshake_secret);
        assert_eq!(reconstruction.faulty_members, vec![1, 3]);
        // With only one good share left, nothing reconstructs, and the liars are named.
        let err = reconstruct_handshake_secret(&c.committee, &attestation.transcript, &releases[1..]).unwrap_err();
        assert!(matches!(err, ZkTlsError::Provenance(ref why) if why.contains("[1, 3]")), "{err:?}");
    }

    #[test]
    fn a_dealt_share_off_the_polynomial_is_localized_against_shts() {
        // A corrupt dealing: member 2's committed share is wrong. Its release opens its commitment,
        // so only the polynomial through the others, checked against `SHTS`, exposes it.
        let s = Session::new([0x42; 32], REQUEST, RESPONSE);
        let mut c = committee(2, 3, &s.handshake_secret);
        let mut bad = c.members[2].notary.share.clone();
        bad.share[5] ^= 1;
        c.commitments[2] = share_commitment(2, &bad.share, &bad.blinding);
        c.members[2].notary.share = bad;
        let attestation = c.attest(&s, &[0, 1, 2]);
        let releases: Vec<ShareRelease> = (0..3).rev().map(|i| c.release(i, &attestation).unwrap()).collect();
        let reconstruction = reconstruct_handshake_secret(&c.committee, &attestation.transcript, &releases).unwrap();
        assert_eq!(reconstruction.handshake_secret, s.handshake_secret);
        assert_eq!(reconstruction.faulty_members, vec![2]);
    }
}
