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
//! 1. The handshake is run by the committee itself ([`crate::distributed_handshake`]): the seats
//!    hold additive shares of the client's `X25519MLKEM768` keys, decapsulate and compute the
//!    RFC 8446 key schedule on shares, and open only `CHTS`, `SHTS` and the client application
//!    secret. The handshake secret
//!    ends up Shamir-shared over `GF(2^8)`, byte by byte, at the points `1..=n`
//!    ([`reshare_handshake_secret`]), with no dealer. Member `i` holds `(share_i, blinding_i)`;
//!    every member holds the vector of commitments `H(i, share_i, blinding_i)`. The client
//!    receives `SHTS` (it keys only the server's handshake flight) and the client application keys
//!    it needs to send its request. Nobody holds the handshake secret, so nobody can derive the
//!    server's application key.
//! 2. Every member relays the connection. It opens the server flight under `SHTS`, has the
//!    certificate chain and `CertificateVerify` checked for the server name under its pinned
//!    [`crate::key_schedule::CertPinPolicy`] ([`crate::key_schedule::verify_server_certificate`]
//!    for pinned WebPKI roots), and signs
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
//! 4. The client reconstructs the handshake secret from the good shares
//!    ([`reconstruct_handshake_secret`]); a share that fails its commitment, or lies off the
//!    polynomial the others agree on with `SHTS`, is named. It then proves both records under the
//!    key schedule ([`crate::session::prove_session_exchange`]).
//!
//! A session is one exchange. Once any share is out, whoever gathers `t` of them holds the
//! handshake secret and so `server_application_traffic_secret_0` for the rest of the connection,
//! and can seal "server" records under it. So a transcript is only ever about the first request
//! record and the first response record (`request_seq == response_seq == 0`): [`sign_exchange`]
//! refuses anything else and so does [`SessionExchangeTranscript::check`], which every verifier
//! runs. And a member signs nothing for a session once a share of it is out, its own
//! ([`ThresholdNotary::release_share`]) or another member's it has seen published
//! ([`ThresholdNotary::observe_release`]).
//!
//! The statement, for one single-exchange session. Let fewer than `t` members be corrupt, and let
//! each honest member's view of the server be unmediated: the records it relays are the ones on
//! its own connection to the server, not a copy an adversary can rewrite. A verifier that accepts
//! `t` signatures of distinct pinned members over a transcript holds at least one honest member's
//! signature. That member signed only the first records it relayed, and before any share of the
//! session was out, so when it relayed the response no coalition of the client and the corrupt
//! members held `t` shares: the server was the only party holding the key the record opens under.
//! With the record proof ([`crate::session`]) the response's plaintext is the server's, up to a
//! forged `ML-DSA-44` signature, a digest collision, a second preimage of `HMAC-SHA256` or an
//! unsound proof. The formal model is `PanZk.Bushel.ZkTlsProvenance.Threshold`; its `deferred`
//! hypothesis is what the single-exchange rule, the release rule and the topology discharge.
//!
//! Why each is needed. Without the sequence rule, a quorum over exchange 0 that used one honest
//! signer hands the client the server key, and a second honest member that had not yet signed
//! would sign a forged record at `response_seq >= 1`. Without the release rule or the topology,
//! the same forged record can be replayed at `response_seq == 0` to an honest member whose view
//! of the server the adversary controls. A corrupt member can publish its own opening early to
//! stop honest members from signing; that costs liveness, not the statement.
//!
//! Limits. The distributed handshake hides the secret from seats that follow its protocol; a seat
//! that deviates during the handshake is outside its statement (see
//! [`crate::distributed_handshake`] for exactly what that leaves open). Shamir sharing hides the
//! secret from `t - 1` shares unconditionally; the commitments hide it computationally. The
//! unmediated topology is a deployment requirement on how members reach the server.
//!
//! [`sign_exchange`]: ThresholdNotary::sign_exchange

use dreggference_wire::mldsa44::{MLDSA44_PK_LEN, MLDSA44_SIG_LEN, mldsa44_verify};
use dsig_field::keccak::digest50_framed as digest50;
use dsig_field::rng::XofRng;

use crate::ZkTlsError;
use crate::key_schedule::{
    CertPinPolicy, Tls13Direction, Tls13KeyBinding, WireRecord, open_server_handshake_flight,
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
/// Beyond the Reed-Solomon decoding radius, [`reconstruct_handshake_secret`] searches every
/// `t`-subset of the committed shares against `SHTS`, but only when there are at most this many
/// subsets; the search is decided before it starts, so it is complete when it runs.
pub const MAX_EXHAUSTIVE_RECONSTRUCTION_SUBSETS: usize = 1 << 12;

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

// Polynomials over GF(2^8): coefficients from the constant term up, with no trailing zero (the
// zero polynomial is empty). Addition and subtraction are both XOR.

fn poly_trim(mut p: Vec<u8>) -> Vec<u8> {
    while p.last() == Some(&0) {
        p.pop();
    }
    p
}

fn poly_add(a: &[u8], b: &[u8]) -> Vec<u8> {
    let mut out = vec![0u8; a.len().max(b.len())];
    for (o, &c) in out.iter_mut().zip(a) {
        *o ^= c;
    }
    for (o, &c) in out.iter_mut().zip(b) {
        *o ^= c;
    }
    poly_trim(out)
}

fn poly_mul(a: &[u8], b: &[u8]) -> Vec<u8> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut out = vec![0u8; a.len() + b.len() - 1];
    for (i, &x) in a.iter().enumerate() {
        for (j, &y) in b.iter().enumerate() {
            out[i + j] ^= gf_mul(x, y);
        }
    }
    poly_trim(out)
}

/// `(quotient, remainder)` of `a` by a nonzero `b`.
fn poly_divmod(a: &[u8], b: &[u8]) -> (Vec<u8>, Vec<u8>) {
    debug_assert!(!b.is_empty());
    let mut remainder = a.to_vec();
    if remainder.len() < b.len() {
        return (Vec::new(), remainder);
    }
    let lead_inv = gf_inv(b[b.len() - 1]);
    let mut quotient = vec![0u8; remainder.len() - b.len() + 1];
    for shift in (0..quotient.len()).rev() {
        let c = gf_mul(remainder[shift + b.len() - 1], lead_inv);
        quotient[shift] = c;
        if c != 0 {
            for (k, &bk) in b.iter().enumerate() {
                remainder[shift + k] ^= gf_mul(c, bk);
            }
        }
    }
    (poly_trim(quotient), poly_trim(remainder))
}

fn poly_eval(p: &[u8], x: u8) -> u8 {
    p.iter().rev().fold(0u8, |acc, &c| gf_mul(acc, x) ^ c)
}

/// Reed-Solomon decoding of `points` (distinct, nonzero `x`), byte by byte, by Gao's algorithm:
/// for each byte position, the polynomial of degree below `t` that disagrees with at most
/// `(m - t) / 2` of the `m` points, if there is one. Returns its coefficients per byte position.
///
/// The work is `O(m^2)` field operations per byte, whatever the order or the values of the points.
fn rs_decode(points: &[(u8, [u8; 32])], t: usize) -> Option<Vec<Vec<u8>>> {
    let m = points.len();
    if t == 0 || m < t {
        return None;
    }
    let radius = (m - t) / 2;
    // g0 = prod (X - x_i).
    let mut g0 = vec![1u8];
    for &(x, _) in points {
        g0 = poly_mul(&g0, &[x, 1]);
    }
    // The Lagrange basis l_i = (g0 / (X - x_i)) / prod_{j != i} (x_i - x_j), shared by every byte.
    let basis: Vec<Vec<u8>> = points
        .iter()
        .map(|&(xi, _)| {
            let (quotient, _) = poly_divmod(&g0, &[xi, 1]);
            let scale = gf_inv(poly_eval(&quotient, xi));
            poly_trim(quotient.iter().map(|&c| gf_mul(c, scale)).collect())
        })
        .collect();
    let mut decoded = Vec::with_capacity(32);
    for byte in 0..32 {
        // g1: the interpolant through all m points at this byte.
        let mut g1 = vec![0u8; m];
        for (l, &(_, y)) in basis.iter().zip(points) {
            for (g, &c) in g1.iter_mut().zip(l) {
                *g ^= gf_mul(c, y[byte]);
            }
        }
        let g1 = poly_trim(g1);
        // Partial extended Euclid on (g0, g1), stopping at the first remainder of degree below
        // (m + t) / 2; its Bezout coefficient v is the error locator.
        let (mut r0, mut r1) = (g0.clone(), g1);
        let (mut v0, mut v1) = (Vec::new(), vec![1u8]);
        while !r1.is_empty() && 2 * (r1.len() - 1) >= m + t {
            let (q, rem) = poly_divmod(&r0, &r1);
            let v2 = poly_add(&v0, &poly_mul(&q, &v1));
            r0 = std::mem::replace(&mut r1, rem);
            v0 = std::mem::replace(&mut v1, v2);
        }
        let (f, rem) = poly_divmod(&r1, &v1);
        if !rem.is_empty() || f.len() > t {
            return None;
        }
        let disagreements = points.iter().filter(|&&(x, y)| poly_eval(&f, x) != y[byte]).count();
        if disagreements > radius {
            return None;
        }
        decoded.push(f);
    }
    Some(decoded)
}

/// `C(m, t)`, saturating at `usize::MAX`.
fn binomial(m: usize, t: usize) -> usize {
    if t > m {
        return 0;
    }
    let t = t.min(m - t);
    let mut out: u128 = 1;
    for i in 0..t {
        out = out * (m - i) as u128 / (i + 1) as u128;
        if out > usize::MAX as u128 {
            return usize::MAX;
        }
    }
    out as usize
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

/// Turn the seats' XOR shares of the handshake secret into a `(t, n)` dealing with no dealer.
///
/// Seat `i` splits its own XOR share `xor_shares[i]` with Shamir's scheme (its randomness
/// `rngs[i]`) and sends the piece at the point `j + 1` to member `j` over a private channel.
/// Member `j`'s share is the XOR of the pieces it received: Shamir sharing over `GF(2^8)` is
/// linear over `GF(2)`, so those are shares of the XOR of the seats' secrets on a polynomial of
/// degree below `t` that no seat knows. Each member then commits to its share under a blinding of
/// its own. A coalition of fewer than `t` members holds fewer than `t` points of every honest
/// seat's polynomial and learns nothing about that seat's XOR share.
///
/// A seat that sends pieces off a polynomial of degree below `t` produces a dealing that
/// [`reconstruct_handshake_secret`] decodes around or refuses against `SHTS`; it cannot make a
/// wrong secret reconstruct.
pub fn reshare_handshake_secret(
    xor_shares: &[[u8; 32]],
    committee: &NotaryCommittee,
    rngs: &mut [XofRng],
) -> Result<HandshakeSecretDealing, ZkTlsError> {
    let n = committee.size();
    if xor_shares.len() != n || rngs.len() != n {
        return provenance("resharing needs one XOR share and one source of randomness per committee member");
    }
    let mut values = vec![[0u8; 32]; n];
    for (xor_share, rng) in xor_shares.iter().zip(rngs.iter_mut()) {
        for (value, piece) in values.iter_mut().zip(shamir_split(xor_share, committee.threshold, n, rng)) {
            for (v, p) in value.iter_mut().zip(piece) {
                *v ^= p;
            }
        }
    }
    let shares: Vec<NotaryShare> = values
        .into_iter()
        .zip(rngs.iter_mut())
        .enumerate()
        .map(|(member, (share, rng))| {
            let mut blinding = [0u8; 32];
            rng.fill(&mut blinding);
            NotaryShare { member, share, blinding }
        })
        .collect();
    let commitments = shares.iter().map(|s| share_commitment(s.member, &s.share, &s.blinding)).collect();
    Ok(HandshakeSecretDealing { shares, commitments })
}

/// Share a known `handshake_secret` `(t, n)` across `committee`: the trusted dealer the
/// distributed handshake replaced, kept for tests that start from a fixed secret.
#[cfg(test)]
pub(crate) fn deal_handshake_secret(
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

fn check_first_records(request_seq: u64, response_seq: u64) -> Result<(), ZkTlsError> {
    if request_seq != 0 || response_seq != 0 {
        return provenance(format!(
            "a threshold session is one exchange: records ({request_seq}, {response_seq}) are not the first ones (0, 0)"
        ));
    }
    Ok(())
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

    /// Whether this transcript is about the first records of the session: a session is one
    /// exchange, because after its shares are out the client holds the server's key.
    pub fn check_single_exchange(&self) -> Result<(), ZkTlsError> {
        check_first_records(self.request_seq, self.response_seq)
    }

    /// Whether this transcript is about `committee` and exactly the records of `wire`, the first
    /// request and response records of the session.
    pub fn check(&self, committee: &NotaryCommittee, wire: &ExchangeWire) -> Result<(), ZkTlsError> {
        self.check_single_exchange()?;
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
        self.transcript.check_single_exchange()?;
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

/// A committee member for one session: its key, its share, the one transcript it has signed,
/// and whether a share of the session is out.
pub struct ThresholdNotary {
    member: usize,
    public_key: Vec<u8>,
    share: NotaryShare,
    signed: Option<SessionExchangeTranscript>,
    /// Set once this member released its share or saw another member's opening: from then on
    /// the server's key may be known to the client, and the member signs nothing.
    shares_out: bool,
}

impl ThresholdNotary {
    /// Member `share.member` with `ML-DSA-44` key `public_key`.
    pub fn new(public_key: Vec<u8>, share: NotaryShare) -> Self {
        Self { member: share.member, public_key, share, signed: None, shares_out: false }
    }

    /// Whether a share of this session is out (released here, or observed), after which this
    /// member signs nothing for it.
    pub fn shares_out(&self) -> bool {
        self.shares_out
    }

    /// Record a share release published for this session. The release counts if it opens its
    /// member's commitment in `share_commitments`, the dealing this member's own share is in: an
    /// opening is the share itself, so whatever signatures it carries, the share is out. From then
    /// on this member signs nothing for the session.
    pub fn observe_release(
        &mut self,
        committee: &NotaryCommittee,
        share_commitments: &[Digest50],
        release: &ShareRelease,
    ) -> Result<(), ZkTlsError> {
        self.check_dealing(committee, share_commitments)?;
        let member = release.share.member;
        if share_commitments.get(member)
            != Some(&share_commitment(member, &release.share.share, &release.share.blinding))
        {
            return provenance("the release does not open a commitment of this session's dealing");
        }
        self.shares_out = true;
        Ok(())
    }

    /// The commitments are this committee's dealing and hold this member's own share at its place.
    fn check_dealing(&self, committee: &NotaryCommittee, share_commitments: &[Digest50]) -> Result<(), ZkTlsError> {
        if share_commitments.len() != committee.size()
            || share_commitments.get(self.member)
                != Some(&share_commitment(self.member, &self.share.share, &self.share.blinding))
        {
            return provenance("the dealt commitments do not hold this member's share");
        }
        Ok(())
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
    /// opens under `shts` and its pinned certificate policy `certificates` ([`CertPinPolicy`])
    /// accepts the chain and `CertificateVerify` for the server name at `now_unix_s`, and
    /// `timestamp_unix_s` is within `max_skew_s` of its own clock `now_unix_s`.
    /// The records signed are the ones in `observation`, digested by the member itself, and they
    /// must be the session's first records (`request_seq == response_seq == 0`).
    ///
    /// A member signs one transcript per session: a second, different one is refused, and once a
    /// share of the session is out ([`Self::release_share`], [`Self::observe_release`]) every
    /// transcript is refused, the one it signed included.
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
        certificates: &CertPinPolicy,
        sign: impl FnOnce(&[u8], &[u8]) -> Option<Vec<u8>>,
    ) -> Result<NotarySignature, ZkTlsError> {
        if self.shares_out {
            return provenance("a share of this session is out: its server key may be known, so nothing more is signed");
        }
        committee.check_member(self.member, &self.public_key)?;
        self.check_dealing(committee, share_commitments)?;
        check_first_records(observation.wire.request_seq, observation.wire.response_seq)?;
        if timestamp_unix_s.abs_diff(now_unix_s) > max_skew_s {
            return provenance("the proposed timestamp is outside this member's clock skew");
        }
        let opening = open_server_handshake_flight(&observation.client_hello, &observation.server_hello, &observation.flight, shts)?;
        if !sni_is_canonical(&opening.certificate.sni_hostname) {
            return provenance("the server name is not a canonical lowercase hostname");
        }
        let Ok(member_clock) = i64::try_from(now_unix_s) else {
            return provenance("this member's clock is out of range");
        };
        certificates.verify(&opening.certificate, member_clock).map_err(|e| {
            ZkTlsError::Provenance(format!("the certificate policy refused the server's chain or its CertificateVerify: {e:?}"))
        })?;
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
    /// any other transcript, nothing is released. After a release the member signs nothing more
    /// for the session.
    pub fn release_share(
        &mut self,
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
        self.shares_out = true;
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
/// member's commitment in the transcript; every other release is faulty. That check is one per
/// release. Under the trusted dealer it already leaves only good shares; a dealing can still hold
/// committed shares off the polynomial (a distributed dealing with a corrupt contributor), so the
/// counted shares, in member order, are then Reed-Solomon decoded (Gao's algorithm): with `m`
/// counted shares of which at most `(m - t) / 2` lie, the polynomial is found in `O(m^2)` work
/// per byte whatever the order of `releases`. Its secret must derive the transcript's `SHTS`, and
/// every counted share off it is faulty.
///
/// Beyond that radius the only witness left is `SHTS`, and every `t`-subset is tried against it
/// when there are at most [`MAX_EXHAUSTIVE_RECONSTRUCTION_SUBSETS`] of them. Otherwise, or with
/// fewer than `t` good shares, the result is an error naming the faulty members found.
pub fn reconstruct_handshake_secret(
    committee: &NotaryCommittee,
    transcript: &SessionExchangeTranscript,
    releases: &[ShareRelease],
) -> Result<Reconstruction, ZkTlsError> {
    transcript.check_single_exchange()?;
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
    let derives_shts = |secret: &[u8; 32]| {
        server_handshake_traffic_secret(secret, &transcript.hello_hash) == transcript.server_handshake_traffic_secret
    };
    committed.sort_unstable_by_key(|&(member, _)| member);
    let points: Vec<(u8, [u8; 32])> = committed.iter().map(|&(member, share)| ((member + 1) as u8, share)).collect();
    if points.len() >= t {
        if let Some(decoded) = rs_decode(&points, t) {
            let secret: [u8; 32] = core::array::from_fn(|byte| decoded[byte].first().copied().unwrap_or(0));
            if derives_shts(&secret) {
                for (&(member, _), &(x, y)) in committed.iter().zip(&points) {
                    if decoded.iter().zip(y).any(|(f, yb)| poly_eval(f, x) != yb) {
                        faulty.push(member);
                    }
                }
                faulty.sort_unstable();
                return Ok(Reconstruction { handshake_secret: secret, faulty_members: faulty });
            }
        }
        if binomial(points.len(), t) <= MAX_EXHAUSTIVE_RECONSTRUCTION_SUBSETS {
            let mut subset: Vec<usize> = (0..t).collect();
            loop {
                let chosen: Vec<(u8, [u8; 32])> = subset.iter().map(|&i| points[i]).collect();
                let secret = interpolate_at(&chosen, 0);
                if derives_shts(&secret) {
                    for (&(member, _), &(x, y)) in committed.iter().zip(&points) {
                        if interpolate_at(&chosen, x) != y {
                            faulty.push(member);
                        }
                    }
                    faulty.sort_unstable();
                    return Ok(Reconstruction { handshake_secret: secret, faulty_members: faulty });
                }
                if !next_subset(&mut subset, points.len()) {
                    break;
                }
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
    use dsig_mldsa::{MlDsaLevel, MlDsaSigningKey, ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic};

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
            let (client_hello, server_hello) = Self::fixed_hellos();
            Self::with_hellos(handshake_secret, client_hello, server_hello, request, response)
        }

        /// A `ClientHello` and a `ServerHello` with no key shares, for sessions whose handshake
        /// secret is given.
        fn fixed_hellos() -> (Vec<u8>, Vec<u8>) {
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
            (client_hello, msg(2, &sh))
        }

        /// The session a server runs from `handshake_secret` after these two hellos.
        pub(crate) fn with_hellos(
            handshake_secret: [u8; 32],
            client_hello: Vec<u8>,
            server_hello: Vec<u8>,
            request: &[u8],
            response: &[u8],
        ) -> Self {
            let hello_hash = sha256(&[client_hello.clone(), server_hello.clone()].concat());
            let shts = server_handshake_traffic_secret(&handshake_secret, &hello_hash);
            let mut plain = msg(8, &[0, 0]);
            plain.extend_from_slice(&crate::key_schedule::test_server::certificate_messages(
                &[client_hello.as_slice(), server_hello.as_slice(), plain.as_slice()].concat(),
            ));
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
        pub(crate) signing_key: MlDsaSigningKey,
    }

    /// A `(t, n)` committee over a session's handshake secret, with each member's share.
    pub(crate) struct Committee {
        pub(crate) committee: NotaryCommittee,
        pub(crate) members: Vec<Member>,
        pub(crate) commitments: Vec<Digest50>,
    }

    pub(crate) fn committee_keys(n: usize) -> Vec<(Vec<u8>, MlDsaSigningKey)> {
        (0..n).map(|i| ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[0x40 + i as u8; 32])).collect()
    }

    pub(crate) fn committee(t: usize, n: usize, handshake_secret: &[u8; 32]) -> Committee {
        let keys = committee_keys(n);
        let committee = NotaryCommittee::new(t, keys.iter().map(|(pk, _)| proxy_key_hash(pk)).collect()).unwrap();
        let dealing = deal_handshake_secret(handshake_secret, &committee, &mut XofRng::from_seed([0x5D; 32]));
        committee_from_dealing(committee, keys, dealing)
    }

    /// The members of `committee` holding the shares of `dealing`, however it was produced.
    pub(crate) fn committee_from_dealing(
        committee: NotaryCommittee,
        keys: Vec<(Vec<u8>, MlDsaSigningKey)>,
        dealing: HandshakeSecretDealing,
    ) -> Committee {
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
                &crate::key_schedule::test_server::pin_policy(),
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

        pub(crate) fn release(&mut self, i: usize, attestation: &ThresholdSessionAttestation) -> Result<ShareRelease, ZkTlsError> {
            let Committee { committee, members, .. } = self;
            let member = &mut members[i];
            let signer = |m: &[u8], c: &[u8]| ml_dsa_sign_deterministic(&member.signing_key, m, c);
            member.notary.release_share(committee, attestation, signer)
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
        let policy = crate::key_schedule::test_server::pin_policy();
        // A policy pinning another root, and one pinning another leaf key, refuse the real flight.
        let stranger = crate::key_schedule::tests::test_pki(&["api.oracle.example"], false);
        let foreign = CertPinPolicy::pinned_webpki_roots(vec![stranger.root_der]).unwrap();
        assert!(notary.sign_exchange(committee, commitments, &observation, &s.shts, NOW, NOW, 30, &foreign, signer).is_err());
        let other_key = CertPinPolicy::pinned_spki_sha256(vec![[0x11; 32]]).unwrap();
        assert!(notary.sign_exchange(committee, commitments, &observation, &s.shts, NOW, NOW, 30, &other_key, signer).is_err());
        assert!(notary.sign_exchange(committee, commitments, &observation, &[0x99; 32], NOW, NOW, 30, &policy, signer).is_err());
        assert!(notary.sign_exchange(committee, commitments, &observation, &s.shts, NOW, NOW + 31, 30, &policy, signer).is_err());
        let mut swapped = commitments.clone();
        swapped.swap(0, 1);
        assert!(notary.sign_exchange(committee, &swapped, &observation, &s.shts, NOW, NOW, 30, &policy, signer).is_err());
        assert!(notary.sign_exchange(committee, commitments, &observation, &s.shts, NOW, NOW, 30, &policy, signer).is_ok());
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

    /// A member that has seen another member's opening published signs nothing for the session;
    /// a "release" that opens no commitment of its dealing changes nothing.
    #[test]
    fn threshold_a_member_that_saw_a_release_signs_nothing_for_the_session() {
        let s = Session::new([0x42; 32], REQUEST, RESPONSE);
        let mut c = committee(3, 5, &s.handshake_secret);
        let quorum = c.attest(&s, &[0, 1, 2]);
        let release = c.release(0, &quorum).unwrap();
        assert!(c.members[0].notary.shares_out());
        let mut bogus = release.clone();
        bogus.share.blinding[0] ^= 1;
        let Committee { committee, members, commitments } = &mut c;
        assert!(members[4].notary.observe_release(committee, commitments, &bogus).is_err());
        assert!(!members[4].notary.shares_out());
        // Another dealing's commitments do not hold member 4's share.
        let mut foreign = commitments.clone();
        foreign[4] = [0u8; 50];
        assert!(members[4].notary.observe_release(committee, &foreign, &release).is_err());
        members[4].notary.observe_release(committee, commitments, &release).unwrap();
        assert!(members[4].notary.shares_out());
        assert!(c.sign(4, &s, &s.observation()).is_err());
        // Member 3 saw nothing and still signs the first exchange.
        assert!(c.sign(3, &s, &s.observation()).is_ok());
    }

    /// A `(t, n)` dealing over `secret` with the committed shares of `liars` moved off the
    /// polynomial (as a corrupt contributor to a distributed dealing could), a quorum of honest
    /// `signers`, and every member's release, signed for that quorum's transcript, in `order`.
    fn releases_with_committed_liars(
        t: usize,
        n: usize,
        liars: &[usize],
        signers: &[usize],
        order: impl Fn(usize) -> usize,
    ) -> (Session, Committee, ThresholdSessionAttestation, Vec<ShareRelease>) {
        let s = Session::new([0x42; 32], REQUEST, RESPONSE);
        let mut c = committee(t, n, &s.handshake_secret);
        for &liar in liars {
            let mut bad = c.members[liar].notary.share.clone();
            bad.share[liar % 32] ^= 0x5A;
            bad.share[(liar * 7 + 3) % 32] ^= 0x01;
            c.commitments[liar] = share_commitment(liar, &bad.share, &bad.blinding);
            c.members[liar].notary.share = bad;
        }
        let attestation = c.attest(&s, signers);
        let digest = attestation.transcript.digest();
        let releases = (0..n)
            .map(|k| {
                let i = order(k);
                let share = c.members[i].notary.share.clone();
                ShareRelease {
                    signature: ml_dsa_sign_deterministic(
                        &c.members[i].signing_key,
                        &share_release_message(&digest, &share),
                        THRESHOLD_SHARE_DOMAIN,
                    )
                    .unwrap(),
                    public_key: c.members[i].notary.public_key.clone(),
                    share,
                }
            })
            .collect();
        (s, c, attestation, releases)
    }

    /// `(4, 76)` with one committed liar released first: `C(75, 3) = 67,525` subsets through the
    /// liar precede the first good one in release order, more than any fixed subset budget of
    /// `2^16`. Decoding does not depend on the order.
    #[test]
    fn threshold_reconstruction_decodes_past_a_committed_liar_released_first() {
        let (t, n) = (4, 76);
        assert!(binomial(n - 1, t - 1) > 1 << 16);
        let (s, c, attestation, releases) = releases_with_committed_liars(t, n, &[0], &[72, 73, 74, 75], |k| k);
        let reconstruction = reconstruct_handshake_secret(&c.committee, &attestation.transcript, &releases).unwrap();
        assert_eq!(reconstruction.handshake_secret, s.handshake_secret);
        assert_eq!(reconstruction.faulty_members, vec![0]);
    }

    #[test]
    fn threshold_reconstruction_decodes_up_to_the_radius_in_any_release_order() {
        let (t, n) = (4, 76);
        // (76 - 4) / 2 = 36 committed liars, the decoding radius, released in reverse order.
        let liars: Vec<usize> = (0..36).map(|k| (k * 2 + 1) % n).collect();
        let mut sorted = liars.clone();
        sorted.sort_unstable();
        let (s, c, attestation, releases) = releases_with_committed_liars(t, n, &liars, &[0, 2, 4, 6], |k| n - 1 - k);
        let reconstruction = reconstruct_handshake_secret(&c.committee, &attestation.transcript, &releases).unwrap();
        assert_eq!(reconstruction.handshake_secret, s.handshake_secret);
        assert_eq!(reconstruction.faulty_members, sorted);
        // Several liars mixed with a release that fails its signature: both kinds are named.
        let few = [3, 9, 40, 41, 70];
        let (s, c, attestation, mut releases) = releases_with_committed_liars(t, n, &few, &[0, 1, 2, 4], |k| (k * 5) % n);
        let unsigned = releases.iter().position(|r| r.share.member == 10).unwrap();
        releases[unsigned].signature[0] ^= 1;
        let reconstruction = reconstruct_handshake_secret(&c.committee, &attestation.transcript, &releases).unwrap();
        assert_eq!(reconstruction.handshake_secret, s.handshake_secret);
        assert_eq!(reconstruction.faulty_members, vec![3, 9, 10, 40, 41, 70]);
    }

    #[test]
    fn threshold_rs_decode_is_exact_within_the_radius() {
        let secret = [0x3C; 32];
        for (t, n) in [(1, 3), (2, 7), (4, 12), (5, 5)] {
            let shares = shamir_split(&secret, t, n, &mut XofRng::from_seed([n as u8; 32]));
            let mut points: Vec<(u8, [u8; 32])> = shares.iter().enumerate().map(|(i, s)| ((i + 1) as u8, *s)).collect();
            let radius = (n - t) / 2;
            for e in 0..=radius {
                let decoded = rs_decode(&points, t).unwrap();
                let got: [u8; 32] = core::array::from_fn(|b| decoded[b].first().copied().unwrap_or(0));
                assert_eq!(got, secret, "({t}, {n}) with {e} errors");
                if e < radius {
                    points[e * 2].1[e] ^= 0xFF;
                }
            }
        }
    }

    #[test]
    fn threshold_sign_refuses_records_other_than_the_first() {
        let s = Session::new([0x42; 32], REQUEST, RESPONSE);
        let mut c = committee(2, 3, &s.handshake_secret);
        for (request_seq, response_seq) in [(0, 1), (1, 0), (1, 1), (7, 9)] {
            let mut observation = s.observation();
            observation.wire.request_seq = request_seq;
            observation.wire.response_seq = response_seq;
            let err = c.sign(0, &s, &observation).unwrap_err();
            assert!(matches!(err, ZkTlsError::Provenance(ref why) if why.contains("one exchange")), "{err:?}");
        }
        assert!(c.sign(0, &s, &s.observation()).is_ok());
    }
}
