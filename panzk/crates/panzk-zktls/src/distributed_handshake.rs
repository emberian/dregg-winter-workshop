//! The dealerless TLS 1.3 handshake of a notary committee, for the hybrid post-quantum group
//! `X25519MLKEM768`: the key exchange secrets and the handshake secret are computed among the
//! seats and never exist at any one of them.
//!
//! This is step 1 of [`crate::threshold_notary`]: its output is a [`HandshakeSecretDealing`],
//! every seat's Shamir share of the handshake secret and everyone's commitments, with no dealer.
//! The committee as a whole is the TLS client. No `P-256` is involved anywhere.
//!
//! The protocol, for `n` seats:
//!
//! 1. **Key generation**, two commit-then-open exchanges.
//!    * `X25519`: seat `i` draws a scalar `x_i` (a multiple of the cofactor) and commits to
//!      `X_i = x_i * B`, a Schnorr proof that it knows `x_i`, and 32 bytes of matrix seed. The
//!      joint share is `X = sum X_i`; the `ML-KEM` matrix seed `rho` is a hash of every seat's.
//!    * `ML-KEM-768`: seat `i` samples its own `(s_i, e_i)` from the FIPS 203 distribution and
//!      commits to `t_i = A s_i + e_i`. The joint encapsulation key is `(sum t_i, rho)`, an
//!      ordinary `ML-KEM-768` key ([`dsig_realcrypto::mlkem::AdditiveKeyShare`]).
//!
//!    Committing before opening keeps a seat from choosing its share as a function of the
//!    others' (a rogue share that cancels them and leaves the seat holding the whole key). The
//!    `ClientHello` key share is `ek || u(X)`.
//! 2. **Shared decapsulation.** With the server's `ct || u(Y)`:
//!    * each seat computes by itself its additive share modulo `q` of `w = v - s^T u`, which is
//!      linear in its `s_i`. The message is `w` rounded, and the rounding happens in the circuit
//!      below, so nobody sees `w` or the message.
//!    * each seat computes the point `x_i * Y` by itself. The u-coordinate of their sum, the
//!      `X25519` secret, is computed on additive shares over `GF(2^255 - 19)` with the affine
//!      Montgomery addition law: per addition one opening of the slope's denominator times a
//!      shared uniform mask, and three or four Beaver multiplications.
//! 3. **Key schedule.** A Boolean circuit takes each seat's shares as its private input. It adds
//!    the shares of `w` modulo `q` and rounds each coefficient to a message bit, hashes the
//!    message with the key's hash (`SHA3-512`, one `Keccak-f`) to the `ML-KEM` shared secret,
//!    adds the shares of the `X25519` secret modulo `p`, and runs RFC 8446 §7.1 on the 64-byte
//!    concatenation: `HKDF-Extract` to the handshake secret, `Derive-Secret` to the client and
//!    server handshake traffic secrets and to the master secret. A second circuit derives
//!    `client_application_traffic_secret_0`. Both are evaluated on XOR shares
//!    ([`crate::mpc_circuit`]). The seats open `CHTS` and `SHTS` (they key only the handshake
//!    flights), and later `CATS_0` so that the request can be sent. Nothing else is opened: the
//!    handshake secret and the master secret stay shared.
//! 4. **Resharing.** Each seat splits its XOR share of the handshake secret with Shamir's scheme
//!    over `GF(2^8)` and sends one piece to every seat; a seat's share is the XOR of the pieces it
//!    got ([`crate::threshold_notary::reshare_handshake_secret`]). From here on the committee is
//!    the `(t, n)` deferred-decryption notary: `server_application_traffic_secret_0` is derived by
//!    nobody until `t` seats have signed the wire and released.
//!
//! Every Beaver triple comes from oblivious transfer between pairs of seats, bootstrapped from
//! `ML-KEM-768` ([`crate::mpc_ot`]), so there is no trusted party and no elliptic curve in the
//! preprocessing either.
//!
//! Why the Fujisaki-Okamoto check of `ML-KEM.Decaps` is not computed. The decapsulation key is
//! used for one ciphertext and then destroyed, and the only party that can choose that ciphertext
//! is the server, which knows the shared secret it encapsulated. A malformed ciphertext makes the
//! seats derive a secret the server does not have, the server's `Finished` does not verify under
//! the opened `SHTS`, and the handshake is aborted with nothing learned about a key that is
//! already gone. Re-encryption inside the circuit would cost ten times the gates for nothing.
//! This argument needs the key to be single-use, and [`DealerlessHandshake`] makes a fresh one
//! per handshake and drops it at decapsulation.
//!
//! The statement. Let every seat follow the protocol (seats may be curious and may pool what they
//! saw). Then any coalition of at most `n - 1` seats learns nothing about either key exchange
//! secret, the handshake secret or the master secret beyond the opened `CHTS`, `SHTS` and
//! `CATS_0`, which are `HKDF` outputs under distinct labels; after resharing, any coalition of at
//! most `t - 1` seats learns nothing about the handshake secret. In particular no single seat
//! can derive the server's application key, which is what the trusted dealer could. The
//! confidentiality of the handshake against a recording adversary rests on `ML-KEM-768` (and
//! `X25519`), and that of the seats' computation on module-LWE and `ChaCha20`.
//!
//! Limits, stated because they are real.
//!
//! * **Passive security only.** A seat that deviates from the protocol is not covered by the
//!   statement. The triples carry no MACs and the OT extension has no consistency check, so a
//!   deviating seat can shift any shared value, and by watching whether the handshake then fails
//!   it can test a predicate of the (single-use) secrets per attempt; with malformed OT messages
//!   it can attack the other seats' triple shares directly. What a deviation cannot do unnoticed
//!   is change the outcome: a wrong `SHTS` does not open the server's flight and a wrong
//!   handshake secret does not derive the signed `SHTS` at reconstruction. Closing this needs
//!   authenticated triples (SPDZ or TinyOT style MACs) and a checked OT extension.
//! * **Rounds.** The Boolean phase takes one round of broadcast per `AND` level, several thousand
//!   in all ([`HandshakeCost`]), nearly all of them `SHA-256`. On one machine that is
//!   milliseconds; between seats it is that many round trips, so the seats must be close to each
//!   other on the network. A constant-round (garbled-circuit) evaluation would remove this and is
//!   not built here.
//! * **Decryption failures.** The joint `ML-KEM` secret is a sum of `n` samples, so its noise is
//!   wider than FIPS 203's: an honest server's ciphertext rounds wrongly, and the handshake
//!   aborts, with probability below `2^-83`, `2^-55` and `2^-32` for two, three and five seats.
//!   [`MAX_SEATS`] is five for that reason.
//! * **In process.** This module is the seats' computation and every message between them, driven
//!   by [`DealerlessHandshake`] as the broadcast and pairwise channels. It carries no transport,
//!   and the private channels it assumes (for OT messages and resharing pieces) are the
//!   deployment's to provide.
//! * `X25519MLKEM768` is the only group. A server that does not accept it is refused rather than
//!   offered a classical one.

use curve25519_dalek::constants::ED25519_BASEPOINT_POINT;
use curve25519_dalek::edwards::{CompressedEdwardsY, EdwardsPoint};
use curve25519_dalek::montgomery::MontgomeryPoint;
use curve25519_dalek::scalar::Scalar;
use curve25519_dalek::traits::IsIdentity;
use dsig_field::keccak::sha3_256;
use dsig_field::rng::XofRng;
use dsig_realcrypto::mlkem::{AdditiveKeyShare, combine_encapsulation_key};
use dsig_realcrypto::mlkem768;
use dsig_realcrypto::sha256::{H0, compress, hmac_sha256, sha256};

use crate::ZkTlsError;
use crate::fe25519::{self, Fe, montgomery_affine};
use crate::key_schedule::{
    SIG_ECDSA_SECP256R1_SHA256, SIG_ECDSA_SECP384R1_SHA384, SIG_ED25519, SIG_RSA_PSS_RSAE_SHA256, SIG_RSA_PSS_RSAE_SHA384,
    SIG_RSA_PSS_RSAE_SHA512, TLS13_CHACHA20_POLY1305_SHA256, hkdf_expand_label, hkdf_label_message, server_hello_key_share,
};
use crate::mpc_circuit::{
    Circuit, CircuitBuilder, FALSE, GmwSeat, GmwStats, KeccakLane, Sha256Block, TRUE, Wire, Word, run_gmw, scheduled_block_bits,
};
use crate::mpc_ot::{CommitteeOt, FieldTriple, PreprocessingStats, SeatTriples, random_field};
use crate::threshold_notary::{HandshakeSecretDealing, NotaryCommittee, reshare_handshake_secret};

/// The `NamedGroup` of `X25519MLKEM768`.
pub const GROUP_X25519_MLKEM768: u16 = 0x11EC;
/// The client's key share: the `ML-KEM-768` encapsulation key, then the `X25519` share.
pub const CLIENT_KEY_SHARE_BYTES: usize = mlkem768::EK_BYTES + 32;
/// The server's key share: the `ML-KEM-768` ciphertext, then the `X25519` share.
pub const SERVER_KEY_SHARE_BYTES: usize = mlkem768::CT_BYTES + 32;
/// The largest committee: beyond it the summed `ML-KEM` noise fails too often (module docs).
pub const MAX_SEATS: usize = 5;

const KEM_RANK: usize = 3;
const KEM_Q: u64 = 3329;
/// Bits of one seat's private input to the first circuit: 256 coefficients of 12 bits, then 255
/// bits of its share of the `X25519` secret.
const SEAT_INPUT_BITS: usize = 256 * 12 + 255;

fn handshake<T>(why: impl Into<String>) -> Result<T, ZkTlsError> {
    Err(ZkTlsError::Handshake(why.into()))
}

fn random_32(rng: &mut XofRng) -> [u8; 32] {
    let mut bytes = [0u8; 32];
    rng.fill(&mut bytes);
    bytes
}

fn random_scalar(rng: &mut XofRng) -> Scalar {
    let mut wide = [0u8; 64];
    rng.fill(&mut wide);
    Scalar::from_bytes_mod_order_wide(&wide)
}

fn framed(domain: &[u8], session: &[u8], seat: usize, parts: &[&[u8]]) -> [u8; 32] {
    let mut m = Vec::with_capacity(64 + session.len() + parts.iter().map(|p| p.len()).sum::<usize>());
    m.extend_from_slice(domain);
    m.extend_from_slice(&(session.len() as u16).to_le_bytes());
    m.extend_from_slice(session);
    m.extend_from_slice(&(seat as u16).to_le_bytes());
    for part in parts {
        m.extend_from_slice(part);
    }
    sha256(&m)
}

// ---------------------------------------------------------------------------------------------
// Key generation: commit, then open.
// ---------------------------------------------------------------------------------------------

/// A seat's commitment to an opening, broadcast before any seat opens.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeygenCommitment(pub [u8; 32]);

/// The opening of a seat's first commitment: its `X25519` public share `X_i` (in Edwards form),
/// a Schnorr proof `(R, s)` of knowledge of its discrete logarithm bound to the session and the
/// seat, and its contribution to the `ML-KEM` matrix seed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CurveOpening {
    pub public_share: [u8; 32],
    pub nonce_point: [u8; 32],
    pub response: [u8; 32],
    pub matrix_seed: [u8; 32],
    pub salt: [u8; 32],
}

/// The opening of a seat's second commitment: its `ML-KEM-768` public share `A s_i + e_i`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KemOpening {
    pub public_share: Vec<u8>,
    pub salt: [u8; 32],
}

/// A seat's secret shares of the client's two key exchange keys. Single use.
pub struct SeatKey {
    seat: usize,
    /// `x_i / 8`: the seat multiplies by this and then by the cofactor.
    scalar: Scalar,
    kem: AdditiveKeyShare<KEM_RANK>,
}

impl core::fmt::Debug for SeatKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("SeatKey").field("seat", &self.seat).finish_non_exhaustive()
    }
}

fn curve_challenge(session: &[u8], seat: usize, public_share: &[u8; 32], nonce_point: &[u8; 32]) -> Scalar {
    Scalar::from_bytes_mod_order(framed(b"PZKTLS/DH/v2/keygen-pok", session, seat, &[public_share, nonce_point]))
}

fn curve_commitment(session: &[u8], seat: usize, o: &CurveOpening) -> KeygenCommitment {
    KeygenCommitment(framed(
        b"PZKTLS/DH/v2/keygen-curve",
        session,
        seat,
        &[&o.public_share, &o.nonce_point, &o.response, &o.matrix_seed, &o.salt],
    ))
}

fn kem_commitment(session: &[u8], seat: usize, o: &KemOpening) -> KeygenCommitment {
    KeygenCommitment(framed(b"PZKTLS/DH/v2/keygen-kem", session, seat, &[&o.public_share, &o.salt]))
}

/// Seat `seat`'s first exchange: its secret scalar and the opening whose commitment it broadcasts
/// first. The public share is `8 k * B`, in the prime-order subgroup like every `X25519` key.
pub fn curve_keygen(session: &[u8], seat: usize, rng: &mut XofRng) -> (Scalar, CurveOpening) {
    let scalar = random_scalar(rng);
    let secret = scalar * Scalar::from(8u8);
    let nonce = random_scalar(rng);
    let public_share = (ED25519_BASEPOINT_POINT * secret).compress().to_bytes();
    let nonce_point = (ED25519_BASEPOINT_POINT * nonce).compress().to_bytes();
    let response = (nonce + curve_challenge(session, seat, &public_share, &nonce_point) * secret).to_bytes();
    (scalar, CurveOpening { public_share, nonce_point, response, matrix_seed: random_32(rng), salt: random_32(rng) })
}

fn decompress(bytes: &[u8; 32]) -> Option<EdwardsPoint> {
    CompressedEdwardsY(*bytes).decompress().filter(|p| p.is_torsion_free() && !p.is_identity())
}

/// Check every seat's first opening against its commitment and its proof; return the joint
/// `X25519` share `X = sum X_i` and the matrix seed `rho`. Every seat runs this on the same
/// broadcasts.
pub fn curve_combine(
    session: &[u8],
    commitments: &[KeygenCommitment],
    openings: &[CurveOpening],
) -> Result<(EdwardsPoint, [u8; 32]), ZkTlsError> {
    if commitments.len() != openings.len() || openings.len() < 2 {
        return handshake("key generation needs one commitment and one opening per seat, of at least two");
    }
    let mut joint = ED25519_BASEPOINT_POINT * Scalar::ZERO;
    let mut seeds = Vec::with_capacity(32 * openings.len());
    for (seat, (commitment, opening)) in commitments.iter().zip(openings).enumerate() {
        if curve_commitment(session, seat, opening) != *commitment {
            return handshake(format!("seat {seat} opened another key share than it committed to"));
        }
        let (Some(public_share), Some(nonce_point)) = (decompress(&opening.public_share), decompress(&opening.nonce_point)) else {
            return handshake(format!("seat {seat}'s key share is not a point of the prime-order subgroup"));
        };
        let Some(response) = Option::<Scalar>::from(Scalar::from_canonical_bytes(opening.response)) else {
            return handshake(format!("seat {seat}'s proof response is not a scalar"));
        };
        let challenge = curve_challenge(session, seat, &opening.public_share, &opening.nonce_point);
        if ED25519_BASEPOINT_POINT * response != nonce_point + public_share * challenge {
            return handshake(format!("seat {seat} did not prove knowledge of its key share"));
        }
        joint += public_share;
        seeds.extend_from_slice(&opening.matrix_seed);
    }
    if joint.is_identity() {
        return handshake("the joint X25519 share is the identity");
    }
    Ok((joint, framed(b"PZKTLS/DH/v2/matrix-seed", session, openings.len(), &[&seeds])))
}

/// Seat `seat`'s second exchange, once `rho` is fixed: its additive `ML-KEM` key share and the
/// opening whose commitment it broadcasts first.
pub fn kem_keygen(rho: &[u8; 32], rng: &mut XofRng) -> (AdditiveKeyShare<KEM_RANK>, KemOpening) {
    let (share, public_share) = AdditiveKeyShare::generate(rho, &random_32(rng));
    (share, KemOpening { public_share, salt: random_32(rng) })
}

/// Check every seat's second opening against its commitment; return the joint `ML-KEM-768`
/// encapsulation key.
pub fn kem_combine(
    session: &[u8],
    rho: &[u8; 32],
    commitments: &[KeygenCommitment],
    openings: &[KemOpening],
) -> Result<[u8; mlkem768::EK_BYTES], ZkTlsError> {
    if commitments.len() != openings.len() {
        return handshake("key generation needs one commitment and one opening per seat");
    }
    for (seat, (commitment, opening)) in commitments.iter().zip(openings).enumerate() {
        if kem_commitment(session, seat, opening) != *commitment {
            return handshake(format!("seat {seat} opened another ML-KEM share than it committed to"));
        }
    }
    let shares: Vec<&[u8]> = openings.iter().map(|o| o.public_share.as_slice()).collect();
    match combine_encapsulation_key::<KEM_RANK>(rho, &shares).map(<[u8; mlkem768::EK_BYTES]>::try_from) {
        Ok(Ok(ek)) => Ok(ek),
        _ => handshake("an ML-KEM key share is not 1152 bytes of canonical coefficients"),
    }
}

// ---------------------------------------------------------------------------------------------
// Shared X25519: the u-coordinate of a sum of points, on additive shares over the field.
// ---------------------------------------------------------------------------------------------

/// Additively shared field arithmetic among the seats, index `i` of a vector being seat `i`'s
/// share. Additions are local; a multiplication consumes one triple and opens two masked values.
struct FieldMpc<'a> {
    triples: Vec<&'a [FieldTriple]>,
    next_triple: usize,
    /// Field elements broadcast, over all seats.
    broadcasts: usize,
}

impl FieldMpc<'_> {
    fn open(&mut self, shares: &[Fe]) -> Fe {
        self.broadcasts += shares.len();
        shares.iter().fold(Fe::ZERO, |acc, s| acc + *s)
    }

    fn mul(&mut self, x: &[Fe], y: &[Fe]) -> Result<Vec<Fe>, ZkTlsError> {
        if self.triples.iter().any(|t| t.len() <= self.next_triple) {
            return handshake("the preprocessed field triples are used up");
        }
        let triples: Vec<FieldTriple> = self.triples.iter().map(|t| t[self.next_triple]).collect();
        self.next_triple += 1;
        let d = self.open(&x.iter().zip(&triples).map(|(x, t)| *x - t.a).collect::<Vec<_>>());
        let e = self.open(&y.iter().zip(&triples).map(|(y, t)| *y - t.b).collect::<Vec<_>>());
        Ok(triples.iter().enumerate().map(|(seat, t)| t.c + d * t.b + e * t.a + if seat == 0 { d * e } else { Fe::ZERO }).collect())
    }
}

/// The number of field triples the shared `X25519` of `seats` seats consumes.
fn x25519_field_triples(seats: usize) -> usize {
    4 * (seats - 1) - 1
}

/// Additive shares of the u-coordinate of `sum points[i]`, seat `i` knowing only `points[i]`
/// (affine, on `v^2 = u^3 + A u^2 + u`).
///
/// The running sum `(u, v)` is shared; adding seat `i`'s point `(s, t)` computes the slope
/// `(t - v) / (s - u)` by opening `(s - u) * r` for a shared uniform `r` and multiplying
/// `(t - v) * r` by the opened value's inverse, then `u' = slope^2 - A - u - s`. The opening is
/// uniform unless the two points share a u-coordinate, which honest uniform key shares do with
/// negligible probability and which aborts the handshake.
fn shared_sum_u(
    points: &[(Fe, Fe)],
    mpc: &mut FieldMpc<'_>,
    rngs: &mut [XofRng],
    opened: &mut Vec<&'static str>,
) -> Result<Vec<Fe>, ZkTlsError> {
    let n = points.len();
    let own = |seat: usize, value: Fe| -> Vec<Fe> { (0..n).map(|k| if k == seat { value } else { Fe::ZERO }).collect() };
    let sub = |a: &[Fe], b: &[Fe]| -> Vec<Fe> { a.iter().zip(b).map(|(a, b)| *a - *b).collect() };
    let (mut u, mut v) = (own(0, points[0].0), own(0, points[0].1));
    for (seat, point) in points.iter().enumerate().skip(1) {
        let (s, t) = (own(seat, point.0), own(seat, point.1));
        let mask: Vec<Fe> = rngs.iter_mut().map(random_field).collect();
        let masked_du = mpc.mul(&sub(&s, &u), &mask)?;
        let masked_dv = mpc.mul(&sub(&t, &v), &mask)?;
        opened.push("x25519: slope denominator times a shared uniform mask");
        let denominator = mpc.open(&masked_du);
        if denominator.is_zero() {
            return handshake("two X25519 points share a u-coordinate (or a mask is zero): the handshake is aborted");
        }
        let inverse = denominator.invert();
        let slope: Vec<Fe> = masked_dv.iter().map(|x| *x * inverse).collect();
        let mut next_u = sub(&sub(&mpc.mul(&slope, &slope)?, &u), &s);
        next_u[0] -= fe25519::montgomery_a();
        if seat + 1 < n {
            let product = mpc.mul(&slope, &sub(&u, &next_u))?;
            v = sub(&product, &v);
        }
        u = next_u;
    }
    Ok(u)
}

// ---------------------------------------------------------------------------------------------
// The key schedule as two circuits.
// ---------------------------------------------------------------------------------------------

/// The `HMAC-SHA256` inner and outer chaining values of a key.
fn hmac_pad_states(key: &[u8; 32]) -> ([u32; 8], [u32; 8]) {
    let state = |pad: u8| {
        let mut block = [pad; 64];
        for (b, k) in block.iter_mut().zip(key) {
            *b ^= k;
        }
        let mut h = H0;
        compress(&mut h, &block);
        h
    };
    (state(0x36), state(0x5C))
}

/// The last padded block of a message of `prefix_blocks` whole 64-byte blocks followed by `tail`
/// (at most 55 bytes).
fn final_block(prefix_blocks: usize, tail: &[u8]) -> [u8; 64] {
    assert!(tail.len() <= 55);
    let mut block = [0u8; 64];
    block[..tail.len()].copy_from_slice(tail);
    block[tail.len()] = 0x80;
    block[56..].copy_from_slice(&(8 * (64 * prefix_blocks + tail.len()) as u64).to_be_bytes());
    block
}

/// `Derive-Secret(0, "derived", "")` of the early secret without a pre-shared key: the salt of
/// the handshake secret's `HKDF-Extract`, a constant of TLS 1.3.
fn derived_early_secret() -> [u8; 32] {
    let early_secret = hmac_sha256(&[0u8; 32], &[0u8; 32]);
    hkdf_expand_label(&early_secret, b"derived", &sha256(b""), 32)
}

fn key_states(b: &mut CircuitBuilder, key: &[Word; 8]) -> ([Word; 8], [Word; 8]) {
    let iv = b.sha256_iv();
    let mut state = |pad: u32| {
        let pad = b.const_word(pad);
        let block: [Word; 16] =
            core::array::from_fn(|i| if i < 8 { core::array::from_fn(|j| b.xor(key[i][j], pad[j])) } else { pad });
        b.sha256_compress(&iv, &Sha256Block::Words(block))
    };
    (state(0x3636_3636), state(0x5C5C_5C5C))
}

/// The padded block of a 32-byte digest that follows one 64-byte block.
fn digest_block(b: &CircuitBuilder, digest: &[Word; 8]) -> [Word; 16] {
    core::array::from_fn(|i| match i {
        0..=7 => digest[i],
        8 => b.const_word(0x8000_0000),
        15 => b.const_word(8 * (64 + 32)),
        _ => b.const_word(0),
    })
}

/// `HMAC` of a one-block message whose schedule is given, under a key given by its two states.
fn hmac_scheduled(b: &mut CircuitBuilder, states: &([Word; 8], [Word; 8]), scheduled: [Word; 64]) -> [Word; 8] {
    let inner = b.sha256_compress(&states.0, &Sha256Block::Scheduled(scheduled));
    let block = digest_block(b, &inner);
    b.sha256_compress(&states.1, &Sha256Block::Words(block))
}

fn scheduled_constant(block: &[u8; 64]) -> [Word; 64] {
    let bits = scheduled_block_bits(block);
    core::array::from_fn(|t| core::array::from_fn(|i| if bits[32 * t + i] { TRUE } else { FALSE }))
}

fn scheduled_input(b: &mut CircuitBuilder) -> [Word; 64] {
    core::array::from_fn(|_| b.input_word())
}

/// What the key schedule yields from the handshake secret before the server's flight is read.
struct Expansion {
    chts: [Word; 8],
    shts: [Word; 8],
    master_states: ([Word; 8], [Word; 8]),
}

/// RFC 8446 §7.1 below the handshake secret: `CHTS`, `SHTS` (from the two given schedules of the
/// blocks that carry the hello hash) and the `HMAC` states of the master secret.
fn expand_handshake_secret(
    b: &mut CircuitBuilder,
    handshake_secret: &[Word; 8],
    chts_schedule: [Word; 64],
    shts_schedule: [Word; 64],
) -> Expansion {
    let handshake_states = key_states(b, handshake_secret);
    let chts = hmac_scheduled(b, &handshake_states, chts_schedule);
    let shts = hmac_scheduled(b, &handshake_states, shts_schedule);
    let derived_block = scheduled_constant(&final_block(1, &hkdf_label_message(32, b"derived", &sha256(b""))));
    let derived = hmac_scheduled(b, &handshake_states, derived_block);
    // master_secret = HKDF-Extract(derived, 0^32).
    let derived_states = key_states(b, &derived);
    let master_secret = hmac_scheduled(b, &derived_states, scheduled_constant(&final_block(1, &[0u8; 32])));
    Expansion { chts, shts, master_states: key_states(b, &master_secret) }
}

/// The circuit from the master secret's `HMAC` states and the schedule of the block that carries
/// the handshake hash to `client_application_traffic_secret_0`.
fn application_circuit() -> (Circuit, [Word; 8]) {
    let mut b = CircuitBuilder::new();
    let states: ([Word; 8], [Word; 8]) = (core::array::from_fn(|_| b.input_word()), core::array::from_fn(|_| b.input_word()));
    let schedule = scheduled_input(&mut b);
    let cats = hmac_scheduled(&mut b, &states, schedule);
    (b.finish(), cats)
}

/// The two circuits of the handshake for a committee of a given size.
///
/// The first takes, per seat, its 256 twelve-bit shares of the `ML-KEM` polynomial `w` and its
/// 255-bit share of the `X25519` secret (all least significant bit first), then the public hash
/// of the encapsulation key and the schedules of the two `Derive-Secret` blocks that carry the
/// hello hash. It yields the handshake secret, `CHTS`, `SHTS`, and the two `HMAC` states of the
/// master secret. The second takes those two states and the schedule of the block that carries
/// the handshake hash, and yields `client_application_traffic_secret_0`.
pub struct ScheduleCircuits {
    seats: usize,
    first: Circuit,
    handshake_secret: [Word; 8],
    expansion: Expansion,
    second: Circuit,
    cats: [Word; 8],
}

impl ScheduleCircuits {
    pub fn new(seats: usize) -> Self {
        assert!((2..=MAX_SEATS).contains(&seats));
        let mut b = CircuitBuilder::new();
        let inputs: Vec<(Vec<Vec<Wire>>, Vec<Wire>)> = (0..seats)
            .map(|_| ((0..256).map(|_| (0..12).map(|_| b.input()).collect()).collect(), (0..255).map(|_| b.input()).collect()))
            .collect();
        let key_hash: Vec<Wire> = (0..256).map(|_| b.input()).collect();
        let chts_schedule = scheduled_input(&mut b);
        let shts_schedule = scheduled_input(&mut b);

        // K-PKE.Decrypt's last step: w = sum of the shares mod q, and message bit j is
        // Compress_1(w_j), which is 1 exactly for 833 <= w_j <= 2496.
        let message: Vec<Wire> = (0..256)
            .map(|j| {
                let mut w = inputs[0].0[j].clone();
                for seat in &inputs[1..] {
                    w = b.add_mod(&w, &seat.0[j], &[KEM_Q, 0, 0, 0]);
                }
                let (low, high) = (b.at_least(&w, 833), b.at_least(&w, 2497));
                let below = b.not(high);
                b.and(low, below)
            })
            .collect();
        // (K, r) = G(m || H(ek)) = SHA3-512: 64 bytes in the 72-byte rate, one permutation.
        let mut state: [KeccakLane; 25] = core::array::from_fn(|lane| match lane {
            0..=3 => core::array::from_fn(|z| message[64 * lane + z]),
            4..=7 => core::array::from_fn(|z| key_hash[64 * (lane - 4) + z]),
            8 => core::array::from_fn(|z| if (0x8000_0000_0000_0006u64 >> z) & 1 == 1 { TRUE } else { FALSE }),
            _ => [FALSE; 64],
        });
        b.keccak_f(&mut state);
        // The X25519 secret: the sum of the shares mod p, as 32 little-endian bytes.
        let mut u = inputs[0].1.clone();
        for seat in &inputs[1..] {
            u = b.add_mod(&u, &seat.1, &fe25519::PRIME);
        }
        u.push(FALSE);
        // IKM = ML-KEM shared secret || X25519 shared secret; bit i of byte m.
        let ikm_bit = |byte: usize, i: usize| if byte < 32 { state[byte / 8][8 * (byte % 8) + i] } else { u[8 * (byte - 32) + i] };
        let ikm: [Word; 16] = core::array::from_fn(|k| core::array::from_fn(|i| ikm_bit(4 * k + 3 - i / 8, i % 8)));
        // HKDF-Extract(salt, IKM) = HMAC(salt, IKM): the IKM block, its padding block, the digest.
        let (salt_inner, salt_outer) = hmac_pad_states(&derived_early_secret());
        let salt_states = (salt_inner.map(|w| b.const_word(w)), salt_outer.map(|w| b.const_word(w)));
        let inner = b.sha256_compress(&salt_states.0, &Sha256Block::Words(ikm));
        let inner = b.sha256_compress(&inner, &Sha256Block::Scheduled(scheduled_constant(&final_block(2, &[]))));
        let inner_block = digest_block(&b, &inner);
        let handshake_secret = b.sha256_compress(&salt_states.1, &Sha256Block::Words(inner_block));
        let expansion = expand_handshake_secret(&mut b, &handshake_secret, chts_schedule, shts_schedule);
        let first = b.finish();
        let (second, cats) = application_circuit();
        Self { seats, first, handshake_secret, expansion, second, cats }
    }

    /// `AND` gates of both circuits: the Boolean triples one handshake consumes.
    pub fn and_gates(&self) -> usize {
        self.first.and_gates() + self.second.and_gates()
    }
}

fn level_of(circuit: &Circuit, words: &[Word; 8]) -> usize {
    words.iter().flatten().map(|&w| circuit.level(w)).max().unwrap_or(0)
}

fn word_bits(words: &[u32]) -> impl Iterator<Item = bool> + '_ {
    words.iter().flat_map(|&w| (0..32).map(move |i| (w >> i) & 1 == 1))
}

fn words_to_bytes(words: &[u32; 8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (chunk, w) in out.chunks_mut(4).zip(words) {
        chunk.copy_from_slice(&w.to_be_bytes());
    }
    out
}

fn open_words(seats: &[GmwSeat<'_>], words: &[Word; 8]) -> [u8; 32] {
    words_to_bytes(&core::array::from_fn(|k| seats.iter().fold(0u32, |acc, seat| acc ^ seat.share_word(&words[k]))))
}

fn share_words(seat: &GmwSeat<'_>, words: &[Word; 8]) -> [u32; 8] {
    core::array::from_fn(|k| seat.share_word(&words[k]))
}

/// The schedules of the two blocks that carry the hello hash, as the bits seat 0 enters.
fn hello_schedules(hello_hash: &[u8; 32]) -> Vec<bool> {
    [b"c hs traffic", b"s hs traffic"]
        .iter()
        .flat_map(|label| scheduled_block_bits(&final_block(1, &hkdf_label_message(32, *label, hello_hash))))
        .collect()
}

// ---------------------------------------------------------------------------------------------
// The handshake messages the committee forms.
// ---------------------------------------------------------------------------------------------

/// A `ClientHello` handshake message offering exactly what this crate proves: TLS 1.3,
/// `TLS_CHACHA20_POLY1305_SHA256`, `X25519MLKEM768` with the committee's joint `key_share` and
/// no other group, and the signature schemes [`crate::key_schedule::verify_server_certificate`]
/// accepts.
pub fn client_hello(random: &[u8; 32], sni_hostname: &[u8], key_share: &[u8; CLIENT_KEY_SHARE_BYTES]) -> Vec<u8> {
    fn extension(out: &mut Vec<u8>, ty: u16, body: &[u8]) {
        out.extend_from_slice(&ty.to_be_bytes());
        out.extend_from_slice(&(body.len() as u16).to_be_bytes());
        out.extend_from_slice(body);
    }
    let mut extensions = Vec::new();
    let mut names = vec![0u8];
    names.extend_from_slice(&(sni_hostname.len() as u16).to_be_bytes());
    names.extend_from_slice(sni_hostname);
    let mut server_name = (names.len() as u16).to_be_bytes().to_vec();
    server_name.extend_from_slice(&names);
    extension(&mut extensions, 0, &server_name);
    extension(&mut extensions, 43, &[2, 3, 4]);
    extension(&mut extensions, 10, &[0, 2, (GROUP_X25519_MLKEM768 >> 8) as u8, GROUP_X25519_MLKEM768 as u8]);
    let schemes = [
        SIG_ECDSA_SECP256R1_SHA256,
        SIG_ECDSA_SECP384R1_SHA384,
        SIG_ED25519,
        SIG_RSA_PSS_RSAE_SHA256,
        SIG_RSA_PSS_RSAE_SHA384,
        SIG_RSA_PSS_RSAE_SHA512,
    ];
    let mut signature_algorithms = ((2 * schemes.len()) as u16).to_be_bytes().to_vec();
    for scheme in schemes {
        signature_algorithms.extend_from_slice(&scheme.to_be_bytes());
    }
    extension(&mut extensions, 13, &signature_algorithms);
    let mut shares = ((4 + key_share.len()) as u16).to_be_bytes().to_vec();
    shares.extend_from_slice(&GROUP_X25519_MLKEM768.to_be_bytes());
    shares.extend_from_slice(&(key_share.len() as u16).to_be_bytes());
    shares.extend_from_slice(key_share);
    extension(&mut extensions, 51, &shares);

    let mut body = vec![3, 3];
    body.extend_from_slice(random);
    body.push(0);
    body.extend_from_slice(&[0, 2]);
    body.extend_from_slice(&TLS13_CHACHA20_POLY1305_SHA256.to_be_bytes());
    body.extend_from_slice(&[1, 0]);
    body.extend_from_slice(&(extensions.len() as u16).to_be_bytes());
    body.extend_from_slice(&extensions);
    let mut message = vec![1, (body.len() >> 16) as u8, (body.len() >> 8) as u8, body.len() as u8];
    message.extend_from_slice(&body);
    message
}

/// The `verify_data` of the client's `Finished` (RFC 8446 §4.4.4), which the opened `CHTS` keys.
pub fn client_finished_verify_data(chts: &[u8; 32], handshake_hash: &[u8; 32]) -> [u8; 32] {
    hmac_sha256(&hkdf_expand_label(chts, b"finished", b"", 32), handshake_hash)
}

// ---------------------------------------------------------------------------------------------
// The committee's handshake.
// ---------------------------------------------------------------------------------------------

/// The two handshake traffic secrets the committee opens.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HandshakeTrafficSecrets {
    pub client: [u8; 32],
    pub server: [u8; 32],
}

/// What one handshake put on the wire and into gates.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HandshakeCost {
    pub preprocessing: PreprocessingStats,
    /// Field elements broadcast by the shared `X25519`, over all seats.
    pub x25519_broadcasts: usize,
    pub x25519_field_triples: usize,
    /// The circuit from the key exchange shares to `CHTS`, `SHTS` and the master secret's states.
    pub first_circuit: GmwStats,
    /// The round of the first circuit after which `CHTS` and `SHTS` can be opened: the rounds
    /// that stand between the `ServerHello` and reading the server's flight.
    pub rounds_to_handshake_traffic_secrets: usize,
    /// The circuit to `client_application_traffic_secret_0`.
    pub second_circuit: GmwStats,
    /// Every value the seats opened beyond the uniformly masked inputs of Beaver
    /// multiplications, in order.
    pub opened: Vec<&'static str>,
}

/// One seat's shares after the first circuit.
struct SeatSchedule {
    /// Its XOR share of the handshake secret.
    handshake_secret: [u8; 32],
    /// Its XOR shares of the master secret's inner and outer `HMAC` states.
    master_states: [u32; 16],
}

/// A committee's dealerless handshakes, all seats in one process: this struct is the seats and
/// the channels between them. `keys`, `triples` and `schedule` hold one entry per seat and each
/// entry is only ever read by that seat's part of a step.
pub struct DealerlessHandshake {
    session: Vec<u8>,
    handshakes: u64,
    circuits: ScheduleCircuits,
    ot: CommitteeOt,
    rngs: Vec<XofRng>,
    triples: Option<Vec<SeatTriples>>,
    keys: Vec<SeatKey>,
    /// `H(ek)` of the key generated for the handshake in progress.
    key_hash: [u8; 32],
    schedule: Vec<SeatSchedule>,
    cost: HandshakeCost,
}

impl DealerlessHandshake {
    /// Set a committee up: base OTs between every pair of seats and the handshake circuits. Done
    /// once; `session` names the committee and `rngs` is each seat's randomness.
    pub fn setup(session: &[u8], mut rngs: Vec<XofRng>) -> Result<Self, ZkTlsError> {
        if !(2..=MAX_SEATS).contains(&rngs.len()) {
            return handshake(format!("a dealerless handshake is for 2 to {MAX_SEATS} seats"));
        }
        let ot = CommitteeOt::setup(session, &mut rngs)?;
        Ok(Self {
            session: session.to_vec(),
            handshakes: 0,
            circuits: ScheduleCircuits::new(rngs.len()),
            ot,
            rngs,
            triples: None,
            keys: Vec::new(),
            key_hash: [0; 32],
            schedule: Vec::new(),
            cost: HandshakeCost::default(),
        })
    }

    pub fn seats(&self) -> usize {
        self.circuits.seats
    }

    pub fn circuits(&self) -> &ScheduleCircuits {
        &self.circuits
    }

    /// The cost of the handshake in progress or just finished.
    pub fn cost(&self) -> &HandshakeCost {
        &self.cost
    }

    /// Bytes the one-time base OTs put on the wire.
    pub fn setup_bytes(&self) -> usize {
        self.ot.setup_bytes()
    }

    /// Generate the triples of one handshake. Independent of the server and of every input, so
    /// it runs before the `ClientHello` is sent.
    pub fn preprocess(&mut self) -> Result<(), ZkTlsError> {
        let field_triples = x25519_field_triples(self.seats());
        let (triples, stats) = self.ot.generate_triples(self.circuits.and_gates(), field_triples, &mut self.rngs)?;
        self.triples = Some(triples);
        self.keys.clear();
        self.schedule.clear();
        self.cost = HandshakeCost { preprocessing: stats, x25519_field_triples: field_triples, ..Default::default() };
        Ok(())
    }

    /// Distributed key generation: the `X25519MLKEM768` key share of the `ClientHello`,
    /// `ek || u(X)`. No seat knows the decapsulation key or the discrete logarithm.
    pub fn keygen(&mut self) -> Result<[u8; CLIENT_KEY_SHARE_BYTES], ZkTlsError> {
        self.handshakes += 1;
        let mut session = self.session.clone();
        session.extend_from_slice(&self.handshakes.to_le_bytes());
        // First exchange: every commitment is broadcast before any opening, then every seat
        // checks every opening.
        let (scalars, curve_openings): (Vec<Scalar>, Vec<CurveOpening>) =
            self.rngs.iter_mut().enumerate().map(|(seat, rng)| curve_keygen(&session, seat, rng)).unzip();
        let commitments: Vec<_> = curve_openings.iter().enumerate().map(|(seat, o)| curve_commitment(&session, seat, o)).collect();
        let (joint, rho) = curve_combine(&session, &commitments, &curve_openings)?;
        // Second exchange, under the matrix the first one fixed.
        let (kem_shares, kem_openings): (Vec<_>, Vec<KemOpening>) = self.rngs.iter_mut().map(|rng| kem_keygen(&rho, rng)).unzip();
        let commitments: Vec<_> = kem_openings.iter().enumerate().map(|(seat, o)| kem_commitment(&session, seat, o)).collect();
        let ek = kem_combine(&session, &rho, &commitments, &kem_openings)?;
        self.keys = scalars.into_iter().zip(kem_shares).enumerate().map(|(seat, (scalar, kem))| SeatKey { seat, scalar, kem }).collect();
        self.key_hash = sha3_256(&ek);
        let mut key_share = [0u8; CLIENT_KEY_SHARE_BYTES];
        key_share[..mlkem768::EK_BYTES].copy_from_slice(&ek);
        key_share[mlkem768::EK_BYTES..].copy_from_slice(&joint.to_montgomery().to_bytes());
        Ok(key_share)
    }

    /// From the `ServerHello`, derive and open `CHTS` and `SHTS`. `hello_hash` is
    /// `Transcript-Hash(ClientHello..ServerHello)`. Both key exchange secrets, the handshake
    /// secret and the master secret stay shared, and the key shares are destroyed.
    pub fn derive_handshake_secrets(
        &mut self,
        server_hello: &[u8],
        hello_hash: &[u8; 32],
    ) -> Result<HandshakeTrafficSecrets, ZkTlsError> {
        let (group, key_exchange) = server_hello_key_share(server_hello)?;
        if group != GROUP_X25519_MLKEM768 || key_exchange.len() != SERVER_KEY_SHARE_BYTES {
            return handshake("the server did not select X25519MLKEM768");
        }
        let (ciphertext, server_u) = key_exchange.split_at(mlkem768::CT_BYTES);
        if self.keys.len() != self.seats() {
            return handshake("the committee has generated no key share for this handshake");
        }
        let Some(triples) = &self.triples else {
            return handshake("the handshake has not been preprocessed");
        };
        // Each seat, by itself: its share of w = v - s^T u, and its scalar times the server's
        // point with the cofactor cleared.
        let w_shares: Vec<[u16; 256]> = self
            .keys
            .iter()
            .map(|key| key.kem.decapsulation_share::<{ mlkem768::DU }, { mlkem768::DV }>(ciphertext, key.seat == 0))
            .collect::<Option<_>>()
            .expect("the ciphertext length was checked");
        let Some(server_point) = MontgomeryPoint(server_u.try_into().unwrap()).to_edwards(0) else {
            return handshake("the server's X25519 share is not on the curve");
        };
        let Some(points) = self
            .keys
            .iter()
            .map(|key| montgomery_affine(&(server_point * key.scalar).mul_by_cofactor()))
            .collect::<Option<Vec<(Fe, Fe)>>>()
        else {
            return handshake("the server's X25519 share has small order");
        };
        let mut mpc = FieldMpc { triples: triples.iter().map(|t| t.field.as_slice()).collect(), next_triple: 0, broadcasts: 0 };
        let u_shares = shared_sum_u(&points, &mut mpc, &mut self.rngs, &mut self.cost.opened)?;
        self.cost.x25519_broadcasts = mpc.broadcasts;
        self.keys.clear();
        self.schedule_from_shares(&w_shares, &u_shares, hello_hash)
    }

    /// The Boolean phase from the seats' shares of `w` and of the `X25519` secret: the first
    /// circuit, and the opening of `CHTS` and `SHTS`.
    fn schedule_from_shares(
        &mut self,
        w_shares: &[[u16; 256]],
        u_shares: &[Fe],
        hello_hash: &[u8; 32],
    ) -> Result<HandshakeTrafficSecrets, ZkTlsError> {
        let Some(triples) = &self.triples else {
            return handshake("the handshake has not been preprocessed");
        };
        let n = self.seats();
        let circuits = &self.circuits;
        let mut public: Vec<bool> = self.key_hash.iter().flat_map(|&byte| (0..8).map(move |i| (byte >> i) & 1 == 1)).collect();
        public.extend(hello_schedules(hello_hash));
        let mut seats: Vec<GmwSeat<'_>> = (0..n)
            .map(|seat| {
                // A seat enters its own shares; the public values are entered by seat 0.
                let mut inputs = vec![false; circuits.first.inputs()];
                let own = &mut inputs[SEAT_INPUT_BITS * seat..SEAT_INPUT_BITS * (seat + 1)];
                for (j, coefficient) in w_shares[seat].iter().enumerate() {
                    for i in 0..12 {
                        own[12 * j + i] = (coefficient >> i) & 1 == 1;
                    }
                }
                let limbs = u_shares[seat].limbs();
                for k in 0..255 {
                    own[256 * 12 + k] = (limbs[k / 64] >> (k % 64)) & 1 == 1;
                }
                if seat == 0 {
                    inputs[SEAT_INPUT_BITS * n..].copy_from_slice(&public);
                }
                GmwSeat::new(&circuits.first, seat, &inputs, &triples[seat], 0)
            })
            .collect();
        self.cost.first_circuit = run_gmw(&circuits.first, &mut seats);
        self.cost.rounds_to_handshake_traffic_secrets =
            level_of(&circuits.first, &circuits.expansion.chts).max(level_of(&circuits.first, &circuits.expansion.shts));
        let secrets = HandshakeTrafficSecrets {
            client: open_words(&seats, &circuits.expansion.chts),
            server: open_words(&seats, &circuits.expansion.shts),
        };
        self.cost.opened.extend(["client_handshake_traffic_secret", "server_handshake_traffic_secret"]);
        self.schedule = seats
            .iter()
            .map(|seat| {
                let (inner, outer) = (share_words(seat, &circuits.expansion.master_states.0), share_words(seat, &circuits.expansion.master_states.1));
                SeatSchedule {
                    handshake_secret: words_to_bytes(&share_words(seat, &circuits.handshake_secret)),
                    master_states: core::array::from_fn(|k| if k < 8 { inner[k] } else { outer[k - 8] }),
                }
            })
            .collect();
        Ok(secrets)
    }

    /// Derive and open `client_application_traffic_secret_0`, with which the request is sealed.
    /// `handshake_hash` is `Transcript-Hash(ClientHello..server Finished)`, known once the opened
    /// `SHTS` has read the server's flight.
    pub fn derive_client_application_secret(&mut self, handshake_hash: &[u8; 32]) -> Result<[u8; 32], ZkTlsError> {
        let (Some(triples), true) = (&self.triples, self.schedule.len() == self.seats()) else {
            return handshake("the handshake secrets have not been derived");
        };
        let circuits = &self.circuits;
        let public = scheduled_block_bits(&final_block(1, &hkdf_label_message(32, b"c ap traffic", handshake_hash)));
        let mut seats: Vec<GmwSeat<'_>> = self
            .schedule
            .iter()
            .enumerate()
            .map(|(seat, schedule)| {
                let mut inputs: Vec<bool> = word_bits(&schedule.master_states).collect();
                inputs.extend(public.iter().map(|&bit| bit && seat == 0));
                GmwSeat::new(&circuits.second, seat, &inputs, &triples[seat], circuits.first.and_gates())
            })
            .collect();
        self.cost.second_circuit = run_gmw(&circuits.second, &mut seats);
        self.cost.opened.push("client_application_traffic_secret_0");
        Ok(open_words(&seats, &circuits.cats))
    }

    /// Turn the seats' XOR shares of the handshake secret into `committee`'s `(t, n)` Shamir
    /// shares and commitments, and forget everything else of the handshake. Seat `i` of the
    /// handshake is member `i` of the committee.
    pub fn share_handshake_secret(&mut self, committee: &NotaryCommittee) -> Result<HandshakeSecretDealing, ZkTlsError> {
        if self.schedule.len() != self.seats() || committee.size() != self.seats() {
            return handshake("the handshake secret is not shared among this committee's seats");
        }
        let shares: Vec<[u8; 32]> = self.schedule.iter().map(|s| s.handshake_secret).collect();
        let dealing = reshare_handshake_secret(&shares, committee, &mut self.rngs)?;
        self.schedule.clear();
        self.triples = None;
        Ok(dealing)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::key_schedule::{
        Tls13Direction, application_traffic_secret, derive_record_key_and_nonce, open_server_handshake_flight, record_nonce,
        server_handshake_traffic_secret, traffic_key_and_iv,
    };
    use crate::provenance::proxy_key_hash;
    use crate::threshold_notary::tests::{Committee, SNI, Session, committee_from_dealing, committee_keys, seal};
    use crate::threshold_notary::{ThresholdSessionAttestation, reconstruct_handshake_secret};
    use std::time::Instant;

    const REQUEST: &[u8] = b"GET /v1/price HTTP/1.1\r\nHost: api.oracle.example\r\nContent-Length: 0\r\n\r\n";
    const RESPONSE: &[u8] = b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\n{}";

    fn hex32(s: &str) -> [u8; 32] {
        core::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
    }

    fn rngs(n: usize, tag: u8) -> Vec<XofRng> {
        (0..n).map(|i| XofRng::from_seed([tag ^ (i as u8).wrapping_mul(0x1D); 32])).collect()
    }

    fn ms(since: Instant) -> f64 {
        since.elapsed().as_secs_f64() * 1e3
    }

    fn xor_secret(parts: &[SeatSchedule]) -> [u8; 32] {
        parts.iter().fold([0u8; 32], |acc, s| core::array::from_fn(|i| acc[i] ^ s.handshake_secret[i]))
    }

    #[test]
    fn dealerless_the_extract_salt_is_the_rfc8448_derived_secret() {
        assert_eq!(derived_early_secret(), hex32("6f2615a108c702c5678f54fc9dbab69716c076189c48250cebeac3576c3611ba"));
    }

    #[test]
    fn dealerless_keygen_refuses_a_swapped_opening_a_bad_proof_and_a_cancelling_share() {
        let session = b"keygen";
        let mut r = rngs(3, 0x21);
        let (scalars, openings): (Vec<Scalar>, Vec<CurveOpening>) = (0..3).map(|i| curve_keygen(session, i, &mut r[i])).unzip();
        let commitments: Vec<_> = openings.iter().enumerate().map(|(i, o)| curve_commitment(session, i, o)).collect();
        let (joint, rho) = curve_combine(session, &commitments, &openings).unwrap();
        let sum = scalars.iter().fold(Scalar::ZERO, |acc, k| acc + k * Scalar::from(8u8));
        assert_eq!(joint, ED25519_BASEPOINT_POINT * sum);
        let refused = |c: &[KeygenCommitment], o: &[CurveOpening], why: &str| {
            curve_combine(session, c, o).is_err_and(|e| format!("{e:?}").contains(why))
        };
        // Another session, or another seat's opening in this seat's place, opens nothing.
        assert!(curve_combine(b"other", &commitments, &openings).is_err());
        let mut swapped = openings.clone();
        swapped.swap(0, 1);
        assert!(refused(&commitments, &swapped, "committed"));
        // A rogue seat that waits for the others and opens X_2 = T - X_0 - X_1 cannot have
        // committed to it, and committing to it honestly it cannot prove knowledge of it.
        let rogue_point =
            ED25519_BASEPOINT_POINT * Scalar::from(56u8) - decompress(&openings[0].public_share).unwrap() - decompress(&openings[1].public_share).unwrap();
        let mut late = openings.clone();
        late[2].public_share = rogue_point.compress().to_bytes();
        assert!(refused(&commitments, &late, "committed"));
        let mut committed = commitments.clone();
        committed[2] = curve_commitment(session, 2, &late[2]);
        assert!(refused(&committed, &late, "prove knowledge"));
        // A share outside the prime-order subgroup (here of order 8 plus the base point) is refused.
        let torsion = curve25519_dalek::constants::EIGHT_TORSION[1];
        let mut mixed = openings.clone();
        mixed[1].public_share = (decompress(&openings[1].public_share).unwrap() + torsion).compress().to_bytes();
        let mut c = commitments.clone();
        c[1] = curve_commitment(session, 1, &mixed[1]);
        assert!(refused(&c, &mixed, "prime-order"));

        // The ML-KEM exchange: the joint key is a key any ML-KEM-768 peer can encapsulate to, and
        // a share swapped after the commitments is refused.
        let (shares, kem_openings): (Vec<_>, Vec<KemOpening>) = r.iter_mut().map(|rng| kem_keygen(&rho, rng)).unzip();
        let kem_commitments: Vec<_> = kem_openings.iter().enumerate().map(|(i, o)| kem_commitment(session, i, o)).collect();
        let ek = kem_combine(session, &rho, &kem_commitments, &kem_openings).unwrap();
        assert_eq!(ek[mlkem768::EK_BYTES - 32..], rho);
        mlkem768::validate_ek(&ek).unwrap();
        let mut late = kem_openings.clone();
        late[0].public_share = kem_openings[1].public_share.clone();
        assert!(kem_combine(session, &rho, &kem_commitments, &late).is_err());
        // The seats' shares of w sum to a polynomial that rounds to the encapsulated message:
        // checked here in the clear, which the protocol never does.
        let message = [0xA7u8; 32];
        let (ct, _) = mlkem768::encapsulate_deterministic(&ek, &message).unwrap();
        let w: Vec<[u16; 256]> = shares.iter().enumerate().map(|(i, s)| s.decapsulation_share::<10, 4>(&ct, i == 0).unwrap()).collect();
        for j in 0..256 {
            let sum = w.iter().map(|share| share[j] as u64).sum::<u64>() % KEM_Q;
            assert_eq!((833..=2496).contains(&sum), (message[j / 8] >> (j % 8)) & 1 == 1, "coefficient {j}");
            // One seat's share alone says nothing of the kind.
        }
        assert!((0..256).any(|j| (833..=2496).contains(&(w[0][j] as u64)) != ((message[j / 8] >> (j % 8)) & 1 == 1)));
    }

    #[test]
    fn dealerless_shared_x25519_is_the_rfc7748_function_and_no_seat_holds_it() {
        for n in [2usize, 3, 4] {
            let mut r = rngs(n, 0x33);
            let mut ot = CommitteeOt::setup(b"x25519", &mut r).unwrap();
            let (triples, _) = ot.generate_triples(0, x25519_field_triples(n), &mut r).unwrap();
            let scalars: Vec<Scalar> = r.iter_mut().map(random_scalar).collect();
            let joint = scalars.iter().fold(ED25519_BASEPOINT_POINT * Scalar::ZERO, |acc, k| acc + (ED25519_BASEPOINT_POINT * k).mul_by_cofactor());
            // A server that runs X25519 as RFC 7748 does, clamping included.
            let server_secret = random_32(&mut r[0]);
            let server_share = MontgomeryPoint::mul_base_clamped(server_secret);
            let expected = joint.to_montgomery().mul_clamped(server_secret).to_bytes();
            let server_point = server_share.to_edwards(0).unwrap();
            let points: Vec<_> = scalars.iter().map(|k| montgomery_affine(&(server_point * k).mul_by_cofactor()).unwrap()).collect();
            let mut mpc = FieldMpc { triples: triples.iter().map(|t| t.field.as_slice()).collect(), next_triple: 0, broadcasts: 0 };
            let mut opened = Vec::new();
            let shares = shared_sum_u(&points, &mut mpc, &mut r, &mut opened).unwrap();
            assert_eq!(mpc.next_triple, x25519_field_triples(n));
            assert_eq!(opened.len(), n - 1);
            let sum = shares.iter().fold(Fe::ZERO, |acc, s| acc + *s);
            assert_eq!(sum.to_bytes(), expected, "n = {n}");
            // Every share is needed: no seat's share, and no n - 1 of them, is the secret.
            for leave_out in 0..n {
                assert_ne!(shares[leave_out].to_bytes(), expected);
                assert_ne!((sum - shares[leave_out]).to_bytes(), expected);
            }
        }
    }

    /// RFC 8448 §3: the trace's handshake secret, XOR-shared among three seats, goes through the
    /// committee's expansion circuits to the trace's `CHTS`, `SHTS` and client application secret.
    /// (The trace's key exchange is `X25519` alone, so its `HKDF-Extract` input is not this
    /// group's; the extract is checked against a server's own in the end-to-end tests.)
    #[test]
    fn dealerless_expansion_reproduces_the_rfc8448_trace_from_shares_of_its_handshake_secret() {
        let hello_hash = hex32("860c06edc07858ee8e78f0e7428c58edd6b43f2ca3e6e95f02ed063cf0e1cad8");
        let handshake_hash = hex32("9608102a0f1ccc6db6250b7b7e417b1a000eaada3daae4777a7686c9ff83df13");
        let handshake_secret = hex32("1dc826e93606aa6fdc0aadc12f741b01046aa6b99f691ed221a9f0ca043fbeac");
        let n = 3;
        let mut b = CircuitBuilder::new();
        let secret: [Word; 8] = core::array::from_fn(|_| b.input_word());
        let (chts_schedule, shts_schedule) = (scheduled_input(&mut b), scheduled_input(&mut b));
        let expansion = expand_handshake_secret(&mut b, &secret, chts_schedule, shts_schedule);
        let first = b.finish();
        let (second, cats) = application_circuit();
        let mut r = rngs(n, 0x44);
        let mut ot = CommitteeOt::setup(b"rfc8448", &mut r).unwrap();
        let (triples, _) = ot.generate_triples(first.and_gates() + second.and_gates(), 0, &mut r).unwrap();
        // Random XOR shares of the secret; the public schedules are entered by seat 0.
        let mut shares: Vec<[u8; 32]> = (1..n).map(|i| random_32(&mut r[i])).collect();
        shares.insert(0, shares.iter().fold(handshake_secret, |acc, s| core::array::from_fn(|i| acc[i] ^ s[i])));
        let public = hello_schedules(&hello_hash);
        let mut seats: Vec<GmwSeat<'_>> = (0..n)
            .map(|seat| {
                let words: Vec<u32> = shares[seat].chunks(4).map(|c| u32::from_be_bytes(c.try_into().unwrap())).collect();
                let mut inputs: Vec<bool> = word_bits(&words).collect();
                inputs.extend(public.iter().map(|&bit| bit && seat == 0));
                GmwSeat::new(&first, seat, &inputs, &triples[seat], 0)
            })
            .collect();
        run_gmw(&first, &mut seats);
        assert_eq!(open_words(&seats, &expansion.chts), hex32("b3eddb126e067f35a780b3abf45e2d8f3b1a950738f52e9600746a0e27a55a21"));
        assert_eq!(open_words(&seats, &expansion.shts), hex32("b67b7d690cc16c4e75e54213cb2d37b4e9c912bcded9105d42befd59d391ad38"));
        let public = scheduled_block_bits(&final_block(1, &hkdf_label_message(32, b"c ap traffic", &handshake_hash)));
        let mut second_seats: Vec<GmwSeat<'_>> = seats
            .iter()
            .enumerate()
            .map(|(seat, s)| {
                let states = [share_words(s, &expansion.master_states.0), share_words(s, &expansion.master_states.1)].concat();
                let mut inputs: Vec<bool> = word_bits(&states).collect();
                inputs.extend(public.iter().map(|&bit| bit && seat == 0));
                GmwSeat::new(&second, seat, &inputs, &triples[seat], first.and_gates())
            })
            .collect();
        run_gmw(&second, &mut second_seats);
        assert_eq!(open_words(&second_seats, &cats), hex32("9e40646ce79a7f9dc05af8889bce6552875afa0b06df0087f792ebb7c17504a5"));
    }

    /// A TLS 1.3 server speaking `X25519MLKEM768` with its own implementations: FIPS 203
    /// encapsulation to the committee's key and RFC 7748 `X25519`. Its `ServerHello`, and from
    /// the secrets it computes by itself, the session it would run.
    fn server(client_hello: &[u8], key_share: &[u8; CLIENT_KEY_SHARE_BYTES], rng: &mut XofRng) -> Session {
        assert!(client_hello.ends_with(key_share));
        let (ek, client_u) = key_share.split_at(mlkem768::EK_BYTES);
        let (ciphertext, kem_secret) = mlkem768::encapsulate_deterministic(ek.try_into().unwrap(), &random_32(rng)).unwrap();
        let server_secret = random_32(rng);
        let curve_secret = MontgomeryPoint(client_u.try_into().unwrap()).mul_clamped(server_secret).to_bytes();
        let handshake_secret = hmac_sha256(&derived_early_secret(), &[kem_secret, curve_secret].concat());
        let mut body = vec![3, 3];
        body.extend_from_slice(&[0x22; 32]);
        body.extend_from_slice(&[0, 0x13, 0x03, 0]);
        let mut extensions = vec![0, 43, 0, 2, 3, 4, 0, 51];
        extensions.extend_from_slice(&((4 + SERVER_KEY_SHARE_BYTES) as u16).to_be_bytes());
        extensions.extend_from_slice(&GROUP_X25519_MLKEM768.to_be_bytes());
        extensions.extend_from_slice(&(SERVER_KEY_SHARE_BYTES as u16).to_be_bytes());
        extensions.extend_from_slice(&ciphertext);
        extensions.extend_from_slice(&MontgomeryPoint::mul_base_clamped(server_secret).to_bytes());
        body.extend_from_slice(&(extensions.len() as u16).to_be_bytes());
        body.extend_from_slice(&extensions);
        let mut server_hello = vec![2, 0, (body.len() >> 8) as u8, body.len() as u8];
        server_hello.extend_from_slice(&body);
        Session::with_hellos(handshake_secret, client_hello.to_vec(), server_hello, REQUEST, RESPONSE)
    }

    /// The whole thing for a `(t, n)` committee against a server that does its own key exchange:
    /// dealerless handshake, quorum signature, release, reconstruction. Prints the timings.
    fn run(t: usize, n: usize) {
        let started = Instant::now();
        let mut hs = DealerlessHandshake::setup(b"committee/1", rngs(n, 0x55)).unwrap();
        let setup_ms = ms(started);

        let started = Instant::now();
        hs.preprocess().unwrap();
        let preprocess_ms = ms(started);

        let started = Instant::now();
        let key_share = hs.keygen().unwrap();
        let hello = client_hello(&[0x11; 32], SNI, &key_share);
        let keygen_ms = ms(started);

        let s = server(&hello, &key_share, &mut XofRng::from_seed([0x99; 32]));

        let started = Instant::now();
        let hello_hash = sha256(&[s.client_hello.clone(), s.server_hello.clone()].concat());
        let secrets = hs.derive_handshake_secrets(&s.server_hello, &hello_hash).unwrap();
        let handshake_ms = ms(started);
        assert_eq!(secrets.server, s.shts);
        assert_eq!(secrets.server, server_handshake_traffic_secret(&s.handshake_secret, &hello_hash));
        // The opened SHTS reads the server's flight, which fixes the handshake hash.
        let opening = open_server_handshake_flight(&s.client_hello, &s.server_hello, &s.flight, &secrets.server).unwrap();
        assert_eq!(opening.handshake_hash, s.handshake_hash);
        // The key shares are gone: the same ServerHello cannot be decapsulated twice.
        assert!(hs.derive_handshake_secrets(&s.server_hello, &hello_hash).is_err());

        let started = Instant::now();
        let cats = hs.derive_client_application_secret(&opening.handshake_hash).unwrap();
        let application_ms = ms(started);
        assert_eq!(cats, application_traffic_secret(&s.handshake_secret, Tls13Direction::Client, &s.handshake_hash));
        // The request the server received opens under the client key the committee opened.
        assert_eq!(seal(&cats, 0, &s.request_plaintext), s.wire.request);

        // Before the quorum: no seat's XOR share is the handshake secret, nor are any n - 1.
        assert_eq!(xor_secret(&hs.schedule), s.handshake_secret);
        assert!(hs.schedule.iter().all(|seat| seat.handshake_secret != s.handshake_secret));
        assert_ne!(xor_secret(&hs.schedule[1..]), s.handshake_secret);

        let keys = committee_keys(n);
        let committee = NotaryCommittee::new(t, keys.iter().map(|(pk, _)| proxy_key_hash(pk)).collect()).unwrap();
        let started = Instant::now();
        let dealing = hs.share_handshake_secret(&committee).unwrap();
        let reshare_ms = ms(started);
        assert!(hs.share_handshake_secret(&committee).is_err(), "the shares are gone after resharing");
        let cost = hs.cost().clone();
        let mut expected_openings = vec!["x25519: slope denominator times a shared uniform mask"; n - 1];
        expected_openings.extend(["client_handshake_traffic_secret", "server_handshake_traffic_secret", "client_application_traffic_secret_0"]);
        assert_eq!(cost.opened, expected_openings);
        assert!(dealing.shares.iter().all(|share| share.share != s.handshake_secret));

        let mut c: Committee = committee_from_dealing(committee, keys, dealing);
        let signers: Vec<usize> = (n - t..n).collect();
        let attestation: ThresholdSessionAttestation = c.attest(&s, &signers);
        attestation.verify(&c.committee, &s.wire).unwrap();
        // Before a quorum has signed, nothing is released; t - 1 releases reconstruct nothing.
        let short = ThresholdSessionAttestation::assemble(attestation.transcript.clone(), attestation.signatures[..t - 1].to_vec());
        assert!(c.release(signers[0], &short).is_err());
        let releases: Vec<_> = signers.iter().map(|&i| c.release(i, &attestation).unwrap()).collect();
        assert!(reconstruct_handshake_secret(&c.committee, &attestation.transcript, &releases[..t - 1]).is_err());
        let reconstruction = reconstruct_handshake_secret(&c.committee, &attestation.transcript, &releases).unwrap();
        assert_eq!(reconstruction.handshake_secret, s.handshake_secret);
        assert!(reconstruction.faulty_members.is_empty());
        // The reconstructed secret gives the key the server's response is under.
        let binding = attestation.transcript.binding(Tls13Direction::Server);
        let (key, nonce) = derive_record_key_and_nonce(&reconstruction.handshake_secret, &binding).unwrap();
        let sats = application_traffic_secret(&s.handshake_secret, Tls13Direction::Server, &s.handshake_hash);
        let (expected_key, iv) = traffic_key_and_iv(&sats);
        assert_eq!((key, nonce), (expected_key, record_nonce(&iv, 0)));

        let online_ms = handshake_ms + application_ms + reshare_ms;
        println!(
            "DEALERLESS ({t}, {n}) ms: setup(base OT + circuits, once) {setup_ms:.1} | preprocess(triples) {preprocess_ms:.1} | \
             keygen {keygen_ms:.2} | decaps + X25519 + schedule to CHTS/SHTS {handshake_ms:.1} | CATS {application_ms:.1} | \
             reshare {reshare_ms:.2} | online total {online_ms:.1}"
        );
        println!(
            "DEALERLESS ({t}, {n}) cost: AND gates {} + {} | rounds {} (CHTS/SHTS open after {}) + {} | online bytes {} + {} | \
             X25519: {} field triples, {} field elements broadcast | preprocessing: {} extended OTs, {} bytes | base-OT bytes {}",
            cost.first_circuit.and_gates,
            cost.second_circuit.and_gates,
            cost.first_circuit.rounds,
            cost.rounds_to_handshake_traffic_secrets,
            cost.second_circuit.rounds,
            cost.first_circuit.bytes_sent,
            cost.second_circuit.bytes_sent,
            cost.x25519_field_triples,
            cost.x25519_broadcasts,
            cost.preprocessing.extended_ots,
            cost.preprocessing.bytes_sent,
            hs.setup_bytes(),
        );
    }

    #[test]
    fn dealerless_handshake_end_to_end_two_of_three() {
        run(2, 3);
    }

    #[test]
    fn dealerless_handshake_end_to_end_two_of_two_and_three_of_five() {
        run(2, 2);
        run(3, 5);
    }

    #[test]
    fn dealerless_handshake_refuses_steps_out_of_order_other_groups_and_bad_server_shares() {
        assert!(DealerlessHandshake::setup(b"one", rngs(1, 0x66)).is_err());
        assert!(DealerlessHandshake::setup(b"six", rngs(MAX_SEATS + 1, 0x66)).is_err());
        let mut hs = DealerlessHandshake::setup(b"order", rngs(2, 0x66)).unwrap();
        let committee = NotaryCommittee::new(2, vec![[1; 50], [2; 50]]).unwrap();
        assert!(hs.derive_client_application_secret(&[0; 32]).is_err());
        assert!(hs.share_handshake_secret(&committee).is_err());
        let key_share = hs.keygen().unwrap();
        let hello = client_hello(&[0x11; 32], SNI, &key_share);
        assert_eq!(crate::key_schedule::client_hello_server_name(&hello).unwrap(), SNI);
        let s = server(&hello, &key_share, &mut XofRng::from_seed([0x98; 32]));
        // No triples yet.
        assert!(hs.derive_handshake_secrets(&s.server_hello, &[0; 32]).is_err());
        // A second key generation makes another key.
        hs.preprocess().unwrap();
        assert_ne!(hs.keygen().unwrap(), key_share);
        // A ServerHello that selects a classical group, or whose X25519 share is the point of
        // order two (u = 0), is refused before anything is computed on shares.
        let at = s.server_hello.len() - SERVER_KEY_SHARE_BYTES;
        let mut classical = s.server_hello.clone();
        classical[at - 4..at - 2].copy_from_slice(&[0x00, 0x1D]);
        assert!(hs.derive_handshake_secrets(&classical, &[0; 32]).is_err_and(|e| format!("{e:?}").contains("X25519MLKEM768")));
        let mut small_order = s.server_hello.clone();
        let len = small_order.len();
        small_order[len - 32..].fill(0);
        assert!(hs.derive_handshake_secrets(&small_order, &[0; 32]).is_err_and(|e| format!("{e:?}").contains("small order")));
    }
}
