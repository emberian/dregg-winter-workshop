//! BLS12-381 aggregate verification (Ethereum's `FastAggregateVerify` over a sync committee, an
//! Alpenglow certificate's aggregate over an epoch's voters) proved over BLS12-381's base field `p`
//! with three circuits authored and proved in Lean, emitted by `lake exe sidecar-emit` into
//! `circuits/`. The key table is fixed for an epoch (Alpenglow) or a period (Ethereum's sync
//! committee, about 27 hours), so its keys are decoded once, and each certificate is proved over
//! the decoded table:
//!
//! * **the epoch** ([`BlsEpoch`], `Dsig.Sidecar.Bls.Key`, `circuits/bls_key.qcir`): one copy per
//!   table key, `n` copies in one proof. Copy `c` reads a 48-byte ZCash-compressed key (its public
//!   bits), decodes it to a point `P` of `G1` (flags, `x < p`, `y² = x³ + 4`, the sign bit, and the
//!   `G1` test `[|z|] ([|z|] P) = -endo P` by two 64-bit ladders: `Key.endo_test`, which gives
//!   `[r] P = O` by `DsigReal.Bls12381Group.endoG1`) and holds `P` at [`KEY_TABLE`]. The proof
//!   commits the decoded table, `(x, y)` of every key, as its own small BaseFold vector
//!   ([`TablePin`]); the receiver keeps its [`TableCommitment`].
//! * **the certificate** ([`BlsCertificate`], `Dsig.Sidecar.Bls.Cert`, `circuits/bls_cert.qcir`):
//!   one 22-slot copy per table row, `n` copies in one proof, chained by the sidecar's chain pin
//!   ([`ChainPin`], `Dsig.Sidecar.Succinct.chain_claim`). Copy `c` reads row `c`'s point at
//!   [`CERT_TABLE`], pinned to the epoch's committed table, and its public inclusion bit, and
//!   carries the running sum `(f, X, Y)` (`O` when `f = 1`) from copy `c - 1`, adding the point
//!   when the bit is one (`Cert.sum_step`). The chain starts at `O` and ends at
//!   `fin = (0, apk.x, apk.y)`.
//! * **the pairing** (`Dsig.Sidecar.Bls.PairingCircuit`, `circuits/bls_pairing.qcir`): one copy
//!   per aggregate. Its committed `H`, `apk` are its public bits packed (`packs_sound`), the
//!   signature decodes to a point of `G2`, and the Miller-loop product `e(apk, H) · e(-g1, S)` has a
//!   residue witness, so its final exponentiation is `1` (`core_sound`).
//!
//! **The receivers** (Lean `Dsig.Sidecar.Bls.received_blsVerify`): [`BlsEpoch::verify`] holds the
//! table's keys and returns the table commitment (`EpochReceived`); [`BlsCertificate::verify`] holds
//! that commitment, the inclusion bits, the 96-byte signature and `H = hash_to_curve(msg,
//! DST_POP)` (RFC 9380), which the receiver computes itself from the message (`CertReceived`).
//! `apk` travels with the certificate's proofs, and the same field values are the certificate
//! chain's end and the pairing proof's `apk` bits, so the two proofs meet at one point without the
//! receiver adding any key. Then `blsVerify msg (included keys) sig` holds.
//! [`BlsEpoch::verify_eth_committee`] and [`BlsCertificate::verify_eth_claim`] add the Ethereum
//! light client's committee root ([`eth_committee_root`], Lean
//! `Dreggference.Finality.EthBls.claim_of_receive`).
//!
//! Public layouts (each integer least significant bit first):
//! * key copy, slots `1 .. 384`: bit `t` of the key's 384-bit big-endian integer at `1 + t`;
//! * certificate copy, slot `1`: the inclusion bit; chain slots `(f, X, Y)` in at `2 .. 4`, out at
//!   `5 .. 7`;
//! * pairing, slots `1 .. 3054`: bit `t` of the signature's 768-bit big-endian integer at `1 + t`;
//!   `H` as `x.c0, x.c1, y.c0, y.c1`, 381 bits each, from 769; `apk` as `x, y` from 2293.
//!
//! Witnesses come from the Lean witness generators (`Dsig.Sidecar.Bls.Key.Witness`,
//! `Dsig.Sidecar.Bls.Cert.Witness`, `Dsig.Sidecar.Bls.PairingWitness`), `inSize` field elements of
//! 48 little-endian bytes per copy.

use dsig_field::rng::XofRng;

use crate::basefold::{BatchRate, CircleP256Profile};
use crate::field::{PrimeField, Scalar};
use crate::fields::FpBls381;
use crate::sidecar::{ChainPin, Sidecar, SidecarError, SidecarProof, TableCommitment, TablePin, TableState};

/// The pairing circuit, `QCR1` bytes.
pub const BLS_PAIRING_QCIR: &[u8] = include_bytes!("../circuits/bls_pairing.qcir");

/// The epoch's key copy circuit, `QCR1` bytes.
pub const BLS_KEY_QCIR: &[u8] = include_bytes!("../circuits/bls_key.qcir");

/// The certificate's copy circuit, `QCR1` bytes.
pub const BLS_CERT_QCIR: &[u8] = include_bytes!("../circuits/bls_cert.qcir");

/// Bits of a coordinate in `F_p`.
pub const COORD_BITS: usize = 381;

/// Bytes of a field element in a witness file and of a big-endian coordinate.
const FE_BYTES: usize = 48;

const ZERO: FpBls381 = <FpBls381 as PrimeField>::ZERO;
const ONE: FpBls381 = <FpBls381 as PrimeField>::ONE;

/// Public bits per key copy: the key's 384 bits.
pub const KEY_PUBLIC_BITS: usize = 384;

/// The decoded point `(x, y)` of a key copy (Lean `Key.tableSlots`).
pub const KEY_TABLE: [usize; 2] = [385, 387];

/// The row's point `(x, y)` in a certificate copy (Lean `Cert.tableSlots`).
pub const CERT_TABLE: [usize; 2] = [8, 9];

/// The running sum `(f, X, Y)` into a certificate copy and out of it.
pub const CHAIN_INS: [usize; 3] = [2, 3, 4];
pub const CHAIN_OUTS: [usize; 3] = [5, 6, 7];

/// Public bits of the pairing: the signature's 768, `H`'s four coordinates, `apk`'s two.
pub const SIG_BITS: usize = 768;
pub const PAIRING_PUBLIC_BITS: usize = SIG_BITS + 6 * COORD_BITS;

/// `H ∈ G2` affine: `x.c0, x.c1, y.c0, y.c1`.
pub type G2Coords = [FpBls381; 4];
/// `apk ∈ G1` affine: `x, y`.
pub type G1Coords = [FpBls381; 2];

/// Split a witness file into per-copy slot vectors of a circuit with `in_size` slots (slots
/// `1 .. in_size`, the one dropped).
pub fn parse_witnesses(bytes: &[u8], in_size: usize) -> Result<Vec<Vec<FpBls381>>, SidecarError> {
    let per = in_size * FE_BYTES;
    if bytes.is_empty() || bytes.len() % per != 0 {
        return Err(SidecarError::Witness("witness file length"));
    }
    bytes
        .chunks_exact(per)
        .map(|w| {
            let slots: Vec<FpBls381> = w
                .chunks_exact(FE_BYTES)
                .map(|c| FpBls381::read_le(c).ok_or(SidecarError::Witness("non-canonical element")))
                .collect::<Result<_, _>>()?;
            if slots[0] != ONE {
                return Err(SidecarError::Witness("slot 0 is not the one"));
            }
            Ok(slots[1..].to_vec())
        })
        .collect()
}

/// The bits of a big-endian integer, least significant first.
fn be_bits(out: &mut Vec<bool>, bytes: &[u8]) {
    let n = bytes.len();
    for t in 0..8 * n {
        out.push((bytes[n - 1 - t / 8] >> (t % 8)) & 1 == 1);
    }
}

/// The 381 bits of a field element, least significant first.
fn fe_bits(out: &mut Vec<bool>, v: FpBls381) {
    let mut le = [0u8; FE_BYTES];
    v.write_le(&mut le);
    out.extend((0..COORD_BITS).map(|t| (le[t / 8] >> (t % 8)) & 1 == 1));
}

/// The field element whose 381 bits, least significant first, are `bits` (`None` past `p`).
fn fe_of_bits(bits: &[bool]) -> Option<FpBls381> {
    let mut le = [0u8; FE_BYTES];
    for (t, &b) in bits.iter().enumerate() {
        le[t / 8] |= (b as u8) << (t % 8);
    }
    FpBls381::read_le(&le)
}

/// A 48-byte big-endian coordinate below `p`.
fn fe_of_be(bytes: &[u8]) -> Option<FpBls381> {
    let mut le = [0u8; FE_BYTES];
    for (d, s) in le.iter_mut().zip(bytes.iter().rev()) {
        *d = *s;
    }
    FpBls381::read_le(&le)
}

/// `apk` from its 96-byte uncompressed encoding (`x || y`, big-endian, flag bits clear).
pub fn g1_from_uncompressed(bytes: &[u8; 96]) -> Option<G1Coords> {
    Some([fe_of_be(&bytes[..48])?, fe_of_be(&bytes[48..])?])
}

/// `H` from its 192-byte uncompressed encoding (`x.c1 || x.c0 || y.c1 || y.c0`, big-endian, flag
/// bits clear), as RFC 9380 implementations serialize a `G2` point.
pub fn g2_from_uncompressed(bytes: &[u8; 192]) -> Option<G2Coords> {
    Some([fe_of_be(&bytes[48..96])?, fe_of_be(&bytes[..48])?, fe_of_be(&bytes[144..])?, fe_of_be(&bytes[96..144])?])
}

/// The public bits of one key copy: the 48-byte compressed key.
pub fn key_public_bits(key: &[u8; 48]) -> Vec<bool> {
    let mut out = Vec::with_capacity(KEY_PUBLIC_BITS);
    be_bits(&mut out, key);
    out
}

/// The public bits of the pairing: the 96-byte compressed signature, `H` and `apk`.
pub fn pairing_public_bits(sig: &[u8; 96], h: &G2Coords, apk: &G1Coords) -> Vec<bool> {
    let mut out = Vec::with_capacity(PAIRING_PUBLIC_BITS);
    be_bits(&mut out, sig);
    for &v in h.iter().chain(apk) {
        fe_bits(&mut out, v);
    }
    out
}

/// The signature, `H` and `apk` the pairing's public bits spell.
pub fn pairing_public_of_bits(bits: &[bool]) -> Option<([u8; 96], G2Coords, G1Coords)> {
    if bits.len() != PAIRING_PUBLIC_BITS {
        return None;
    }
    let mut sig = [0u8; 96];
    for (t, &b) in bits[..SIG_BITS].iter().enumerate() {
        sig[95 - t / 8] |= (b as u8) << (t % 8);
    }
    let coord = |j: usize| fe_of_bits(&bits[SIG_BITS + j * COORD_BITS..SIG_BITS + (j + 1) * COORD_BITS]);
    Some((sig, [coord(0)?, coord(1)?, coord(2)?, coord(3)?], [coord(4)?, coord(5)?]))
}

/// The certificate chain's end for an affine `apk`: `(f, X, Y) = (0, apk.x, apk.y)`.
pub fn chain_end(apk: &G1Coords) -> [FpBls381; 3] {
    [ZERO, apk[0], apk[1]]
}

/// An epoch's prover of `n` table keys at `profile`, committing their decoded table.
pub fn epoch_batch<S: Scalar<Base = FpBls381>>(n: usize, profile: CircleP256Profile) -> Result<Sidecar<FpBls381>, SidecarError> {
    epoch_batch_at::<S>(n, profile, BatchRate::Sixteenth)
}

/// [`epoch_batch`] with the batch opening at `rate`.
pub fn epoch_batch_at<S: Scalar<Base = FpBls381>>(
    n: usize,
    profile: CircleP256Profile,
    rate: BatchRate,
) -> Result<Sidecar<FpBls381>, SidecarError> {
    let sc = Sidecar::new_at_rate::<S>(BLS_KEY_QCIR, n, profile, rate)?.with_table(TablePin { slots: KEY_TABLE.to_vec() })?;
    if sc.circuit.pub_bits.len() != KEY_PUBLIC_BITS {
        return Err(SidecarError::Layout);
    }
    Ok(sc)
}

/// A certificate's prover over a table of `n` rows at `profile`, chained from `O`, its rows on the
/// epoch's table.
pub fn cert_batch<S: Scalar<Base = FpBls381>>(n: usize, profile: CircleP256Profile) -> Result<Sidecar<FpBls381>, SidecarError> {
    cert_batch_at::<S>(n, profile, BatchRate::Sixteenth)
}

/// [`cert_batch`] with the batch opening at `rate`.
pub fn cert_batch_at<S: Scalar<Base = FpBls381>>(
    n: usize,
    profile: CircleP256Profile,
    rate: BatchRate,
) -> Result<Sidecar<FpBls381>, SidecarError> {
    let sc = Sidecar::new_at_rate::<S>(BLS_CERT_QCIR, n, profile, rate)?
        .with_chain(ChainPin { ins: CHAIN_INS.to_vec(), outs: CHAIN_OUTS.to_vec(), init: vec![ONE, ZERO, ZERO] })?
        .with_table(TablePin { slots: CERT_TABLE.to_vec() })?;
    if sc.circuit.pub_bits != [1] {
        return Err(SidecarError::Layout);
    }
    Ok(sc)
}

/// The prover of one pairing check at `profile`.
pub fn pairing<S: Scalar<Base = FpBls381>>(profile: CircleP256Profile) -> Result<Sidecar<FpBls381>, SidecarError> {
    pairing_at::<S>(profile, BatchRate::Sixteenth)
}

/// [`pairing`] with the batch opening at `rate`.
pub fn pairing_at<S: Scalar<Base = FpBls381>>(profile: CircleP256Profile, rate: BatchRate) -> Result<Sidecar<FpBls381>, SidecarError> {
    let sc = Sidecar::new_at_rate::<S>(BLS_PAIRING_QCIR, 1, profile, rate)?;
    if sc.circuit.pub_bits.len() != PAIRING_PUBLIC_BITS {
        return Err(SidecarError::Layout);
    }
    Ok(sc)
}

/// The 48 bytes a key copy's 384 public bits spell (big-endian, bit `t` of the integer first).
fn key_of_bits(bits: &[bool]) -> [u8; 48] {
    let mut key = [0u8; 48];
    for (t, &b) in bits.iter().enumerate().take(384) {
        key[47 - t / 8] |= (b as u8) << (t % 8);
    }
    key
}

/// The prover and receiver of an epoch over a table of `n` keys.
pub struct BlsEpoch {
    pub keys: Sidecar<FpBls381>,
}

/// An Ethereum period's epoch as its receiver keeps it: the committee's SSZ root and the decoded
/// table's commitment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EthEpoch<S: Scalar> {
    pub root: [u8; 32],
    pub table: TableCommitment<S>,
}

impl BlsEpoch {
    pub fn new<S: Scalar<Base = FpBls381>>(n: usize, profile: CircleP256Profile) -> Result<Self, SidecarError> {
        Ok(Self { keys: epoch_batch::<S>(n, profile)? })
    }

    /// Prove the key copies (one per table key); returns the keys their public bits spell, the
    /// proof and the committed table, which the epoch's certificates are proved on.
    pub fn prove<S: Scalar<Base = FpBls381>>(
        &self,
        copies: &[Vec<FpBls381>],
        rng: &mut XofRng,
    ) -> Result<(Vec<[u8; 48]>, SidecarProof<S>, TableState<S>), SidecarError> {
        let (bits, proof, table) = self.keys.prove_committing_table::<S>(copies, &[], rng)?;
        Ok((bits.chunks_exact(KEY_PUBLIC_BITS).map(key_of_bits).collect(), proof, table))
    }

    /// The receiver's check of an epoch (Lean `Dsig.Sidecar.Bls.EpochReceived`): every copy's
    /// public bits pinned to its key; returns the decoded table's commitment.
    pub fn verify<S: Scalar<Base = FpBls381>>(
        &self,
        keys: &[[u8; 48]],
        proof: &SidecarProof<S>,
    ) -> Result<TableCommitment<S>, SidecarError> {
        if keys.len() != self.keys.n {
            return Err(SidecarError::PublicInput("key table size"));
        }
        let bits: Vec<bool> = keys.iter().flat_map(key_public_bits).collect();
        self.keys.verify_committing_table(&bits, &[], proof)
    }

    /// The Ethereum light client's receiver of a period's committee (once per period): the 512
    /// keys and the aggregate key hash to the committee root `root` the Step proofs publish, and
    /// the epoch proof verifies on those keys.
    pub fn verify_eth_committee<S: Scalar<Base = FpBls381>>(
        &self,
        root: &[u8; 32],
        committee: &[[u8; 48]],
        aggregate: &[u8; 48],
        proof: &SidecarProof<S>,
    ) -> Result<EthEpoch<S>, SidecarError> {
        if eth_committee_root(committee, aggregate) != Some(*root) {
            return Err(SidecarError::PublicInput("committee root"));
        }
        Ok(EthEpoch { root: *root, table: self.verify(committee, proof)? })
    }
}

/// What a receiver of a certificate holds besides the epoch's table commitment: the inclusion
/// bits in table order (a certificate's bitmap, an update's participation bits), the signature,
/// and `H`, which the receiver computes itself as `hash_to_curve(msg, DST_POP)` (RFC 9380) of the
/// message it expects signed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlsCertificatePublic {
    pub bits: Vec<bool>,
    pub sig: [u8; 96],
    pub h: G2Coords,
}

/// The certificate's proof and the pairing's, with `apk`, the point both are pinned to: the
/// certificate chain's end `(0, apk.x, apk.y)` and the pairing's `apk` bits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlsCertificateProof<S: Scalar> {
    pub apk: G1Coords,
    pub cert: SidecarProof<S>,
    pub pairing: SidecarProof<S>,
}

impl<S: Scalar> BlsCertificateProof<S> {
    /// Bytes on the wire: `apk` (two 48-byte coordinates) and the two proofs.
    pub fn byte_len(&self, c: &BlsCertificate) -> usize {
        2 * FE_BYTES + self.cert.byte_len(&c.cert) + self.pairing.byte_len(&c.pairing)
    }
}

/// The two provers of one certificate over a table of `n` rows.
pub struct BlsCertificate {
    pub cert: Sidecar<FpBls381>,
    pub pairing: Sidecar<FpBls381>,
}

impl BlsCertificate {
    pub fn new<S: Scalar<Base = FpBls381>>(n: usize, profile: CircleP256Profile) -> Result<Self, SidecarError> {
        Ok(Self { cert: cert_batch::<S>(n, profile)?, pairing: pairing::<S>(profile)? })
    }

    /// Prove the certificate copies (one per table row) on the epoch's table and the pairing copy.
    /// `apk` is read off the pairing copy's public bits and is the certificate chain's end, so the
    /// included rows must sum to it (`Witness` otherwise).
    pub fn prove<S: Scalar<Base = FpBls381>>(
        &self,
        table: &TableState<S>,
        cert_copies: &[Vec<FpBls381>],
        pairing_copy: &[FpBls381],
        rng: &mut XofRng,
    ) -> Result<(BlsCertificatePublic, BlsCertificateProof<S>), SidecarError> {
        if pairing_copy.len() + 1 != self.pairing.circuit.in_size {
            return Err(SidecarError::Witness("copy count or slot count"));
        }
        let pairing_copies = [pairing_copy.to_vec()];
        let pbits = self.pairing.public_bits(&pairing_copies);
        let (sig, h, apk) = pairing_public_of_bits(&pbits).ok_or(SidecarError::Witness("pairing public bits"))?;
        let (bits, cert) = self.cert.prove_on_table::<S>(cert_copies, &chain_end(&apk), table, rng)?;
        let (_, pairing) = self.pairing.prove::<S>(&pairing_copies, rng)?;
        Ok((BlsCertificatePublic { bits, sig, h }, BlsCertificateProof { apk, cert, pairing }))
    }

    /// The receiver's check of a certificate (Lean `Dsig.Sidecar.Bls.CertReceived`): the
    /// certificate proof on the epoch's table commitment (every copy's public bit pinned to its
    /// inclusion bit, the chain from the identity to `(0, apk)`), the pairing proof against the
    /// signature, `H` and the same `apk`. With the epoch received on the keys
    /// ([`BlsEpoch::verify`]), `blsVerify msg (included keys) sig` holds for the message `H` was
    /// hashed from.
    pub fn verify<S: Scalar<Base = FpBls381>>(
        &self,
        table: &TableCommitment<S>,
        public: &BlsCertificatePublic,
        proof: &BlsCertificateProof<S>,
    ) -> Result<(), SidecarError> {
        if public.bits.len() != self.cert.n {
            return Err(SidecarError::PublicInput("inclusion bit count"));
        }
        self.cert.verify_on_table(&public.bits, &chain_end(&proof.apk), table, &proof.cert)?;
        self.pairing.verify(&pairing_public_bits(&public.sig, &public.h, &proof.apk), &proof.pairing)
    }

    /// The Ethereum light client's receiver of an update's aggregate claim (Lean
    /// `Dreggference.Finality.EthBls.claim_of_receive`): the claim's committee root is the
    /// period's, and the certificate verifies on the period's table with the published
    /// participation bits. `h` is the receiver's own hash to the curve of `claim.msg`. On success
    /// the update's `EthStep.Claim bls r bits m` holds.
    pub fn verify_eth_claim<S: Scalar<Base = FpBls381>>(
        &self,
        epoch: &EthEpoch<S>,
        claim: &EthClaim,
        sig: &[u8; 96],
        h: &G2Coords,
        proof: &BlsCertificateProof<S>,
    ) -> Result<(), SidecarError> {
        if claim.root != epoch.root {
            return Err(SidecarError::PublicInput("committee root"));
        }
        self.verify(&epoch.table, &BlsCertificatePublic { bits: claim.bits.to_vec(), sig: *sig, h: *h }, proof)
    }
}

/// An Ethereum update's aggregate claim as the light-client Step proof publishes it (Lean
/// `EthStep.Claim`): the signing committee's root `r` (public words 34..41), the participation
/// bits (42..49) and the signing root `m` (50..57).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EthClaim {
    pub root: [u8; 32],
    pub bits: [bool; 512],
    pub msg: [u8; 32],
}

impl EthClaim {
    /// Read the claim from the Step program's public words: each 32-byte group is 8 words holding
    /// big-endian `u32`s in their low halves; bit `i` of the participation bits is bit `i % 64`
    /// of word `42 + i / 64` (SSZ `Bitvector[512]` order).
    pub fn from_step_words(words: &[u64]) -> Option<Self> {
        if words.len() < 58 {
            return None;
        }
        let group = |at: usize| {
            let mut out = [0u8; 32];
            for (j, w) in words[at..at + 8].iter().enumerate() {
                out[4 * j..4 * j + 4].copy_from_slice(&(*w as u32).to_be_bytes());
            }
            out
        };
        let mut bits = [false; 512];
        for (i, b) in bits.iter_mut().enumerate() {
            *b = (words[42 + i / 64] >> (i % 64)) & 1 == 1;
        }
        Some(Self { root: group(34), bits, msg: group(50) })
    }
}

fn sha256_pair(a: &[u8; 32], b: &[u8; 32]) -> [u8; 32] {
    use sha2::Digest;
    let mut h = sha2::Sha256::new();
    h.update(a);
    h.update(b);
    h.finalize().into()
}

/// SSZ `hash_tree_root` of a 48-byte key: its two 32-byte chunks, the second zero-padded.
fn eth_key_root(key: &[u8; 48]) -> [u8; 32] {
    let (mut c0, mut c1) = ([0u8; 32], [0u8; 32]);
    c0.copy_from_slice(&key[..32]);
    c1[..16].copy_from_slice(&key[32..]);
    sha256_pair(&c0, &c1)
}

/// SSZ `hash_tree_root` of a sync committee (Lean `Ssz.Committee.root`): the depth-9 Merkle root
/// of the 512 keys' roots, hashed with the aggregate key's root. `None` unless there are 512 keys.
pub fn eth_committee_root(keys: &[[u8; 48]], aggregate: &[u8; 48]) -> Option<[u8; 32]> {
    if keys.len() != 512 {
        return None;
    }
    let mut level: Vec<[u8; 32]> = keys.iter().map(eth_key_root).collect();
    while level.len() > 1 {
        level = level.chunks_exact(2).map(|p| sha256_pair(&p[0], &p[1])).collect();
    }
    Some(sha256_pair(&level[0], &eth_key_root(aggregate)))
}

#[cfg(test)]
mod tests {
    use super::*;

    const PAIRING_WIT: &[u8] = include_bytes!("../circuits/bls_pairing_sepolia.wit");
    const KEYS8_WIT: &[u8] = include_bytes!("../circuits/bls_keys_sepolia8.wit");
    const CERT8_WIT: &[u8] = include_bytes!("../circuits/bls_cert_sepolia8.wit");
    /// The Sepolia light-client update of 2026-12-17 (`Dsig.Bls12381.Vectors`).
    const SEPOLIA_JSON: &str = include_str!("../../../../consensus/research/eth/sepolia-2026-12-17.json");
    const SEPOLIA_SIGNATURE: &str = "b53834a0a21e3ada3fadec4cd055375165202fb208be095a52d80ab9addb7e13d32f518f6aa6b48ceacb26abb3d7605308bc302205460a2f053c5ae13703f07fb511f1cf721c7ba6af82cfbbe302d1cd91dac110cefa209e0c58a328e171951d";
    const DST_POP: &[u8] = b"BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_";

    fn unhex(h: &str) -> Vec<u8> {
        let h = h.strip_prefix("0x").unwrap_or(h);
        (0..h.len() / 2).map(|i| u8::from_str_radix(&h[2 * i..2 * i + 2], 16).unwrap()).collect()
    }

    /// The hex strings of the JSON array after `key` (the first occurrence).
    fn json_hex_list(key: &str) -> Vec<Vec<u8>> {
        hex_list_in(SEPOLIA_JSON, key)
    }

    fn json_hex(key: &str) -> Vec<u8> {
        hex_in(SEPOLIA_JSON, key)
    }

    /// The hex strings of the JSON array after the first `key` of `text`.
    fn hex_list_in(text: &str, key: &str) -> Vec<Vec<u8>> {
        let at = text.find(key).unwrap() + key.len();
        let body = &text[at..];
        let body = &body[body.find('[').unwrap() + 1..body.find(']').unwrap()];
        body.split(',').map(|s| unhex(s.trim().trim_matches('"'))).collect()
    }

    /// The first hex string after the first `key` of `text`.
    fn hex_in(text: &str, key: &str) -> Vec<u8> {
        let at = text.find(key).unwrap() + key.len();
        let body = &text[at..];
        let start = body.find("\"0x").unwrap() + 1;
        let end = start + body[start..].find('"').unwrap();
        unhex(&body[start..end])
    }

    /// The committee keys and participation bits (bit `i % 8` of byte `i / 8`).
    fn committee() -> Vec<([u8; 48], bool)> {
        let keys = json_hex_list("\"current_sync_committee\"");
        let bits = json_hex("\"sync_committee_bits\"");
        assert_eq!((keys.len(), bits.len()), (512, 64));
        keys.iter().enumerate().map(|(i, k)| (k[..].try_into().unwrap(), (bits[i / 8] >> (i % 8)) & 1 == 1)).collect()
    }

    fn sha256(data: &[u8]) -> [u8; 32] {
        let mut out = [0u8; 32];
        unsafe { blst::blst_sha256(out.as_mut_ptr(), data.as_ptr(), data.len()) };
        out
    }

    fn h2(a: &[u8], b: &[u8]) -> [u8; 32] {
        sha256(&[a, b].concat())
    }

    /// `compute_signing_root(attested_header, domain)` as `Dsig.Bls12381.Vectors.signingRoot`.
    fn signing_root() -> [u8; 32] {
        let le = |n: u64| {
            let mut c = [0u8; 32];
            c[..8].copy_from_slice(&n.to_le_bytes());
            c
        };
        let z = [0u8; 32];
        let parent = unhex("2d6d895c3bfabeb1154b6061676e48a0beb7a85ef39491036c1450b6a94ef38a");
        let state = unhex("e3dd7987fcb013d59b2153cbda75b872941e7bbc7e418448bb846990ec0789e2");
        let body = unhex("ddbcf9805734d6efd1d714a180e367abb270a7964ca356f6e8cbdb73f5b5b774");
        let header = h2(
            &h2(&h2(&le(11813673), &le(177)), &h2(&parent, &state)),
            &h2(&h2(&body, &z), &h2(&z, &z)),
        );
        let gvr = unhex("d8ea171f3c94aea21ebc42a1ed61052acf3f9209c00e4efbaaddac09ed9b8078");
        let mut fork = [0u8; 32];
        fork[..4].copy_from_slice(&[0x90, 0x00, 0x00, 0x76]);
        let fork_data = h2(&fork, &gvr);
        let mut domain = [0u8; 32];
        domain[..4].copy_from_slice(&[0x07, 0, 0, 0]);
        domain[4..].copy_from_slice(&fork_data[..28]);
        h2(&header, &domain)
    }

    /// `H` by blst's RFC 9380 hash to `G2`.
    fn blst_hash(msg: &[u8]) -> G2Coords {
        let mut p = blst::blst_p2::default();
        let mut a = blst::blst_p2_affine::default();
        let mut ser = [0u8; 192];
        unsafe {
            blst::blst_hash_to_g2(&mut p, msg.as_ptr(), msg.len(), DST_POP.as_ptr(), DST_POP.len(), core::ptr::null(), 0);
            blst::blst_p2_to_affine(&mut a, &p);
            blst::blst_p2_affine_serialize(ser.as_mut_ptr(), &a);
        }
        g2_from_uncompressed(&ser).unwrap()
    }

    /// The aggregate of the keys by blst.
    fn blst_aggregate(keys: &[[u8; 48]]) -> G1Coords {
        let pks: Vec<blst::min_pk::PublicKey> =
            keys.iter().map(|k| blst::min_pk::PublicKey::key_validate(k).unwrap()).collect();
        let refs: Vec<&blst::min_pk::PublicKey> = pks.iter().collect();
        let agg = blst::min_pk::AggregatePublicKey::aggregate(&refs, false).unwrap();
        g1_from_uncompressed(&agg.to_public_key().serialize()).unwrap()
    }

    fn participants() -> Vec<[u8; 48]> {
        committee().into_iter().filter(|&(_, b)| b).map(|(k, _)| k).collect()
    }

    /// Every zero check of the three loaded circuits (one layer, every check over the input) vanishes
    /// on the Lean-emitted witnesses, and the compiled one-copy template's output layer (its two
    /// accumulators) is zero on them.
    #[test]
    fn bls_loaded_checks_vanish_and_the_compiled_template_agrees() {
        use crate::qcir::{QCircuit, tests::failing_checks};
        use crate::template::{build_z_powers, eval_all, make_layer_views};
        for (name, qcir, wit) in
            [("key", BLS_KEY_QCIR, KEYS8_WIT), ("cert", BLS_CERT_QCIR, CERT8_WIT), ("pairing", BLS_PAIRING_QCIR, PAIRING_WIT)]
        {
            let c = QCircuit::<FpBls381>::from_bytes(qcir).unwrap();
            assert_eq!(c.depth(), 1, "{name}");
            let copies = parse_witnesses(wit, c.in_size).unwrap();
            let tmpl = c.compile();
            let (z1, z2) = build_z_powers(tmpl.num_checks(), FpBls381::from_u64(7), FpBls381::from_u64(11));
            let views = make_layer_views(&tmpl, &z1, &z2);
            for (i, slots) in copies.iter().enumerate() {
                let mut input = vec![ZERO; 1 << c.log_block()];
                input[0] = ONE;
                input[1..c.in_size].copy_from_slice(slots);
                assert_eq!(failing_checks(&c, &input), Vec::<(usize, usize)>::new(), "{name} copy {i}");
                let out = eval_all(&views, input).remove(0);
                assert!(out.iter().all(|v| PrimeField::is_zero(*v)), "{name} copy {i}: {out:?}");
            }
        }
    }

    /// The pairing proof on the Sepolia aggregate: its public bits are the signature, blst's hash
    /// of the signing root and blst's aggregate of the 462 participants; another `H` does not
    /// verify; a changed committed slot stops the prover.
    #[test]
    fn bls_pairing_sidecar_proves_the_sepolia_aggregate() {
        let sc = pairing::<FpBls381>(CircleP256Profile::Everyday80).unwrap();
        assert_eq!(sc.circuit.pub_bits, (1..=PAIRING_PUBLIC_BITS).collect::<Vec<_>>());
        let copies = parse_witnesses(PAIRING_WIT, sc.circuit.in_size).unwrap();
        assert_eq!(copies.len(), 1);
        let parts = participants();
        assert_eq!(parts.len(), 462);
        let sig: [u8; 96] = unhex(SEPOLIA_SIGNATURE).try_into().unwrap();
        assert_eq!(json_hex("\"sync_committee_signature\""), sig);
        let expect = pairing_public_bits(&sig, &blst_hash(&signing_root()), &blst_aggregate(&parts));
        let mut rng = XofRng::from_seed([0xb1; 32]);
        let (pubs, proof) = sc.prove::<FpBls381>(&copies, &mut rng).unwrap();
        assert_eq!(pubs, expect);
        sc.verify(&pubs, &proof).unwrap();
        let mut other = pubs.clone();
        other[SIG_BITS + 5] ^= true;
        assert!(sc.verify(&other, &proof).is_err());
        // `H`'s first bit (slot 769): a bit no longer, or no longer its packed coordinate's.
        let mut bad = copies;
        bad[0][SIG_BITS] += ONE;
        assert!(matches!(sc.prove::<FpBls381>(&bad, &mut rng), Err(SidecarError::Witness(_))));
    }

    /// The epoch over the first eight committee keys and a certificate on its table: the epoch's
    /// public bits are the keys; the certificate's are the participation bits, its chain ends at
    /// blst's aggregate of the included keys, and both verify. Another end, another table
    /// commitment or another inclusion bit does not verify; the certificate's rows proved on the
    /// table of other keys (committee keys 8 to 15) do not prove; with the full aggregate's
    /// pairing copy the chain end differs from the pairing's `apk` and the prover stops.
    #[test]
    fn bls_epoch_and_certificate_on_eight_sepolia_keys() {
        let n = 8;
        let profile = CircleP256Profile::Everyday80;
        let epoch = BlsEpoch::new::<FpBls381>(n, profile).unwrap();
        assert_eq!(epoch.keys.circuit.pub_bits, (1..=KEY_PUBLIC_BITS).collect::<Vec<_>>());
        let key_copies = parse_witnesses(KEYS8_WIT, epoch.keys.circuit.in_size).unwrap();
        let mut rng = XofRng::from_seed([0xb2; 32]);
        let (keys, eproof, table) = epoch.prove::<FpBls381>(&key_copies, &mut rng).unwrap();
        let first: Vec<([u8; 48], bool)> = committee().into_iter().take(n).collect();
        assert_eq!(keys, first.iter().map(|e| e.0).collect::<Vec<_>>());
        let tc = epoch.verify(&keys, &eproof).unwrap();
        assert_eq!(tc, table.commitment);
        let mut other_keys = keys.clone();
        other_keys[2][47] ^= 1;
        assert!(epoch.verify(&other_keys, &eproof).is_err());

        let sc = cert_batch::<FpBls381>(n, profile).unwrap();
        assert_eq!(sc.circuit.pub_bits, vec![1]);
        let copies = parse_witnesses(CERT8_WIT, sc.circuit.in_size).unwrap();
        assert_eq!(copies.len(), n);
        let included: Vec<[u8; 48]> = first.iter().filter(|&&(_, b)| b).map(|&(k, _)| k).collect();
        let fin: Vec<FpBls381> = CHAIN_OUTS.iter().map(|&s| copies[n - 1][s - 1]).collect();
        assert_eq!(fin, chain_end(&blst_aggregate(&included)));
        let (pubs, proof) = sc.prove_on_table::<FpBls381>(&copies, &fin, &table, &mut rng).unwrap();
        assert_eq!(pubs, first.iter().map(|e| e.1).collect::<Vec<_>>());
        sc.verify_on_table(&pubs, &fin, &tc, &proof).unwrap();
        let mut other = fin.clone();
        other[1] += ONE;
        assert!(sc.verify_on_table(&pubs, &other, &tc, &proof).is_err());
        let mut moved = tc.clone();
        moved.value += ONE;
        assert!(sc.verify_on_table(&pubs, &fin, &moved, &proof).is_err());
        let mut flipped = pubs.clone();
        flipped[0] ^= true;
        assert!(sc.verify_on_table(&flipped, &fin, &tc, &proof).is_err());

        // The table of committee keys 8 to 15, from the emitted committee epoch.
        let bytes = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/circuits/bls_keys_sepolia.wit"))
            .expect("circuits/bls_keys_sepolia.wit: run scripts/emit-all");
        let later = parse_witnesses(&bytes, epoch.keys.circuit.in_size).unwrap()[8..16].to_vec();
        let (_, _, later_table) = epoch.prove::<FpBls381>(&later, &mut rng).unwrap();
        let moved_rows = sc.prove_on_table::<FpBls381>(&copies, &fin, &later_table, &mut rng);
        assert!(match moved_rows {
            Err(_) => true,
            Ok((p, pr)) => sc.verify_on_table(&p, &fin, &later_table.commitment, &pr).is_err(),
        });

        let cert = BlsCertificate::new::<FpBls381>(n, profile).unwrap();
        let pairing_copy = parse_witnesses(PAIRING_WIT, cert.pairing.circuit.in_size).unwrap().remove(0);
        assert!(matches!(cert.prove::<FpBls381>(&table, &copies, &pairing_copy, &mut rng), Err(SidecarError::Witness(_))));
    }

    /// The bootstrap's sync committee of `text` (a light-client JSON): its 512 keys, aggregate
    /// key, branch and the header's state root.
    fn bootstrap_committee(text: &str) -> (Vec<[u8; 48]>, [u8; 48], Vec<[u8; 32]>, [u8; 32]) {
        let boot = &text[text.find("\"bootstrap\"").unwrap()..];
        let state_root = hex_in(boot, "\"state_root\"").try_into().unwrap();
        let committee = &boot[boot.find("\"current_sync_committee\"").unwrap()..];
        let keys = hex_list_in(committee, "\"pubkeys\"").into_iter().map(|k| k.try_into().unwrap()).collect();
        let aggregate = hex_in(committee, "\"aggregate_pubkey\"").try_into().unwrap();
        let branch = hex_list_in(boot, "\"current_sync_committee_branch\"").into_iter().map(|b| b.try_into().unwrap()).collect();
        (keys, aggregate, branch, state_root)
    }

    /// `leaf` opened along `branch` at generalized index `gindex`.
    fn open_branch(leaf: [u8; 32], branch: &[[u8; 32]], gindex: usize) -> [u8; 32] {
        let mut h = leaf;
        for (i, b) in branch.iter().enumerate() {
            h = if (gindex >> i) & 1 == 1 { sha256_pair(b, &h) } else { sha256_pair(&h, b) };
        }
        h
    }

    /// The SSZ root of the sync committee (`eth_committee_root`, Lean `Ssz.Committee.root`) opens
    /// to the bootstrap header's state root at the current sync committee's generalized index, on
    /// mainnet period 1934 (Fulu) and on the Sepolia update (Gloas); another aggregate key or key
    /// order does not.
    #[test]
    fn eth_committee_root_opens_to_the_bootstrap_state_root() {
        let mainnet = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"),
            "/../../../consensus/research/eth/mainnet-periods-1934-1939.json")).unwrap();
        // Fulu's current-sync-committee index is 86 (depth 6); Gloas's (Sepolia) is 2945 (depth 11).
        for (text, gindex, depth) in [(mainnet.as_str(), 86, 6), (SEPOLIA_JSON, 2945, 11)] {
            let (keys, aggregate, branch, state_root) = bootstrap_committee(text);
            assert_eq!((keys.len(), branch.len()), (512, depth));
            let root = eth_committee_root(&keys, &aggregate).unwrap();
            assert_eq!(open_branch(root, &branch, gindex), state_root);
            let mut other = aggregate;
            other[47] ^= 1;
            assert_ne!(eth_committee_root(&keys, &other), Some(root));
            let mut swapped = keys.clone();
            swapped.swap(0, 1);
            assert_ne!(eth_committee_root(&swapped, &aggregate), Some(root));
            assert_eq!(eth_committee_root(&keys[1..], &aggregate), None);
        }
    }

    /// The Step program's public words carry the claim as `EthClaim::from_step_words` reads it.
    #[test]
    fn eth_claim_reads_the_step_public_words() {
        let mut words = vec![0u64; 92];
        for j in 0..8 {
            words[34 + j] = 0xdead_0000_0000_0000 | (0x0102_0304u64 + j as u64);
            words[50 + j] = 0xa0b0_c0d0 + j as u64;
        }
        words[42] = 1 | (1 << 63);
        words[49] = 1 << 63;
        let c = EthClaim::from_step_words(&words).unwrap();
        assert_eq!(c.root[..8], [1, 2, 3, 4, 1, 2, 3, 5]);
        assert_eq!(c.msg[28..], [0xa0, 0xb0, 0xc0, 0xd7]);
        let set: Vec<usize> = (0..512).filter(|&i| c.bits[i]).collect();
        assert_eq!(set, vec![0, 63, 511]);
        assert!(EthClaim::from_step_words(&words[..57]).is_none());
    }

    /// The receivers on the Sepolia sync committee's aggregate (512 key copies and 512
    /// certificate copies, `circuits/bls_keys_sepolia.wit` and `bls_cert_sepolia.wit`, written by
    /// `scripts/emit-all`): the epoch's keys are the committee, the certificate's bits its
    /// participation bits, `H` is blst's hash of the signing root, and the receivers and the light
    /// client's checks accept; another participation bit, key, `H`, `apk`, table commitment or
    /// committee root does not.
    #[test]
    #[ignore = "proves 512 key copies (about 4 GB)"]
    fn bls_receivers_check_the_sepolia_committee_epoch_and_certificate() {
        let read = |name: &str| {
            std::fs::read(format!("{}/circuits/{name}", env!("CARGO_MANIFEST_DIR")))
                .unwrap_or_else(|_| panic!("circuits/{name}: run scripts/emit-all"))
        };
        let profile = CircleP256Profile::Everyday80;
        let epoch = BlsEpoch::new::<FpBls381>(512, profile).unwrap();
        let cert = BlsCertificate::new::<FpBls381>(512, profile).unwrap();
        let key_copies = parse_witnesses(&read("bls_keys_sepolia.wit"), epoch.keys.circuit.in_size).unwrap();
        let cert_copies = parse_witnesses(&read("bls_cert_sepolia.wit"), cert.cert.circuit.in_size).unwrap();
        let pairing_copy = parse_witnesses(PAIRING_WIT, cert.pairing.circuit.in_size).unwrap().remove(0);
        let mut rng = XofRng::from_seed([0xb3; 32]);
        let (keys, eproof, table) = epoch.prove::<FpBls381>(&key_copies, &mut rng).unwrap();
        let (public, proof) = cert.prove::<FpBls381>(&table, &cert_copies, &pairing_copy, &mut rng).unwrap();
        let committee = committee();
        assert_eq!(keys, committee.iter().map(|e| e.0).collect::<Vec<_>>());
        assert_eq!(public.bits, committee.iter().map(|e| e.1).collect::<Vec<_>>());
        assert_eq!(public.h, blst_hash(&signing_root()));
        let included: Vec<[u8; 48]> = keys.iter().zip(&public.bits).filter(|&(_, &b)| b).map(|(k, _)| *k).collect();
        assert_eq!(included, participants());
        let tc = epoch.verify(&keys, &eproof).unwrap();
        cert.verify(&tc, &public, &proof).unwrap();
        println!(
            "sepolia 512: epoch proof {} B, certificate {} B",
            eproof.byte_len(&epoch.keys),
            proof.byte_len(&cert)
        );

        let mut other = public.clone();
        other.bits[7] ^= true;
        assert!(cert.verify(&tc, &other, &proof).is_err());
        let mut other_keys = keys.clone();
        other_keys[3][20] ^= 1;
        assert!(epoch.verify(&other_keys, &eproof).is_err());
        let mut other = public.clone();
        other.h[0] += ONE;
        assert!(cert.verify(&tc, &other, &proof).is_err());
        let mut moved = proof.clone();
        moved.apk[1] += ONE;
        assert!(cert.verify(&tc, &public, &moved).is_err());
        let mut moved_tc = tc.clone();
        moved_tc.zeta[0] += ONE;
        assert!(cert.verify(&moved_tc, &public, &proof).is_err());

        let (boot_keys, aggregate, _, _) = bootstrap_committee(SEPOLIA_JSON);
        let root = eth_committee_root(&boot_keys, &aggregate).unwrap();
        let eth = epoch.verify_eth_committee(&root, &boot_keys, &aggregate, &eproof).unwrap();
        let mut claim = EthClaim { root, bits: [false; 512], msg: signing_root() };
        claim.bits.copy_from_slice(&public.bits);
        cert.verify_eth_claim(&eth, &claim, &public.sig, &public.h, &proof).unwrap();
        let mut wrong = claim.clone();
        wrong.root[0] ^= 1;
        assert!(matches!(cert.verify_eth_claim(&eth, &wrong, &public.sig, &public.h, &proof), Err(SidecarError::PublicInput(_))));
        let mut wrong_root = root;
        wrong_root[0] ^= 1;
        assert!(matches!(
            epoch.verify_eth_committee(&wrong_root, &boot_keys, &aggregate, &eproof),
            Err(SidecarError::PublicInput(_))
        ));
    }

    /// The bytes of a base58 string, `len` of them, big-endian.
    fn base58(s: &str, len: usize) -> Vec<u8> {
        const ALPHABET: &[u8] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
        let mut out = vec![0u8; len];
        for c in s.bytes() {
            let mut carry = ALPHABET.iter().position(|&a| a == c).unwrap() as u32;
            for b in out.iter_mut().rev() {
                carry += 58 * *b as u32;
                *b = carry as u8;
                carry >>= 8;
            }
            assert_eq!(carry, 0, "{s}: more than {len} bytes");
        }
        out
    }

    /// The first quoted string after `key` in `text`.
    fn quoted_after<'a>(text: &'a str, key: &str) -> &'a str {
        let body = &text[text.find(key).unwrap() + key.len()..];
        let start = body.find('"').unwrap() + 1;
        &body[start..start + body[start..].find('"').unwrap()]
    }

    /// The number after `key` in `text`.
    fn number_after(text: &str, key: &str) -> u64 {
        let body = text[text.find(key).unwrap() + key.len()..].trim_start_matches([':', ' ']);
        body[..body.find(|c: char| !c.is_ascii_digit()).unwrap()].parse().unwrap()
    }

    /// A row of an epoch's stakes in a `SOLCAP01` sidecar.
    struct StakeRow {
        node: [u8; 32],
        stake: u64,
        key: [u8; 48],
        key_ok: bool,
    }

    /// The carrier slot and the epoch-stakes rows of a `SOLCAP01` sidecar
    /// (`consensus/solcap/src/blockctx.rs` `sidecar`).
    fn solcap_rows(b: &[u8]) -> (u64, Vec<StakeRow>) {
        assert_eq!(&b[..8], b"SOLCAP01");
        let le = |o: usize, n: usize| (0..n).fold(0u64, |a, i| a | (b[o + i] as u64) << (8 * i));
        let mut o = 8 + 8 + 32 + 1;
        o += if b[o] == 1 { 2049 } else { 1 };
        o += if b[o] == 1 { 9 } else { 1 };
        assert_eq!(b[o], 1, "a footer");
        o += 1 + 8;
        for _ in 0..2 {
            o += if b[o] == 1 { 13 + 2 * le(o + 9, 4) as usize } else { 1 };
        }
        let n = le(o, 4) as usize;
        o += 4;
        assert_eq!(b.len(), o + 121 * n);
        let rows = (0..n)
            .map(|i| {
                let r = o + 121 * i;
                StakeRow {
                    node: b[r + 32..r + 64].try_into().unwrap(),
                    stake: le(r + 64, 8),
                    key: b[r + 72..r + 120].try_into().unwrap(),
                    key_ok: b[r + 120] == 1,
                }
            })
            .collect();
        (le(8, 8), rows)
    }

    /// Agave's rank map of an epoch's stakes (`BLSPubkeyToRankMap::new`, Agave 4.5
    /// `runtime/src/epoch_stakes.rs`): staked rows with a key that decompresses, none sharing a key
    /// or node with another, by stake descending and then compressed key ascending.
    fn rank_map(rows: &[StakeRow]) -> Vec<([u8; 48], u64)> {
        let ok: Vec<&StakeRow> = rows.iter().filter(|r| r.stake > 0 && r.key_ok && r.key != [0; 48]).collect();
        let mut t: Vec<([u8; 48], u64)> = ok
            .iter()
            .filter(|r| ok.iter().filter(|s| s.key == r.key).count() == 1 && ok.iter().filter(|s| s.node == r.node).count() == 1)
            .map(|r| (r.key, r.stake))
            .collect();
        t.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));
        t
    }

    /// Reset this process's peak resident set (Linux `clear_refs`) and read it back (`VmHWM`, kB).
    fn reset_peak() {
        let _ = std::fs::write("/proc/self/clear_refs", "5");
    }

    fn peak_kb() -> u64 {
        std::fs::read_to_string("/proc/self/status")
            .ok()
            .and_then(|s| s.lines().find(|l| l.starts_with("VmHWM:")).and_then(|l| l[6..].trim().trim_end_matches(" kB").parse().ok()))
            .unwrap_or(0)
    }

    /// A fast certificate of a captured footer over the rank map `table`: the certified slot, the
    /// bitmap's bits (one per rank; a rank past the bitmap's count did not sign), the signature and
    /// the notarize payload it signs (`01 || LE64 slot || BlockId || LE16 shred version`), after
    /// checking that the stake of the included keys reaches the fast threshold and that blst
    /// accepts the aggregate.
    fn fast_certificate(footer: &str, table: &[([u8; 48], u64)]) -> (u64, Vec<bool>, [u8; 96], Vec<u8>) {
        use blst::min_pk::{AggregatePublicKey, PublicKey, Signature};
        let n = table.len();
        let cert_text = &footer[footer.find("\"final_cert\"").unwrap()..];
        let slot = number_after(cert_text, "\"slot\"");
        let version = u16::try_from(number_after(footer, "\"shred_version\"")).unwrap();
        let block = base58(quoted_after(cert_text, "\"block_id\""), 32);
        let notar = &cert_text[cert_text.find("\"notarize\"").unwrap() + "\"notarize\"".len()..];
        assert!(notar.trim_start_matches([':', ' ']).starts_with("null"), "a fast certificate");
        let bitmap = unhex(quoted_after(cert_text, "\"bitmap\""));
        let sig: [u8; 96] = unhex(quoted_after(cert_text, "\"signature\"")).try_into().unwrap();
        // Base2: `00 || LE16(count) || ceil(count / 8)` bytes, least significant bit first.
        let count = usize::from(u16::from_le_bytes([bitmap[1], bitmap[2]]));
        assert!(bitmap[0] == 0 && count <= n && bitmap.len() == 3 + count.div_ceil(8));
        let bits: Vec<bool> = (0..n).map(|i| i < count && (bitmap[3 + i / 8] >> (i % 8)) & 1 == 1).collect();
        let msg = [&[1u8][..], &slot.to_le_bytes(), &block, &version.to_le_bytes()].concat();
        assert_eq!(msg.len(), 43);
        let signed: u128 = table.iter().zip(&bits).filter(|&(_, &b)| b).map(|(r, _)| u128::from(r.1)).sum();
        let total: u128 = table.iter().map(|r| u128::from(r.1)).sum();
        assert!(5 * signed >= 4 * total, "the fast threshold");
        let pks: Vec<PublicKey> =
            table.iter().zip(&bits).filter(|&(_, &b)| b).map(|(r, _)| PublicKey::key_validate(&r.0).unwrap()).collect();
        let agg = AggregatePublicKey::aggregate(&pks.iter().collect::<Vec<_>>(), false).unwrap().to_public_key();
        let s = Signature::sig_validate(&sig, true).unwrap();
        assert_eq!(s.verify(true, &msg, DST_POP, &[], &agg, false), blst::BLST_ERROR::BLST_SUCCESS);
        (slot, bits, sig, msg)
    }

    /// Two mainnet Alpenglow certificates received on one epoch proof, as Lean
    /// `Dsig.Sidecar.Bls.Received msg (Solana.Consensus.keyTable (ranks s) bits) sig` says with one
    /// key table for every bitmap (`Consensus.keyTable_keys`). The footers of blocks 482,658,310
    /// and 482,658,396 (`consensus/helius/mainnet/block-*.footer.json`) certify slots 482,658,308
    /// and 482,658,395 of epoch 1117 with fast certificates (no notarize aggregate: the finalize
    /// field is the FinalizeFast aggregate over the notarize payload), whose bitmaps (432 and 537
    /// signers, 221 ranks apart) index the rank map of the epoch's stakes in each block's
    /// `SOLCAP01` sidecar (`block-*.footer.solcap`, 644 voters, the same in both). blst accepts
    /// each aggregate over its bitmap's keys with at least 80% of the stake. The epoch is proved
    /// once on the 644 key copies and each certificate on that proof's committed table
    /// (`alpenglow_keys_1117.wit`, `alpenglow_cert_<slot>_notarize.wit`,
    /// `alpenglow_pairing_<slot>_notarize.wit`, written by `scripts/emit-all panzk/alpenglow-cert`):
    /// the epoch's keys are the rank map's, each certificate's bits its bitmap's, `H` blst's hash of
    /// its payload and `apk` blst's aggregate, and the receivers accept each on the one table
    /// commitment; another bit, the finalize payload's `H`, the other certificate's bits or
    /// signature, or another key order does not. Prints the epoch's and each certificate's prove
    /// and verify times, bytes and peak resident set.
    #[test]
    #[ignore = "proves 644 key copies (about 7 GB)"]
    fn bls_receivers_check_mainnet_alpenglow_certificates_on_one_epoch() {
        use std::time::Instant;
        let capture = |name: &str| {
            std::fs::read(format!("{}/../../../consensus/helius/mainnet/{name}", env!("CARGO_MANIFEST_DIR"))).unwrap()
        };
        let read = |name: &str| {
            std::fs::read(format!("{}/circuits/{name}", env!("CARGO_MANIFEST_DIR")))
                .unwrap_or_else(|_| panic!("circuits/{name}: run scripts/emit-all panzk/alpenglow-cert"))
        };
        let carriers = [(482_658_310u64, 482_658_308u64), (482_658_396, 482_658_395)];
        let tables: Vec<Vec<([u8; 48], u64)>> = carriers
            .iter()
            .map(|&(carrier, _)| {
                let (slot, rows) = solcap_rows(&capture(&format!("block-{carrier}.footer.solcap")));
                assert_eq!(slot, carrier);
                rank_map(&rows)
            })
            .collect();
        let table = &tables[0];
        assert_eq!(tables[1], *table, "one rank map for the epoch");
        let n = table.len();
        assert_eq!(n, 644);

        let profile = CircleP256Profile::Everyday80;
        let epoch = BlsEpoch::new::<FpBls381>(n, profile).unwrap();
        let cert = BlsCertificate::new::<FpBls381>(n, profile).unwrap();
        let key_copies = parse_witnesses(&read("alpenglow_keys_1117.wit"), epoch.keys.circuit.in_size).unwrap();
        let mut rng = XofRng::from_seed([0xa1; 32]);
        reset_peak();
        let t = Instant::now();
        let (keys, eproof, tstate) = epoch.prove::<FpBls381>(&key_copies, &mut rng).unwrap();
        let (ep, ep_kb) = (t.elapsed().as_secs_f64() * 1e3, peak_kb());
        assert_eq!(keys, table.iter().map(|r| r.0).collect::<Vec<_>>());
        let t = Instant::now();
        let tc = epoch.verify(&keys, &eproof).unwrap();
        let ev = t.elapsed().as_secs_f64() * 1e3;
        println!(
            "alpenglow epoch 1117 n={n} {}: prove {ep:.0} ms, verify {ev:.1} ms, {} B, peak {} MB",
            profile.name(),
            eproof.byte_len(&epoch.keys),
            ep_kb / 1024
        );

        let mut received = Vec::new();
        for &(carrier, certified) in &carriers {
            let footer = String::from_utf8(capture(&format!("block-{carrier}.footer.json"))).unwrap();
            let (slot, bits, sig, msg) = fast_certificate(&footer, table);
            assert_eq!((slot, slot / 432_000), (certified, carrier / 432_000));
            let cert_copies =
                parse_witnesses(&read(&format!("alpenglow_cert_{slot}_notarize.wit")), cert.cert.circuit.in_size).unwrap();
            let pairing_copy =
                parse_witnesses(&read(&format!("alpenglow_pairing_{slot}_notarize.wit")), cert.pairing.circuit.in_size)
                    .unwrap()
                    .remove(0);
            reset_peak();
            let t = Instant::now();
            let (public, proof) = cert.prove::<FpBls381>(&tstate, &cert_copies, &pairing_copy, &mut rng).unwrap();
            let (cp, cp_kb) = (t.elapsed().as_secs_f64() * 1e3, peak_kb());
            assert_eq!(public.bits, bits);
            assert_eq!(public.sig, sig);
            assert_eq!(public.h, blst_hash(&msg));
            let included: Vec<[u8; 48]> = table.iter().zip(&bits).filter(|&(_, &b)| b).map(|(r, _)| r.0).collect();
            assert_eq!(proof.apk, blst_aggregate(&included));
            let t = Instant::now();
            cert.verify(&tc, &public, &proof).unwrap();
            let cv = t.elapsed().as_secs_f64() * 1e3;
            println!(
                "alpenglow certificate slot {slot} ({} of {n} voters) {}: prove {cp:.0} ms, verify {cv:.1} ms, {} B, peak {} MB",
                included.len(),
                profile.name(),
                proof.byte_len(&cert),
                cp_kb / 1024
            );

            let last = bits.iter().rposition(|&b| b).unwrap();
            for i in [0, last, n - 1] {
                let mut other = public.clone();
                other.bits[i] ^= true;
                assert!(cert.verify(&tc, &other, &proof).is_err(), "slot {slot} bit {i}");
            }
            let finalize = [&[2u8][..], &slot.to_le_bytes(), &msg[41..]].concat();
            let mut other = public.clone();
            other.h = blst_hash(&finalize);
            assert!(cert.verify(&tc, &other, &proof).is_err());
            received.push((public, proof));
        }
        // Each certificate's proofs are for its own bitmap and signature.
        let ((p0, pr0), (p1, pr1)) = (&received[0], &received[1]);
        assert_ne!(p0.bits, p1.bits);
        assert!(cert.verify(&tc, p1, pr0).is_err());
        assert!(cert.verify(&tc, p0, pr1).is_err());
        let mut mixed = p0.clone();
        mixed.bits = p1.bits.clone();
        assert!(cert.verify(&tc, &mixed, pr0).is_err());
        let mut swapped = keys.clone();
        swapped.swap(15, 16);
        assert!(epoch.verify(&swapped, &eproof).is_err());
    }
}
