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

pub mod alpenglow;
pub mod witness;
mod witness_consts;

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

/// A certificate's copies over an epoch's decoded table (each key copy's [`KEY_TABLE`] slots, the
/// copies as [`parse_witnesses`] gives them) with the rows' inclusion bits, chained from `O`, and
/// the chain's end `(f, X, Y)`: the input vectors `Dsig.Sidecar.Bls.Cert.Witness.chain` writes,
/// computed here per certificate. Each copy adds its row's point to the running sum in the case
/// `Pt.add` takes (the sum is `O`; chord; tangent; the sum is minus the point), with the slope's
/// denominator inverted (`0` stays `0`), and keeps the sum when the row is not included.
pub fn cert_copies(key_copies: &[Vec<FpBls381>], bits: &[bool]) -> (Vec<Vec<FpBls381>>, [FpBls381; 3]) {
    let b = |c: bool| if c { ONE } else { ZERO };
    let three = FpBls381::from_u64(3);
    let mut sum = [ONE, ZERO, ZERO];
    let mut out = Vec::with_capacity(key_copies.len().min(bits.len()));
    for (key, &incl) in key_copies.iter().zip(bits) {
        let (x, y) = (key[KEY_TABLE[0] - 1], key[KEY_TABLE[1] - 1]);
        let [f_in, xi, yi] = sum;
        let open = f_in == ZERO && xi == x;
        let (cn, tg, ch) = (open && yi + y == ZERO, open && yi == y, f_in == ZERO && xi != x);
        let d = b(ch) * (x - xi) + b(tg) * (y + y);
        let n = b(ch) * (y - yi) + b(tg) * (three * (x * x));
        let i = <FpBls381 as PrimeField>::inverse(d);
        let l = n * i;
        let x3 = l * l - xi - x;
        let y3 = l * (xi - x3) - yi;
        let sx = f_in * x + (b(ch) + b(tg)) * x3;
        let sy = f_in * y + (b(ch) + b(tg)) * y3;
        let (f_out, x_out, y_out) = if incl { (b(cn), sx, sy) } else { (f_in, xi, yi) };
        // Slots 1 .. 21: the bit, the sum in and out, the point, x², the case bits, d, n, l, i,
        // x3, y3 and the sum before gating.
        out.push(vec![
            b(incl), f_in, xi, yi, f_out, x_out, y_out, x, y, x * x, b(ch), b(tg), b(cn), d, n, l, i, x3, y3, sx, sy,
        ]);
        sum = if f_out == ONE { [ONE, ZERO, ZERO] } else { [ZERO, x_out, y_out] };
    }
    (out, sum)
}

/// The certificate chain's end for an affine `apk`: `(f, X, Y) = (0, apk.x, apk.y)`.
pub fn chain_end(apk: &G1Coords) -> [FpBls381; 3] {
    [ZERO, apk[0], apk[1]]
}

/// An epoch's prover of `n` table keys at `profile`, committing their decoded table, its opening
/// at `rate`: the proof's [`crate::Destination`] or, to measure, a [`BatchRate`].
pub fn epoch_batch<S: Scalar<Base = FpBls381>>(
    n: usize,
    profile: CircleP256Profile,
    rate: impl Into<BatchRate>,
) -> Result<Sidecar<FpBls381>, SidecarError> {
    let sc = Sidecar::new::<S>(BLS_KEY_QCIR, n, profile, rate)?.with_table(TablePin { slots: KEY_TABLE.to_vec() })?;
    if sc.circuit.pub_bits.len() != KEY_PUBLIC_BITS {
        return Err(SidecarError::Layout);
    }
    Ok(sc)
}

/// A certificate's prover over a table of `n` rows at `profile`, chained from `O`, its rows on the
/// epoch's table, its opening at `rate`.
pub fn cert_batch<S: Scalar<Base = FpBls381>>(
    n: usize,
    profile: CircleP256Profile,
    rate: impl Into<BatchRate>,
) -> Result<Sidecar<FpBls381>, SidecarError> {
    let sc = Sidecar::new::<S>(BLS_CERT_QCIR, n, profile, rate)?
        .with_chain(ChainPin { ins: CHAIN_INS.to_vec(), outs: CHAIN_OUTS.to_vec(), init: vec![ONE, ZERO, ZERO] })?
        .with_table(TablePin { slots: CERT_TABLE.to_vec() })?;
    if sc.circuit.pub_bits != [1] {
        return Err(SidecarError::Layout);
    }
    Ok(sc)
}

/// The prover of one pairing check at `profile`, its opening at `rate`.
pub fn pairing<S: Scalar<Base = FpBls381>>(profile: CircleP256Profile, rate: impl Into<BatchRate>) -> Result<Sidecar<FpBls381>, SidecarError> {
    let sc = Sidecar::new::<S>(BLS_PAIRING_QCIR, 1, profile, rate)?;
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
    /// The epoch prover of `n` keys, its opening at `rate`: the proof's [`crate::Destination`] or,
    /// to measure, a [`BatchRate`]. Its receiver lays it out with the same.
    pub fn new<S: Scalar<Base = FpBls381>>(
        n: usize,
        profile: CircleP256Profile,
        rate: impl Into<BatchRate>,
    ) -> Result<Self, SidecarError> {
        Ok(Self { keys: epoch_batch::<S>(n, profile, rate)? })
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

    /// The wire form: `apk`'s two coordinates (48 bytes each, little-endian), the certificate
    /// proof on the epoch's table, the pairing proof ([`SidecarProof::to_bytes`]).
    pub fn to_bytes(&self, c: &BlsCertificate) -> Vec<u8> {
        let mut out = vec![0u8; 2 * FE_BYTES];
        self.apk[0].write_le(&mut out[..FE_BYTES]);
        self.apk[1].write_le(&mut out[FE_BYTES..]);
        out.extend_from_slice(&self.cert.to_bytes(&c.cert));
        out.extend_from_slice(&self.pairing.to_bytes(&c.pairing));
        out
    }

    /// The inverse of [`Self::to_bytes`]; `None` unless `bytes` is exactly one proof for `c`.
    pub fn from_bytes(bytes: &[u8], c: &BlsCertificate) -> Option<Self>
    where
        S: Scalar<Base = FpBls381>,
    {
        let coord = |at: usize| FpBls381::read_le(bytes.get(at..at + FE_BYTES)?);
        let apk = [coord(0)?, coord(FE_BYTES)?];
        let mut rest = &bytes[2 * FE_BYTES..];
        let cert = SidecarProof::read(&mut rest, &c.cert, false)?;
        let pairing = SidecarProof::from_bytes(rest, &c.pairing, false)?;
        Some(Self { apk, cert, pairing })
    }
}

/// The two provers of one certificate over a table of `n` rows.
pub struct BlsCertificate {
    pub cert: Sidecar<FpBls381>,
    pub pairing: Sidecar<FpBls381>,
}

impl BlsCertificate {
    /// The certificate and pairing provers over a table of `n` rows, their openings at `rate`.
    pub fn new<S: Scalar<Base = FpBls381>>(
        n: usize,
        profile: CircleP256Profile,
        rate: impl Into<BatchRate>,
    ) -> Result<Self, SidecarError> {
        let rate = rate.into();
        Ok(Self { cert: cert_batch::<S>(n, profile, rate)?, pairing: pairing::<S>(profile, rate)? })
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

    /// [`cert_copies`] gives the Lean witness generator's certificate vectors
    /// (`Dsig.Sidecar.Bls.Cert.Witness.chain`, `sidecar-emit`), element for element: the first
    /// eight Sepolia rows, the inclusion bits read from the vectors' public slot.
    #[test]
    fn cert_copies_are_the_lean_vectors() {
        let check = |keys: &[u8], cert: &[u8]| {
            let key_in = crate::qcir::QCircuit::<FpBls381>::from_bytes(BLS_KEY_QCIR).unwrap().in_size;
            let kin = parse_witnesses(keys, key_in).unwrap();
            let lean = parse_witnesses(cert, 22).unwrap();
            let bits: Vec<bool> = lean.iter().map(|c| c[0] == ONE).collect();
            let (ours, end) = cert_copies(&kin[..lean.len()], &bits);
            assert_eq!(ours, lean);
            let last = lean.last().unwrap();
            let want = if last[4] == ONE { [ONE, ZERO, ZERO] } else { [ZERO, last[5], last[6]] };
            assert_eq!(end, want);
        };
        check(KEYS8_WIT, CERT8_WIT);
    }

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
        use crate::quad_gkr::eval_layers as eval_all;
        use crate::template::{build_z_powers, make_layer_views};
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
        let sc = pairing::<FpBls381>(CircleP256Profile::Everyday80, crate::Destination::Offchain).unwrap();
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
        let epoch = BlsEpoch::new::<FpBls381>(n, profile, crate::Destination::Offchain).unwrap();
        assert_eq!(epoch.keys.circuit.pub_bits, (1..=KEY_PUBLIC_BITS).collect::<Vec<_>>());
        let key_copies = parse_witnesses(KEYS8_WIT, epoch.keys.circuit.in_size).unwrap();
        let mut rng = XofRng::from_seed([0xb2; 32]);
        let (keys, eproof, table) = epoch.prove::<FpBls381>(&key_copies, &mut rng).unwrap();
        let first: Vec<([u8; 48], bool)> = committee().into_iter().take(n).collect();
        assert_eq!(keys, first.iter().map(|e| e.0).collect::<Vec<_>>());
        let tc = epoch.verify(&keys, &eproof).unwrap();
        assert_eq!(tc, table.commitment);
        // The committing proof's wire form carries the table's root and value; read as an opening
        // of a committed table it does not decode.
        let wire = eproof.to_bytes(&epoch.keys);
        assert_eq!(wire.len(), eproof.byte_len(&epoch.keys));
        assert_eq!(SidecarProof::from_bytes(&wire, &epoch.keys, true).as_ref(), Some(&eproof));
        assert!(SidecarProof::<FpBls381>::from_bytes(&wire, &epoch.keys, false).is_none());
        let mut other_keys = keys.clone();
        other_keys[2][47] ^= 1;
        assert!(epoch.verify(&other_keys, &eproof).is_err());

        let sc = cert_batch::<FpBls381>(n, profile, crate::Destination::Offchain).unwrap();
        assert_eq!(sc.circuit.pub_bits, vec![1]);
        let copies = parse_witnesses(CERT8_WIT, sc.circuit.in_size).unwrap();
        assert_eq!(copies.len(), n);
        let included: Vec<[u8; 48]> = first.iter().filter(|&&(_, b)| b).map(|&(k, _)| k).collect();
        let fin: Vec<FpBls381> = CHAIN_OUTS.iter().map(|&s| copies[n - 1][s - 1]).collect();
        assert_eq!(fin, chain_end(&blst_aggregate(&included)));
        let (pubs, proof) = sc.prove_on_table::<FpBls381>(&copies, &fin, &table, &mut rng).unwrap();
        assert_eq!(pubs, first.iter().map(|e| e.1).collect::<Vec<_>>());
        sc.verify_on_table(&pubs, &fin, &tc, &proof).unwrap();
        let wire = proof.to_bytes(&sc);
        assert_eq!(wire.len(), proof.byte_len(&sc));
        assert_eq!(SidecarProof::from_bytes(&wire, &sc, false).as_ref(), Some(&proof));
        assert!(SidecarProof::<FpBls381>::from_bytes(&wire, &sc, true).is_none());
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

        let cert = BlsCertificate::new::<FpBls381>(n, profile, crate::Destination::Offchain).unwrap();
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
        let epoch = BlsEpoch::new::<FpBls381>(512, profile, crate::Destination::Offchain).unwrap();
        let cert = BlsCertificate::new::<FpBls381>(512, profile, crate::Destination::Offchain).unwrap();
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
    /// bitmap's bits, the signature and the notarize payload it signs
    /// ([`alpenglow::FastCertificate`]), after checking that the stake of the included keys
    /// reaches the fast threshold and that blst accepts the aggregate.
    fn fast_certificate(footer: &str, table: &[([u8; 48], u64)]) -> (u64, Vec<bool>, [u8; 96], Vec<u8>) {
        use blst::min_pk::{AggregatePublicKey, PublicKey, Signature};
        let c = alpenglow::FastCertificate::from_footer(footer, table.len()).expect("a fast certificate");
        let msg = c.payload();
        assert_eq!(msg.len(), 43);
        assert!(c.reaches_fast_threshold(table), "the fast threshold");
        let pks: Vec<PublicKey> =
            table.iter().zip(&c.bits).filter(|&(_, &b)| b).map(|(r, _)| PublicKey::key_validate(&r.0).unwrap()).collect();
        let agg = AggregatePublicKey::aggregate(&pks.iter().collect::<Vec<_>>(), false).unwrap().to_public_key();
        let s = Signature::sig_validate(&c.sig, true).unwrap();
        assert_eq!(s.verify(true, &msg, DST_POP, &[], &agg, false), blst::BLST_ERROR::BLST_SUCCESS);
        (c.slot, c.bits, c.sig, msg)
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
    /// once on the 644 key copies (`alpenglow_keys_1117.wit`, written by `scripts/emit-all
    /// panzk/alpenglow-cert`) and each certificate on that proof's committed table, its copies
    /// computed here ([`cert_copies`] over the bitmap's bits, [`witness::pairing_copy`] on the
    /// signature, blst's `H` of the payload and the chain's end): the epoch's keys are the rank
    /// map's, each certificate's bits its bitmap's, `H` blst's hash of its payload and `apk` blst's
    /// aggregate, and the receivers accept each on the one table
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
                let (slot, rows) = alpenglow::solcap_rows(&capture(&format!("block-{carrier}.footer.solcap"))).unwrap();
                assert_eq!(slot, carrier);
                alpenglow::rank_map(&rows)
            })
            .collect();
        let table = &tables[0];
        assert_eq!(tables[1], *table, "one rank map for the epoch");
        let n = table.len();
        assert_eq!(n, 644);

        let profile = CircleP256Profile::Everyday80;
        let epoch = BlsEpoch::new::<FpBls381>(n, profile, crate::Destination::Offchain).unwrap();
        let cert = BlsCertificate::new::<FpBls381>(n, profile, crate::Destination::Offchain).unwrap();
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
            let (cert_copies, end) = cert_copies(&key_copies, &bits);
            let pairing_copy = witness::pairing_copy(&sig, &blst_hash(&msg), &[end[1], end[2]]).unwrap();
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

    /// Build a complete 1,952-slot `BLS_KEY_QCIR` input block `[1, slots_1..1951]` for a candidate
    /// compressed 48-byte key encoding `enc` and affine point `(x, y)` (following
    /// `Dsig.Sidecar.Bls.Key` slot layout), so individual specification constraints can be tested
    /// in isolation.
    fn build_bls_key_input(enc: &[u8; 48], x: FpBls381, y: FpBls381) -> Vec<FpBls381> {
        let mut w = vec![ZERO; 1952];
        w[0] = ONE;
        for (t, b) in key_public_bits(enc).into_iter().enumerate() {
            w[1 + t] = if b { ONE } else { ZERO };
        }
        // Moduli `p` and `(p + 1) / 2` in little-endian bytes.
        let mut pm1 = [0u8; 48];
        (-ONE).write_le(&mut pm1);
        let mut p = pm1;
        for b in &mut p {
            let (v, c) = b.overflowing_add(1);
            *b = v;
            if !c {
                break;
            }
        }
        let mut half = [0u8; 48];
        for i in 0..48 {
            let hi = if i + 1 < 48 { pm1[i + 1] } else { 0 };
            half[i] = (pm1[i] >> 1) | (hi << 7);
        }
        let mut ph = half;
        for b in &mut ph {
            let (v, c) = b.overflowing_add(1);
            *b = v;
            if !c {
                break;
            }
        }
        let le_bytes = |v: FpBls381| {
            let mut b = [0u8; 48];
            v.write_le(&mut b);
            b
        };
        let lt_le = |a: &[u8; 48], b: &[u8; 48]| {
            for i in (0..48).rev() {
                if a[i] != b[i] {
                    return a[i] < b[i];
                }
            }
            false
        };
        let y_le = le_bytes(y);
        let t = if lt_le(&half, &y_le) { -y } else { y };
        let t_le = le_bytes(t);
        w[385] = x;
        w[386] = x * x;
        w[387] = y;
        w[388] = t;
        for k in 0..380 {
            w[389 + k] = if (t_le[k / 8] >> (k % 8)) & 1 == 1 { ONE } else { ZERO };
        }
        let put_lt = |w: &mut [FpBls381], base: usize, width: usize, v: &[u8; 48], c: &[u8; 48]| {
            let mut zv = [0u8; 48];
            let mut borrow = 1i32;
            for i in 0..48 {
                let d = c[i] as i32 - v[i] as i32 - borrow;
                borrow = i32::from(d < 0);
                zv[i] = d.rem_euclid(256) as u8;
            }
            for k in 0..width {
                w[base + k] = if (zv[k / 8] >> (k % 8)) & 1 == 1 { ONE } else { ZERO };
            }
            let nch = width.div_ceil(128);
            let mut cy = 0u32;
            for j in 0..nch - 1 {
                let mut carry = cy;
                for i in 16 * j..16 * (j + 1) {
                    carry = (v[i] as u32 + zv[i] as u32 + carry) >> 8;
                }
                cy = carry;
                w[base + width + j] = FpBls381::from_u64(cy as u64);
            }
        };
        // Low 381 bits of `enc` in little-endian for `ltX`:
        let mut x_raw = [0u8; 48];
        for (i, &b) in enc.iter().rev().enumerate() {
            x_raw[i] = b;
        }
        x_raw[47] &= 0x1f;
        put_lt(&mut w, 769, 381, &x_raw, &p);
        put_lt(&mut w, 1152, 380, &t_le, &ph);

        // Two 63-step ladders by `|x| = 0xd201_0000_0001_0000`.
        const X_ABS: u64 = 0xd201_0000_0001_0000;
        let three = FpBls381::from_u64(3);
        let mut pos = 1534usize;
        let (mut bx, mut by) = (x, y);
        for ladder in 0..2 {
            let (mut qx, mut qy) = (bx, by);
            for m in 0..63 {
                let l = three * (qx * qx) * <FpBls381 as PrimeField>::inverse(qy + qy);
                let xd = l * l - qx - qx;
                let yd = l * (qx - xd) - qy;
                w[pos] = l;
                w[pos + 1] = xd;
                w[pos + 2] = yd;
                pos += 3;
                if (X_ABS >> (62 - m)) & 1 == 1 {
                    let inv = <FpBls381 as PrimeField>::inverse(bx - xd);
                    let la = (by - yd) * inv;
                    let xa = la * la - xd - bx;
                    let ya = la * (xd - xa) - yd;
                    w[pos] = la;
                    w[pos + 1] = inv;
                    w[pos + 2] = xa;
                    w[pos + 3] = ya;
                    pos += 4;
                    (qx, qy) = (xa, ya);
                } else {
                    (qx, qy) = (xd, yd);
                }
            }
            if ladder == 0 {
                (bx, by) = (qx, qy);
            }
        }
        assert_eq!(pos, 1952);
        w
    }

    /// `BLS_KEY_QCIR` conforms to `Dsig.Bls12381.decodeG1` + `InG1`: refuses uncompressed flags,
    /// infinity encodings (`0xc000..00` and `0xc000..01`), flipped ZCash sign bit, non-canonical
    /// `x = p < 2^381` (where `(0, 2)` is on `E1` mod `p`!), off-curve points, and an on-curve
    /// `E1(Fp)` point outside the prime-order subgroup `G1` (`x = 4`, `y^2 = 68`).
    #[test]
    fn bls_key_circuit_refuses_noncanonical_infinity_off_curve_and_out_of_subgroup_g1() {
        use crate::qcir::{QCircuit, tests::failing_checks};

        let c = QCircuit::<FpBls381>::from_bytes(BLS_KEY_QCIR).unwrap();
        assert!(c.pub_bits_are_constrained_bool());
        let epoch1 = BlsEpoch::new::<FpBls381>(1, CircleP256Profile::Everyday80, crate::Destination::Offchain).unwrap();
        let mut rng = XofRng::from_seed([0xb4; 32]);

        let valid_slots = parse_witnesses(KEYS8_WIT, c.in_size).unwrap().remove(0);
        let mut valid_in = vec![ONE];
        valid_in.extend_from_slice(&valid_slots);
        assert!(failing_checks(&c, &valid_in).is_empty());

        let assert_refused = |input: &[FpBls381], label: &str, rng: &mut XofRng| {
            let fails = failing_checks(&c, input);
            assert!(!fails.is_empty(), "{label}: circuit checks unexpectedly vanished");
            assert!(
                matches!(epoch1.prove::<FpBls381>(&[input[1..].to_vec()], rng), Err(SidecarError::Witness(_))),
                "{label}: BlsEpoch::prove must refuse witness"
            );
            fails
        };

        // 1. Uncompressed flag (bit 383 clear -> slot 384 = 0).
        let mut uncomp = valid_in.clone();
        uncomp[384] = ZERO;
        assert_refused(&uncomp, "uncompressed G1 flag", &mut rng);

        // 2. Infinity flag set (`0xc000..00` and non-canonical `0xc000..01`).
        let mut inf_enc = [0u8; 48];
        inf_enc[0] = 0xc0;
        let inf_in = build_bls_key_input(&inf_enc, ZERO, FpBls381::from_u64(2));
        assert_refused(&inf_in, "canonical infinity G1 key", &mut rng);
        inf_enc[47] = 1;
        let noncanon_inf_in = build_bls_key_input(&inf_enc, ONE, FpBls381::from_u64(2));
        assert_refused(&noncanon_inf_in, "non-canonical infinity G1 key", &mut rng);

        // 3. Flipped ZCash sign bit (slot 382).
        let mut bad_sign = valid_in.clone();
        bad_sign[382] = ONE - bad_sign[382];
        assert_refused(&bad_sign, "flipped ZCash G1 sign bit", &mut rng);

        // 4. Non-canonical `x = p < 2^381`: `p ≡ 0 (mod p)` and `(0, 2)` is on `E1` (`2^2 = 0^3 + 4`),
        // so `pack` and `decodeRes` both hold and ONLY `ltX` (`x < p`) catches it!
        let mut p_le = [0u8; 48];
        (-ONE).write_le(&mut p_le);
        for b in &mut p_le {
            let (v, cy) = b.overflowing_add(1);
            *b = v;
            if !cy {
                break;
            }
        }
        let mut p_be_comp = [0u8; 48];
        for i in 0..48 {
            p_be_comp[47 - i] = p_le[i];
        }
        p_be_comp[0] |= 0x80; // compressed, infinity=0, sign=0 (`y = 2 <= (p-1)/2`)
        let x_eq_p_in = build_bls_key_input(&p_be_comp, ZERO, FpBls381::from_u64(2));
        assert_refused(&x_eq_p_in, "non-canonical x = p >= p", &mut rng);

        // 5. Off-curve point (`y` perturbed by +1).
        let mut off_curve = valid_in.clone();
        off_curve[387] += ONE;
        assert_refused(&off_curve, "off-curve G1 point", &mut rng);

        // 6. On-curve `E1(Fp)` point NOT in prime-order subgroup `G1`: `x = 4`, `y = sqrt(68)`
        // (`Dsig.Bls12381.Endo` `#guard`: `OnCurve b1 P && !EndoTest P && !InG1 P`).
        // Compute `y = 68^((p + 1) / 4) mod p`:
        let mut exp = p_le;
        for b in &mut exp {
            let (v, cy) = b.overflowing_add(1);
            *b = v;
            if !cy {
                break;
            }
        }
        let mut e_div4 = [0u8; 48];
        for i in 0..48 {
            let hi = if i + 1 < 48 { exp[i + 1] } else { 0 };
            e_div4[i] = (exp[i] >> 2) | (hi << 6);
        }
        let base68 = FpBls381::from_u64(68);
        let mut y4 = ONE;
        for &byte in e_div4.iter().rev() {
            for bit in (0..8).rev() {
                y4 = <FpBls381 as PrimeField>::square(y4);
                if (byte >> bit) & 1 == 1 {
                    y4 *= base68;
                }
            }
        }
        assert_eq!(y4 * y4, base68, "68 is a quadratic residue in Fp");
        let x4 = FpBls381::from_u64(4);
        // Determine canonical ZCash sign bit of `y4`:
        let mut pm1 = [0u8; 48];
        (-ONE).write_le(&mut pm1);
        let mut half = [0u8; 48];
        for i in 0..48 {
            let hi = if i + 1 < 48 { pm1[i + 1] } else { 0 };
            half[i] = (pm1[i] >> 1) | (hi << 7);
        }
        let mut y4_le = [0u8; 48];
        y4.write_le(&mut y4_le);
        let sign4 = (0..48).rev().find(|&i| half[i] != y4_le[i]).is_some_and(|i| half[i] < y4_le[i]);
        let mut enc4 = [0u8; 48];
        enc4[0] = 0x80 | if sign4 { 0x20 } else { 0 };
        enc4[47] = 4;
        let torsion_in = build_bls_key_input(&enc4, x4, y4);
        let torsion_fails = assert_refused(&torsion_in, "on-curve E1 point outside G1 subgroup (x = 4)", &mut rng);
        // Every boolean, flag, pack, range, curve-decode and 126-step ladder check passes;
        // ONLY the two GLV endomorphism checks (`endoRes`, prepended last by `Compile.addCheck`
        // into check indices `0` and `1` of layer 0) fail!
        assert_eq!(
            torsion_fails,
            vec![(0, 0), (0, 1)],
            "expected only endoRes to fail on E1 cofactor point, got {torsion_fails:?}"
        );
    }

    /// `BLS_CERT_QCIR` and `BLS_PAIRING_QCIR` specification conformance:
    /// 1. Empty signer set (`bits = [false; 8]`, identity accumulator `O`) is refused;
    /// 2. Cross-size `TableCommitment` (`epoch n = 5` vs `cert n = 6`, same `log_copies = 3`) is
    ///    refused by `BlsCertificate::verify`;
    /// 3. `decode_g2` refuses uncompressed, infinity (`0xc000..00`, `0xc000..01`), and `x >= p`;
    /// 4. An on-twist `E2(Fp2)` point outside the prime-order subgroup `G2` decodes as a witness
    ///    and the pairing circuit has a failing check on it (the circuit's `[r] S = O`,
    ///    `Sig.cancelRes`, is the clause the Lean statement rests on; this case does not separate it
    ///    from the residue checks, which fail on it too);
    /// 5. Corrupted residue witnesses (`c * c' != 1`, `c = 0`, perturbed `W`) are refused.
    #[test]
    fn bls_cert_and_pairing_refuse_empty_signers_mismatched_table_torsion_g2_and_bad_residue() {
        use crate::qcir::{QCircuit, tests::failing_checks};

        let cert_qcir = QCircuit::<FpBls381>::from_bytes(BLS_CERT_QCIR).unwrap();
        let pair_qcir = QCircuit::<FpBls381>::from_bytes(BLS_PAIRING_QCIR).unwrap();
        assert!(cert_qcir.pub_bits_are_constrained_bool());
        assert!(pair_qcir.pub_bits_are_constrained_bool());

        let profile = CircleP256Profile::Everyday80;
        let mut rng = XofRng::from_seed([0xb5; 32]);
        let key_copies8 = parse_witnesses(KEYS8_WIT, 1952).unwrap();

        // 1. Empty signer set (`bits = [false; 8]`): sum is `O` (`fOut = 1`), refused against `chain_end(&apk)`.
        let epoch8 = BlsEpoch::new::<FpBls381>(8, profile, crate::Destination::Offchain).unwrap();
        let cert8 = BlsCertificate::new::<FpBls381>(8, profile, crate::Destination::Offchain).unwrap();
        let (_, _, table8) = epoch8.prove::<FpBls381>(&key_copies8, &mut rng).unwrap();
        let (empty_copies, empty_end) = cert_copies(&key_copies8, &[false; 8]);
        assert_eq!(empty_end, [ONE, ZERO, ZERO]);
        let pair_valid = parse_witnesses(PAIRING_WIT, pair_qcir.in_size).unwrap().remove(0);
        assert!(matches!(
            cert8.prove::<FpBls381>(&table8, &empty_copies, &pair_valid, &mut rng),
            Err(SidecarError::Witness(_))
        ));

        // 2. Cross-size `TableCommitment` (`n_epoch = 5` vs `n_cert = 6`, both `log_copies = 3`).
        let epoch5 = BlsEpoch::new::<FpBls381>(5, profile, crate::Destination::Offchain).unwrap();
        let cert5 = BlsCertificate::new::<FpBls381>(5, profile, crate::Destination::Offchain).unwrap();
        let cert6 = BlsCertificate::new::<FpBls381>(6, profile, crate::Destination::Offchain).unwrap();
        let (keys5, eproof5, table5) = epoch5.prove::<FpBls381>(&key_copies8[..5], &mut rng).unwrap();
        let tc5 = epoch5.verify(&keys5, &eproof5).unwrap();
        let bits5 = vec![true, false, true, false, false];
        let (cc5, end5) = cert_copies(&key_copies8[..5], &bits5);
        let sig_sepolia: [u8; 96] = unhex(SEPOLIA_SIGNATURE).try_into().unwrap();
        let h_sepolia = blst_hash(&signing_root());
        let end5_fin = chain_end(&[end5[1], end5[2]]);
        let (pubs5, cproof5) = cert5.cert.prove_on_table::<FpBls381>(&cc5, &end5_fin, &table5, &mut rng).unwrap();
        cert5.cert.verify_on_table(&pubs5, &end5_fin, &tc5, &cproof5).unwrap();
        // The six-row receiver refuses the five-row table's commitment before it reads either
        // proof, so the certificate proof stands in for the pairing proof here.
        let dummy_pub6 = BlsCertificatePublic {
            bits: vec![true, false, true, false, false, true],
            sig: sig_sepolia,
            h: h_sepolia,
        };
        let dummy_pf = BlsCertificateProof { apk: [end5[1], end5[2]], cert: cproof5.clone(), pairing: cproof5 };
        assert!(matches!(
            cert6.verify(&tc5, &dummy_pub6, &dummy_pf),
            Err(SidecarError::PublicInput("table commitment"))
        ));

        // 3. `decode_g2` canonical compressed checks.
        let mut uncomp_g2 = sig_sepolia;
        uncomp_g2[0] &= 0x7f;
        assert!(witness::decode_g2(&uncomp_g2).is_none());
        let mut inf_g2 = [0u8; 96];
        inf_g2[0] = 0xc0;
        assert!(witness::decode_g2(&inf_g2).is_none());
        inf_g2[95] = 1;
        assert!(witness::decode_g2(&inf_g2).is_none());
        // `x.c1 = 0` and `x.c0 = 2^384 - 1`, which is not below `p`.
        let mut noncanon_x0 = [0u8; 96];
        noncanon_x0[0] = 0x80;
        noncanon_x0[48..].fill(0xff);
        assert!(witness::decode_g2(&noncanon_x0).is_none());

        // 4. On-twist `E2(Fp2)` point NOT in prime-order subgroup `G2`:
        // Take `x = (k, 1)` on `E2 : y^2 = x^3 + 4(1 + u)` for the smallest `k >= 1` whose RHS is a
        // square in `Fp2` (its cofactor component is non-trivial, so `[r] S != O`).
        let mut torsion_sig = None;
        for k in 1u64..64 {
            let mut cand = [0u8; 96];
            cand[0] = 0x80;
            cand[47] = 1; // x.c1 = 1
            cand[95] = k as u8; // x.c0 = k
            if witness::decode_g2(&cand).is_some() {
                // Verify via blst that `cand` is on `E2` (`deserialize` ok) and NOT in `G2` (`sig_validate` err)!
                if blst::min_pk::Signature::deserialize(&cand).is_ok()
                    && blst::min_pk::Signature::sig_validate(&cand, true).is_err()
                {
                    torsion_sig = Some(cand);
                    break;
                }
            }
        }
        let torsion_sig = torsion_sig.expect("found on-twist E2 point outside prime-order subgroup G2");
        let torsion_pair = witness::pairing_copy(&torsion_sig, &h_sepolia, &[end5[1], end5[2]])
            .expect("decode_g2 decodes affine E2 point so pairing_copy fills witness");
        let mut torsion_in = vec![ONE];
        torsion_in.extend_from_slice(&torsion_pair);
        let pair_sc = pairing::<FpBls381>(profile, crate::Destination::Offchain).unwrap();
        assert!(!failing_checks(&pair_qcir, &torsion_in).is_empty());
        assert!(matches!(pair_sc.prove::<FpBls381>(&[torsion_pair], &mut rng), Err(SidecarError::Witness(_))));

        // 5. Pairing residue witness constraints (`c * c' = 1` and `conj(F_63) * ι(W) = c^λ`).
        let mut valid_pair_in = vec![ONE];
        valid_pair_in.extend_from_slice(&pair_valid);
        assert!(failing_checks(&pair_qcir, &valid_pair_in).is_empty());
        // Perturb `c` (slot 7085), `c'` (slot 7097), and `W` (slot 7109), and zero `c = c' = 0`:
        for (slot, label) in [(7085usize, "residue c"), (7097, "residue c'"), (7109, "residue W")] {
            let mut bad = valid_pair_in.clone();
            bad[slot] += ONE;
            assert!(!failing_checks(&pair_qcir, &bad).is_empty(), "{label} perturbation must fail");
        }
        let mut zero_unit = valid_pair_in;
        for s in 7085..7115 {
            zero_unit[s] = ZERO;
        }
        assert!(!failing_checks(&pair_qcir, &zero_unit).is_empty(), "c = c' = W = 0 must fail c * c' = 1");
    }
}
