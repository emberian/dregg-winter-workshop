//! BLS12-381 aggregate verification (Ethereum's `FastAggregateVerify` over a sync committee)
//! proved over BLS12-381's base field `p` with two circuits authored and proved in Lean, emitted by
//! `lake exe sidecar-emit` into `circuits/`:
//!
//! * **the key batch** (`Dsig.Sidecar.Bls.Key`, `circuits/bls_key.qcir`): one copy per committee
//!   key, `n` copies in one proof, chained by the sidecar's chain pin ([`ChainPin`],
//!   `Dsig.Sidecar.Succinct.chain_claim`). Copy `c` reads a 48-byte ZCash-compressed key and its
//!   inclusion bit, decodes the key to a point `P` of `G1` (flags, `x < p`, `y² = x³ + 4`, the sign
//!   bit, and the `G1` test `[|z|] ([|z|] P) = -endo P` by two 64-bit ladders: `Key.endo_test`,
//!   which gives `[r] P = O` by `DsigReal.Bls12381Group.endoG1`), and carries the running sum
//!   `(f, X, Y)` (`O` when `f = 1`) from copy `c - 1`, adding `P` when the inclusion bit is one
//!   (`Key.sum_step`). The chain starts at `O` (`init = (1, 0, 0)`) and ends at
//!   `fin = (0, apk.x, apk.y)`: the last copy's sum out is the aggregate key `apk` of the included
//!   keys.
//! * **the pairing** (`Dsig.Sidecar.Bls.PairingCircuit`, `circuits/bls_pairing.qcir`): one copy
//!   per aggregate. Its committed `H`, `apk` are its public bits packed (`packs_sound`), and the
//!   Miller-loop product `e(apk, H) · e(-g1, S)` has a residue witness, so its final exponentiation
//!   is `1` (`core_sound`). Today `S` is committed beside the signature's bits; the signature's
//!   decoding and `G2` subgroup check (`Dsig.Sidecar.Bls.Sig`) are being appended to this circuit,
//!   which changes `inSize` and the slots after the public ones, so sizes are read from the
//!   circuit, and only the public layout is a constant here.
//!
//! **What the verifier computes itself**: `H = hash_to_curve(msg, DST_POP)` natively from the
//! message (RFC 9380). It reads as public input the committee keys and inclusion bits (the key
//! batch's public bits), the 96-byte signature, `H`, and `apk`; the same `apk` field values are the
//! key proof's chain end `fin` and the pairing proof's `apk` bits ([`BlsAggregate::verify`]), so
//! the two proofs meet at one point without the verifier adding any key.
//!
//! Public layouts (each integer least significant bit first):
//! * key copy, slots `1 .. 385`: bit `t` of the key's 384-bit big-endian integer at `1 + t`, then
//!   the inclusion bit at 385; chain slots `(f, X, Y)` in at `386 .. 388`, out at `389 .. 391`;
//! * pairing, slots `1 .. 3054`: bit `t` of the signature's 768-bit big-endian integer at `1 + t`;
//!   `H` as `x.c0, x.c1, y.c0, y.c1`, 381 bits each, from 769; `apk` as `x, y` from 2293.
//!
//! Witnesses come from the Lean witness generators (`Dsig.Sidecar.Bls.Key.Witness`,
//! `Dsig.Sidecar.Bls.PairingWitness`), `inSize` field elements of 48 little-endian bytes per copy.

use dsig_field::rng::XofRng;

use crate::basefold::CircleP256Profile;
use crate::field::{PrimeField, Scalar};
use crate::fields::FpBls381;
use crate::sidecar::{ChainPin, Sidecar, SidecarError, SidecarProof};

/// The pairing circuit, `QCR1` bytes.
pub const BLS_PAIRING_QCIR: &[u8] = include_bytes!("../circuits/bls_pairing.qcir");

/// The key copy circuit, `QCR1` bytes.
pub const BLS_KEY_QCIR: &[u8] = include_bytes!("../circuits/bls_key.qcir");

/// Bits of a coordinate in `F_p`.
pub const COORD_BITS: usize = 381;

/// Bytes of a field element in a witness file and of a big-endian coordinate.
const FE_BYTES: usize = 48;

const ZERO: FpBls381 = <FpBls381 as PrimeField>::ZERO;
const ONE: FpBls381 = <FpBls381 as PrimeField>::ONE;

/// Public bits per key copy: the key's 384 bits and the inclusion bit.
pub const KEY_PUBLIC_BITS: usize = 385;

/// The running sum `(f, X, Y)` into a key copy and out of it.
pub const CHAIN_INS: [usize; 3] = [386, 387, 388];
pub const CHAIN_OUTS: [usize; 3] = [389, 390, 391];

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

/// The public bits of one key copy: the 48-byte compressed key and its inclusion bit.
pub fn key_public_bits(key: &[u8; 48], included: bool) -> Vec<bool> {
    let mut out = Vec::with_capacity(KEY_PUBLIC_BITS);
    be_bits(&mut out, key);
    out.push(included);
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

/// The key chain's end for an affine `apk`: `(f, X, Y) = (0, apk.x, apk.y)`.
pub fn chain_end(apk: &G1Coords) -> [FpBls381; 3] {
    [ZERO, apk[0], apk[1]]
}

/// A batch prover for `n` committee keys at `profile`, chained from `O`.
pub fn key_batch<S: Scalar<Base = FpBls381>>(n: usize, profile: CircleP256Profile) -> Result<Sidecar<FpBls381>, SidecarError> {
    Sidecar::new::<S>(BLS_KEY_QCIR, n, profile)?.with_chain(ChainPin {
        ins: CHAIN_INS.to_vec(),
        outs: CHAIN_OUTS.to_vec(),
        init: vec![ONE, ZERO, ZERO],
    })
}

/// The prover of one pairing check at `profile`.
pub fn pairing<S: Scalar<Base = FpBls381>>(profile: CircleP256Profile) -> Result<Sidecar<FpBls381>, SidecarError> {
    let sc = Sidecar::new::<S>(BLS_PAIRING_QCIR, 1, profile)?;
    if sc.circuit.pub_bits.len() != PAIRING_PUBLIC_BITS {
        return Err(SidecarError::Layout);
    }
    Ok(sc)
}

/// What the verifier of an aggregate reads: the key batch's public bits (`n` times
/// [`KEY_PUBLIC_BITS`]), the signature, `H` (computed by the verifier from the message) and `apk`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlsAggregatePublic {
    pub key_bits: Vec<bool>,
    pub sig: [u8; 96],
    pub h: G2Coords,
    pub apk: G1Coords,
}

/// The key batch's proof and the pairing's.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlsAggregateProof<S: Scalar> {
    pub keys: SidecarProof<S>,
    pub pairing: SidecarProof<S>,
}

/// The two provers of one aggregate over `n` keys.
pub struct BlsAggregate {
    pub keys: Sidecar<FpBls381>,
    pub pairing: Sidecar<FpBls381>,
}

impl BlsAggregate {
    pub fn new<S: Scalar<Base = FpBls381>>(n: usize, profile: CircleP256Profile) -> Result<Self, SidecarError> {
        let keys = key_batch::<S>(n, profile)?;
        if keys.circuit.pub_bits.len() != KEY_PUBLIC_BITS {
            return Err(SidecarError::Layout);
        }
        Ok(Self { keys, pairing: pairing::<S>(profile)? })
    }

    /// Prove the key copies and the pairing copy. `apk` is read off the pairing copy's public
    /// bits and is the key chain's end, so the key copies must sum to it (`Witness` otherwise).
    pub fn prove<S: Scalar<Base = FpBls381>>(
        &self,
        key_copies: &[Vec<FpBls381>],
        pairing_copy: &[FpBls381],
        rng: &mut XofRng,
    ) -> Result<(BlsAggregatePublic, BlsAggregateProof<S>), SidecarError> {
        if pairing_copy.len() + 1 != self.pairing.circuit.in_size {
            return Err(SidecarError::Witness("copy count or slot count"));
        }
        let pairing_copies = [pairing_copy.to_vec()];
        let pbits = self.pairing.public_bits(&pairing_copies);
        let (sig, h, apk) = pairing_public_of_bits(&pbits).ok_or(SidecarError::Witness("pairing public bits"))?;
        let (key_bits, keys) = self.keys.prove_chained::<S>(key_copies, &chain_end(&apk), rng)?;
        let (_, pairing) = self.pairing.prove::<S>(&pairing_copies, rng)?;
        Ok((BlsAggregatePublic { key_bits, sig, h, apk }, BlsAggregateProof { keys, pairing }))
    }

    /// Verify both proofs against one `apk`: the key chain's end and the pairing's `apk` bits.
    pub fn verify<S: Scalar<Base = FpBls381>>(
        &self,
        public: &BlsAggregatePublic,
        proof: &BlsAggregateProof<S>,
    ) -> Result<(), SidecarError> {
        self.keys.verify_chained(&public.key_bits, &chain_end(&public.apk), &proof.keys)?;
        self.pairing.verify(&pairing_public_bits(&public.sig, &public.h, &public.apk), &proof.pairing)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const PAIRING_WIT: &[u8] = include_bytes!("../circuits/bls_pairing_sepolia.wit");
    const KEYS8_WIT: &[u8] = include_bytes!("../circuits/bls_keys_sepolia8.wit");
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
        let at = SEPOLIA_JSON.find(key).unwrap() + key.len();
        let body = &SEPOLIA_JSON[at..];
        let body = &body[body.find('[').unwrap() + 1..body.find(']').unwrap()];
        body.split(',').map(|s| unhex(s.trim().trim_matches('"'))).collect()
    }

    fn json_hex(key: &str) -> Vec<u8> {
        let at = SEPOLIA_JSON.find(key).unwrap() + key.len();
        let body = &SEPOLIA_JSON[at..];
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

    /// Every zero check of both loaded circuits (one layer, every check over the input) vanishes
    /// on the Lean-emitted witnesses, and the compiled one-copy template's output layer (its two
    /// accumulators) is zero on them.
    #[test]
    fn bls_loaded_checks_vanish_and_the_compiled_template_agrees() {
        use crate::qcir::{QCircuit, tests::failing_checks};
        use crate::template::{build_z_powers, eval_all, make_layer_views};
        for (name, qcir, wit) in [("key", BLS_KEY_QCIR, KEYS8_WIT), ("pairing", BLS_PAIRING_QCIR, PAIRING_WIT)] {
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

    /// The key batch over the first eight committee keys, chained from `O`: its public bits are
    /// the keys and inclusion bits, its end is blst's aggregate of the included ones, and another
    /// end does not verify. With the full aggregate's pairing copy, the chain end differs from the
    /// pairing's `apk` and the aggregate prover stops.
    #[test]
    fn bls_key_batch_chains_eight_sepolia_keys_to_their_aggregate() {
        let n = 8;
        let sc = key_batch::<FpBls381>(n, CircleP256Profile::Everyday80).unwrap();
        assert_eq!(sc.circuit.pub_bits, (1..=KEY_PUBLIC_BITS).collect::<Vec<_>>());
        let copies = parse_witnesses(KEYS8_WIT, sc.circuit.in_size).unwrap();
        assert_eq!(copies.len(), n);
        let first: Vec<([u8; 48], bool)> = committee().into_iter().take(n).collect();
        let expect: Vec<bool> = first.iter().flat_map(|(k, b)| key_public_bits(k, *b)).collect();
        let included: Vec<[u8; 48]> = first.iter().filter(|&&(_, b)| b).map(|&(k, _)| k).collect();
        let fin: Vec<FpBls381> = CHAIN_OUTS.iter().map(|&s| copies[n - 1][s - 1]).collect();
        assert_eq!(fin, chain_end(&blst_aggregate(&included)));
        let mut rng = XofRng::from_seed([0xb2; 32]);
        let (pubs, proof) = sc.prove_chained::<FpBls381>(&copies, &fin, &mut rng).unwrap();
        assert_eq!(pubs, expect);
        sc.verify_chained(&pubs, &fin, &proof).unwrap();
        let mut other = fin.clone();
        other[1] += ONE;
        assert!(sc.verify_chained(&pubs, &other, &proof).is_err());

        let agg = BlsAggregate::new::<FpBls381>(n, CircleP256Profile::Everyday80).unwrap();
        let pairing_copy = parse_witnesses(PAIRING_WIT, agg.pairing.circuit.in_size).unwrap().remove(0);
        assert!(matches!(agg.prove::<FpBls381>(&copies, &pairing_copy, &mut rng), Err(SidecarError::Witness(_))));
    }
}
