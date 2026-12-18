//! secp256k1 ECDSA and Ethereum key recovery proved over secp256k1's base field
//! `2^256 - 2^32 - 977`: the circuit authored and proved in Lean
//! (`dsig-v2/lean/Dsig/Sidecar/Secp256k1.lean`, emitted by `lake exe sidecar-emit` into
//! `circuits/secp256k1_ecdsa.qcir`), `n` signatures per proof.
//!
//! What a proof establishes (`Dsig.Sidecar.Secp256k1.secp256k1Sidecar_batch_sound`): for every
//! copy, `Rel Q e r s v` (`Dsig/Curves/Secp256k1.lean`) of the copy's committed integers: `Q` and
//! `R = (r, y_R)` on the curve with canonical coordinates, `y_R` of parity `v`, `r, s ∈ [1, n)`,
//! and `e G + r Q - s R = O` by the Renes–Costello–Batina complete formulas. Under the group-law
//! step (`Secp256k1.GroupLaw`) that is `ecrecover e r s v = some Q` and FIPS 186-5 verification
//! (`secp256k1Sidecar_ecrecover`).
//!
//! Public bits per signature (input slots `1 .. 1281`, each integer least significant bit first):
//! `Q_x | Q_y | e | r | s` (256 each), then the parity `v`. Stand-alone the verifier pins them; in
//! linked mode ([`linked`]) the parity link ([`crate::parity_link`]) ties all of them to the
//! binary prover: copy `c`'s bit `t` of [`public_bits`] is position `2^11 c + 1 + t` of the MAC's
//! string (`Dsig.Sidecar.Secp256k1.linkBit`), and `Dsig.Sidecar.Secp256k1.linked_ecrecover`
//! gives `ecrecover` of the binary side's integers. Witnesses come from the Lean witness generator (`Dsig.Sidecar.Secp256k1.Witness.witness`),
//! `IN_SIZE` field elements of 32 little-endian bytes per signature (`circuits/*.wit`).

use crate::basefold::{BatchRate, CircleP256Profile};
use crate::field::{PrimeField, Scalar};
use crate::fields::FpSecp256k1;
use crate::sidecar::{Opening, Sidecar, SidecarError};

/// The circuit, `QCR1` bytes (FNV-1a-64 13756847649785477454, pinned by `#guard` in Lean).
pub const SECP256K1_QCIR: &[u8] = include_bytes!("../circuits/secp256k1_ecdsa.qcir");

/// Input slots of one signature, the one included.
pub const IN_SIZE: usize = 1943;

/// Public bits per signature: `Q_x`, `Q_y`, `e`, `r`, `s`, `v`.
pub const PUBLIC_BITS: usize = 1281;

/// Bits per copy tied to the binary prover by the MAC link: every public bit.
pub const LINKED_BITS: usize = PUBLIC_BITS;

/// Split a witness file into per-signature slot vectors (slots `1 .. IN_SIZE`, the one dropped).
pub fn parse_witnesses(bytes: &[u8]) -> Result<Vec<Vec<FpSecp256k1>>, SidecarError> {
    let per = IN_SIZE * 32;
    if bytes.is_empty() || bytes.len() % per != 0 {
        return Err(SidecarError::Witness("witness file length"));
    }
    bytes
        .chunks_exact(per)
        .map(|w| {
            let slots: Vec<FpSecp256k1> = w
                .chunks_exact(32)
                .map(|c| FpSecp256k1::read_le(c).ok_or(SidecarError::Witness("non-canonical element")))
                .collect::<Result<_, _>>()?;
            if slots[0] != <FpSecp256k1 as PrimeField>::ONE {
                return Err(SidecarError::Witness("slot 0 is not the one"));
            }
            Ok(slots[1..].to_vec())
        })
        .collect()
}

/// The 256 bits of a 32-byte big-endian integer, least significant first.
fn be_bits(out: &mut Vec<bool>, bytes: &[u8; 32]) {
    for t in 0..256 {
        out.push((bytes[31 - t / 8] >> (t % 8)) & 1 == 1);
    }
}

/// The public bits of one signature from the key `(Q_x, Q_y)`, the digest `e`, `(r, s)`, all
/// 32-byte big-endian integers as Ethereum writes them, and the parity `v` (`0` or `1`: an
/// Ethereum `v` less 27, or less `35 + 2 chain_id`).
pub fn public_bits(qx: &[u8; 32], qy: &[u8; 32], e: &[u8; 32], r: &[u8; 32], s: &[u8; 32], v: bool) -> Vec<bool> {
    let mut out = Vec::with_capacity(PUBLIC_BITS);
    be_bits(&mut out, qx);
    be_bits(&mut out, qy);
    be_bits(&mut out, e);
    be_bits(&mut out, r);
    be_bits(&mut out, s);
    out.push(v);
    out
}

/// A batch prover for `n` secp256k1 signatures at `profile`, its opening at `rate`: the proof's
/// [`crate::Destination`] or, to measure, a [`BatchRate`].
pub fn batch<S: Scalar<Base = FpSecp256k1>>(
    n: usize,
    profile: CircleP256Profile,
    rate: impl Into<BatchRate>,
) -> Result<Sidecar<FpSecp256k1>, SidecarError> {
    Sidecar::new::<S>(SECP256K1_QCIR, n, profile, rate)
}

/// A prover for `n` signatures in linked mode ([`crate::linked`]): every copy's public bits (the
/// circuit's `linkRange`) tied to the binary prover by the parity link, nothing pinned. Its batch
/// opening is at `rate`, as [`batch`]'s.
pub fn linked<S: Scalar<Base = FpSecp256k1>>(
    n: usize,
    profile: CircleP256Profile,
    rate: impl Into<BatchRate>,
) -> Result<Sidecar<FpSecp256k1>, SidecarError> {
    Sidecar::new_linked::<S>(SECP256K1_QCIR, n, profile, Opening::Batch(rate.into()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fields::FpSecp256k1Ext2;
    use dsig_field::rng::XofRng;

    const EIP155_WIT: &[u8] = include_bytes!("../circuits/secp256k1_eip155.wit");

    fn hex32(h: &str) -> [u8; 32] {
        core::array::from_fn(|i| u8::from_str_radix(&h[2 * i..2 * i + 2], 16).unwrap())
    }

    /// EIP-155's example transaction: the sender key (address `0x9d8a62f6…4855a4f`), the signing
    /// hash, `v = 37` (parity 0) and `(r, s)`.
    const QX: &str = "4bc2a31265153f07e70e0bab08724e6b85e217f8cd628ceb62974247bb493382";
    const QY: &str = "ce28cab79ad7119ee1ad3ebcdb98a16805211530ecc6cfefa1b88e6dff99232a";
    const E: &str = "daf5a779ae972f972197303d7b574746c7ef83eadac0f2791ad23db92e4c8e53";

    fn eip155_public() -> Vec<bool> {
        public_bits(
            &hex32(QX),
            &hex32(QY),
            &hex32(E),
            &hex32("28ef61340bd939bc2195fe537567866003e1a15d3c71ff63e1590620aa636276"),
            &hex32("67cbe9d8997f761aecb703304b3800ccf555c9f3dc64214b297fb1966a3b6d83"),
            false,
        )
    }

    fn prove_eip155<S: Scalar<Base = FpSecp256k1>>(profile: CircleP256Profile) {
        let copies = parse_witnesses(EIP155_WIT).unwrap();
        assert_eq!(copies.len(), 1);
        let copies = vec![copies[0].clone(), copies[0].clone()];
        let sc = batch::<S>(2, profile, crate::Destination::Offchain).unwrap();
        assert_eq!(sc.circuit.in_size, IN_SIZE);
        assert_eq!(sc.circuit.pub_bits.len(), PUBLIC_BITS);
        let mut rng = XofRng::from_seed([0x1c; 32]);
        let (pubs, proof) = sc.prove::<S>(&copies, &mut rng).unwrap();
        let expect = eip155_public();
        assert_eq!(pubs[..PUBLIC_BITS], expect[..]);
        assert_eq!(pubs[PUBLIC_BITS..], expect[..]);
        sc.verify(&pubs, &proof).unwrap();
        // Another digest: the proof does not verify.
        let mut other = pubs.clone();
        other[512] ^= true;
        assert!(sc.verify(&other, &proof).is_err());
        // The other parity: the proof does not verify.
        let mut other = pubs.clone();
        other[PUBLIC_BITS + 1280] ^= true;
        assert!(sc.verify(&other, &proof).is_err());
        // A changed committed slot: the circuit no longer holds.
        let mut bad = copies;
        bad[1][1600] += <FpSecp256k1 as PrimeField>::ONE;
        assert!(matches!(sc.prove::<S>(&bad, &mut rng), Err(SidecarError::Witness(_))));
    }

    #[test]
    fn secp256k1_sidecar_proves_the_eip155_example_transaction() {
        prove_eip155::<FpSecp256k1>(CircleP256Profile::Everyday80);
        prove_eip155::<FpSecp256k1Ext2>(CircleP256Profile::Standard128);
    }

    /// Linked mode on two copies of EIP-155's example (the parity link): the MACs are those of
    /// the binary side's string, each copy's public bits at `c · 2^11 + 1 + t`, under the link
    /// challenge; the proof verifies against the same root and MACs and returns that challenge,
    /// and does not verify against another root, another MAC, the MACs of a string with the
    /// second copy's parity changed, or a revealed sum moved by 2.
    fn linked_eip155<S: Scalar<Base = FpSecp256k1>>(profile: CircleP256Profile) {
        use crate::linked::{LinkProof, LinkedSlots};
        use crate::parity_link::{challenges, macs, receiver_macs};
        let copy = parse_witnesses(EIP155_WIT).unwrap().remove(0);
        let copies = vec![copy.clone(), copy];
        let sc = linked::<S>(2, profile, crate::Destination::Offchain).unwrap();
        assert!(sc.pins.is_empty());
        let Some(LinkedSlots::Parity { shape, .. }) = sc.link() else { panic!("a batch links by parity") };
        let mut rng = XofRng::from_seed([0x1d; 32]);
        let p2 = sc.commit_linked::<S>(&copies, &[], &mut rng).unwrap().draw_phase2(b"binary root").unwrap();
        let (got, ch, pubs) = (p2.macs().to_vec(), p2.link_challenge(), p2.public_bits().to_vec());
        assert!(pubs.is_empty());
        let public = eip155_public();
        assert_eq!(public.len(), LINKED_BITS);
        assert_eq!(receiver_macs(shape, &ch, &[public.clone(), public.clone()]).unwrap(), got);
        let betas = challenges(&ch, shape.reps, shape.k);
        let proof = p2.finish().unwrap();
        let back = sc.linked_proof_from_bytes::<S>(&sc.linked_proof_bytes(&proof)).unwrap();
        assert_eq!(back, proof);
        assert_eq!(sc.verify_linked(&pubs, b"binary root", &got, &proof).unwrap(), ch);
        assert!(sc.verify_linked(&pubs, b"other root", &got, &proof).is_err());
        let mut other = got.clone();
        other[0] ^= 1 << 77;
        assert!(sc.verify_linked(&pubs, b"binary root", &other, &proof).is_err());
        let flipped = macs(&betas, &shape.blocks(|c, s| public[s - 1] ^ (c == 1 && s == LINKED_BITS)));
        assert_ne!(flipped, got);
        assert!(sc.verify_linked(&pubs, b"binary root", &flipped, &proof).is_err());
        // A sum with the same parity but another value: the MACs agree, the linear claim on the
        // committed bits does not.
        let mut shifted = proof.clone();
        let LinkProof::Parity(p) = &mut shifted.link else { panic!("a batch links by parity") };
        p.sums[5] += 2;
        assert!(sc.verify_linked(&pubs, b"binary root", &got, &shifted).is_err());
    }

    #[test]
    fn secp256k1_sidecar_linked_roundtrip_on_the_eip155_example() {
        linked_eip155::<FpSecp256k1>(CircleP256Profile::Everyday80);
        linked_eip155::<FpSecp256k1Ext2>(CircleP256Profile::Standard128);
    }
}
