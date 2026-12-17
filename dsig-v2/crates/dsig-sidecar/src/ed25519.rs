//! Ed25519 verification proved over `GF(2^255 - 19)`: the circuit authored and proved in Lean
//! (`dsig-v2/lean/Dsig/Sidecar/Ed25519.lean`, emitted by `lake exe sidecar-emit` into
//! `circuits/ed25519.qcir`), `n` signatures per proof.
//!
//! What a proof establishes (`Dsig.Sidecar.Ed25519.ed25519Sidecar_batch_sound`): for every copy,
//! `Core aEnc rEnc k s` (`Dsig/Curves/Core.lean`) of the copy's committed bits: `A` and `R` decode
//! (RFC 8032 section 5.1.3), `s < L`, the ladder of `[s] B + [k] (-A)` ends at `R`, and neither
//! `A` nor `R` has small order. The same proposition the binary-field circuit concludes
//! (`core_of_circuit`). The 1024 bits `A_enc | R_enc | k | S` (input slots 1..1024, each a
//! 256-bit little-endian integer, least significant bit first) are the circuit's public bits in
//! standalone mode, so with `k = SHA-512(R || A || M) mod L` computed by the verifier a proof gives
//! `verify_strict` of each exact signature (`Dsig.Sidecar.Link.public_verifyStrict`); the first
//! 768 are the bits a MAC links to the binary side's hash circuit.
//!
//! Witnesses come from the Lean witness generator (`Dsig.Sidecar.Ed25519.Witness.witness`), as
//! `inSize` field elements of 32 little-endian bytes per signature (`circuits/*.wit`).

use crate::basefold::CircleP256Profile;
use crate::field::{PrimeField, Scalar};
use crate::fields::Fp25519;
use crate::sidecar::{Sidecar, SidecarError};

/// The circuit, `QCR1` bytes (FNV-1a-64 13516971560369059879, pinned by `#guard` in Lean).
pub const ED25519_QCIR: &[u8] = include_bytes!("../circuits/ed25519.qcir");

/// Input slots of one signature, the one included.
pub const IN_SIZE: usize = 3343;

/// Public bits per signature: `A_enc`, `R_enc`, `k`, `S`.
pub const PUBLIC_BITS: usize = 1024;

/// Split a witness file into per-signature slot vectors (slots `1 .. IN_SIZE`, the one dropped).
pub fn parse_witnesses(bytes: &[u8]) -> Result<Vec<Vec<Fp25519>>, SidecarError> {
    let per = IN_SIZE * 32;
    if bytes.is_empty() || bytes.len() % per != 0 {
        return Err(SidecarError::Witness("witness file length"));
    }
    bytes
        .chunks_exact(per)
        .map(|w| {
            let slots: Vec<Fp25519> = w
                .chunks_exact(32)
                .map(|c| Fp25519::read_le(c).ok_or(SidecarError::Witness("non-canonical element")))
                .collect::<Result<_, _>>()?;
            if slots[0] != <Fp25519 as PrimeField>::ONE {
                return Err(SidecarError::Witness("slot 0 is not the one"));
            }
            Ok(slots[1..].to_vec())
        })
        .collect()
}

/// The public bits of one signature from its 32-byte key, its 64-byte signature `R || S` and the
/// 32-byte little-endian challenge `k = SHA-512(R || A || M) mod L`.
pub fn public_bits(key: &[u8; 32], sig: &[u8; 64], k: &[u8; 32]) -> Vec<bool> {
    let r_enc: &[u8; 32] = sig[..32].try_into().unwrap();
    let s: &[u8; 32] = sig[32..].try_into().unwrap();
    let mut out = Vec::with_capacity(PUBLIC_BITS);
    for bytes in [key, r_enc, k, s] {
        for t in 0..256 {
            out.push((bytes[t / 8] >> (t % 8)) & 1 == 1);
        }
    }
    out
}

/// Verify a batch proof against the signatures: per signature the 32-byte key, the 64-byte
/// signature `R || S` and the 32-byte little-endian challenge `k = SHA-512(R || A || msg) mod L`,
/// which the verifier computes from the message (or reads from the binary-side hash circuit,
/// `Dsig.Curves.HashCircuit`). A proof that verifies gives `VerifyStrict msg key sig` of every
/// signature (`Dsig.Sidecar.Link.public_verifyStrict`).
pub fn verify_batch<S: Scalar<Base = Fp25519>>(
    sc: &Sidecar<Fp25519>,
    items: &[([u8; 32], [u8; 64], [u8; 32])],
    proof: &crate::sidecar::SidecarProof<S>,
) -> Result<(), SidecarError> {
    if items.len() != sc.n {
        return Err(SidecarError::PublicInput("signature count"));
    }
    let bits: Vec<bool> = items.iter().flat_map(|(key, sig, k)| public_bits(key, sig, k)).collect();
    sc.verify(&bits, proof)
}

/// A batch prover for `n` Ed25519 signatures at `profile`.
pub fn batch<S: Scalar<Base = Fp25519>>(n: usize, profile: CircleP256Profile) -> Result<Sidecar<Fp25519>, SidecarError> {
    Sidecar::new::<S>(ED25519_QCIR, n, profile)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fields::Fp25519Ext2;
    use dsig_field::rng::XofRng;

    const VECTORS_WIT: &[u8] = include_bytes!("../circuits/ed25519_vectors.wit");

    fn hex32(h: &str) -> [u8; 32] {
        core::array::from_fn(|i| u8::from_str_radix(&h[2 * i..2 * i + 2], 16).unwrap())
    }

    fn prove_three<S: Scalar<Base = Fp25519>>(profile: CircleP256Profile) {
        let copies = parse_witnesses(VECTORS_WIT).unwrap();
        assert_eq!(copies.len(), 3);
        let sc = batch::<S>(3, profile).unwrap();
        assert_eq!(sc.circuit.in_size, IN_SIZE);
        let mut rng = XofRng::from_seed([0x25; 32]);
        let (pubs, proof) = sc.prove::<S>(&copies, &mut rng).unwrap();
        // The mainnet signature (copy 1): its key and R are the committed public bits.
        let key = hex32("aef8393c06d3b045a9071f237def201a60572a2bd620057ec5fad7aff9388d4a");
        let r = hex32("edf6eb48764f28246db961a22584d7519185c890f78964fb47df97c42980c1bb");
        let mut sig = [0u8; 64];
        sig[..32].copy_from_slice(&r);
        assert_eq!(pubs[PUBLIC_BITS..PUBLIC_BITS + 256], public_bits(&key, &sig, &[0; 32])[..256]);
        assert_eq!(pubs[PUBLIC_BITS + 256..PUBLIC_BITS + 512], public_bits(&key, &sig, &[0; 32])[256..512]);
        sc.verify(&pubs, &proof).unwrap();
        // The same check from bytes: key, signature and k read back from the committed public bits.
        let bytes_of = |bits: &[bool]| -> [u8; 32] {
            core::array::from_fn(|i| (0..8).fold(0u8, |acc, j| acc | ((bits[8 * i + j] as u8) << j)))
        };
        let items: Vec<([u8; 32], [u8; 64], [u8; 32])> = pubs
            .chunks_exact(PUBLIC_BITS)
            .map(|c| {
                let mut sig = [0u8; 64];
                sig[..32].copy_from_slice(&bytes_of(&c[256..512]));
                sig[32..].copy_from_slice(&bytes_of(&c[768..1024]));
                (bytes_of(&c[..256]), sig, bytes_of(&c[512..768]))
            })
            .collect();
        assert_eq!((items[1].0, items[1].1[..32].to_vec()), (key, r.to_vec()));
        verify_batch(&sc, &items, &proof).unwrap();
        // Another S: the proof does not verify.
        let mut other_s = items.clone();
        other_s[2].1[40] ^= 1;
        assert!(verify_batch(&sc, &other_s, &proof).is_err());
        // Another key: the proof does not verify.
        let mut other = pubs.clone();
        other[PUBLIC_BITS + 3] ^= true;
        assert!(sc.verify(&other, &proof).is_err());
        // A changed committed slot: the circuit no longer holds.
        let mut bad = copies;
        bad[2][900] += <Fp25519 as PrimeField>::ONE;
        assert!(matches!(sc.prove::<S>(&bad, &mut rng), Err(SidecarError::Witness(_))));
    }

    #[test]
    fn ed25519_sidecar_proves_a_mainnet_signature_and_two_rfc8032_vectors() {
        prove_three::<Fp25519>(CircleP256Profile::Everyday80);
        prove_three::<Fp25519Ext2>(CircleP256Profile::Standard128);
    }
}
