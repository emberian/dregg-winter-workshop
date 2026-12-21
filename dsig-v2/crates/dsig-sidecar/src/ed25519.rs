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
//! A signature's input vector is computed here from its key, signature and message ([`witness`]):
//! the public bits, then the circuit's run order (`circuits/ed25519.qrun`, Lean
//! `Dsig.Sidecar.Ed25519Run.order`, run by [`crate::run`]), which reproduces every input the circuit
//! holds on (`Ed25519Run.run_eq`). A block's signatures are read from its `SVMWIRE1` capture by
//! [`wire_signatures`]. `circuits/ed25519_tv1.wit` and `ed25519_vectors.wit` hold the Lean witness
//! generator's vectors (`Dsig.Sidecar.Ed25519.Witness.witness`), `inSize` field elements of 32
//! little-endian bytes per signature, against which the tests check it.

use crate::basefold::{BatchRate, CircleP256Profile};
use crate::field::{PrimeField, Scalar};
use crate::fields::Fp25519;
use crate::run::RunOrder;
use crate::sidecar::{Sidecar, SidecarError};
use std::sync::OnceLock;

/// The circuit, `QCR1` bytes (FNV-1a-64 7442926522887037539, pinned by `#guard` in Lean).
pub const ED25519_QCIR: &[u8] = include_bytes!("../circuits/ed25519.qcir");

/// The run order of one signature's input vector (`QRN1`, `Dsig.Sidecar.Ed25519Run.artifact`).
pub const ED25519_QRUN: &[u8] = include_bytes!("../circuits/ed25519.qrun");

/// The loaded run order.
pub fn run_order() -> &'static RunOrder<Fp25519> {
    static ORDER: OnceLock<RunOrder<Fp25519>> = OnceLock::new();
    ORDER.get_or_init(|| RunOrder::from_bytes(ED25519_QRUN).expect("circuits/ed25519.qrun"))
}

/// One signature's input vector without the one (slots `1 .. IN_SIZE`, as [`parse_witnesses`]
/// gives): `k = SHA-512(R || A || msg) mod L`, the 1,024 public bits, then the run order. If the
/// signature does not verify, the vector is one the circuit does not hold on, and proving fails.
pub fn witness(key: &[u8; 32], sig: &[u8; 64], msg: &[u8]) -> Vec<Fp25519> {
    let k = challenge(key, sig, msg);
    let one = <Fp25519 as PrimeField>::ONE;
    let start: Vec<Fp25519> = core::iter::once(one)
        .chain(public_bits(key, sig, &k).into_iter().map(|b| if b { one } else { <Fp25519 as PrimeField>::ZERO }))
        .collect();
    let mut v = run_order().run(&start).expect("the run order's start is slot 0 and the public bits");
    v.remove(0);
    v
}

/// Input slots of one signature, the one included.
pub const IN_SIZE: usize = 1936;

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

/// Every signature of a block in `SVMWIRE1` form (`consensus/solcap/src/blockctx.rs` `wire`: the
/// magic, then per transaction a `LE16` length and its wire bytes), in block order, as
/// `(key, signature, signed message)`. Legacy and v0 transactions put a short-vec of signatures
/// before the message (v0 behind a `0x80` prefix), whose header's first byte counts them and whose
/// first keys sign; v1 (prefix `0x81`, SIMD-0385) is the message first, then its `header[0]`
/// signatures, with the keys at byte 42. `None` if the file or a transaction is not framed so.
pub fn wire_signatures(b: &[u8]) -> Option<Vec<([u8; 32], [u8; 64], Vec<u8>)>> {
    fn short_vec(t: &[u8], i: usize) -> Option<(usize, usize)> {
        let (mut v, mut j) = (0usize, i);
        for shift in [0, 7, 14] {
            let b = *t.get(j)? as usize;
            j += 1;
            v |= (b & 0x7f) << shift;
            if b < 0x80 {
                break;
            }
        }
        Some((v, j))
    }
    if b.get(..8)? != b"SVMWIRE1" {
        return None;
    }
    let (mut o, mut out) = (8, Vec::new());
    while o < b.len() {
        let n = u16::from_le_bytes([*b.get(o)?, *b.get(o + 1)?]) as usize;
        let t = b.get(o + 2..o + 2 + n)?;
        o += 2 + n;
        let key = |at: usize| -> [u8; 32] { t[at..at + 32].try_into().unwrap() };
        let sig = |at: usize| -> [u8; 64] { t[at..at + 64].try_into().unwrap() };
        if *t.first()? == 0x81 {
            let (nsig, nkeys) = (*t.get(1)? as usize, *t.get(41)? as usize);
            if nsig > nkeys || t.len() < 42 + 32 * nkeys + 64 * nsig {
                return None;
            }
            let m = t.len() - 64 * nsig;
            out.extend((0..nsig).map(|j| (key(42 + 32 * j), sig(m + 64 * j), t[..m].to_vec())));
        } else {
            let (nsig, p) = short_vec(t, 0)?;
            let m = p + 64 * nsig;
            let h = if *t.get(m)? == 0x80 { m + 1 } else { m };
            if *t.get(h)? as usize != nsig {
                return None;
            }
            let (nkeys, q) = short_vec(t, h + 3)?;
            if nsig > nkeys || q + 32 * nkeys > t.len() {
                return None;
            }
            out.extend((0..nsig).map(|j| (key(q + 32 * j), sig(p + 64 * j), t[m..].to_vec())));
        }
    }
    Some(out)
}

/// `L = 2^252 + 27742317777372353535851937790883648493`, little-endian 64-bit limbs.
const ELL: [u64; 5] = [0x5812_631a_5cf5_d3ed, 0x14de_f9de_a2f7_9cd6, 0, 0x1000_0000_0000_0000, 0];

/// The challenge `k = SHA-512(R || A || msg) mod L` (RFC 8032 section 5.1.7), 32 little-endian
/// bytes: what the receiver of a standalone batch computes from each message.
pub fn challenge(key: &[u8; 32], sig: &[u8; 64], msg: &[u8]) -> [u8; 32] {
    use sha2::{Digest, Sha512};
    let h = Sha512::new().chain_update(&sig[..32]).chain_update(key).chain_update(msg).finalize();
    // Bit by bit from the most significant (the digest is a little-endian integer): r = 2 r + bit,
    // then r - L when r >= L, so r < L < 2^253 throughout.
    let mut r = [0u64; 5];
    for t in (0..512).rev() {
        let mut carry = u64::from((h[t / 8] >> (t % 8)) & 1);
        for limb in r.iter_mut() {
            let top = *limb >> 63;
            *limb = (*limb << 1) | carry;
            carry = top;
        }
        if (0..5).rev().find(|&i| r[i] != ELL[i]).is_none_or(|i| r[i] > ELL[i]) {
            let mut borrow = 0u64;
            for (x, &l) in r.iter_mut().zip(&ELL) {
                let (d, b1) = x.overflowing_sub(l);
                let (d, b2) = d.overflowing_sub(borrow);
                *x = d;
                borrow = u64::from(b1 | b2);
            }
        }
    }
    core::array::from_fn(|i| (r[i / 8] >> (8 * (i % 8))) as u8)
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

/// A batch prover for `n` Ed25519 signatures at `profile`, its opening at `rate`: the proof's
/// [`crate::Destination`] or, to measure, a [`BatchRate`].
pub fn batch<S: Scalar<Base = Fp25519>>(
    n: usize,
    profile: CircleP256Profile,
    rate: impl Into<BatchRate>,
) -> Result<Sidecar<Fp25519>, SidecarError> {
    Sidecar::new::<S>(ED25519_QCIR, n, profile, rate)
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

    fn hex64(h: &str) -> [u8; 64] {
        core::array::from_fn(|i| u8::from_str_radix(&h[2 * i..2 * i + 2], 16).unwrap())
    }

    fn unhex(h: &str) -> Vec<u8> {
        (0..h.len() / 2).map(|i| u8::from_str_radix(&h[2 * i..2 * i + 2], 16).unwrap()).collect()
    }

    fn prove_three<S: Scalar<Base = Fp25519>>(profile: CircleP256Profile) {
        let copies = parse_witnesses(VECTORS_WIT).unwrap();
        assert_eq!(copies.len(), 3);
        let sc = batch::<S>(3, profile, crate::Destination::Offchain).unwrap();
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

    /// `challenge` is the `k` the Lean witness generator (`Dsig.Curves.Spec.challenge`) wrote into
    /// each vector's public bits: RFC 8032 test 1 (empty message), the mainnet signature and
    /// `TEST SHA(abc)`.
    /// The run order gives the Lean witness generator's vectors, byte for byte: RFC 8032 test 1,
    /// the mainnet signature and `TEST SHA(abc)` (`ed25519_vectors.wit`).
    #[test]
    fn run_order_gives_the_lean_vectors() {
        let order = run_order();
        assert_eq!((order.in_size, order.start.len(), order.steps.len()), (IN_SIZE, PUBLIC_BITS + 1, 143));
        let tv1_key = hex32("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a");
        let tv1_sig = hex64("e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b");
        let main_key = hex32("aef8393c06d3b045a9071f237def201a60572a2bd620057ec5fad7aff9388d4a");
        let main_msg = unhex("01000103aef8393c06d3b045a9071f237def201a60572a2bd620057ec5fad7aff9388d4a8e19d6490e8744874bdbb235b4238919213ad0a2e7558d5c4ab301896c7d3aa6000000000000000000000000000000000000000000000000000000000000000063bde822657e0fd826dff4800505298c6f451472aecd70e21cec1caaa870b16101020200010c02000000466a2c0100000000");
        let main_sig = hex64("edf6eb48764f28246db961a22584d7519185c890f78964fb47df97c42980c1bb578e73a17cd98d2ce6bb5bc7240548c515b3281518901e6a4e8fcd6382cde104");
        let abc_key = hex32("ec172b93ad5e563bf4932c70e1245034c35467ef2efd4d64ebf819683467e2bf");
        let abc_msg = unhex("ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f");
        let abc_sig = hex64("dc2a4459e7369633a52b1bf277839a00201009a3efbf3ecb69bea2186c26b58909351fc9ac90b3ecfdfbc7c66431e0303dca179c138ac17ad9bef1177331a704");
        let ours = [witness(&tv1_key, &tv1_sig, &[]), witness(&main_key, &main_sig, &main_msg), witness(&abc_key, &abc_sig, &abc_msg)];
        let lean = parse_witnesses(VECTORS_WIT).unwrap();
        for (a, b) in ours.iter().zip(&lean) {
            assert_eq!(a, b);
        }
        // Another message: k changes, the ladder no longer ends at R, and the batch does not prove.
        let other = witness(&main_key, &main_sig, &main_msg[1..]);
        let sc = batch::<Fp25519>(1, CircleP256Profile::Everyday80, crate::Destination::Offchain).unwrap();
        let mut rng = XofRng::from_seed([0x26; 32]);
        assert!(matches!(sc.prove::<Fp25519>(&[other], &mut rng), Err(SidecarError::Witness(_))));
        sc.prove::<Fp25519>(&ours[1..2], &mut rng).unwrap();
    }

    #[test]
    fn challenge_is_the_witness_k() {
        let copies = parse_witnesses(VECTORS_WIT).unwrap();
        let tv1_key = hex32("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a");
        let tv1_sig = hex64("e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b");
        let main_key = hex32("aef8393c06d3b045a9071f237def201a60572a2bd620057ec5fad7aff9388d4a");
        let main_msg = unhex("01000103aef8393c06d3b045a9071f237def201a60572a2bd620057ec5fad7aff9388d4a8e19d6490e8744874bdbb235b4238919213ad0a2e7558d5c4ab301896c7d3aa6000000000000000000000000000000000000000000000000000000000000000063bde822657e0fd826dff4800505298c6f451472aecd70e21cec1caaa870b16101020200010c02000000466a2c0100000000");
        let main_sig = hex64("edf6eb48764f28246db961a22584d7519185c890f78964fb47df97c42980c1bb578e73a17cd98d2ce6bb5bc7240548c515b3281518901e6a4e8fcd6382cde104");
        let abc_key = hex32("ec172b93ad5e563bf4932c70e1245034c35467ef2efd4d64ebf819683467e2bf");
        let abc_msg = unhex("ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f");
        let abc_sig = hex64("dc2a4459e7369633a52b1bf277839a00201009a3efbf3ecb69bea2186c26b58909351fc9ac90b3ecfdfbc7c66431e0303dca179c138ac17ad9bef1177331a704");
        let ks = [challenge(&tv1_key, &tv1_sig, &[]), challenge(&main_key, &main_sig, &main_msg), challenge(&abc_key, &abc_sig, &abc_msg)];
        for (copy, k) in copies.iter().zip(&ks) {
            // Copy slots drop the one: k's 256 bits are slots 513.. of the circuit, 512.. here.
            let bits: Vec<bool> = copy[512..768].iter().map(|x| *x == <Fp25519 as PrimeField>::ONE).collect();
            assert_eq!(bits, public_bits(&[0; 32], &[0; 64], k)[512..768]);
        }
        assert_ne!(ks[1], challenge(&main_key, &main_sig, &main_msg[1..]));
    }

    #[test]
    fn ed25519_sidecar_proves_a_mainnet_signature_and_two_rfc8032_vectors() {
        prove_three::<Fp25519>(CircleP256Profile::Everyday80);
        prove_three::<Fp25519Ext2>(CircleP256Profile::Standard128);
    }

    /// Build one signature's full input block `[1, slots_1..slots_{IN_SIZE-1}]` from raw 256-bit
    /// `(key, r_enc, k, s)` bytes via [`ED25519_QRUN`].
    fn run_raw_ed25519_input(key: &[u8; 32], r_enc: &[u8; 32], k: &[u8; 32], s: &[u8; 32]) -> Vec<Fp25519> {
        let mut sig = [0u8; 64];
        sig[..32].copy_from_slice(r_enc);
        sig[32..].copy_from_slice(s);
        let one = <Fp25519 as PrimeField>::ONE;
        let zero = <Fp25519 as PrimeField>::ZERO;
        let start: Vec<Fp25519> = core::iter::once(one)
            .chain(public_bits(key, &sig, k).into_iter().map(|b| if b { one } else { zero }))
            .collect();
        run_order().run(&start).expect("run order executes from slot 0 and 1,024 public bits")
    }

    /// Specification conformance against `Dsig.Curves.Spec.VerifyStrict` / `ed25519-dalek`:
    /// 1. `challenge` agrees bit-for-bit with `Spec.lean`'s `#guard` vectors (empty 1-block and
    ///    100-byte 2-block messages);
    /// 2. Malleated scalar `S + L < 2^256` (satisfying `[S + L] B + [k](-A) = R`) is refused by
    ///    `S < L`;
    /// 3. Non-canonical point encodings `y >= p` (`y = p` and `y = p + 1 < 2^255`, congruent to
    ///    `0` and `1` mod `p`) and negative-zero `x = 0` with sign bit `1` (`[0x01, 0.., 0x80]`)
    ///    are refused;
    /// 4. Small-order / 8-torsion points (`(0, -1)` order 2, `(sqrt(-1), 0)` order 4) satisfying
    ///    `[0] B + [1](-A) = R` are refused by `X([8] A) != 0` and `X([8] R) != 0`;
    /// 5. Mixed-order `R' = R + (0, -1) = (-x_R, -y_R)`, of order `2 L`: `[8] R' = [8] R` is not the
    ///    identity, so the small-order clause passes and a cofactored equation
    ///    `[8]([S] B + [k](-A)) = [8] R'` would hold; the circuit's equation is the cofactorless
    ///    `[S] B + [k](-A) = R'`, which fails.
    #[test]
    fn ed25519_conforms_to_verify_strict_and_refuses_malleable_noncanonical_and_torsion_inputs() {
        use crate::qcir::{QCircuit, tests::failing_checks};

        // 1. `Dsig.Curves.Spec` `#guard` challenge vectors (big-endian hex literals in Lean).
        let tv1_key = hex32("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a");
        let tv1_sig = hex64("e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b");
        let mut want_empty = hex32("0454522e167e3e8a132cec316125d8f86cdf00c6e70405293d19964c8ebcea86");
        want_empty.reverse();
        assert_eq!(challenge(&tv1_key, &tv1_sig, &[]), want_empty);
        let msg_100: Vec<u8> = (0u8..100).collect();
        let mut want_100 = hex32("07e8b9289533e767b664e22bc57266f8ee00b7e2f3ba1835b35019361512d8d4");
        want_100.reverse();
        assert_eq!(challenge(&tv1_key, &tv1_sig, &msg_100), want_100);

        let c = QCircuit::<Fp25519>::from_bytes(ED25519_QCIR).unwrap();
        assert!(c.pub_bits_are_constrained_bool());
        let sc = batch::<Fp25519>(1, CircleP256Profile::Everyday80, crate::Destination::Offchain).unwrap();
        let mut rng = XofRng::from_seed([0x27; 32]);

        let tv1_r: [u8; 32] = tv1_sig[..32].try_into().unwrap();
        let tv1_s: [u8; 32] = tv1_sig[32..].try_into().unwrap();
        let tv1_k = challenge(&tv1_key, &tv1_sig, &[]);
        let ok_in = run_raw_ed25519_input(&tv1_key, &tv1_r, &tv1_k, &tv1_s);
        assert!(failing_checks(&c, &ok_in).is_empty());

        let assert_refused = |input: Vec<Fp25519>, label: &str, rng: &mut XofRng| {
            assert!(!failing_checks(&c, &input).is_empty(), "{label}: circuit checks unexpectedly vanished");
            assert!(
                matches!(sc.prove::<Fp25519>(&[input[1..].to_vec()], rng), Err(SidecarError::Witness(_))),
                "{label}: prover must refuse witness"
            );
        };

        // 2. Malleated scalar `S + L < 2^256` with the original challenge `k` (passes group equation, fails `S < L`).
        let mut s_plus_l = [0u8; 32];
        let mut carry = 0u128;
        for i in 0..4 {
            let sw = u64::from_le_bytes(tv1_s[8 * i..8 * i + 8].try_into().unwrap()) as u128;
            let sum = sw + ELL[i] as u128 + carry;
            s_plus_l[8 * i..8 * i + 8].copy_from_slice(&(sum as u64).to_le_bytes());
            carry = sum >> 64;
        }
        assert_eq!(carry, 0, "S + L fits in 256 bits");
        assert_refused(run_raw_ed25519_input(&tv1_key, &tv1_r, &tv1_k, &s_plus_l), "S + L >= L", &mut rng);

        // 3a. Non-canonical `y >= p` (`y = p + 1 = 2^255 - 18 < 2^255`, congruent to `1 mod p`) on `A` and on `R`.
        let mut y_p_plus_1 = [0xffu8; 32];
        y_p_plus_1[0] = 0xee;
        y_p_plus_1[31] = 0x7f;
        assert_refused(run_raw_ed25519_input(&y_p_plus_1, &tv1_r, &tv1_k, &tv1_s), "non-canonical y_A = p + 1", &mut rng);
        assert_refused(run_raw_ed25519_input(&tv1_key, &y_p_plus_1, &tv1_k, &tv1_s), "non-canonical y_R = p + 1", &mut rng);

        // 3b. Negative-zero `x = 0` with sign bit `1` (`y = 1, sign = 1`: `[0x01, 0.., 0x80]`).
        let mut neg_zero_id = [0u8; 32];
        neg_zero_id[0] = 1;
        neg_zero_id[31] = 0x80;
        assert_refused(run_raw_ed25519_input(&neg_zero_id, &tv1_r, &tv1_k, &tv1_s), "negative-zero x_A = 0, sign = 1", &mut rng);
        assert_refused(run_raw_ed25519_input(&tv1_key, &neg_zero_id, &tv1_k, &tv1_s), "negative-zero x_R = 0, sign = 1", &mut rng);

        // 4a. Order-2 small-order points `A = (0, -1)` and `R = (0, -1)` with `S = 0, k = 1`
        // (`[0] B + [1](-(0, -1)) = (0, -1)` holds on the curve!).
        let mut order2 = [0xffu8; 32];
        order2[0] = 0xec; // p - 1 = 2^255 - 20
        order2[31] = 0x7f;
        let zero32 = [0u8; 32];
        let mut one32 = [0u8; 32];
        one32[0] = 1;
        assert_refused(run_raw_ed25519_input(&order2, &order2, &one32, &zero32), "order-2 A and R", &mut rng);
        // Order-1 identity `R = (0, 1)` with valid `A`, `S = 0, k = 0` (`[0] B + [0](-A) = (0, 1)`).
        assert_refused(run_raw_ed25519_input(&tv1_key, &one32, &zero32, &zero32), "order-1 R = (0, 1)", &mut rng);

        // 4b. Order-4 small-order points `A = (x_4, 0)` (sign 0) and `R = (-x_4, 0)` (sign 1) with
        // `S = 0, k = 1` (`[0] B + [1](-(x_4, 0)) = (-x_4, 0)` holds on the curve!).
        let ord4_a = [0u8; 32]; // y = 0, sign = 0 -> even sqrt(-1)
        let mut ord4_r = [0u8; 32];
        ord4_r[31] = 0x80; // y = 0, sign = 1 -> odd -sqrt(-1)
        assert_refused(run_raw_ed25519_input(&ord4_a, &ord4_r, &one32, &zero32), "order-4 A and R", &mut rng);

        // 5. Mixed-torsion `R' = R + (0, -1) = (-x_R, -y_R)`: passes `X([8] R') != 0` and
        // cofactored `[8]([S] B + [k](-A)) = [8] R'`, but must fail cofactorless `verify_strict`.
        let curve = crate::ed25519_batch::Curve::new();
        let pt_r = curve.decode(&tv1_r).unwrap();
        let pt_t2 = curve.decode(&order2).unwrap();
        let r_plus_t2 = curve.encode(&curve.add(&pt_r, &pt_t2));
        assert_ne!(r_plus_t2, tv1_r);
        let mixed_in = run_raw_ed25519_input(&tv1_key, &r_plus_t2, &tv1_k, &tv1_s);
        // Only the final projective equality checks `Q_128 == R'` (2 checks in layer 0) fail;
        // decoding, ranges and `X([8] R') != 0` all pass!
        let mixed_fails = failing_checks(&c, &mixed_in);
        assert_eq!(mixed_fails.len(), 2, "expected only Q_128 == R' checks to fail on R + T_2, got {mixed_fails:?}");
        assert_refused(mixed_in, "mixed-torsion R + T_2 (cofactorless strict equation)", &mut rng);
    }
}
