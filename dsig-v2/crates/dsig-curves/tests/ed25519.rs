//! The Lean-emitted Ed25519 verification circuit (`Dsig.Curves.Ed25519.ed25519Circuit`) on real
//! signatures: SHA-512 of `R || A || M`, reduction modulo `L`, decoding of `A` and `R`, `S < L` and
//! `[S] B + [k] (-A) = R`, all inside the circuit.

use dsig_binfield::BinZkProfile;
use dsig_curves::{Artifact, ED25519_1, Recipe, ed25519_trace};
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, SlabCircuitError, prove_slab_circuit, verify_slab_circuit,
};
use num_bigint::BigUint;
use sha2::{Digest, Sha512};

fn ell() -> BigUint {
    (BigUint::from(1u8) << 252u32) + BigUint::parse_bytes(b"27742317777372353535851937790883648493", 10).unwrap()
}

fn hex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

/// RFC 8032 section 7.1 TEST 1, 2 and 3 (public key, message, signature).
const VECTORS: &[(&str, &str, &str)] = &[
    (
        "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a",
        "",
        "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b",
    ),
    (
        "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c",
        "72",
        "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00",
    ),
    (
        "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025",
        "af82",
        "6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a",
    ),
];

fn load() -> (LoadedSlabCircuit, Recipe) {
    let a = Artifact::load(ED25519_1).unwrap();
    (LoadedSlabCircuit::from_slbc_bytes(&a.slbc).unwrap(), Recipe::from_bytes(&a.wrec).unwrap())
}

fn trace(r: &Recipe, pk: &[u8], msg: &[u8], sig: &[u8]) -> Vec<u64> {
    ed25519_trace(r, pk.try_into().unwrap(), msg, sig.try_into().unwrap()).unwrap()
}

fn check(c: &LoadedSlabCircuit, w: &[u64]) -> Result<(), SlabCircuitError> {
    let io: Vec<u64> = c.pub_io_words().iter().map(|&i| w[i]).collect();
    c.check_witness(&io, w)
}

#[test]
fn ed25519_accepts_rfc8032_signatures_and_hashes_like_sha2() {
    let (c, r) = load();
    for (pk, msg, sig) in VECTORS {
        let (pk, msg, sig) = (hex(pk), hex(msg), hex(sig));
        let w = trace(&r, &pk, &msg, &sig);
        check(&c, &w).unwrap();
        // the circuit's `k` (words 4..8) is SHA-512(R || A || M) mod L as the `sha2` crate computes it
        let mut h = Sha512::new();
        h.update(&sig[..32]);
        h.update(&pk);
        h.update(&msg);
        let mut k = (BigUint::from_bytes_le(&h.finalize()) % ell()).to_u64_digits();
        k.resize(4, 0);
        assert_eq!(&w[4..8], &k[..]);
    }
}

/// What a receiver must not accept leaves the circuit unsatisfied: a signature checked against
/// another message, `S` changed, `S + L` in place of `S` (same point, non-canonical scalar), and
/// `R` with its sign bit flipped.
#[test]
fn ed25519_rejects_other_messages_scalars_and_encodings() {
    let (c, r) = load();
    let (pk, msg, sig) = (hex(VECTORS[1].0), hex(VECTORS[1].1), hex(VECTORS[1].2));
    assert!(check(&c, &trace(&r, &pk, &hex("73"), &sig)).is_err());
    let mut s1 = sig.clone();
    s1[32] ^= 1;
    assert!(check(&c, &trace(&r, &pk, &msg, &s1)).is_err());
    let mut s2 = sig.clone();
    let s_plus_l = (BigUint::from_bytes_le(&sig[32..]) + ell()).to_bytes_le();
    s2[32..].copy_from_slice(&s_plus_l);
    assert!(check(&c, &trace(&r, &pk, &msg, &s2)).is_err());
    let mut s3 = sig.clone();
    s3[31] ^= 0x80;
    assert!(check(&c, &trace(&r, &pk, &msg, &s3)).is_err());
}

/// Prove and verify one signature; prints the prover's time and proof size.
#[test]
#[ignore = "heavy: proves a table of about 2^27 bits; run alone with --ignored --nocapture"]
fn measure_ed25519_proof() {
    let (c, r) = load();
    let (pk, msg, sig) = (hex(VECTORS[0].0), hex(VECTORS[0].1), hex(VECTORS[0].2));
    let w = trace(&r, &pk, &msg, &sig);
    let io: Vec<u64> = c.pub_io_words().iter().map(|&i| w[i]).collect();
    let bits = c.build_plan(&io).unwrap().layout.bit_vars();
    println!("ed25519: {} words, table 2^{bits} bits", c.num_words());
    let mut rng = XofRng::from_seed([1; 32]);
    let t0 = std::time::Instant::now();
    let proof =
        prove_slab_circuit(&c, &io, &w, b"ed25519", BinZkProfile::Everyday80, &mut rng)
            .unwrap();
    let prove = t0.elapsed();
    let t1 = std::time::Instant::now();
    verify_slab_circuit(&c, &io, b"ed25519", BinZkProfile::Everyday80, &proof).unwrap();
    println!(
        "ed25519: prove {:.2} s, verify {:.2} s, proof {} B",
        prove.as_secs_f64(),
        t1.elapsed().as_secs_f64(),
        proof.byte_len()
    );
}
