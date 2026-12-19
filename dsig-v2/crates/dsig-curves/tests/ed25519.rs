//! The Lean-emitted Ed25519 verification circuit (`Dsig.Curves.Ed25519.ed25519Circuit 2`) on real
//! signatures, one of them a Solana mainnet transaction's: SHA-512 of `R || A || M`, reduction modulo `L`, decoding of `A` and `R`, `S < L` and
//! `[S] B + [k] (-A) = R` and the small-order checks of `verify_strict`, all inside the circuit.

use dsig_binfield::BinZkProfile;
use dsig_curves::{Artifact, ED25519_2, Recipe, ed25519_trace};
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

/// Signatures over messages of 48 to 175 bytes (public key, message, signature):
///
/// * Solana mainnet, slot 482556690, transaction 7 (a legacy System transfer): the fee payer's
///   signature over the 150-byte serialized message, as `getBlock` returned it on 2026-12-17;
/// * RFC 8032 section 7.1 `TEST SHA(abc)`.
const VECTORS: &[(&str, &str, &str)] = &[
    (
        "aef8393c06d3b045a9071f237def201a60572a2bd620057ec5fad7aff9388d4a",
        "01000103aef8393c06d3b045a9071f237def201a60572a2bd620057ec5fad7aff9388d4a8e19d6490e8744874bdbb235b4238919213ad0a2e7558d5c4ab301896c7d3aa6000000000000000000000000000000000000000000000000000000000000000063bde822657e0fd826dff4800505298c6f451472aecd70e21cec1caaa870b16101020200010c02000000466a2c0100000000",
        "edf6eb48764f28246db961a22584d7519185c890f78964fb47df97c42980c1bb578e73a17cd98d2ce6bb5bc7240548c515b3281518901e6a4e8fcd6382cde104",
    ),
    (
        "ec172b93ad5e563bf4932c70e1245034c35467ef2efd4d64ebf819683467e2bf",
        "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f",
        "dc2a4459e7369633a52b1bf277839a00201009a3efbf3ecb69bea2186c26b58909351fc9ac90b3ecfdfbc7c66431e0303dca179c138ac17ad9bef1177331a704",
    ),
];

fn load() -> (LoadedSlabCircuit, Recipe) {
    let a = Artifact::load(ED25519_2).unwrap();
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
fn ed25519_accepts_a_mainnet_transaction_and_an_rfc8032_vector() {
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
    let (pk, msg, sig) = (hex(VECTORS[0].0), hex(VECTORS[0].1), hex(VECTORS[0].2));
    let mut other = msg.clone();
    *other.last_mut().unwrap() ^= 1;
    assert!(check(&c, &trace(&r, &pk, &other, &sig)).is_err());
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

/// `verify_strict` refuses a key of small order. Under the identity as key, `R = B`, `S = 1`
/// satisfies `[S] B = R + [k] A` for every message; the circuit has no satisfying trace for it.
#[test]
fn ed25519_rejects_a_small_order_key() {
    let (c, r) = load();
    let mut identity = [0u8; 32];
    identity[0] = 1;
    let mut sig = hex("5866666666666666666666666666666666666666666666666666666666666666");
    sig.extend_from_slice(&[0u8; 32]);
    sig[32] = 1;
    assert!(check(&c, &trace(&r, &identity, &[7u8; 64], &sig)).is_err());
}

/// Prove and verify one signature; prints the prover's time and proof size.
#[test]
#[ignore = "heavy: proves a table of about 2^26 bits; run alone with --ignored --nocapture"]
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
        prove_slab_circuit(&c, &io, &w, b"ed25519", BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &mut rng)
            .unwrap();
    let prove = t0.elapsed();
    let t1 = std::time::Instant::now();
    verify_slab_circuit(&c, &io, b"ed25519", BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &proof).unwrap();
    println!(
        "ed25519: prove {:.2} s, verify {:.2} s, proof {} B",
        prove.as_secs_f64(),
        t1.elapsed().as_secs_f64(),
        proof.byte_len()
    );
}

/// The compiled Lean check (`dsig_slab::witness_proof::lean_check`, Lean `check_iff_sat4`) on the
/// signatures the tests above accept and reject and on traces with one word changed at spread
/// positions: it refuses exactly where Lean's locator names a failing constraint. Prints the time
/// of each check.
#[test]
fn ed25519_lean_check_and_locate() {
    use dsig_slab::witness_proof::{lean_check, lean_checkable, lean_locate};
    let slbc = Artifact::load(ED25519_2).unwrap().slbc;
    let (c, r) = load();
    assert!(lean_checkable(&slbc));
    let (pk, msg, sig) = (hex(VECTORS[0].0), hex(VECTORS[0].1), hex(VECTORS[0].2));
    let mut cases: Vec<Vec<u64>> = VECTORS.iter().map(|(pk, msg, sig)| trace(&r, &hex(pk), &hex(msg), &hex(sig))).collect();
    let mut other = msg.clone();
    *other.last_mut().unwrap() ^= 1;
    cases.push(trace(&r, &pk, &other, &sig));
    let mut s1 = sig.clone();
    s1[32] ^= 1;
    cases.push(trace(&r, &pk, &msg, &s1));
    let mut s2 = sig.clone();
    let s_plus_l = (BigUint::from_bytes_le(&sig[32..]) + ell()).to_bytes_le();
    s2[32..].copy_from_slice(&s_plus_l);
    cases.push(trace(&r, &pk, &msg, &s2));
    let honest = cases[0].clone();
    for i in (0..honest.len()).step_by(honest.len() / 61) {
        let mut w = honest.clone();
        w[i] ^= 1 << (i % 64);
        cases.push(w);
    }
    let mut accepted = 0;
    for w in &cases {
        let io: Vec<u64> = c.pub_io_words().iter().map(|&i| w[i]).collect();
        let t = std::time::Instant::now();
        let lean = lean_check(&slbc, &io, w);
        let dt = t.elapsed();
        assert_eq!(lean, lean_locate(&slbc, false, &io, w) == 0);
        accepted += usize::from(lean);
        eprintln!("lean_check {lean} in {dt:?}");
    }
    assert!(accepted >= VECTORS.len() && accepted < cases.len(), "{accepted} of {}", cases.len());
}
