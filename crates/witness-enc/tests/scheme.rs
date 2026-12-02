//! Round trips, refusals and message independence at the insecure toy parameters.
use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;
use witness_enc::bqs::Bqs;
use witness_enc::circuit::{Builder, Lin};
use witness_enc::params::Params;
use witness_enc::scheme::{decrypt, decrypt_forced, encrypt, DecryptOptions, Outcome, HEADER_BYTES};

/// "143 = a b with a, b four-bit numbers", plus a three-product constraint so cosets hold
/// several products: `a_0 a_1 + a_2 a_3 + b_0 b_1 = a_0 a_1 + a_2 a_3 + b_0 b_1` written
/// against a fresh unknown. Witnesses: (11, 13) and (13, 11).
fn factor_statement(ab: Option<(u8, u8)>) -> (Bqs, Option<Vec<u8>>) {
    let mut b = Builder::new(ab.is_some());
    let a_bits: Vec<Lin> = (0..4).map(|i| b.fresh(ab.map(|(a, _)| (a >> i) & 1 == 1))).collect();
    let b_bits: Vec<Lin> = (0..4).map(|i| b.fresh(ab.map(|(_, x)| (x >> i) & 1 == 1))).collect();
    let num = |bits: &[Lin]| bits.iter().enumerate().fold(Lin::default(), |acc, (i, x)| acc.add(&x.scale(1 << i)));
    b.quadratic(vec![(num(&a_bits), num(&b_bits))], Lin::constant(143));
    let v = ab.map(|(a, x)| {
        let p = |y: u8, i: u32, j: u32| ((y >> i) & 1) * ((y >> j) & 1);
        p(a, 0, 1) + p(a, 2, 3) + p(x, 0, 1)
    });
    let s0 = b.fresh(v.map(|v| v & 1 == 1));
    let s1 = b.fresh(v.map(|v| v >> 1 == 1));
    b.quadratic(
        vec![(a_bits[0].clone(), a_bits[1].clone()), (a_bits[2].clone(), a_bits[3].clone()), (b_bits[0].clone(), b_bits[1].clone())],
        s0.add(&s1.scale(2)),
    );
    b.finish()
}

fn rng(seed: u64) -> ChaCha20Rng {
    ChaCha20Rng::seed_from_u64(seed)
}

fn enc(s: &Bqs, msg: &[u8], seed: u64) -> Vec<u8> {
    let mut ct = vec![];
    encrypt(s, &Params::insecure_toy(), msg, &mut ct, &mut rng(seed)).unwrap();
    ct
}

#[test]
fn every_witness_recovers_the_message() {
    let (s, _) = factor_statement(None);
    let msg = b"an escrowed key, 32 bytes long!!";
    let ct = enc(&s, msg, 1);
    for ab in [(11, 13), (13, 11)] {
        let (s2, w) = factor_statement(Some(ab));
        assert_eq!(s2, s, "the statement must not depend on the witness");
        let (out, rep) = decrypt(&s, &Params::insecure_toy(), &w.unwrap(), &mut &ct[..], &DecryptOptions::default()).unwrap();
        match out {
            Outcome::Message(m) => assert_eq!(m, msg, "witness {ab:?}"),
            Outcome::Refused => panic!("witness {ab:?} refused: {rep:?}"),
        }
    }
}

#[test]
fn a_non_witness_forced_through_decryption_is_refused() {
    let (s, _) = factor_statement(None);
    let ct = enc(&s, b"secret", 2);
    // 11 * 12 = 132: Boolean, satisfies the second constraint, fails the first.
    let (_, w) = factor_statement(Some((11, 12)));
    let w = w.unwrap();
    assert!(s.check(&w).is_err());
    assert!(decrypt(&s, &Params::insecure_toy(), &w, &mut &ct[..], &DecryptOptions::default()).is_err());
    let (out, _) = decrypt_forced(&s, &Params::insecure_toy(), &w, &mut &ct[..], &DecryptOptions::default()).unwrap();
    assert!(matches!(out, Outcome::Refused), "a non-witness decrypted");
}

/// Forced decryption with a real witness succeeds, so the refusal above is the witness's
/// doing, not an artefact of the truncating path.
#[test]
fn forced_decryption_with_a_witness_succeeds() {
    let (s, w) = factor_statement(Some((13, 11)));
    let ct = enc(&s, b"secret", 3);
    let (out, _) = decrypt_forced(&s, &Params::insecure_toy(), &w.unwrap(), &mut &ct[..], &DecryptOptions::default()).unwrap();
    assert!(matches!(out, Outcome::Message(m) if m == b"secret"));
}

/// With the same coins, two messages give the same group elements: the
/// message enters only the authenticated payload.
#[test]
fn group_elements_do_not_depend_on_the_message() {
    let (s, _) = factor_statement(None);
    let (m1, m2) = (b"message number one", b"message number two");
    let (c1, c2) = (enc(&s, m1, 9), enc(&s, m2, 9));
    assert_eq!(c1.len(), c2.len());
    let masked = HEADER_BYTES..HEADER_BYTES + m1.len();
    assert_ne!(c1[masked.clone()], c2[masked.clone()]);
    assert_eq!(c1[..HEADER_BYTES - 24], c2[..HEADER_BYTES - 24]);
    assert_ne!(c1[HEADER_BYTES - 24..HEADER_BYTES - 8], c2[HEADER_BYTES - 24..HEADER_BYTES - 8]);
    assert_eq!(c1[masked.end..], c2[masked.end..]);
}

#[test]
fn a_ciphertext_for_another_statement_is_rejected() {
    let (s, w) = factor_statement(Some((11, 13)));
    let mut other = s.clone();
    other.constraints[0].c[0].1 += ark_bn254::Fr::from(1u64); // 144 = 12 * 12
    let ct = enc(&other, b"x", 4);
    assert!(decrypt(&s, &Params::insecure_toy(), &w.unwrap(), &mut &ct[..], &DecryptOptions::default()).is_err());
}

/// Three quotient and three remainder chunks, so the statement's two constraints are padded
/// with a third and every chunk path runs; both witnesses still decrypt.
#[test]
fn chunked_powers_and_padding_constraints_round_trip() {
    let p = Params { quo_chunks: 3, rem_chunks: 3, ..Params::insecure_toy() };
    let (s, _) = factor_statement(None);
    let mut ct = vec![];
    encrypt(&s, &p, b"chunked", &mut ct, &mut rng(11)).unwrap();
    assert_eq!(ct.len() as u128, witness_enc::params::ciphertext_bytes(&s.shape(), &p, 7).unwrap());
    for ab in [(11, 13), (13, 11)] {
        let (_, w) = factor_statement(Some(ab));
        let (out, rep) = decrypt(&s, &p, &w.unwrap(), &mut &ct[..], &DecryptOptions::default()).unwrap();
        assert!(matches!(out, Outcome::Message(ref m) if m == b"chunked"), "witness {ab:?}: {rep:?}");
    }
}

/// n = 128 forms, so the weights U and V take the FFT multiplication path (the toy n = 4 is
/// schoolbook); both witnesses still decrypt.
#[test]
fn round_trip_with_forms_long_enough_for_fft_multiplication() {
    let p = Params { ring_degree: 64, rows: 1, left_legs: 8, right_legs: 8, ..Params::insecure_toy() };
    p.validate().unwrap();
    assert!(p.n() > 64);
    let (s, _) = factor_statement(None);
    let mut ct = vec![];
    encrypt(&s, &p, b"fft", &mut ct, &mut rng(13)).unwrap();
    for ab in [(11, 13), (13, 11)] {
        let (_, w) = factor_statement(Some(ab));
        let (out, rep) = decrypt(&s, &p, &w.unwrap(), &mut &ct[..], &DecryptOptions::default()).unwrap();
        assert!(matches!(out, Outcome::Message(ref m) if m == b"fft"), "witness {ab:?}: {rep:?}");
    }
}

#[test]
fn altered_payload_is_refused() {
    let (s, w) = factor_statement(Some((11, 13)));
    let mut ct = enc(&s, b"payload", 41);
    ct[HEADER_BYTES] ^= 1;
    let (out, _) = decrypt(&s, &Params::insecure_toy(), &w.unwrap(), &mut &ct[..], &DecryptOptions::default()).unwrap();
    assert!(matches!(out, Outcome::Refused));
}

#[test]
fn rejects_target_outside_the_prime_order_subgroup() {
    use ark_bn254::Fq12;
    use ark_serialize::CanonicalSerialize;
    let (s, w) = factor_statement(Some((11, 13)));
    let mut ct = enc(&s, b"subgroup", 8);
    let mut encoded = Vec::new();
    Fq12::from(2u64).serialize_compressed(&mut encoded).unwrap();
    // The target element follows the version, context digest and public seed.
    let offset = 8 + 32 + 32;
    ct[offset..offset + encoded.len()].copy_from_slice(&encoded);
    assert!(decrypt(&s, &Params::insecure_toy(), &w.unwrap(), &mut &ct[..], &DecryptOptions::default()).is_err());
}
