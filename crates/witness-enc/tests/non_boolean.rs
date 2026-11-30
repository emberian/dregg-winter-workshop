//! The QAP's Booleanity points stop a non-Boolean solution: "2 x = 4" is false over Boolean x and
//! solved by x = 2. An attacker decrypting with that field assignment, over a search range wide
//! enough for its r(w), is refused. Without the Booleanity points the same attack opens the
//! ciphertext (tests/booleanity.rs, under the insecure-ablation feature), so deleting them from
//! the scheme fails this test.
use ark_bn254::Fr;
use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;
use witness_enc::bqs::{Bqs, Constraint};
use witness_enc::params::Params;
use witness_enc::scheme::{decrypt_field, encrypt, DecryptOptions, Outcome};

#[test]
fn a_non_boolean_solution_of_a_false_statement_is_refused() {
    let s = Bqs {
        unknowns: 2,
        constraints: vec![
            Constraint { products: vec![(vec![(0, Fr::from(1u64))], vec![(1, Fr::from(2u64))])], c: vec![(0, Fr::from(4u64))] },
            Constraint { products: vec![(vec![(2, Fr::from(1u64))], vec![(2, Fr::from(1u64))])], c: vec![(2, Fr::from(1u64))] },
        ],
    };
    let p = Params::insecure_toy();
    for w in [[0u8, 0], [0, 1], [1, 0], [1, 1]] {
        assert!(s.check(&[1, w[0], w[1]]).is_err());
    }
    let mut ct = vec![];
    encrypt(&s, &p, b"x = 2", &mut ct, &mut ChaCha20Rng::seed_from_u64(31)).unwrap();
    let w = [Fr::from(1u64), Fr::from(2u64), Fr::from(0u64)];
    let bound = 4 * 3 * (p.g as u128 + 1);
    let opts = DecryptOptions { babies: Some(128), ..Default::default() };
    let (out, _) = decrypt_field(&s, &p, &w, &mut &ct[..], &opts, 0, bound).unwrap();
    assert!(matches!(out, Outcome::Refused));
}
