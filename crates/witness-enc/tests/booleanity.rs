//! The QAP's Booleanity points are what stop a non-Boolean solution. The statement `2 x = 4` is
//! false over Boolean `x` and solved by `x = 2`. An attacker decrypts with that field assignment
//! and searches a range wide enough for its `r(w)`: refused with the Booleanity points, opened
//! when they are removed (`insecure-ablation`).
use ark_bn254::Fr;
use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;
use witness_enc::bqs::{Bqs, Constraint};
use witness_enc::params::Params;
use witness_enc::scheme::ablation::{decrypt_field_without_booleanity, encrypt_without_booleanity};
use witness_enc::scheme::{decrypt_field, encrypt, DecryptOptions, Outcome};

/// `1 * (2 x_1) = 4`, plus `x_2 * x_2 = x_2` so a second unknown appears.
fn statement() -> Bqs {
    Bqs {
        unknowns: 2,
        constraints: vec![
            Constraint { products: vec![(vec![(0, Fr::from(1u64))], vec![(1, Fr::from(2u64))])], c: vec![(0, Fr::from(4u64))] },
            Constraint { products: vec![(vec![(2, Fr::from(1u64))], vec![(2, Fr::from(1u64))])], c: vec![(2, Fr::from(1u64))] },
        ],
    }
}

fn attack(ct: &[u8], ablated: bool) -> Outcome {
    let s = statement();
    let p = Params::insecure_toy();
    for w in [[0u8, 0], [0, 1], [1, 0], [1, 1]] {
        assert!(s.check(&[1, w[0], w[1]]).is_err(), "the statement must be false over Boolean assignments");
    }
    let w = [Fr::from(1u64), Fr::from(2u64), Fr::from(0u64)];
    // r(w) = r_0 + 2 r_1 lies within 0 .. 4 (N + 1)(g + 1); search all of it.
    let bound = 4 * 3 * (p.g as u128 + 1);
    let opts = DecryptOptions { babies: Some(128), ..Default::default() };
    let r = if ablated {
        decrypt_field_without_booleanity(&s, &p, &w, &mut &ct[..], &opts, 0, bound)
    } else {
        decrypt_field(&s, &p, &w, &mut &ct[..], &opts, 0, bound)
    };
    r.unwrap().0
}

#[test]
fn a_non_boolean_solution_is_refused_with_booleanity_and_opens_without_it() {
    let s = statement();
    let p = Params::insecure_toy();
    let mut ct = vec![];
    encrypt(&s, &p, b"x = 2", &mut ct, &mut ChaCha20Rng::seed_from_u64(31)).unwrap();
    assert!(matches!(attack(&ct, false), Outcome::Refused));
    let mut ct = vec![];
    encrypt_without_booleanity(&s, &p, b"x = 2", &mut ct, &mut ChaCha20Rng::seed_from_u64(31)).unwrap();
    assert!(matches!(attack(&ct, true), Outcome::Message(ref m) if m == b"x = 2"), "the ablated scheme should open: the test has no teeth otherwise");
}
