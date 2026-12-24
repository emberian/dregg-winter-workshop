//! A hidden-message ML-DSA-65 proof (`mldsa65_link`): the revealed MACs are those of the signed message's `mu`
//! under the challenge the verifier draws, and nothing else is accepted.

use dsig_field::rng::XofRng;
use dsig_realcrypto::mldsa65::format_message;
use dsig_realcrypto::mldsa65_circuit::Statement;
use dsig_realcrypto::mldsa65_link::{Linked, LinkedError, REPS, mac_challenges, shared_blocks};
use ml_dsa::{ExpandedSigningKey, MlDsa65, Seed};

/// The product in `GF(2^128) = GF(2)[Z] / (Z^128 + Z^7 + Z^2 + Z + 1)`, bit by bit.
fn mul(mut a: u128, b: u128) -> u128 {
    let mut out = 0;
    for i in 0..128 {
        out ^= if (b >> i) & 1 == 1 { a } else { 0 };
        a = (a << 1) ^ ((a >> 127) * 0x87);
    }
    out
}

#[test]
fn a_hidden_message_is_the_one_its_macs_name() {
    let sk = ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from([7; 32]));
    let other = ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from([8; 32]));
    let pk = sk.verifying_key().encode().as_slice().to_vec();
    let other_pk = other.verifying_key().encode().as_slice().to_vec();
    let msg = b"schema, validity, claim root, holder";
    let sig = sk.sign_deterministic(msg, b"").expect("an empty context fits").encode().as_slice().to_vec();
    let m_prime = format_message(msg, b"").unwrap();
    let mut rng = XofRng::from_seed([5; 32]);
    let masks: [u128; REPS] = [3 << 90, 0x1234_5678, u128::MAX / 5];
    let external = b"the other proof's commitment";

    let start = std::time::Instant::now();
    let phase2 = Linked::get().commit(&pk, &m_prime, &sig, &masks, &mut rng).unwrap().draw_phase2(external);
    let (macs, challenge) = (phase2.macs, phase2.link_challenge);
    let proof = phase2.finish(&mut rng);
    println!("prove {:?}, {} bytes", start.elapsed(), proof.to_bytes().len());
    let start = std::time::Instant::now();
    assert_eq!(Linked::get().verify(&pk, external, &macs, &proof), Ok(challenge));
    println!("verify {:?}", start.elapsed());

    // The other proof's side of the link, from the message alone.
    let x = shared_blocks(&Statement::for_message(&pk, &m_prime).unwrap().mu);
    let a = mac_challenges(&challenge);
    for r in 0..REPS {
        assert_eq!(macs[r], a[r].iter().zip(&x).fold(masks[r], |m, (&aj, &xj)| m ^ mul(aj, xj)), "MAC {r}");
    }

    // Another MAC, another commitment on the other side, another key.
    let mut wrong = macs;
    wrong[1] ^= 1;
    assert!(Linked::get().verify(&pk, external, &wrong, &proof).is_err());
    assert!(Linked::get().verify(&pk, b"another commitment", &macs, &proof).is_err());
    assert!(Linked::get().verify(&other_pk, external, &macs, &proof).is_err());

    // A signature that is not on the message is refused before anything is committed.
    let other_message = format_message(b"another message", b"").unwrap();
    let refused = Linked::get().commit(&pk, &other_message, &sig, &masks, &mut rng);
    assert_eq!(refused.err(), Some(LinkedError::Signature));
}
