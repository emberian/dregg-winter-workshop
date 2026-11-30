//! The ML-DSA-65 hiding proof opens its batch and `psi` commitments (both `2^25` variables) with
//! one shared-rounds pair proof, and the verifier checks that proof: tampering with either
//! commitment's round-0 opening or with a round of the stacked oracle is refused.
//!
//! A proving test (minutes, several GB): it runs on the build box.

use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp};
use dsig_piop::zk::WhirOpenings;
use dsig_realcrypto::hex;
use dsig_realcrypto::mldsa65::{PK_BYTES, SIG_BYTES, format_message, verify_trace};
use dsig_realcrypto::mldsa65_circuit::*;

/// The first KAT of `tests/kat/mldsa65.kat.txt`, as `tests/mldsa65_circuit.rs` reads it.
fn first_instance() -> (Statement, Choices) {
    let field = |s: &str| if s == "-" { Vec::new() } else { hex(s) };
    let line = include_str!("kat/mldsa65.kat.txt")
        .lines()
        .find(|l| !l.starts_with('#') && !l.trim().is_empty())
        .expect("a KAT line");
    let f: Vec<&str> = line.split_whitespace().collect();
    assert_eq!(f.len(), 5, "malformed KAT line");
    let (msg, ctx) = (field(f[2]), field(f[3]));
    let m_prime = match f[0] {
        "pure" => format_message(&msg, &ctx).expect("context length"),
        "internal" => msg,
        m => panic!("unknown mode {m}"),
    };
    let (pk, sig) = (field(f[1]), field(f[4]));
    assert_eq!((pk.len(), sig.len()), (PK_BYTES, SIG_BYTES));
    let tr = verify_trace(&pk, &m_prime, &sig).expect("decodes");
    let st = Statement::for_message(&pk, &m_prime).expect("public key");
    (st, Choices::honest(&tr))
}

#[test]
fn mldsa65_hiding_proof_uses_and_checks_the_pair_opening() {
    let c = MlDsaCircuit::get();
    let (st, ch) = first_instance();
    let proof = c.prove_assignment(&c.assign(&st, &ch), &mut XofRng::from_seed([1; 32]));
    let WhirOpenings::Pair(pair) = &proof.whir else { panic!("ML-DSA-65's batch and psi have equal sizes") };
    assert_eq!(c.verify(&st, &proof), Ok(()));

    let mut bad = proof.clone();
    let WhirOpenings::Pair(p) = &mut bad.whir else { unreachable!() };
    p.opening0[1].base[0] += Fp::ONE;
    assert!(c.verify(&st, &bad).is_err(), "psi's round-0 opening is checked");

    let mut bad = proof.clone();
    let WhirOpenings::Pair(p) = &mut bad.whir else { unreachable!() };
    p.opening0[0].base[0] += Fp::ONE;
    assert!(c.verify(&st, &bad).is_err(), "the batch's round-0 opening is checked");

    let mut bad = proof.clone();
    let WhirOpenings::Pair(p) = &mut bad.whir else { unreachable!() };
    p.rounds[0].opening.ext[0] += Ext5::ONE;
    assert!(c.verify(&st, &bad).is_err(), "the stacked oracle's first round is checked");

    // A separate-form proof with both openings present passes the psi-presence guard; only the
    // form check refuses it, with `Shape`, before any WHIR verification runs.
    let mut bad = proof.clone();
    let stub = |ood: &Vec<Ext5>| dsig_whir::WhirProof { ood: ood.clone(), rounds: vec![], final_poly: vec![], pow_nonces: vec![] };
    bad.whir = WhirOpenings::Separate { batch: stub(&pair.ood[0]), psi: Some(stub(&pair.ood[1])) };
    assert_eq!(
        c.verify(&st, &bad),
        Err(VerifyError::Proof(dsig_piop::ZkVerifyError::Shape)),
        "a separate-form proof is refused where the descriptor fixes the pair"
    );

    let bytes = proof.to_bytes();
    let back = dsig_piop::ZkPiopProof::from_bytes(&bytes).expect("decodes");
    assert_eq!(back.to_bytes(), bytes);
    assert_eq!(c.verify(&st, &back), Ok(()));
}
