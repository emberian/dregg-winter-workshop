//! Attack: a full ML-DSA-65 forgery that `MlDsaCircuit::verify` accepts.
//!
//! `verify` runs `dsig_piop::verify_zk` for `Sat` of the pinned `mldsa65_verify` descriptor.
//! `Dsig.Emit.MlDsa.mlDsa65_sound_witness` needs one more hypothesis, `hkeccak` (each `kout`
//! instance is Keccak-f[1600] of its `kin` instance), which no verifier in the tree checks; it is
//! returned as `KeccakPending`. This test builds a forger that uses no secret key and no
//! signature: for a message the key never signed it takes `z = 0`, `h = 0` and Keccak outputs of
//! its own choosing, so `c_tilde` and the challenge `c` are whatever it likes. The PIOP accepts.
//! The signature read off the witness is rejected by FIPS 204 verification. The forgery stands
//! against any caller that treats `Ok(_)` from `verify` as acceptance without discharging the
//! returned obligation.

use dsig_field::keccak::{State, keccak_f};
use dsig_field::rng::XofRng;
use dsig_realcrypto::hex;
use dsig_realcrypto::mldsa65::{CTILDE_BYTES, K, L, N, PK_BYTES, Signature, format_message, verify, verify_internal};
use dsig_realcrypto::mldsa65_circuit::*;

/// The public key of the first KAT line. The forger only reads it.
fn kat_pk() -> Vec<u8> {
    let line = include_str!("kat/mldsa65.kat.txt")
        .lines()
        .find(|l| !l.starts_with('#') && !l.trim().is_empty())
        .expect("a KAT line");
    let pk = hex(line.split_whitespace().nth(1).expect("pk field"));
    assert_eq!(pk.len(), PK_BYTES);
    pk
}

/// The forger's choices: no key, no signature. Every Keccak output is a constant it picks.
/// With `kout[7] = 0` every SampleInBall candidate byte is `0` and is accepted, so the first 49
/// are taken and `c` is fixed by the forger's constant.
fn forged_choices(ctilde_seed: u8) -> Choices {
    let mut kout: [State; PERMS] = [[0u64; 25]; PERMS];
    // `c_tilde` is the first 48 bytes of the last absorb's output: pick it freely.
    kout[PERMS - 2] = core::array::from_fn(|i| 0x0101_0101_0101_0101u64.wrapping_mul(ctilde_seed as u64 + i as u64));
    let accepts = fips_accepts(&candidate_bytes(&kout[PERMS - 1]));
    Choices { z: vec![[0i32; N]; L], h: vec![[false; N]; K], kout, accepts }
}

fn ctilde_of(kout6: &State) -> [u8; CTILDE_BYTES] {
    core::array::from_fn(|b| (kout6[b / 8] >> (8 * (b % 8))) as u8)
}

#[test]
fn forged_signature_on_unsigned_message_is_accepted_by_verify() {
    let pk = kat_pk();
    let msg = b"this message was never signed by the holder of this key";
    let ctx = b"";
    let m_prime = format_message(msg, ctx).expect("context length");
    let st = Statement::for_message(&pk, &m_prime).expect("public key");

    let ch = forged_choices(0x5a);
    let c = MlDsaCircuit::get();
    let a = c.assign(&st, &ch);
    assert!(a.closes, "the forged assignment fits every decomposition");
    assert_eq!(c.violations(&a), Vec::<String>::new(), "the forged assignment satisfies the descriptor");
    assert!(!a.keccak_holds(), "the forged Keccak outputs are not Keccak-f of their inputs");

    // Two readings of `c_tilde`: the claimed output `kout[6]` that the circuit compares and
    // SampleInBall reads, and `ctildeOf` of `mlDsa65_sound_witness`, the first 48 bytes of
    // Keccak-f of the committed `kin[6]`. They agree under `hkeccak` and differ here; FIPS 204
    // rejects the signature under either.
    let kin = a.fill("kin");
    let mut kin6: State = [0u64; 25];
    for i in 0..1600 {
        kin6[i / 64] |= kin.u("bit", 2048 * (PERMS - 2) + i) << (i % 64);
    }
    keccak_f(&mut kin6);
    for (reading, ctilde) in [("kout[6]", ctilde_of(&ch.kout[PERMS - 2])), ("ctildeOf", ctilde_of(&kin6))] {
        let sig = Signature { c_tilde: ctilde, z: ch.z.clone(), h: ch.h.clone() }.to_bytes();
        assert!(!verify_internal(&pk, &m_prime, &sig), "FIPS 204 rejects the forged signature ({reading})");
        assert!(!verify(&pk, msg, ctx, &sig), "{reading}");
    }
    assert_ne!(ctilde_of(&kin6), ctilde_of(&ch.kout[PERMS - 2]), "the two readings differ without hkeccak");

    let proof = c.prove_assignment(&a, &mut XofRng::from_seed([0x5a; 32]));
    let pending = c.verify(&st, &proof).expect("verify_zk accepts the forgery").into_obligations();
    assert_eq!(pending.len(), 1, "only the undischarged mldsa_perm obligation stands between the proof and acceptance");
}

/// The same forger, two different `c_tilde`: the forged signature is not even unique, so nothing
/// about the accepted proof is tied to a value the public key determines.
#[test]
fn forged_assignment_is_free_in_ctilde() {
    let pk = kat_pk();
    let m_prime = format_message(b"another unsigned message", b"").expect("context length");
    let st = Statement::for_message(&pk, &m_prime).expect("public key");
    let c = MlDsaCircuit::get();
    for seed in [1u8, 2, 3] {
        let a = c.assign(&st, &forged_choices(seed));
        assert!(a.closes, "seed {seed}");
        assert_eq!(c.violations(&a), Vec::<String>::new(), "seed {seed}");
    }
}
