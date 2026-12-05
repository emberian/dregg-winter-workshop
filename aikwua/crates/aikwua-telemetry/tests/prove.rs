//! End-to-end hiding zero-knowledge cumulative state-chain proofs (`Everyday80` default and
//! `Standard128` reference), anti-rollback ledger chaining, and forgery rejection.

mod common;

use aikwua_telemetry::SecurityTier;
use aikwua_telemetry::state_chain::{
    EpochLedger, StateChainError, TransitionWitness, prove_epoch, verify_epoch,
};
use common::{Rng, TestFacility, compliant};
use dsig_field::Fp;

#[test]
fn multi_epoch_hiding_state_chain_proves_and_verifies_both_tiers() {
    assert_eq!(SecurityTier::default(), SecurityTier::Everyday80);

    let fac = TestFacility::new(7, 11);
    let mut rng = Rng(2026);
    let genesis = fac.genesis(&mut rng);
    let max_energy = 100_000u64;
    let max_high = 500u64;

    // 1. Default Everyday80 tier: 3-epoch hiding cumulative state chain S_0 -> S_1 -> S_2 -> S_3.
    let mut ledger80 =
        EpochLedger::new(7, fac.key.pk_leaf(), genesis.commit(), SecurityTier::Everyday80);
    let mut state = genesis.clone();
    let mut ep1_samples = Vec::new();
    let mut ep1_salt = [Fp::ZERO; 2];
    let mut bytes80 = 0usize;

    for ep in 1..=3u64 {
        let samples = compliant(&mut rng, 128);
        let next_salt = rng.salt();
        if ep == 1 {
            ep1_samples = samples.clone();
            ep1_salt = next_salt;
        }
        let hnonce = fac.diode.epoch_nonce_commit(7, ep);
        let tw = TransitionWitness {
            samples,
            prev_state: state,
            next_salt,
            meter_key: fac.key.clone(),
            host_nonce_commit: hnonce,
            max_total_energy: max_energy,
            max_total_high_links: max_high,
        };
        let (pub_stmt, next_state, proof, timings) =
            prove_epoch(&tw, SecurityTier::Everyday80, [ep as u8; 32]).expect("Everyday80 prove");
        if ep == 1 {
            bytes80 = proof.byte_len();
            // Cross-tier rejection: Everyday80 proof rejected by Standard128 verifier.
            assert!(
                verify_epoch(&pub_stmt, &proof, SecurityTier::Standard128).is_err(),
                "Everyday80 proof must fail Standard128 verifier"
            );
        }
        ledger80
            .verify_and_advance(&pub_stmt, &proof, hnonce)
            .expect("Everyday80 ledger advance");
        assert_eq!(ledger80.current_epoch, ep);
        assert_eq!(ledger80.current_state_commit, next_state.commit());

        // Anti-rollback: replaying the same epoch proof fails.
        assert!(matches!(
            ledger80.verify_and_advance(&pub_stmt, &proof, hnonce),
            Err(StateChainError::ChainMismatch(_))
        ));

        println!(
            "Everyday80 epoch {ep}: {} B, witness {:?}, prove {:?}",
            proof.byte_len(),
            timings.witness,
            timings.prove
        );
        state = next_state;
    }

    // 2. Reference Standard128 tier on epoch 1: strictly larger proof, cross-tier rejected.
    let hnonce1 = fac.diode.epoch_nonce_commit(7, 1);
    let tw128 = TransitionWitness {
        samples: ep1_samples,
        prev_state: genesis,
        next_salt: ep1_salt,
        meter_key: fac.key,
        host_nonce_commit: hnonce1,
        max_total_energy: max_energy,
        max_total_high_links: max_high,
    };
    let (pub128, _, proof128, timings128) =
        prove_epoch(&tw128, SecurityTier::Standard128, [0x28; 32]).expect("Standard128 prove");
    verify_epoch(&pub128, &proof128, SecurityTier::Standard128).expect("Standard128 verify");
    assert!(
        verify_epoch(&pub128, &proof128, SecurityTier::Everyday80).is_err(),
        "Standard128 proof must fail Everyday80 verifier"
    );
    let bytes128 = proof128.byte_len();
    assert!(
        bytes80 < bytes128,
        "Everyday80 ({bytes80} B) must be smaller than Standard128 ({bytes128} B)"
    );
    println!(
        "Standard128 epoch 1: {bytes128} B, witness {:?}, prove {:?}",
        timings128.witness, timings128.prove
    );
}

#[test]
fn forged_public_statement_fields_are_rejected_by_zk_verifier() {
    let fac = TestFacility::new(9, 21);
    let mut rng = Rng(777);
    let genesis = fac.genesis(&mut rng);
    let hnonce = fac.diode.epoch_nonce_commit(9, 1);
    let tw = TransitionWitness {
        samples: compliant(&mut rng, 128),
        prev_state: genesis,
        next_salt: rng.salt(),
        meter_key: fac.key,
        host_nonce_commit: hnonce,
        max_total_energy: 50_000,
        max_total_high_links: 256,
    };
    let (pub_stmt, _, proof, _) =
        prove_epoch(&tw, SecurityTier::Everyday80, [0x55; 32]).expect("honest prove");
    verify_epoch(&pub_stmt, &proof, SecurityTier::Everyday80).expect("honest verify");

    // Tampering any single public statement field is rejected by verify_epoch.
    let mut bad_epoch = pub_stmt.clone();
    bad_epoch.epoch += 1;
    assert!(verify_epoch(&bad_epoch, &proof, SecurityTier::Everyday80).is_err());

    let mut bad_prev = pub_stmt.clone();
    bad_prev.prev_state_commit[0] = bad_prev.prev_state_commit[0] + Fp::ONE;
    assert!(verify_epoch(&bad_prev, &proof, SecurityTier::Everyday80).is_err());

    let mut bad_next = pub_stmt.clone();
    bad_next.next_state_commit[0] = bad_next.next_state_commit[0] + Fp::ONE;
    assert!(verify_epoch(&bad_next, &proof, SecurityTier::Everyday80).is_err());

    let mut bad_nul = pub_stmt.clone();
    bad_nul.nullifier[0] = bad_nul.nullifier[0] + Fp::ONE;
    assert!(verify_epoch(&bad_nul, &proof, SecurityTier::Everyday80).is_err());

    let mut bad_hnonce = pub_stmt.clone();
    bad_hnonce.host_nonce_commit[0] = bad_hnonce.host_nonce_commit[0] + Fp::ONE;
    assert!(verify_epoch(&bad_hnonce, &proof, SecurityTier::Everyday80).is_err());

    let mut bad_attest = pub_stmt.clone();
    bad_attest.attestation_commit[0] = bad_attest.attestation_commit[0] + Fp::ONE;
    assert!(verify_epoch(&bad_attest, &proof, SecurityTier::Everyday80).is_err());

    let mut bad_pk = pub_stmt.clone();
    bad_pk.enrolled_pk_leaf[0] = bad_pk.enrolled_pk_leaf[0] + Fp::ONE;
    assert!(verify_epoch(&bad_pk, &proof, SecurityTier::Everyday80).is_err());

    let mut bad_cap = pub_stmt;
    bad_cap.max_total_energy -= 1;
    assert!(verify_epoch(&bad_cap, &proof, SecurityTier::Everyday80).is_err());
}
