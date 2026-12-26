// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg(feature = "silent-preonboard")]

use dsig_mldsa::{ml_dsa_keygen_from_seed, MlDsaLevel};
use dsig_realcrypto::mlkem1024::MlKem1024DecapsKey;
use oblivious_naming::principal_pin;

fn billing_pin(seed: u8) -> [u8; 32] {
    let (public, _) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[seed; 32]);
    principal_pin(&public)
}

#[test]
fn preonboarding_claim_binds_the_billing_principal_and_reply_key() {
    use oblivious_naming::silent_preonboard::{
        DeterministicFactVerifier, ModeEClaimRequest, SilentPreOnboardError, SilentPreOnboardPolicy, WebOrigin,
    };
    use pqtr_core::Slot;
    use pqtr_sched::{Kind, Tag};

    let policy = SilentPreOnboardPolicy::new(WebOrigin::Domain("example.org".into()), "alice", [1; 32]).unwrap();
    let slot = Tag::new(Kind::OwnChain, Slot { chain_id: 1, epoch: 7, round: 8, outcome: 0 });
    let pin = billing_pin(9);
    let reply = MlKem1024DecapsKey::keygen_from_seed(&[2; 32], &[3; 32]);
    let claim = ModeEClaimRequest::build([4; 32], 0, slot, &policy, *reply.encapsulation_key(), pin).unwrap();
    // The notary authorizes the original request only. The proof bytes have fresh prover coins.
    assert_eq!(claim.zk_witness.notary_fact_digest, policy.derive_notary_fact_digest(&claim.claim_nullifier, &pin));
    let verifier = DeterministicFactVerifier::new([claim.authorization_digest()]);
    claim.verify_mode_e_claim(&verifier).unwrap();

    let another = MlKem1024DecapsKey::keygen_from_seed(&[5; 32], &[6; 32]);
    let wrong_key = ModeEClaimRequest { ek_r: *another.encapsulation_key(), ..claim.clone() };
    assert_eq!(wrong_key.verify_mode_e_claim(&verifier), Err(SilentPreOnboardError::ClaimNullifierMismatch));
    // The proof binds the request context independently of the notary check.
    let replay = ModeEClaimRequest { incarnation: 1, ..claim.clone() };
    replay.validate_well_formed().unwrap();
    assert!(matches!(replay.verify_policy_proof(), Err(SilentPreOnboardError::PolicyProofRejected(_))));

    let other_pin = billing_pin(7);
    let substituted = ModeEClaimRequest { new_principal_pin: other_pin, ..claim.clone() };
    substituted.validate_well_formed().unwrap();
    assert!(matches!(substituted.verify_policy_proof(), Err(SilentPreOnboardError::PolicyProofRejected(_))));

    // A fresh, valid proof for a different principal still needs its own authorization.
    let redirected = ModeEClaimRequest::build(claim.gate_key, 0, slot, &policy, claim.ek_r, other_pin).unwrap();
    redirected.verify_policy_proof().unwrap();
    assert_eq!(redirected.claim_nullifier, claim.claim_nullifier);
    assert!(matches!(redirected.verify_mode_e_claim(&verifier), Err(SilentPreOnboardError::PolicyProofRejected(_))));
}
