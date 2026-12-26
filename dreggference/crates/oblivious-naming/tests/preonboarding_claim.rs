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
    use ml_dsa::{ExpandedSigningKey, MlDsa65, Seed, B32};
    use oblivious_naming::silent_preonboard::{
        derive_ek_r_digest, ModeEClaimRequest, NotaryFactVerifier, SilentPreOnboardAnchor,
        SilentPreOnboardError, SilentPreOnboardPolicy, WebOrigin, PREONBOARD_FACT_TAG,
    };
    use pqtr_core::Slot;
    use pqtr_sched::{Kind, Tag};

    let policy =
        SilentPreOnboardPolicy::new(WebOrigin::Domain("example.org".into()), "alice", [1; 32]).unwrap();
    let slot = Tag::new(
        Kind::OwnChain,
        Slot {
            chain_id: 1,
            epoch: 7,
            round: 8,
            outcome: 0,
        },
    );
    let pin = billing_pin(9);
    let reply = MlKem1024DecapsKey::keygen_from_seed(&[2; 32], &[3; 32]);
    let anchor = SilentPreOnboardAnchor {
        slot_tag: slot,
        claim_policy_commit: policy.claim_policy_commit(),
        ct_da_digest: [0x12; 32],
        drgpool5_note_cm: [0x34; 32],
        value: 100,
    };
    let mut claim =
        ModeEClaimRequest::build([4; 32], 0, &anchor, &policy, *reply.encapsulation_key(), pin).unwrap();
    // The notary authorizes the original request only. The proof bytes have fresh prover coins.
    let fact = policy.derive_notary_fact_digest(
        &claim.claim_nullifier,
        &pin,
        &derive_ek_r_digest(reply.encapsulation_key()),
    );
    assert_eq!(claim.zk_witness.notary_fact_digest, fact);
    let sk = ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from([0x76; 32]));
    let verifier = NotaryFactVerifier::new(sk.verifying_key().encode().to_vec()).unwrap();
    let message = dsig_realcrypto::mldsa65::format_message(&fact, PREONBOARD_FACT_TAG).unwrap();
    claim.zk_witness.notary_signature = sk
        .sign_internal(&[&message], &B32::from([7; 32]))
        .encode()
        .to_vec();
    claim.verify_mode_e_claim(&verifier).unwrap();

    let another = MlKem1024DecapsKey::keygen_from_seed(&[5; 32], &[6; 32]);
    let wrong_key = ModeEClaimRequest {
        ek_r: *another.encapsulation_key(),
        ..claim.clone()
    };
    wrong_key.validate_well_formed().unwrap();
    assert!(matches!(
        wrong_key.verify_mode_e_claim(&verifier),
        Err(SilentPreOnboardError::PolicyProofRejected(_))
    ));
    // The proof binds the request context independently of the notary check.
    let replay = ModeEClaimRequest {
        incarnation: 1,
        ..claim.clone()
    };
    assert_eq!(
        replay.validate_well_formed(),
        Err(SilentPreOnboardError::ClaimNullifierMismatch)
    );

    let other_pin = billing_pin(7);
    let substituted = ModeEClaimRequest {
        new_principal_pin: other_pin,
        ..claim.clone()
    };
    substituted.validate_well_formed().unwrap();
    assert!(matches!(
        substituted.verify_policy_proof(),
        Err(SilentPreOnboardError::PolicyProofRejected(_))
    ));

    // A fresh, valid proof for a different principal still needs its own authorization.
    let mut redirected =
        ModeEClaimRequest::build(claim.gate_key, 0, &anchor, &policy, claim.ek_r, other_pin).unwrap();
    redirected.zk_witness.notary_signature = claim.zk_witness.notary_signature.clone();
    redirected.verify_policy_proof().unwrap();
    assert_eq!(redirected.claim_nullifier, claim.claim_nullifier);
    assert!(matches!(
        redirected.verify_mode_e_claim(&verifier),
        Err(SilentPreOnboardError::PolicyProofRejected(_))
    ));
}
