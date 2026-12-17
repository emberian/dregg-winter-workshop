//! A valid issuer signature cannot replace the buyer's model and policy checks.
#[path = "../../../../../dreggference-sdk/tests/support/observer.rs"]
mod observer;

use super::super::{InferenceMeter, InferencePolicy, RegisteredWorkerCache, VrfServerCommitment};
use crate::{
    bonsai_engine::BonsaiModelState,
    paid_service::{config, PaidModel, REGISTERED},
    receipt_pq::ReceiptPqKey,
};
use dreggference_sdk::provider_market::workshop::BONSAI_PLAN;
use dreggference_wire::receipt::sha256;
use panzk_zkvm::{anchor_powercall::AnchorPortalHost, captp_vat::MembraneRegistry};
use std::{fs, path::PathBuf};

#[test]
#[ignore = "requires pinned DREGG_BONSAI_2B_GGUF"]
fn signed_receipt_refusals_preserve_one_powercall_and_one_payment() {
    dark_3pc_core::par::set_num_threads(2);
    let path = PathBuf::from(std::env::var_os("DREGG_BONSAI_2B_GGUF").unwrap());
    let model = PaidModel::load(&path).unwrap();
    let cfg = config();
    let owner = RegisteredWorkerCache::new(model.into_weights(), config(), REGISTERED);
    let verifier = owner.verifier(97).unwrap();
    let tmp = tempfile::tempdir().unwrap();
    let journal = tmp.path().join("buyer");
    let custody = [21; 32];
    let scope = [11; 32];
    let prompt = [760, 314];
    let temp = 65_536;
    let key = ReceiptPqKey::from_xi(&[8; 32]);
    let mut buyer = InferenceMeter::new(
        &verifier, &cfg, &prompt, temp, scope, 2, 3, 500, [43; 32], [42; 32], &journal, &custody,
    )
    .unwrap();
    assert_eq!(buyer.plan_digest(), BONSAI_PLAN);
    let terms = *buyer.terms();
    let lease = terms.app_tag();
    buyer.set_receipt(Some((*key.pk(), lease))).unwrap();

    let mut lair = observer::observer(400);
    let book = [47; 50];
    let mut registry = MembraneRegistry::new();
    registry.create_membrane(1, lair.lair_id, book).unwrap();
    let mut portal = AnchorPortalHost::new([61; 32], 400, 6, false).unwrap();
    let mut policy = InferencePolicy {
        lair: &mut lair,
        portal: &mut portal,
        registry: &registry,
        membrane: 1,
        constraint_book: book,
        publication: None,
    };
    let secret = [7; 32];
    let call = policy
        .request(&mut buyer, VrfServerCommitment::commit(&secret))
        .unwrap();
    let pending = fs::read(&journal).unwrap();
    let mut state = BonsaiModelState::new_for_model(owner.model(), cfg.chunk_buf_config());
    let (token, valid) = super::issue(
        &crate::paid_service::BONSAI_2B.pin(),
        owner.model(),
        &mut state,
        &prompt,
        buyer.chain(),
        temp,
        call.nonce(),
        secret,
        lease,
        &key,
    )
    .unwrap();
    drop(state);

    // The in-memory verifier consumes its pending challenge on every attempt.
    // Recover it only under the durable journal and this same controller nonce.
    let resume = || {
        let mut meter = InferenceMeter::resume(
            &verifier,
            &cfg,
            &prompt,
            temp,
            scope,
            terms,
            &journal,
            &custody,
            0,
            [0; 32],
            Some(call.nonce()),
        )
        .unwrap();
        meter.set_receipt(Some((*key.pk(), lease))).unwrap();
        meter
    };
    let saved_receipt = journal.with_extension("step-0.receipt");
    let wrong_secret = super::changed(&valid, &key, |r| r.server_nonce[0] ^= 1);
    let mut bad_key = valid.clone();
    *bad_key.last_mut().unwrap() ^= 1;
    for (response, reason) in [
        (bad_key, "wrong receipt signature"),
        (wrong_secret.clone(), "receipt draw commitment mismatch"),
        (
            super::changed(&valid, &key, |r| r.step += 1),
            "receipt lease, challenge or step mismatch",
        ),
        (
            super::changed(&valid, &key, |r| r.model[0] ^= 1),
            "receipt model mismatch",
        ),
        (
            super::changed(&valid, &key, |r| r.prompt[0] ^= 1),
            "receipt prompt mismatch",
        ),
        (
            super::changed(&valid, &key, |r| r.plan[0] ^= 1),
            "receipt model mismatch",
        ),
        (
            super::changed(&valid, &key, |r| r.boundaries[0] ^= 1),
            "receipt forward mismatch",
        ),
    ] {
        let err = policy
            .fulfill(&mut buyer, &call, response)
            .err()
            .expect("invalid receipt paid");
        assert!(
            err.to_string().contains(reason),
            "expected {reason}, got {err}"
        );
        assert_eq!(buyer.released(), 0);
        assert!(buyer.tokens().is_empty());
        assert!(buyer.issued_frame().is_none());
        assert!(!saved_receipt.exists());
        assert!(policy.checkpoint(&call).is_err());
        assert!(!policy.lair.soons.get(call.id()).unwrap().is_resolved());
        assert!(fs::read(&journal).unwrap() == pending);
        drop(buyer);
        buyer = resume();
    }

    // Lose the buyer after the portal resolves but before payment is durable.
    let err = policy
        .fulfill_recorded(&mut buyer, &call, valid.clone(), |_, _| {
            Err("interrupted before payment".into())
        })
        .err()
        .expect("payment escaped interrupted publication");
    assert!(err.to_string().contains("interrupted before payment"));
    assert_eq!(policy.checkpoint(&call).unwrap(), (1, sha256(&[&valid])));
    assert_eq!(buyer.released(), 0);
    assert!(fs::read(&journal).unwrap() == pending);
    drop(buyer);

    let mut buyer = resume();
    let (selected, frame) = policy.fulfill(&mut buyer, &call, valid.clone()).unwrap();
    assert_eq!((selected, frame.tick), (token, 1));
    assert_eq!(buyer.tokens(), &[token]);
    assert!(policy.fulfill(&mut buyer, &call, valid.clone()).is_err());
    assert_eq!(buyer.released(), 1);
    drop(buyer);
    assert!(fs::read(saved_receipt).unwrap() == valid);
    assert!(InferenceMeter::recover_payment(&journal, scope, terms, &wrong_secret).is_err());
    let (saved, same) = InferenceMeter::recover_payment(&journal, scope, terms, &valid).unwrap();
    assert_eq!(saved, token);
    assert!(same.to_wire_bytes() == frame.to_wire_bytes());
}
