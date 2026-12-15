#[path = "support/capability_directory.rs"]
mod routes;
use dreggference_sdk::capability_directory::{Endorsement, RouteError, RoutePolicy, SolverService};
use dreggference_wire::interchain::CrossChainCoReceiptTerms;
use panzk_passkey::prf_custody::{FaceIdPrfCustody, NoteDiscoveryEnvelope};
use panzk_zkvm::bushel_host::CapTurn;
use qsag_cred::{ml_dsa_keygen_from_seed, MlDsaLevel};
use routes::{contact, Fixture, SERVICE};

#[test]
fn only_a_current_named_solver_can_endorse_an_order() {
    let terms = CrossChainCoReceiptTerms {
        origin_chain_scope: [1; 32],
        target_chain_scope: [2; 32],
        origin_nullifier: [3; 32],
        sell_asset: [4; 32],
        sell_amount: 102,
        buy_asset: [5; 32],
        min_buy_amount: 80,
        receive_precommit: [6; 32],
        owner_root: [7; 32],
        target_proceeds_cm: [8; 32],
        expiry_timestamp: 500,
        drglink_bus_commit48: [9; 48],
        nonce: [10; 32],
    };
    let mut f = Fixture::new([[61; 20], [62; 20]]);
    let policy = RoutePolicy {
        service: SERVICE,
        terms: &terms,
        principal: 100,
        timestamp: 400,
        era: 20,
    };
    assert!(matches!(f.ask(policy, 0, 1), Err(RouteError::NoDelegation)));
    f.delegate(0);
    f.delegate(1);
    // A holder really has the grant. The untrusted route hint still
    // cannot substitute an arbitrary payout for the directory commitment.
    f.profiles[0].payout = [11; 20];
    assert!(matches!(f.ask(policy, 0, 1), Err(RouteError::WrongProfile)));
    f.profiles[0].payout = [61; 20];
    assert!(matches!(f.ask(policy, 0, 3), Err(RouteError::InvalidOrder)));
    let mut primary = f.ask(policy, 0, 1).unwrap();
    let mut backup = f.ask(policy, 1, 2).unwrap();
    let inbox = f.deliver(0, &mut primary);
    assert_eq!(
        inbox.len(),
        NoteDiscoveryEnvelope::STANDARD_BUCKET_WIRE_BYTES
    );
    assert!(primary.introduce(|_| true).is_err());
    let stranger = FaceIdPrfCustody::from_prf_secret([85; 32]).unwrap();
    assert!(Endorsement::open(
        &stranger,
        f.profiles[0],
        &inbox,
        f.host.bushel_host(),
        policy
    )
    .is_err());
    let a = f.reply(0, &inbox, policy, 1);
    let inbox = f.deliver(1, &mut backup);
    let b = f.reply(1, &inbox, policy, 2);
    let pair = [
        (&backup, contact(1), Some(b.as_slice())),
        (&primary, contact(0), Some(a.as_slice())),
    ];
    let selected = policy
        .select(f.host.bushel_host_mut(), &f.book, &f.root, pair)
        .unwrap();
    assert_eq!(selected.payout(), [61; 20]);
    assert_eq!(selected.fee(), 1);
    assert_eq!(selected.charge(), 101);
    assert_eq!(selected.terms().sell_amount, 101);
    let original_pin = selected.pin();
    // The cheaper solver disappears. Before a reservation the second
    // solver can endorse the same invoice through its independent grant.
    let fallback = policy
        .select(
            f.host.bushel_host_mut(),
            &f.book,
            &f.root,
            [(&primary, contact(0), None), pair[0]],
        )
        .unwrap();
    assert_eq!(fallback.payout(), [62; 20]);
    assert_ne!(fallback.pin(), original_pin);
    assert_eq!(fallback.fee(), 2);
    assert_eq!(fallback.charge(), 102);
    assert!(policy
        .select(
            f.host.bushel_host_mut(),
            &f.book,
            &f.root,
            [(&primary, contact(0), None), (&backup, contact(1), None)]
        )
        .is_err());
    assert!(policy
        .select(
            f.host.bushel_host_mut(),
            &f.book,
            &f.root,
            [(&primary, contact(0), Some(b.as_slice()))]
        )
        .is_err());

    // A fresh challenge does not change the local route identifier. It
    // needs a fresh response and cannot reuse the first introduction.
    let mut repeat = f.ask(policy, 0, 1).unwrap();
    assert!(repeat.introduce(|id| f.spent.insert(id)).is_err());
    assert!(policy
        .select(
            f.host.bushel_host_mut(),
            &f.book,
            &f.root,
            [(&repeat, contact(0), Some(a.as_slice()))]
        )
        .is_err());
    let renewed = f.reply(0, repeat.encrypted(), policy, 1);
    assert_eq!(
        policy
            .select(
                f.host.bushel_host_mut(),
                &f.book,
                &f.root,
                [(&repeat, contact(0), Some(renewed.as_slice()))]
            )
            .unwrap()
            .pin(),
        original_pin
    );

    let altered = CrossChainCoReceiptTerms {
        target_chain_scope: [22; 32],
        ..terms
    };
    let other = SolverService {
        target: (51, 18),
        ..SERVICE
    };
    let foreign = SolverService {
        host_id: [27; 32],
        ..SERVICE
    };
    for denied in [
        RoutePolicy {
            service: other,
            ..policy
        },
        RoutePolicy {
            service: foreign,
            ..policy
        },
        RoutePolicy {
            terms: &altered,
            ..policy
        },
        RoutePolicy {
            principal: 101,
            ..policy
        },
        RoutePolicy {
            timestamp: 501,
            ..policy
        },
        RoutePolicy {
            timestamp: 399,
            ..policy
        },
        RoutePolicy { era: 19, ..policy },
        RoutePolicy { era: 81, ..policy },
        RoutePolicy { era: 100, ..policy },
    ] {
        assert!(denied
            .select(f.host.bushel_host_mut(), &f.book, &f.root, pair)
            .is_err());
    }
    let mut next = f.root;
    next.epoch += 1;
    assert!(policy
        .select(f.host.bushel_host_mut(), &f.book, &next, pair)
        .is_err());
    let mut new_delivery = contact(0);
    new_delivery.dir_id = contact(1).dir_id;
    assert!(policy
        .select(
            f.host.bushel_host_mut(),
            &f.book,
            &f.root,
            [(&primary, new_delivery, Some(a.as_slice()))]
        )
        .is_err());
    let mut rotated = f.book.clone();
    rotated
        .confirm_owner_rotation("spruce", [96; 32], 1)
        .unwrap();
    assert!(policy
        .select(f.host.bushel_host_mut(), &rotated, &f.root, [pair[1]])
        .is_err());

    // Change the registered principal key while retaining the credential.
    let (new_key, _) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[87; 32]);
    f.host
        .bushel_host_mut()
        .authenticator_mut()
        .enroll(3, new_key.try_into().unwrap());
    assert!(policy
        .select(f.host.bushel_host_mut(), &f.book, &f.root, [pair[0]])
        .is_err());
    f.turn(CapTurn::Revoke { slot: 0 });
    assert!(policy
        .select(f.host.bushel_host_mut(), &f.book, &f.root, pair)
        .is_err());
    f.delegate(0);
    // Same object, holder, operation, slot and expiry. The derivation
    // has changed. Neither participant can accept the old challenge.
    let primary_keys = FaceIdPrfCustody::from_prf_secret([84; 32]).unwrap();
    assert!(matches!(
        Endorsement::open(
            &primary_keys,
            f.profiles[0],
            primary.encrypted(),
            f.host.bushel_host(),
            policy
        ),
        Err(RouteError::NoDelegation)
    ));
    assert!(policy
        .select(f.host.bushel_host_mut(), &f.book, &f.root, [pair[1]])
        .is_err());
    let replacement = f.ask(policy, 0, 1).unwrap();
    let current = f.reply(0, replacement.encrypted(), policy, 1);
    assert_ne!(
        policy
            .select(
                f.host.bushel_host_mut(),
                &f.book,
                &f.root,
                [(&replacement, contact(0), Some(current.as_slice()))]
            )
            .unwrap()
            .pin(),
        original_pin
    );
    assert!(f.host.bushel_host().verify_log());
}
