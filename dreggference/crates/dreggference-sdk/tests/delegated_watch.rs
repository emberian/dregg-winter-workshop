//! Delegation experiment. Bushel checks capability turns in a local Lair.
//! The observer can recommend collection on one lease. Only the controller
//! holds the pending request and reserves an attempt, with no transaction.
#[path = "support/observer.rs"]
mod observer;

use dreggference_sdk::{
    delegated_watch::{
        DelegatedWatch as Controller, OBSERVE as READ, REQUEST_COLLECTION as SCHEDULE,
    },
    dreggfi_router::{ChainDomain, ChainShieldedPool, DreggFiClientWallet},
    service_watch::{ServiceWatch, WatchAction},
};
use dreggference_wire::{
    pool5::{pool5_nullifier, POOL5_QUAD_DEPTH},
    pool5_payword::{Pool5PayWordChannelTerms, ShieldedPayWordPayer},
};
use panzk_passkey::prf_custody::FaceIdPrfCustody;
use panzk_zkvm::bushel_host::{CapTurn, MacKeyring};
#[path = "support/watch_authority.rs"]
mod watch_authority;
use watch_authority::*;

fn reply(
    host: &Host,
    sender: &MacKeyring,
    control: &mut Controller,
    pool: &ChainShieldedPool,
    terms: Pool5PayWordChannelTerms,
    era: u64,
) -> Vec<u8> {
    control
        .observe(host, pool, now(era), |obs| {
            // The controller supplies the pin independently of the encrypted record.
            let custody = FaceIdPrfCustody::from_prf_secret([55; 32]).unwrap();
            let mut remote =
                ServiceWatch::resume(pool, era, terms, &custody, &obs.encrypted, obs.pin).unwrap();
            assert!(matches!(
                remote.plan(pool, era),
                Ok(WatchAction::Collect { .. })
            ));
            Ok(sender
                .tag(
                    WATCHER,
                    &authority(host).collection_message(&obs.capability, &obs.pin),
                )
                .unwrap())
        })
        .unwrap()
}

#[test]
fn delegated_watch_rechecks_authority_and_earnings_before_scheduling() {
    let (mut host, sender) = setup();
    let mut pool = ChainShieldedPool::new(
        ChainDomain::Solana {
            cluster_genesis: [1; 32],
            program_id: [2; 32],
            pool_id: [3; 32],
        },
        POOL5_QUAD_DEPTH,
    )
    .unwrap();
    let scope = pool.pool_scope();
    let mut payer = ShieldedPayWordPayer::new([4; 32], scope, 5, 2, 500, [9; 32], [8; 32]).unwrap();
    let terms = *payer.terms();
    let secret = [7; 32];
    let asset = [6; 32];
    let note = terms.channel_note(asset, 10, &secret, [1; 24]);
    pool.deposit_note(note).unwrap();
    let nf = pool5_nullifier(&terms.channel_key(&secret), &note.commitment(), 0, &scope);
    let mut control = Controller::new(
        ServiceWatch::new(&pool, scope, terms, &note, 0, &secret, 400).unwrap(),
        authority(&host),
        DreggFiClientWallet::from_webauthn_prf([55; 32], None)
            .unwrap()
            .descriptor(),
    )
    .unwrap();
    control
        .accept(&payer.issue_tick(2).unwrap().to_wire_bytes())
        .unwrap();
    let revoke = CapTurn::Revoke { slot: 0 };
    let both = (1 << READ) | (1 << SCHEDULE);

    delegate(&mut host, &sender, (TARGET.0, TARGET.1 + 1), both, 499);
    assert!(control.observe(&host, &pool, now(400), |_| Ok(())).is_err());
    turn(&mut host, &sender, revoke.clone());
    delegate(&mut host, &sender, TARGET, 1 << READ, 499);
    let read_only = reply(&host, &sender, &mut control, &pool, terms, 401);
    assert!(control
        .schedule(&mut host, &pool, now(401), &read_only)
        .is_err());
    turn(&mut host, &sender, revoke.clone());
    delegate(&mut host, &sender, TARGET, both, 402);
    let expired = reply(&host, &sender, &mut control, &pool, terms, 402);
    assert!(control
        .schedule(&mut host, &pool, now(403), &expired)
        .is_err());
    turn(&mut host, &sender, revoke.clone());

    delegate(&mut host, &sender, TARGET, both, 499);
    let original = host.caps().slot(WATCHER, SLOT).unwrap().clone();
    let old = reply(&host, &sender, &mut control, &pool, terms, 404);
    turn(&mut host, &sender, revoke);
    assert!(control.schedule(&mut host, &pool, now(405), &old).is_err());
    delegate(&mut host, &sender, TARGET, both, 499);
    // Same actor, slot, object and grant fields. Only the derivation changed.
    let replacement = host.caps().slot(WATCHER, SLOT).unwrap();
    assert_eq!(replacement.grant, original.grant);
    assert_ne!(replacement.id, original.id);
    assert!(host.verify_log());
    assert!(control.schedule(&mut host, &pool, now(405), &old).is_err());
    let stale = reply(&host, &sender, &mut control, &pool, terms, 406);
    control
        .accept(&payer.issue_tick(3).unwrap().to_wire_bytes())
        .unwrap();
    assert!(control
        .schedule(&mut host, &pool, now(407), &stale)
        .is_err());
    let live = reply(&host, &sender, &mut control, &pool, terms, 408);
    assert!(control
        .schedule(&mut host, &pool, now(408), &stale)
        .is_err());
    // Failed replacement must not invalidate a signed, published recommendation.
    let mut failed_tag = Vec::new();
    let failed = control.observe(&host, &pool, now(408), |obs| {
        failed_tag = sender
            .tag(
                WATCHER,
                &authority(&host).collection_message(&obs.capability, &obs.pin),
            )
            .unwrap();
        Err::<(), _>("courier unavailable".to_string())
    });
    assert!(failed.is_err());
    assert!(control
        .schedule(&mut host, &pool, now(408), &failed_tag)
        .is_err());
    let controller = DreggFiClientWallet::from_webauthn_prf([57; 32], None)
        .unwrap()
        .descriptor();
    let custody = FaceIdPrfCustody::from_prf_secret([57; 32]).unwrap();
    let recipient = DreggFiClientWallet::from_webauthn_prf([55; 32], None)
        .unwrap()
        .descriptor();
    let (before, head) = control.checkpoint(&controller).unwrap();
    drop(control);
    let auth = authority(&host);
    let reopen = |bytes: &[u8], pin| {
        Controller::restore(
            &pool,
            408,
            terms,
            &custody,
            auth,
            recipient.clone(),
            bytes,
            pin,
        )
    };
    let mut control = reopen(&before, head).unwrap();
    let mut other = observer::observer(408).bushel.with_host_id([88; 32]);
    assert_eq!(
        control
            .schedule(&mut other, &pool, now(408), &live)
            .unwrap_err(),
        "different watch host"
    );
    let mut changed = live.clone();
    changed[0] ^= 1;
    assert!(control
        .schedule(&mut host, &pool, now(408), &changed)
        .is_err());
    assert_eq!(
        control.schedule(&mut host, &pool, now(408), &live),
        Ok(WatchAction::Collect {
            ticks: 3,
            amount: 6
        })
    );
    let (after, latest) = control.checkpoint(&controller).unwrap();
    drop(control);
    assert!(reopen(&before, latest).is_err());
    let mut control = reopen(&after, latest).unwrap();
    assert!(control.schedule(&mut host, &pool, now(408), &live).is_err());
    assert_eq!(control.plan(&pool, 408).unwrap(), WatchAction::Recheck);
    assert!(!pool.is_nullifier_spent(&nf));
    let retry = reply(&host, &sender, &mut control, &pool, terms, 409);
    // Another observer only knows that the channel was consumed. No
    // credited output is assumed from the nullifier alone.
    pool.consume_coreceipt_note(&pool.current_root(), nf, &asset, 0, None)
        .unwrap();
    assert!(control
        .schedule(&mut host, &pool, now(410), &retry)
        .is_err());
    assert_eq!(control.plan(&pool, 410).unwrap(), WatchAction::Closed);
}
