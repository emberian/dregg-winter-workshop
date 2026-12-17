//! Delegation experiment. Bushel checks capability turns in a local Lair.
//! The observer can recommend collection on one lease. Only the controller
//! holds the pending request and reserves an attempt, with no transaction.
#[path = "support/observer.rs"]
mod observer;

use dreggference_sdk::{
    delegated_watch::{
        DelegatedWatch as Controller, WatchTime, OBSERVE as READ, REQUEST_COLLECTION as SCHEDULE,
    },
    dreggfi_router::{ChainDomain, ChainShieldedPool, DreggFiClientWallet},
    service_watch::{PayerEvidence, ServiceWatch, SettlementStatus, WatchAction},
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

    delegate(&mut host, &sender, Target::index(TARGET.bushel, TARGET.instance.as_index().unwrap() + 1), both, 499);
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
    let status = control.progress(&host, &pool, now(410), None).unwrap();
    assert_eq!(status.settlement, SettlementStatus::ConsumedUnknown);
    assert_eq!(status.payout_matches_attempt(), None);
    assert!(status.pending.is_none());
}

/// A cumulative DTIK is real payment evidence. The local Pool5 mirror and
/// identities are fixtures. Both recipients verify their own D12 outputs.
#[test]
fn delegated_watch_durable_request_to_two_wallets() {
    use dreggference_sdk::{
        delegated_watch::CollectionLimits, dreggfi_router::seal_dreggfi_joinsplit_memo,
    };
    use dreggference_wire::{
        pool5_discovery::TREE_POOL5_L1,
        pool5_joinsplit::pool5_joinsplit_memo_hash,
        pool5_payword::{
            pool5_payword_binding, prove_pool5_payword_settle_os, Pool5PayWordSettleWitness,
            PAYWORD_SETTLE_MODE_TICKS, POOL5_PAYWORD_DEFAULT_MAX_STEPS,
        },
    };
    use dsig_solana_wire::pcs::SolanaSecurityTier;

    let (mut host, sender) = setup();
    let auth = authority(&host);
    let ops = (1 << READ) | (1 << SCHEDULE);
    delegate(&mut host, &sender, TARGET, ops, 90);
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
    let wallet = |id| DreggFiClientWallet::from_webauthn_prf([id; 32], None).unwrap();
    let [worker, buyer] = [11, 12].map(wallet);
    let mut payer = ShieldedPayWordPayer::new(
        [4; 32],
        scope,
        5,
        2,
        500,
        worker.owner_root(),
        buyer.owner_root(),
    )
    .unwrap();
    let terms = *payer.terms();
    let (asset, secret, salt) = ([6; 32], [7; 32], [1; 24]);
    let note = terms.channel_note(asset, 10, &secret, salt);
    pool.deposit_note(note).unwrap();
    let watch = ServiceWatch::new(&pool, scope, terms, &note, 0, &secret, 400).unwrap();
    let controller_key = wallet(57).descriptor();
    let controller = FaceIdPrfCustody::from_prf_secret([57; 32]).unwrap();
    let recipient = wallet(55).descriptor();
    let mut control = Controller::new(watch, auth, recipient.clone()).unwrap();
    let payment = payer.issue_tick(3).unwrap();
    control.accept(&payment.to_wire_bytes()).unwrap();
    let time = WatchTime {
        grant_era: 80,
        pool_slot: 410,
    };
    let bounds = CollectionLimits {
        max_earnings: 6,
        last_pool_slot: 412,
    };
    // Invalid terms fail before invoking storage or exposing an observation.
    for limits in [
        CollectionLimits {
            max_earnings: 5,
            ..bounds
        },
        CollectionLimits {
            last_pool_slot: 409,
            ..bounds
        },
    ] {
        assert!(control
            .observe_durable(
                &host,
                &pool,
                time,
                limits,
                &controller_key,
                |_, _, _| -> Result<(), String> { panic!("out-of-bounds handoff") }
            )
            .is_err());
    }
    // Store the encrypted outgoing record and the private controller
    // checkpoint together. The test retains the head independently in the
    // caller. No complete record is visible until its file is synced.
    use panzk_passkey::prf_custody::NoteDiscoveryEnvelope;
    use std::{fs, io::Write};
    let dir = std::env::temp_dir().join(format!(
        "watch-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        builder.mode(0o700);
    }
    builder.create(&dir).unwrap();
    let durable = dir.join("outbox");
    let head = control
        .observe_durable(
            &host,
            &pool,
            time,
            bounds,
            &controller_key,
            |o, bytes, head| {
                let temp = dir.join("candidate");
                let persist = || -> std::io::Result<()> {
                    let mut file = fs::File::create_new(&temp)?;
                    file.write_all(&o.pin)?;
                    file.write_all(&o.capability)?;
                    file.write_all(&o.encrypted)?;
                    file.write_all(&bytes)?;
                    file.sync_all()?;
                    drop(file);
                    fs::rename(&temp, &durable)?;
                    #[cfg(unix)]
                    fs::File::open(&dir)?.sync_all()?;
                    Ok(())
                };
                persist().map_err(|e| e.to_string())?;
                Ok(head)
            },
        )
        .unwrap();
    drop(control);
    // Recover from the independent head and the one persisted object.
    let outbox = fs::read(&durable).unwrap();
    fs::remove_file(&durable).unwrap();
    fs::remove_dir(&dir).unwrap();
    let pin: [u8; 32] = outbox[..32].try_into().unwrap();
    let cap: [u8; 50] = outbox[32..82].try_into().unwrap();
    let (wire, bytes) = outbox[82..].split_at(NoteDiscoveryEnvelope::STANDARD_BUCKET_WIRE_BYTES);
    let holder = FaceIdPrfCustody::from_prf_secret([55; 32]).unwrap();
    let mut remote = ServiceWatch::resume(&pool, 411, terms, &holder, wire, pin).unwrap();
    let expected = WatchAction::Collect {
        ticks: 3,
        amount: 6,
    };
    assert_eq!(remote.plan(&pool, 411).unwrap(), expected);
    let tag = sender
        .tag(WATCHER, &auth.collection_message(&cap, &pin))
        .unwrap();
    drop(remote);
    let reopen = |slot| {
        Controller::restore(
            &pool,
            slot,
            terms,
            &controller,
            auth,
            recipient.clone(),
            bytes,
            head,
        )
        .unwrap()
    };
    let mut late = reopen(413);
    let after = WatchTime {
        grant_era: 81,
        pool_slot: 413,
    };
    assert!(late.schedule(&mut host, &pool, after, &tag).is_err());
    assert_eq!(late.plan(&pool, 413).unwrap(), expected);

    let mut control = reopen(411);
    assert!(control
        .schedule(
            &mut host,
            &pool,
            WatchTime {
                grant_era: 79,
                pool_slot: 411
            },
            &tag
        )
        .is_err());
    assert!(control
        .observe_durable(
            &host,
            &pool,
            WatchTime {
                pool_slot: 411,
                ..time
            },
            bounds,
            &controller_key,
            |_, _, _| Err::<(), _>("cannot commit".into())
        )
        .is_err());
    let deadline = WatchTime {
        grant_era: 90,
        pool_slot: 412,
    };
    // A cancellation consumes the exact unanswered request only. This
    // alternate run starts with the same committed observation.
    let mut cancelled = reopen(411);
    assert!(cancelled.cancel_pending([0; 32]).is_err());
    cancelled.cancel_pending(pin).unwrap();
    let (cancel_bytes, cancel_head) = cancelled.checkpoint(&controller_key).unwrap();
    drop(cancelled);
    let mut cancelled = Controller::restore(
        &pool,
        411,
        terms,
        &controller,
        auth,
        recipient.clone(),
        &cancel_bytes,
        cancel_head,
    )
    .unwrap();
    assert!(cancelled
        .schedule(&mut host, &pool, deadline, &tag)
        .is_err());
    let status = cancelled.progress(&host, &pool, deadline, None).unwrap();
    assert_eq!(status.last_cancelled, Some(pin));
    assert_eq!(status.pending, None);
    assert_eq!(status.last_attempt, None);
    assert_eq!(status.verified_ticks, 3);
    assert_eq!(status.settlement, SettlementStatus::Unspent);
    assert_eq!(cancelled.plan(&pool, 412).unwrap(), expected);

    // No external job is permitted on a failed durable reservation.
    assert!(reopen(411)
        .schedule_durable(
            &mut host,
            &pool,
            deadline,
            &tag,
            &controller_key,
            |_, _, _| Err("storage unavailable".into())
        )
        .is_err());
    let mut committed = None;
    let (control, attempt) = control
        .schedule_durable(
            &mut host,
            &pool,
            deadline,
            &tag,
            &controller_key,
            |a, b, h| {
                committed = Some((a, b, h));
                Ok(())
            },
        )
        .unwrap();
    drop(control);
    let (persisted, submitted, latest) = committed.unwrap();
    assert_eq!(attempt, persisted);
    assert_eq!(attempt.request_id, auth.collection_message(&cap, &pin));
    assert_eq!((attempt.grant_era, attempt.pool_slot), (90, 412));
    let mut changed = submitted.clone();
    *changed.last_mut().unwrap() ^= 1;
    assert!(Controller::restore(
        &pool,
        412,
        terms,
        &controller,
        auth,
        recipient.clone(),
        &changed,
        latest
    )
    .is_err());
    let mut control = Controller::restore(
        &pool,
        412,
        terms,
        &controller,
        auth,
        recipient.clone(),
        &submitted,
        latest,
    )
    .unwrap();
    assert_eq!(control.plan(&pool, 412).unwrap(), WatchAction::Recheck);
    assert!(control.schedule(&mut host, &pool, deadline, &tag).is_err());

    assert!(control.cancel_pending(pin).is_err());
    let lost = control.progress(&host, &pool, deadline, None).unwrap();
    assert_eq!(lost.last_attempt, Some(attempt));
    assert_eq!(lost.payout_matches_attempt(), None);
    assert_eq!(lost.settlement, SettlementStatus::Unspent);
    drop(control);
    // The controller's decision is only a trigger. The worker separately
    // supplies its own spend authority, payment word and current opening.
    let (ticks, amount) = (attempt.ticks, attempt.amount);
    assert_eq!(ticks, payment.tick);
    let notes = [
        terms.payee_proceeds_note(asset, amount, [2; 24]),
        terms.payer_refund_note(asset, 10 - amount, salt),
    ];
    let frames = [worker.descriptor(), buyer.descriptor()]
        .iter()
        .enumerate()
        .map(|(i, r)| {
            seal_dreggfi_joinsplit_memo(r, &scope, &notes, TREE_POOL5_L1, i as u8).unwrap()
        })
        .collect::<Vec<_>>();
    let memo = pool5_joinsplit_memo_hash(&[&frames[0], &frames[1]]);
    let payout = FaceIdPrfCustody::from_prf_secret([11; 32]).unwrap();
    let witness = Pool5PayWordSettleWitness {
        depth: POOL5_QUAD_DEPTH,
        max_steps: POOL5_PAYWORD_DEFAULT_MAX_STEPS,
        pool_root: pool.current_root(),
        pool_scope: scope,
        asset_id: asset,
        deposit_amt: 10,
        salt_in: salt,
        leaf_idx: 0,
        chan_secret: secret,
        terms,
        path: pool.tree().opening(0).unwrap().0,
        k: ticks.into(),
        tick_preimage: payment.preimage,
        payee_salt: notes[0].salt,
        auth_sk: *payout.sk_spend(),
        auth_guardian_policy_root: [0; 32],
        binding: pool5_payword_binding(
            &[2; 32],
            &[3; 32],
            &scope,
            500,
            PAYWORD_SETTLE_MODE_TICKS,
            &[79; 32],
            &[80; 32],
            &memo,
        ),
    };
    let tier = SolanaSecurityTier::Everyday80;
    let (statement, proof) = prove_pool5_payword_settle_os(&witness, tier).unwrap();
    let settle = |p: &mut ChainShieldedPool| {
        p.settle_payword(
            &statement,
            &proof,
            tier,
            412,
            [79; 32],
            [80; 32],
            frames.clone(),
        )
    };
    let mut timeout_pool = pool.clone();
    assert_eq!(settle(&mut pool).unwrap(), (1, 2));
    assert!(settle(&mut pool).is_err());
    // Lose the reply. Reopen only after the grant has expired. No fresh
    // authorization is available, but the controller can still reconcile.
    let recovered = |pool: &ChainShieldedPool, slot| {
        Controller::restore(
            pool,
            slot,
            terms,
            &controller,
            auth,
            recipient.clone(),
            &submitted,
            latest,
        )
        .unwrap()
    };
    let mut control = recovered(&pool, 413);
    let expired = WatchTime {
        grant_era: 91,
        pool_slot: 413,
    };
    assert!(control.observe(&host, &pool, expired, |_| Ok(())).is_err());
    assert!(control.schedule(&mut host, &pool, expired, &tag).is_err());
    let bare = control.progress(&host, &pool, expired, None).unwrap();
    assert_eq!(bare.last_attempt, Some(attempt));
    assert_eq!(bare.settlement, SettlementStatus::ConsumedUnknown);
    assert_eq!(bare.payout_matches_attempt(), None);
    let evidence = || PayerEvidence {
        wallet: &buyer,
        channel: &note,
        secret: &secret,
    };
    assert!(control
        .progress(
            &host,
            &pool,
            expired,
            Some(PayerEvidence {
                wallet: &worker,
                ..evidence()
            })
        )
        .is_err());
    assert!(control
        .progress(
            &host,
            &pool,
            expired,
            Some(PayerEvidence {
                secret: &[0; 32],
                ..evidence()
            })
        )
        .is_err());
    let applied = control
        .progress(&host, &pool, expired, Some(evidence()))
        .unwrap();
    assert_eq!(
        applied.settlement,
        SettlementStatus::Applied {
            ticks: 3,
            paid: 6,
            refunded: 4,
            refund_spent: false
        }
    );
    assert_eq!(applied.payout_matches_attempt(), Some(true));
    assert_eq!(
        control
            .progress(&host, &pool, expired, Some(evidence()))
            .unwrap(),
        applied
    );
    assert_eq!(control.plan(&pool, 413).unwrap(), WatchAction::Closed);
    let commitments = [statement.payee_proceeds_cm, statement.payer_refund_cm];
    for (i, w) in [wallet(11), wallet(12)].iter().enumerate() {
        let found = w
            .scan_joinsplit_memos(
                &scope,
                TREE_POOL5_L1,
                &pool.current_root(),
                1,
                &commitments,
                [
                    &pool.tree().opening(1).unwrap().0,
                    &pool.tree().opening(2).unwrap().0,
                ],
                &memo,
                [&frames[0], &frames[1]],
            )
            .unwrap();
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].note, notes[i]);
    }

    // A second branch from the same unspent snapshot loses the race to
    // timeout. The same submitted record must report the other outcome.
    use dreggference_sdk::dreggfi_router::seal_dreggfi_discovery_memo;
    use dreggference_wire::pool5_payword::PAYWORD_SETTLE_MODE_REFUND;
    let refund = terms.payer_refund_note(asset, 10, salt);
    let desc = buyer.descriptor();
    let envelope =
        seal_dreggfi_discovery_memo(&desc.ek_1024, &desc.dir_id, &scope, &refund, 1, &[]).unwrap();
    let memo = pool5_joinsplit_memo_hash(&[&envelope]);
    let payer_auth = FaceIdPrfCustody::from_prf_secret([12; 32]).unwrap();
    let mut timeout = witness;
    timeout.k = 0;
    timeout.tick_preimage = terms.pay_root;
    timeout.auth_sk = *payer_auth.sk_spend();
    timeout.binding = pool5_payword_binding(
        &[2; 32],
        &[3; 32],
        &scope,
        500,
        PAYWORD_SETTLE_MODE_REFUND,
        &[79; 32],
        &[80; 32],
        &memo,
    );
    let (expired_statement, expired_proof) = prove_pool5_payword_settle_os(&timeout, tier).unwrap();
    assert_eq!(expired_statement.nf, statement.nf);
    assert_eq!(
        timeout_pool
            .settle_payword(
                &expired_statement,
                &expired_proof,
                tier,
                500,
                [79; 32],
                [80; 32],
                vec![envelope]
            )
            .unwrap(),
        (1, 1)
    );
    assert!(settle(&mut timeout_pool).is_err());
    let mut recovered_timeout = recovered(&timeout_pool, 501);
    let status = recovered_timeout
        .progress(
            &host,
            &timeout_pool,
            WatchTime {
                grant_era: 92,
                pool_slot: 501,
            },
            Some(evidence()),
        )
        .unwrap();
    assert_eq!(status.last_attempt, Some(attempt));
    assert_eq!(
        status.settlement,
        SettlementStatus::Applied {
            ticks: 0,
            paid: 0,
            refunded: 10,
            refund_spent: false
        }
    );
    assert_eq!(status.payout_matches_attempt(), Some(false));
}
