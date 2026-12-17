//! A second, unrelated obligation remains open while the SOL order closes.
//! Test identities and a private local Pool5 ledger. No network or GPU.
use super::{home, policy, save, Closed};
use dreggference_sdk::{
    delegated_watch::{
        CollectionLimits, DelegatedWatch, WatchAuthority, WatchTime, OBSERVE, REQUEST_COLLECTION,
    },
    dreggfi_router::{ChainDomain, ChainShieldedPool, DreggFiClientWallet},
    personal::view::{Heads, Lease, ReturnView, ServiceHead},
    service_watch::{ServiceWatch, SettlementStatus, WatchAction},
    spine_vault::origin::{recovery::OriginWatch, OriginPolicy, RefundRule},
};
use dreggference_wire::{
    pool5::{pool5_nullifier, POOL5_QUAD_DEPTH},
    pool5_payword::{Pool5PayWordChannelTerms as Terms, ShieldedPayWordPayer},
    receipt::sha256,
};
use dsig_field::keccak::keccak256;
use panzk_passkey::prf_custody::FaceIdPrfCustody;
use panzk_zkvm::{
    bushel_host::{
        cap_turn_message, AuthGrant, BushelHost, CapTable, CapTurn, GrantScope, MacKeyring,
    },
    lair::continuation::{Outcome, Pin, Policy},
    wire::{WireReader, WireWriter},
};
use std::{fs, path::Path};

type Host = BushelHost<MacKeyring, Closed>;
const NOW: WatchTime = WatchTime {
    grant_era: 15,
    pool_slot: 410,
};
fn wallet(id: u8) -> DreggFiClientWallet {
    DreggFiClientWallet::from_webauthn_prf([id; 32], None).unwrap()
}
fn custody(id: u8) -> FaceIdPrfCustody {
    FaceIdPrfCustody::from_prf_secret([id; 32]).unwrap()
}
fn base(p: &Policy) -> Host {
    let id = sha256(&[b"lease/v1", &p.maker]);
    let mut host = home(p).bushel.with_host_id(id);
    host.authenticator_mut().enroll(2, [2; 32]);
    assert!(host.bind_pay_vaults(id));
    host
}
fn authority(host: &Host) -> WatchAuthority {
    WatchAuthority {
        host_id: *host.host_id(),
        owner: 1,
        holder: 2,
        slot: 3,
        target: dregg_authmesh::Target::index(71, 42),
    }
}
fn head(root: &Path) -> ServiceHead {
    let raw = fs::read(root.join("service-head")).unwrap();
    let mut r = WireReader::new(&raw).unwrap();
    let pins = ServiceHead {
        ledger: r.arr().unwrap(),
        grants: r.arr().unwrap(),
        controller: r.arr().unwrap(),
    };
    r.end().unwrap();
    pins
}

pub fn prepare(root: &Path) {
    let p = policy(root);
    let mut host = base(&p);
    let auth = authority(&host);
    host.authenticator_mut().enroll(1, [1; 32]);
    let route = AuthGrant {
        holder: 1,
        ops_mask: 0,
        cap: 0,
        ..AuthGrant::own(2)
    };
    assert!(host.install_cap_genesis(
        CapTable::genesis(&[(1, 0, AuthGrant::own(1)), (1, 1, route)]).unwrap()
    ));
    let action = CapTurn::Delegate {
        cap_slot: 0,
        via_slot: 1,
        dst_slot: auth.slot,
        child: AuthGrant {
            root: 1,
            holder: 2,
            scope: GrantScope::Object(71, dregg_authmesh::ObjectName::index(42)),
            ops_mask: (1 << OBSERVE) | (1 << REQUEST_COLLECTION),
            offset: 0,
            cap: 0,
            expiry_era: 20,
            caveats: vec![],
        },
    };
    let msg = host.signing_message(&cap_turn_message(1, 0, &action));
    let tag = host.authenticator_mut().tag(1, &msg).unwrap();
    host.cap_turn(1, 0, &action, &tag).unwrap();

    let mut pool = ChainShieldedPool::new(
        ChainDomain::Solana {
            cluster_genesis: [1; 32],
            program_id: [2; 32],
            pool_id: sha256(&[b"service fixture", &p.maker]),
        },
        POOL5_QUAD_DEPTH,
    )
    .unwrap();
    let scope = pool.pool_scope();
    let mut payer = ShieldedPayWordPayer::new(
        [4; 32],
        scope,
        5,
        2,
        500,
        wallet(11).owner_root(),
        wallet(12).owner_root(),
    )
    .unwrap();
    let terms = *payer.terms();
    let secret = [7; 32];
    let channel = terms.channel_note([6; 32], 10, &secret, [1; 24]);
    pool.deposit_note(channel).unwrap();
    let watch = ServiceWatch::new(&pool, scope, terms, &channel, 0, &secret, 400).unwrap();
    let mut control = DelegatedWatch::new(watch, auth, wallet(55).descriptor()).unwrap();
    let tick = payer.issue_tick(3).unwrap().to_wire_bytes();
    control.accept(&tick).unwrap();
    // Only the worker retains the preimage. Neither watcher nor controller
    // receives it in the restored service checkpoint.
    let worker = wallet(11).descriptor();
    let voucher = seal_note_discovery(&worker.ek_1024, &worker.dir_id, &tick)
        .unwrap()
        .encode()
        .unwrap();
    let (ledger, l) = pool.export_ledger().unwrap();
    let (grants, g) = host.export_checkpoint().unwrap();
    control
        .observe_durable(
            &host,
            &pool,
            WatchTime {
                grant_era: 10,
                pool_slot: 405,
            },
            CollectionLimits {
                max_earnings: 6,
                last_pool_slot: 412,
            },
            &wallet(57).descriptor(),
            |obs, watch, w| {
                let dir = root.join("service");
                fs::create_dir(&dir).unwrap();
                for (name, b) in [
                    ("ledger", &ledger),
                    ("grants", &grants),
                    ("watch", &watch),
                    ("ticket", &obs.encrypted),
                    ("worker", &voucher),
                ] {
                    save(&dir.join(name), b);
                }
                let mut data = WireWriter::new();
                data.raw(&terms.pay_root);
                data.u64(terms.max_ticks);
                data.u64(terms.unit_price);
                data.u64(terms.expiry_slot);
                data.raw(&terms.payee_owner_root);
                data.raw(&terms.payer_refund_owner_root);
                data.raw(&obs.capability);
                save(&dir.join("terms"), &data.finish());
                save(&root.join("service-head"), &[l.as_slice(), &g, &w].concat());
                Ok(())
            },
        )
        .unwrap();
    // Counterfactual consumption. A spent marker alone cannot tell the payer
    // which settlement won. Leave the authenticated open ledger untouched.
    let nf = pool5_nullifier(
        &terms.channel_key(&secret),
        &channel.commitment(),
        0,
        &scope,
    );
    let tree = pool.current_root();
    pool.consume_coreceipt_note(&tree, nf, &[6; 32], 0, None)
        .unwrap();
    assert_eq!(tree, pool.current_root());
    assert_ne!(l, pool.export_ledger().unwrap().1);
    let progress = control.progress(&host, &pool, NOW, None).unwrap();
    assert_eq!(progress.settlement, SettlementStatus::ConsumedUnknown);
    assert!(progress.pending.is_none());
}

fn with_lease<T>(
    root: &Path,
    p: &Policy,
    f: impl FnOnce(Lease<'_, MacKeyring, Closed>, [u8; 50]) -> T,
) -> T {
    let get = |name: &str| fs::read(root.join("service").join(name)).unwrap();
    let data = get("terms");
    let mut r = WireReader::new(&data).unwrap();
    let terms = Terms {
        pay_root: r.arr().unwrap(),
        max_ticks: r.u64().unwrap(),
        unit_price: r.u64().unwrap(),
        expiry_slot: r.u64().unwrap(),
        payee_owner_root: r.arr().unwrap(),
        payer_refund_owner_root: r.arr().unwrap(),
    };
    let cap = r.arr().unwrap();
    r.end().unwrap();
    let host = base(p);
    f(
        Lease {
            grants: &host,
            authority: authority(&host),
            recipient: wallet(55).descriptor(),
            custody: &custody(57),
            terms,
            ledger_bytes: &get("ledger"),
            grant_bytes: &get("grants"),
            watch_bytes: &get("watch"),
        },
        cap,
    )
}

pub fn terminal(root: &Path) -> Option<[u8; 32]> {
    let p = policy(root);
    with_lease(root, &p, |lease, _| {
        let status = lease.progress(head(root), NOW, None).unwrap();
        // This controller has no payer evidence. Even a spent marker
        // cannot certify a specific payment or stand in for its receipt.
        assert!(!matches!(
            status.settlement,
            SettlementStatus::Applied { .. }
        ));
        None
    })
}

pub fn show(root: &Path, p: &Policy, pin: Pin, id: [u8; 32], out: &Outcome) {
    let origin = OriginWatch {
        genesis: p.lane.genesis,
        program: p.lane.program.into(),
        intent: out.intent,
        maker: p.maker.into(),
        policy: OriginPolicy {
            adapter: keccak256(&p.finalizer).into(),
            spine: p.lane.spine_scope,
            rule: RefundRule::ProvenEmpty,
        },
    };
    with_lease(root, p, |lease, cap| {
        let current = || {
            let guard = fs::read(root.join("guard")).unwrap();
            Heads {
                payment: Pin {
                    funding: guard[..32].try_into().unwrap(),
                    admission: guard[32..].try_into().unwrap(),
                },
                terminal: fs::read(root.join("settle-a")).unwrap().try_into().unwrap(),
                service: head(root),
                grant_era: NOW.grant_era,
                pool_slot: NOW.pool_slot,
            }
        };
        let before = current();
        assert_eq!(before.payment, pin);
        assert_eq!(before.terminal, id);
        let dir = root.join("authority");
        let mut read = 0;
        assert!(ReturnView::read(
            || {
                read += 1;
                let mut h = current();
                if read == 2 {
                    h.service.ledger[0] ^= 1;
                }
                Ok(h)
            },
            p,
            &dir,
            home(p),
            &origin,
            &lease,
            None
        )
        .is_err());
        assert_eq!(read, 2);
        let view =
            ReturnView::read(|| Ok(current()), p, &dir, home(p), &origin, &lease, None).unwrap();
        assert_eq!(view.service.settlement, SettlementStatus::Unspent);
        assert_eq!(view.voucher_value, 6);
        let pending = view.service.pending.unwrap();
        println!("{view}");

        // Only the designated recipient can read the ticket. Scheduling
        // on a disposable copy verifies the right without issuing an attempt.
        let pool =
            ChainShieldedPool::reopen_ledger(lease.ledger_bytes, before.service.ledger).unwrap();
        let ticket = fs::read(root.join("service/ticket")).unwrap();
        let resume = |key| {
            ServiceWatch::resume(
                &pool,
                NOW.pool_slot,
                lease.terms,
                &custody(key),
                &ticket,
                pending,
            )
        };
        assert!(resume(58).is_err());
        let expected = WatchAction::Collect {
            ticks: 3,
            amount: 6,
        };
        assert_eq!(
            resume(55).unwrap().plan(&pool, NOW.pool_slot).unwrap(),
            expected
        );
        let mut host =
            BushelHost::restore_checkpoint(lease.grants, lease.grant_bytes, &before.service.grants)
                .unwrap();
        let mut control = DelegatedWatch::restore(
            &pool,
            NOW.pool_slot,
            lease.terms,
            lease.custody,
            lease.authority,
            lease.recipient.clone(),
            lease.watch_bytes,
            before.service.controller,
        )
        .unwrap();
        let msg = lease.authority.collection_message(&cap, &pending);
        let tag = host.authenticator_mut().tag(2, &msg).unwrap();
        assert!(control.schedule(&mut host, &pool, NOW, &[0; 32]).is_err());
        assert_eq!(
            control.schedule(&mut host, &pool, NOW, &tag).unwrap(),
            expected
        );
        assert!(control.schedule(&mut host, &pool, NOW, &tag).is_err());
        assert!(lease
            .progress(
                before.service,
                WatchTime {
                    grant_era: 21,
                    ..NOW
                },
                None
            )
            .unwrap()
            .pending
            .is_none());
        assert_eq!(lease.progress(head(root), NOW, None).unwrap(), view.service);
    });
}

use dreggference_sdk::{dreggfi_router::seal_dreggfi_joinsplit_memo, service_watch::PayerEvidence};
use dreggference_wire::{
    pool5_discovery::TREE_POOL5_L1,
    pool5_joinsplit::pool5_joinsplit_memo_hash,
    pool5_payword::{
        pool5_payword_binding, pool5_payword_d12_vk, prove_pool5_payword_settle_os,
        Pool5PayWordSettlePublic, Pool5PayWordSettleWitness, ShieldedPayWordVerifier,
        PAYWORD_SETTLE_MODE_TICKS, POOL5_PAYWORD_DEFAULT_MAX_STEPS,
    },
};
use dsig_solana_wire::{pcs::SolanaSecurityTier, prover::ProvedSlab};
use panzk_passkey::prf_custody::{seal_note_discovery, NoteDiscoveryEnvelope};

const TIER: SolanaSecurityTier = SolanaSecurityTier::Everyday80;
fn binding(p: &Policy, scope: &[u8; 32], terms: &Terms, memo: &[u8; 32]) -> [u8; 32] {
    pool5_payword_binding(
        &[2; 32],
        &sha256(&[b"service fixture", &p.maker]),
        scope,
        terms.expiry_slot,
        PAYWORD_SETTLE_MODE_TICKS,
        &[79; 32],
        &[80; 32],
        memo,
    )
}

fn prior(
    lease: &Lease<'_, MacKeyring, Closed>,
    pins: ServiceHead,
) -> (Host, ChainShieldedPool, DelegatedWatch) {
    let host = Host::restore_checkpoint(lease.grants, lease.grant_bytes, &pins.grants).unwrap();
    let pool = ChainShieldedPool::reopen_ledger(lease.ledger_bytes, pins.ledger).unwrap();
    let watch = DelegatedWatch::restore(
        &pool,
        NOW.pool_slot,
        lease.terms,
        lease.custody,
        lease.authority,
        lease.recipient.clone(),
        lease.watch_bytes,
        pins.controller,
    )
    .unwrap();
    (host, pool, watch)
}

pub fn collect(root: &Path) {
    let p = policy(root);
    let dir = root.join("service");
    let get = |name: &str| fs::read(dir.join(name)).unwrap();
    with_lease(root, &p, |lease, cap| {
        let (mut host, mut pool, mut watch) = prior(&lease, head(root));
        let pending = watch
            .progress(&host, &pool, NOW, None)
            .unwrap()
            .pending
            .unwrap();
        let mut ticket = ServiceWatch::resume(
            &pool,
            NOW.pool_slot,
            lease.terms,
            &custody(55),
            &get("ticket"),
            pending,
        )
        .unwrap();
        let WatchAction::Collect { ticks, amount } = ticket.plan(&pool, NOW.pool_slot).unwrap()
        else {
            panic!("not collectible")
        };
        let msg = lease.authority.collection_message(&cap, &pending);
        let tag = host.authenticator_mut().tag(2, &msg).unwrap();
        let (_, attempt) = watch
            .schedule_durable(
                &mut host,
                &pool,
                NOW,
                &tag,
                &wallet(57).descriptor(),
                |a, bytes, pin| {
                    assert_eq!((a.request_id, a.ticks, a.amount), (msg, ticks, amount));
                    save(&dir.join("authorized"), &tag);
                    save(&dir.join("submitted"), &bytes);
                    save(&dir.join("submitted-head"), &pin);
                    Ok(())
                },
            )
            .unwrap();
        // Simulate the worker receiving the request. No payer seed or live
        // controller is needed to prove the original cumulative payment.
        let scope = pool.pool_scope();
        let terms = lease.terms;
        let envelope = NoteDiscoveryEnvelope::decode(&get("worker")).unwrap();
        assert!(custody(55).open_note_discovery(&envelope).is_err());
        let worker = custody(11);
        let wire = worker.open_note_discovery(&envelope).unwrap();
        let mut verifier = ShieldedPayWordVerifier::new(terms, scope, 5).unwrap();
        verifier.verify_wire_tick(&wire).unwrap();
        let payment = verifier.current_voucher();
        assert_eq!(payment.tick, attempt.ticks);
        let notes = [
            terms.payee_proceeds_note([6; 32], amount, [2; 24]),
            terms.payer_refund_note([6; 32], 10 - amount, [1; 24]),
        ];
        let frames = [11, 12]
            .into_iter()
            .enumerate()
            .map(|(i, k)| {
                seal_dreggfi_joinsplit_memo(
                    &wallet(k).descriptor(),
                    &scope,
                    &notes,
                    TREE_POOL5_L1,
                    i as u8,
                )
                .unwrap()
            })
            .collect::<Vec<_>>();
        let memo = pool5_joinsplit_memo_hash(&[&frames[0], &frames[1]]);
        let witness = Pool5PayWordSettleWitness {
            depth: POOL5_QUAD_DEPTH,
            max_steps: POOL5_PAYWORD_DEFAULT_MAX_STEPS,
            pool_root: pool.current_root(),
            pool_scope: scope,
            asset_id: [6; 32],
            deposit_amt: 10,
            salt_in: [1; 24],
            leaf_idx: 0,
            chan_secret: [7; 32],
            terms,
            path: pool.tree().opening(0).unwrap().0,
            k: ticks.into(),
            tick_preimage: payment.preimage,
            payee_salt: notes[0].salt,
            auth_sk: *worker.sk_spend(),
            auth_guardian_policy_root: [0; 32],
            binding: binding(&p, &scope, &terms, &memo),
        };
        let (statement, proof) = prove_pool5_payword_settle_os(&witness, TIER).unwrap();
        save(&dir.join("proof"), &proof.proof_bytes);
        assert_eq!(
            pool.settle_payword(
                &statement,
                &proof,
                TIER,
                NOW.pool_slot,
                [79; 32],
                [80; 32],
                frames
            )
            .unwrap(),
            (1, 2)
        );
        let (ledger, pin) = pool.export_ledger().unwrap();
        save(&dir.join("paid"), &ledger);
        save(&dir.join("paid-head"), &pin);
        println!(
            "Service settled before acknowledgement · Everyday80 D12 · {} B proof, {} B ledger",
            proof.proof_bytes.len(),
            ledger.len()
        );
    });
}

pub fn verify_paid(root: &Path) -> [u8; 32] {
    let p = policy(root);
    let dir = root.join("service");
    let get = |name: &str| fs::read(dir.join(name)).unwrap();
    with_lease(root, &p, |lease, cap| {
        let (mut host, mut original, mut pending_watch) = prior(&lease, head(root));
        let pending = pending_watch
            .progress(&host, &original, NOW, None)
            .unwrap()
            .pending
            .unwrap();
        let tag = get("authorized");
        // Check the operation in the original context. It may no longer
        // be authorized at the time of recovery.
        let action = pending_watch
            .schedule(&mut host, &original, NOW, &tag)
            .unwrap();
        assert_eq!(
            action,
            WatchAction::Collect {
                ticks: 3,
                amount: 6
            }
        );
        let submitted: [u8; 32] = get("submitted-head").try_into().unwrap();
        let paid: [u8; 32] = get("paid-head").try_into().unwrap();
        let pool = ChainShieldedPool::reopen_ledger(&get("paid"), paid).unwrap();
        assert!(ChainShieldedPool::reopen_ledger(lease.ledger_bytes, paid).is_err());
        let expired = WatchTime {
            grant_era: 21,
            pool_slot: 413,
        };
        let mut restored = DelegatedWatch::restore(
            &pool,
            expired.pool_slot,
            lease.terms,
            lease.custody,
            lease.authority,
            lease.recipient.clone(),
            &get("submitted"),
            submitted,
        )
        .unwrap();
        assert!(restored.schedule(&mut host, &pool, expired, &tag).is_err());
        let bare = restored.progress(&host, &pool, expired, None).unwrap();
        assert_eq!(bare.settlement, SettlementStatus::ConsumedUnknown);
        let attempt = bare.last_attempt.unwrap();
        assert_eq!(
            attempt.request_id,
            lease.authority.collection_message(&cap, &pending)
        );
        assert_eq!(
            (attempt.pool_slot, attempt.grant_era),
            (NOW.pool_slot, NOW.grant_era)
        );
        let terms = lease.terms;
        let scope = pool.pool_scope();
        let secret = [7; 32];
        let note = terms.channel_note([6; 32], 10, &secret, [1; 24]);
        let buyer = wallet(12);
        let progress = restored
            .progress(
                &host,
                &pool,
                expired,
                Some(PayerEvidence {
                    wallet: &buyer,
                    channel: &note,
                    secret: &secret,
                }),
            )
            .unwrap();
        assert_eq!(
            progress.settlement,
            SettlementStatus::Applied {
                ticks: 3,
                paid: 6,
                refunded: 4,
                refund_spent: false
            }
        );
        assert_eq!(progress.payout_matches_attempt(), Some(true));
        let frames = pool.published_memos();
        assert_eq!(frames.len(), 2);
        let memo = pool5_joinsplit_memo_hash(&[&frames[0], &frames[1]]);
        let notes = [
            terms.payee_proceeds_note([6; 32], attempt.amount, [2; 24]),
            terms.payer_refund_note([6; 32], 10 - attempt.amount, [1; 24]),
        ];
        let commitments = notes.map(|n| n.commitment());
        let statement = Pool5PayWordSettlePublic {
            pool_root: original.current_root(),
            pool_scope: scope,
            nf: pool5_nullifier(&terms.channel_key(&secret), &note.commitment(), 0, &scope),
            payee_proceeds_cm: commitments[0],
            payer_refund_cm: commitments[1],
            expiry_slot: terms.expiry_slot,
            settle_mode: PAYWORD_SETTLE_MODE_TICKS,
            binding: binding(&p, &scope, &terms, &memo),
        };
        let proof = ProvedSlab {
            proof_bytes: get("proof"),
            vk_digest: pool5_payword_d12_vk().1,
            statements_root: statement.statements_root(),
            batch_count: 1,
            security_tier: TIER as u8,
        };
        let settle = |pool: &mut ChainShieldedPool, proof: &ProvedSlab| {
            pool.settle_payword(
                &statement,
                proof,
                TIER,
                attempt.pool_slot,
                [79; 32],
                [80; 32],
                frames.to_vec(),
            )
        };
        assert!(pool.is_nullifier_spent(&statement.nf));
        assert!(!original.is_nullifier_spent(&statement.nf));
        for field in 0..4 {
            let mut wrong = proof.clone();
            match field {
                0 => wrong.proof_bytes[0] ^= 1,
                1 => wrong.vk_digest[0] ^= 1,
                2 => wrong.batch_count = 2,
                _ => wrong.security_tier = 255,
            }
            assert!(settle(&mut original, &wrong).is_err());
            assert_eq!(original.export_ledger().unwrap().1, head(root).ledger);
        }
        assert_eq!(settle(&mut original, &proof).unwrap(), (1, 2));
        assert_eq!(original.export_ledger().unwrap().1, paid);
        assert!(matches!(
            settle(&mut original, &proof),
            Err(dreggference_sdk::dreggfi_router::DreggFiRouterError::Pool5(
                dreggference_wire::pool5::Pool5Error::NullifierAlreadySpent
            ))
        ));
        assert_eq!(original.export_ledger().unwrap().1, paid);
        for (i, w) in [wallet(11), buyer].iter().enumerate() {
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
            assert!(!pool.is_nullifier_spent(&found[0].nullifier));
        }
        println!("Service reconciled · 3 verified ticks · worker 6 · buyer 4 · duplicate rejected");
        sha256(&[
            b"personal/lease/payment/v1",
            &fs::read(root.join("service-head")).unwrap(),
            &attempt.request_id,
            &submitted,
            &sha256(&[&tag]),
            &statement.statements_root(),
            &paid,
        ])
    })
}

/// Use the current ledger and controller, keeping the original signed
/// payment and payer history as evidence. Never fall back to a live
/// collection request if either post-settlement head is missing.
pub fn read_at(root: &Path, p: &Policy, out: &Outcome, paid: bool) -> ReturnView {
    let origin = OriginWatch {
        genesis: p.lane.genesis,
        program: p.lane.program.into(),
        intent: out.intent,
        maker: p.maker.into(),
        policy: OriginPolicy {
            adapter: keccak256(&p.finalizer).into(),
            spine: p.lane.spine_scope,
            rule: RefundRule::ProvenEmpty,
        },
    };
    let get = |path: &str| fs::read(root.join(path)).unwrap();
    let heads = || {
        let guard = get("guard");
        let mut service = head(root);
        if paid {
            service.ledger = get("service/paid-head").try_into().unwrap();
            service.controller = get("service/submitted-head").try_into().unwrap();
        } else if root.join("service/paid-head").exists()
            || root.join("service/submitted-head").exists()
        {
            return Err("service advanced beyond parent snapshot".to_owned());
        }
        Ok(Heads {
            payment: Pin {
                funding: guard[..32].try_into().unwrap(),
                admission: guard[32..].try_into().unwrap(),
            },
            terminal: get("settle-a").try_into().unwrap(),
            service,
            grant_era: if paid { 21 } else { NOW.grant_era },
            pool_slot: if paid { 413 } else { NOW.pool_slot },
        })
    };
    with_lease(root, p, |lease, _| {
        let dir = root.join("authority");
        if !paid {
            return ReturnView::read(heads, p, &dir, home(p), &origin, &lease, None).unwrap();
        }
        let latest = Lease {
            ledger_bytes: &get("service/paid"),
            watch_bytes: &get("service/submitted"),
            ..lease
        };
        let buyer = wallet(12);
        let secret = [7; 32];
        let note = latest.terms.channel_note([6; 32], 10, &secret, [1; 24]);
        let payer = PayerEvidence {
            wallet: &buyer,
            channel: &note,
            secret: &secret,
        };
        let view =
            ReturnView::read(heads, p, &dir, home(p), &origin, &latest, Some(payer)).unwrap();
        assert_eq!(view.service.payout_matches_attempt(), Some(true));
        view
    })
}

#[path = "personal_coverage.rs"]
pub mod coverage;
