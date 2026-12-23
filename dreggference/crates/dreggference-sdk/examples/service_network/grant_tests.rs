//! Use real signed offers and capability turns. Stop at the wallet callback
//! so these checks need no subprocess providers, model weights or pool proofs.
use super::*;
use dreggference_node::receipt_pq::ReceiptPqKey;
use dreggference_sdk::provider_market::{BuyerPolicy, Market, Offer, Request, WorkerPin};
use panzk_zkvm::bushel_host::LogEntry;

const NOW: u64 = 400;
const SCOPE: [u8; 32] = [4; 32];

fn award() -> (Plan, [Terms; 2]) {
    let request = Request {
        id: [1; 32],
        model_plan: [2; 32],
        policy: [3; 32],
        scope: SCOPE,
        asset: QUOTE,
        buyer: escrow::buyer().unwrap(),
        deadline: 500,
    };
    let keys = [51, 52].map(|i| ReceiptPqKey::from_xi(&[i; 32]));
    let pins = [0usize, 1].map(|i| WorkerPin {
        key_hash: keys[i].pk_hash(),
        payee: escrow::worker(i).unwrap(),
    });
    let asks = [0usize, 1].map(|i| {
        Offer {
            request,
            payee: pins[i].payee,
            unit_price: 2,
            capacity: 5,
            ready_at: NOW,
            slots_per_tick: 1,
        }
        .sign(crate::operator::standing(i, [0x5d; 57], pins[i].payee), *keys[i].pk(), |msg, context| {
            keys[i].sign_message(msg, context)
        })
        .unwrap()
    });
    let policy = BuyerPolicy {
        ticks: 10,
        cap: CAP,
        max_price: 2,
        incumbent: None,
        switch_cost: 0,
    };
    let plan = Market::default()
        .award(&request, &policy, &pins, &asks, NOW)
        .unwrap();
    assert_eq!(plan.reserved, CAP);
    let terms = [0usize, 1].map(|i| {
        let lease = &plan.leases[i];
        Terms::open_from_seed(
            &[60 + i as u8; 32],
            lease.ticks.into(),
            lease.unit_price,
            request.deadline,
            lease.payee,
            request.buyer,
        )
        .unwrap()
    });
    plan.check_terms(&terms).unwrap();
    (plan, terms)
}

#[test]
fn regrant_requires_both_parties_to_approve_the_new_slot_identity() {
    let (plan, terms) = award();
    let mut lair = observer::observer(NOW);
    let host = &mut lair.bushel;
    let tier = SolanaSecurityTier::Everyday80.tag();
    let order = Purchase::checked(host, &plan, &terms, SCOPE, CAP, NOW, tier).unwrap();
    let route = AuthGrant {
        holder: BUYER,
        ops_mask: 0,
        cap: 0,
        ..AuthGrant::own(AGENT)
    };
    let table = CapTable::genesis(&[
        (BUYER, ROOT_SLOT, order.grant(BUYER)),
        (BUYER, ROUTE_SLOT, route),
    ])
    .unwrap();
    assert!(host.install_cap_genesis(table));
    let owner = enroll(host, BUYER, b"test/buyer");
    let agent = enroll(host, AGENT, b"test/agent");
    let delegate = |dst_slot| CapTurn::Delegate {
        cap_slot: ROOT_SLOT,
        via_slot: ROUTE_SLOT,
        child: order.grant(AGENT),
        dst_slot,
    };
    let approve = |host: &Host| {
        let key = order.credential(host, NOW).unwrap();
        let msg = order.message(&key);
        (
            key,
            Approval {
                owner: owner.tag(BUYER, &msg).unwrap(),
                agent: agent.tag(AGENT, &msg).unwrap(),
            },
        )
    };
    // The named slot must exist. An equal grant in another slot does
    // not authorize the callback, even when the holder is the same.
    owner_turn(host, &owner, delegate(AGENT_SLOT + 1)).unwrap();
    assert!(order.credential(host, NOW).is_err());
    owner_turn(host, &owner, delegate(AGENT_SLOT)).unwrap();
    let (old_id, old) = approve(host);
    order.check_reply(host, NOW, &old).unwrap();
    let revoke = CapTurn::Revoke { slot: ROOT_SLOT };
    owner_turn(host, &owner, revoke.clone()).unwrap();
    assert!(host.caps().slot(AGENT, AGENT_SLOT + 1).is_none());
    assert!(order.check_reply(host, NOW, &old).is_err());
    owner_turn(host, &owner, delegate(AGENT_SLOT)).unwrap();
    let (new_id, live) = approve(host);
    assert_ne!(old_id, new_id);
    assert!(order.check_reply(host, NOW, &old).is_err());
    // A valid current approval from one side cannot revive the other.
    for mixed in [
        Approval {
            owner: old.owner,
            agent: live.agent.clone(),
        },
        Approval {
            owner: live.owner.clone(),
            agent: old.agent,
        },
    ] {
        assert!(order.check_reply(host, NOW, &mixed).is_err());
    }
    // Independently exercise the full message check by holding the local
    // routing address fixed while changing the wallet's funded pay root.
    let mut changed = terms;
    changed[0].pay_root[0] ^= 1;
    let mut other = Purchase::checked(host, &plan, &changed, SCOPE, CAP, NOW, tier).unwrap();
    assert_ne!(other.digest, order.digest);
    other.object = order.object;
    assert_eq!(other.credential(host, NOW).unwrap(), new_id);
    assert!(other.check_reply(host, NOW, &live).is_err());
    order.check_reply(host, NOW, &live).unwrap();
    owner_turn(host, &owner, revoke).unwrap();
    assert!(order.check_reply(host, NOW, &live).is_err());
    assert!(host.verify_log());
}

#[test]
fn invalid_reservations_do_not_enroll_principals_or_reach_wallet() {
    let (plan, terms) = award();
    let mut lair = observer::observer(NOW);
    let host = &mut lair.bushel;
    let before = (
        host.log_head(),
        host.caps().table_root(),
        host.cap_turn_seq(BUYER),
    );
    let tier = SolanaSecurityTier::Everyday80.tag();
    let mut changed = terms;
    changed[0].unit_price += 1;
    let mut alias = terms;
    alias[0].pay_root = terms[1].pay_root;
    let mut swapped = terms;
    swapped.swap(0, 1);
    for (leases, limit, era) in [
        (changed, CAP, NOW),
        (alias, CAP, NOW),
        (swapped, CAP, NOW),
        (terms, CAP - 1, NOW),
        (terms, CAP, plan.request.deadline),
    ] {
        let result: Result<((), [u8; 32]), String> =
            purchase(host, &plan, &leases, SCOPE, limit, era, tier, |_| {
                panic!("invalid request reached wallet")
            });
        assert!(result.is_err());
        assert_eq!(
            before,
            (
                host.log_head(),
                host.caps().table_root(),
                host.cap_turn_seq(BUYER)
            )
        );
        // The host starts without keys, and `purchase` enrolls the two only for an order it checked.
        for who in [BUYER, AGENT] {
            assert!(host.authenticator_mut().key(who).is_none());
        }
    }
    // A valid award can still use the same controller after preflight refusals.
    let approved = Purchase::checked(host, &plan, &terms, SCOPE, CAP, NOW, tier).unwrap();
    let (amount, order) =
        purchase(host, &plan, &terms, SCOPE, CAP, NOW, tier, |_| Ok(17u64)).unwrap();
    assert_eq!((amount, order), (17, approved.digest));
    for who in [BUYER, AGENT] {
        assert!(host.authenticator_mut().key(who).is_some());
    }

    // Identical funding terms do not identify the authorized order.
    let mut other = plan.clone();
    other.request.id[0] ^= 1;
    let changed = Purchase::checked(host, &other, &terms, SCOPE, CAP, NOW, tier).unwrap();
    assert_ne!(order, changed.digest);
    let stronger = Purchase::checked(
        host,
        &plan,
        &terms,
        SCOPE,
        CAP,
        NOW,
        SolanaSecurityTier::Standard128.tag(),
    )
    .unwrap();
    assert_ne!(order, stronger.digest);
}

#[test]
fn revoke_precedes_funding_and_failed_wallet_does_not_reopen_authority() {
    let (plan, terms) = award();
    for tier in [
        SolanaSecurityTier::Everyday80,
        SolanaSecurityTier::Standard128,
    ] {
        let mut lair = observer::observer(NOW);
        let host = &mut lair.bushel;
        let mut entered = false;
        let result: Result<((), [u8; 32]), String> = purchase(
            host,
            &plan,
            &terms,
            SCOPE,
            CAP,
            NOW,
            tier.tag(),
            |at_dispatch| {
                entered = true;
                assert!(at_dispatch.verify_log());
                assert_eq!(at_dispatch.cap_turn_seq(BUYER), 4);
                assert!(at_dispatch.caps().slot(AGENT, AGENT_SLOT).is_none());
                let parent = at_dispatch.caps().slot(BUYER, ROOT_SLOT).unwrap();
                let Some(LogEntry::CapTurn(receipt)) = at_dispatch.log().last() else {
                    panic!("wallet dispatch lacks a recorded capability turn")
                };
                assert_eq!(receipt.actor, BUYER);
                assert_eq!(receipt.seq, 3);
                assert_eq!(receipt.turn, CapTurn::Revoke { slot: ROOT_SLOT });
                assert_eq!(receipt.revoked_count, 1);
                assert_eq!(receipt.cap_digest, Some(cap_digest(parent)));
                assert_eq!(receipt.post_root, at_dispatch.caps().table_root());
                Err("wallet interrupted".into())
            },
        );
        assert!(entered);
        assert_eq!(result.unwrap_err(), "wallet interrupted");
        let head = host.log_head();
        let replay: Result<((), [u8; 32]), String> =
            purchase(host, &plan, &terms, SCOPE, CAP, NOW, tier.tag(), |_| {
                panic!("fresh delegation on wallet retry")
            });
        assert!(replay.is_err());
        assert_eq!(host.log_head(), head);
        assert!(host.caps().slot(AGENT, AGENT_SLOT).is_none());
    }
}
