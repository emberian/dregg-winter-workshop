use super::super::view::ServiceHead;
use super::*;
use crate::delegated_watch::CollectionProgress;
use panzk_zkvm::lair::continuation::Pin;

fn sample() -> Checked {
    Checked {
        scope: [9; 32],
        channel: [7; 32],
        view: ReturnView {
            heads: Heads {
                payment: Pin {
                    funding: [1; 32],
                    admission: [2; 32],
                },
                terminal: [3; 32],
                service: ServiceHead {
                    ledger: [4; 32],
                    grants: [5; 50],
                    controller: [6; 32],
                },
                grant_era: 7,
                pool_slot: 8,
            },
            intent: [8; 32],
            origin_lamports: 5,
            destination_wei: Some(100),
            voucher_value: 6,
            service: CollectionProgress {
                verified_ticks: 3,
                pending: Some([8; 32]),
                last_cancelled: None,
                last_attempt: None,
                settlement: SettlementStatus::Unspent,
            },
        },
    }
}
#[test]
fn every_live_head_and_clock_binds_the_premises() {
    let c = sample();
    let h = c.heads();
    let id = c.premise_id();
    assert_eq!(c.ensure_current(h), Ok(()));
    for i in 0..8 {
        let mut changed = sample();
        let x = &mut changed.view.heads;
        match i {
            0 => x.payment.funding[0] ^= 1,
            1 => x.payment.admission[0] ^= 1,
            2 => x.terminal[0] ^= 1,
            3 => x.service.ledger[0] ^= 1,
            4 => x.service.grants[0] ^= 1,
            5 => x.service.controller[0] ^= 1,
            6 => x.grant_era += 1,
            _ => x.pool_slot += 1,
        }
        assert!(c.ensure_current(changed.heads()).is_err());
        assert_ne!(id, changed.premise_id());
    }
}
#[test]
fn consumed_is_not_paid() {
    let mut c = sample();
    assert_eq!(c.service(), Service::Requested([8; 32]));
    c.view.service.settlement = SettlementStatus::ConsumedUnknown;
    assert_eq!(c.service(), Service::Reconcile);
    c.view.service.settlement = SettlementStatus::Applied {
        ticks: 3,
        paid: 6,
        refunded: 4,
        refund_spent: false,
    };
    assert_eq!(
        c.service(),
        Service::Applied {
            paid: 6,
            refunded: 4,
            matches_attempt: None
        }
    );
}

#[test]
fn pending_and_attempt_remain_distinct_from_channel_outcome() {
    let mut c = sample();
    c.view.service.settlement = SettlementStatus::ConsumedUnknown;
    assert_eq!(c.pending(), Some([8; 32]));
    c.view.service.settlement = SettlementStatus::Applied {
        ticks: 3,
        paid: 6,
        refunded: 4,
        refund_spent: false,
    };
    c.view.service.last_attempt = Some(crate::delegated_watch::CollectionAttempt {
        request_id: [2; 32],
        ticks: 2,
        amount: 4,
        grant_era: 7,
        pool_slot: 8,
    });
    assert_eq!(c.pending(), Some([8; 32]));
    assert_eq!(
        c.service(),
        Service::Applied {
            paid: 6,
            refunded: 4,
            matches_attempt: Some(false)
        }
    );
}
