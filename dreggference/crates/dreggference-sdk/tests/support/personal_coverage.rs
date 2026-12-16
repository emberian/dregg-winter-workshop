//! Included as a child of personal_view to reuse its real fixture restoration.
use super::*;
use dreggference_sdk::personal::coverage::{Checked, Service};
fn check_fresh(checked: &Checked) {
    let heads = checked.heads();
    assert!(checked.ensure_current(heads).is_ok());
    let mut stale = heads;
    stale.service.controller[0] ^= 1;
    assert!(checked.ensure_current(stale).is_err());
    assert_ne!(checked.premise_id(), [0; 32]);
    if let Some(binary) = std::env::var_os("PERSONAL_COVERAGE_LEAN") {
        let scope = super::super::hex(&checked.scope());
        let premises = super::super::hex(&checked.premise_id());
        let run = |request: &str, head: &str| {
            std::process::Command::new(&binary)
                .args(["personal", &scope, &premises, request, head])
                .output()
                .unwrap()
        };
        assert!(run(&scope, &premises).status.success());
        let mut sibling = checked.scope();
        sibling[0] ^= 1;
        assert!(!run(&super::super::hex(&sibling), &premises)
            .status
            .success());
        let mut head = checked.premise_id();
        head[0] ^= 1;
        assert!(!run(&scope, &super::super::hex(&head)).status.success());
        println!("Lean reader matched checked personal scope and heads; no new effect authorized");
    }
}
pub fn check_at(root: &Path, p: &Policy, out: &Outcome, paid: bool) {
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
            let checked = Checked::read(heads, p, &dir, home(p), &origin, &lease, None).unwrap();
            assert_eq!(checked.intent(), out.intent);
            assert_eq!(checked.view().voucher_value, 6);
            assert!(matches!(checked.service(), Service::Requested(_)));
            check_fresh(&checked);
            return;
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
        let checked =
            Checked::read(heads, p, &dir, home(p), &origin, &latest, Some(payer)).unwrap();
        let view = checked.view();
        assert_eq!(view.service.payout_matches_attempt(), Some(true));
        assert!(matches!(
            checked.service(),
            Service::Applied { paid: 6, .. }
        ));
        check_fresh(&checked);
    })
}

pub fn pending_at(
    root: &Path,
    p: &Policy,
    pin: Pin,
    draft: [u8; 32],
    now: u64,
    grants: &BushelHost<panzk_zkvm::spined::Mldsa44Keyring, Closed>,
    right: &dreggference_sdk::personal::finish::FinishRight,
    mandate: &[u8; dreggference_wire::mldsa44::MLDSA44_SIG_LEN],
) -> dreggference_sdk::personal::coverage::Pending {
    use dreggference_sdk::personal::coverage::{Pending, PendingHeads};
    let heads = PendingHeads {
        payment: pin,
        draft,
        service: head(root),
        finish_grants: fs::read(root.join("finish-head"))
            .unwrap()
            .try_into()
            .unwrap(),
        grant_era: now,
        pool_slot: NOW.pool_slot,
    };
    with_lease(root, p, |lease, _| {
        let read = |h| {
            Pending::read(
                h,
                p,
                &root.join("authority"),
                || home(p),
                &lease,
                grants,
                right,
                mandate,
            )
        };
        let checked = read(|| Ok(heads)).unwrap();
        assert!(checked.service().pending.is_some());
        assert_eq!(checked.service().verified_ticks, 3);
        assert_eq!(checked.service().settlement, SettlementStatus::Unspent);
        assert_eq!(checked.heads().draft, draft);
        assert_ne!(checked.challenge(), [0; 32]);
        assert_eq!(checked.ensure_current(heads), Ok(()));
        let mut other = heads;
        other.draft[0] ^= 1;
        assert!(checked.ensure_current(other).is_err());
        assert!(Pending::read(
            || Ok(other),
            p,
            &root.join("authority"),
            || home(p),
            &lease,
            grants,
            right,
            mandate
        )
        .is_err());
        let mut calls = 0;
        assert!(Pending::read(
            || {
                calls += 1;
                let mut h = heads;
                if calls == 2 {
                    h.service.ledger[0] ^= 1;
                }
                Ok(h)
            },
            p,
            &root.join("authority"),
            || home(p),
            &lease,
            grants,
            right,
            mandate
        )
        .is_err());
        assert_eq!(calls, 2);
        println!("Pending coverage: original payment draft and service request checked, no completion issued");
        checked
    })
}
