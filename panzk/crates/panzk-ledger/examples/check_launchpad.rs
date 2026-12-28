// SPDX-License-Identifier: AGPL-3.0-or-later
//! Prove and verify all six launchpad leg transitions (Create, Open, pre- and
//! post-graduation Row, creator-signer Release, and Close) against the emitted
//! `verifier.desc`, plus slot and instance tamper controls.
use panzk_ledger::{
    solana_squared::step::{
        claims::Claim,
        closing::launchpad::{Action, Pocket, Position, Registry, Transition},
    },
    verifier_machine::Descriptor,
};

fn main() {
    let dir = std::path::PathBuf::from(std::env::args_os().nth(1).expect("directory"));
    let descriptor =
        Descriptor::from_bytes(&std::fs::read(dir.join("verifier.desc")).unwrap()).unwrap();
    println!("Launchpad descriptor {:?}", descriptor.digest());
    assert_eq!(
        descriptor.digest(),
        panzk_ledger::solana_squared::step::closing::launchpad::WALLET_SHAPE
    );

    let r = Registry {
        shape: descriptor.digest(),
        notes: [8; 4],
        epoch_slots: 10,
    };
    let home = r.home(7);
    let inst = [5; 4];
    let ticket = [[31; 24], [32; 24]];
    let public_key = [14; 4];
    let creator_signer = [27; 4];
    let mut v = None;
    let steps = [
        (
            "Create",
            0u64,
            30u64,
            Action::Create {
                symbol: [17; 4],
                config: [600000, 1000, 10000, 100000],
                grant: 1000,
                creator: creator_signer,
            },
        ),
        (
            "Open",
            1,
            31,
            Action::Open {
                public_key,
                exit_key: Pocket::exit_key(ticket, public_key),
                view: [15; 4],
                amount: 200001,
                owner: [42; 4],
                signer: creator_signer,
                salt: [41; 4],
            },
        ),
        (
            "Row(graduate)",
            2,
            32,
            Action::Row {
                reserves: [100000, 8000, 1000, 1],
                balances: [100001, 1000, 1, 0],
                next_salt: [43; 4],
                row: [61; 4],
                windows: 1,
            },
        ),
        (
            "Row(post-grad-exit)",
            3,
            33,
            Action::Row {
                reserves: [88001, 9000, 1000, 2],
                balances: [112000, 0, 2, 0],
                next_salt: [44; 4],
                row: [62; 4],
                windows: 1,
            },
        ),
        (
            "Release(cliff)",
            4,
            2590,
            Action::Release { next_salt: [45; 4] },
        ),
        ("Close", 5, 2591, Action::Close { ticket }),
        (
            "Redeem",
            6,
            2592,
            Action::Redeem {
                public_key,
                exit_key: Pocket::exit_key(ticket, public_key),
                view: [15; 4],
                salt: [46; 4],
            },
        ),
    ];
    for (i, (label, nonce, slot, act)) in steps.into_iter().enumerate() {
        let pos = Position {
            home,
            inst,
            nonce,
            slot,
        };
        let t = Transition::prepare(r, pos, v.as_ref(), 0, act).unwrap();
        let now = std::time::Instant::now();
        let call = t.call(&inst, &descriptor, [7 + i as u8; 32]).unwrap();
        let mut wrong = t.claim.clone();
        if let Claim::Leg { slot, .. } = &mut wrong {
            *slot += 1;
        }
        assert!(call.check_node(&inst, &wrong).is_err());
        assert!(call.check_node(&[6; 4], &t.claim).is_err());
        call.check_node(&inst, &t.claim).unwrap();
        println!(
            "leg {i} ({label}) passed, {} bytes, {:?}",
            call.node_bytes().len(),
            now.elapsed()
        );
        v = Some(t.after);
    }
}
