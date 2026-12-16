//! Differential for docs/notes/ShortReceipt.lean. Only locally generated values.
use dreggference_sdk::{
    coreceipt_flash::pool5_nullifier_pda,
    dreggfi_router::DreggFiClientWallet as Wallet,
    pool5_short::{ClosedLease, LeaseRole, ShortLease, WorkerLocks},
};
use dreggference_wire::{
    anon_pool::PoolNullifierRecord,
    pool5::{pool5_scope, SparsePool5Tree},
    pool5_payword::ShieldedPayWordPayer,
    pool5_short::ShortReceipt,
};
use solana_address::Address;

#[test]
#[ignore = "run docs/notes/check-short-receipt.sh to produce the Lean cases"]
fn short_receipt_agrees_with_lean() {
    let cases =
        std::fs::read_to_string(std::env::var_os("SHORT_RECEIPT_VECTORS").unwrap()).unwrap();
    let program = Address::from([1; 32]);
    let pool_id = [2; 32];
    let genesis = [3; 32];
    let scope = pool5_scope(program.as_array(), &genesis, &pool_id);
    let mut rows = cases.lines();
    let mut accepted = 0;
    let mut gates = 0;
    let wallets = [[5; 32], [6; 32]].map(|seed| Wallet::from_webauthn_prf(seed, None).unwrap());
    for ticks in 1..=16 {
        for price in [1000, u64::MAX / ticks] {
            let payer = ShieldedPayWordPayer::new(
                [4; 32],
                scope,
                ticks,
                price,
                500,
                wallets[0].owner_root(),
                wallets[1].owner_root(),
            )
            .unwrap();
            let locks = WorkerLocks::derive(&scope, payer.terms(), &[7; 24], &[8; 32]);
            let lease = ShortLease::new(scope, [9; 32], *payer.terms(), [7; 24], &locks, &[10; 32])
                .unwrap();
            for index in [0, 2] {
                let nf = lease.nullifier(index);
                let (key, bump) = pool5_nullifier_pda(&program, &pool_id, &nf);
                for tick in 0..=16 {
                    for first_output in [
                        0,
                        1,
                        2,
                        3,
                        255,
                        256,
                        65535,
                        65536,
                        1193046,
                        16777214,
                        16777215,
                        16777216,
                        305419896,
                        u32::MAX,
                    ] {
                        for spent_slot in [499, 500] {
                            let row = rows.next().unwrap();
                            let n: Vec<u64> = row
                                .split_ascii_whitespace()
                                .map(|x| x.parse().unwrap())
                                .collect();
                            assert_eq!(n.len(), if first_output == 3 { 24 } else { 18 });
                            assert_eq!(n[17], u64::from(index));
                            assert_eq!(
                                n[..5],
                                [
                                    ticks,
                                    price,
                                    u64::from(tick),
                                    u64::from(first_output),
                                    spent_slot
                                ]
                            );
                            let record = PoolNullifierRecord {
                                pool_id,
                                nullifier: nf,
                                chan_nym: [0; 32],
                                channel_pda: [0; 32],
                                spent_slot,
                                bump,
                            };
                            let mut bytes = [0; PoolNullifierRecord::LEN];
                            record.pack(&mut bytes).unwrap();
                            assert!(ShortReceipt::read(&bytes).is_none());
                            let receipt = ShortReceipt { tick, first_output };
                            if first_output == 0 {
                                assert!(receipt.attach(&mut bytes).is_none());
                                bytes[145..].copy_from_slice(&[116, 1, tick, 0, 0, 0, 0]);
                                assert!(ShortReceipt::read(&bytes).is_none());
                                assert_eq!(n[12], 0);
                                continue;
                            }
                            receipt.attach(&mut bytes).unwrap();
                            assert_eq!(
                                bytes[145..]
                                    .iter()
                                    .copied()
                                    .map(u64::from)
                                    .collect::<Vec<_>>(),
                                &n[5..12]
                            );
                            assert!(receipt.attach(&mut bytes).is_none());
                            assert_eq!(ShortReceipt::read(&bytes), Some((record, receipt)));
                            let seen = ClosedLease::observe(
                                &lease,
                                index,
                                &program,
                                &genesis,
                                &pool_id,
                                (&key, &program, &bytes),
                            );
                            assert_eq!(seen.is_some(), n[12] == 1, "{row}");
                            if let Some(closed) = seen {
                                accepted += 1;
                                if first_output == 3 {
                                    let mut tree = SparsePool5Tree::new(12).unwrap();
                                    for k in 0..3 {
                                        tree.insert(if k == index {
                                            lease.note().commitment()
                                        } else {
                                            [k as u8 + 21; 32]
                                        })
                                        .unwrap();
                                    }
                                    for note in
                                        lease.outputs_at(index, tick).unwrap().into_iter().flatten()
                                    {
                                        tree.insert(note.commitment()).unwrap();
                                    }
                                    for (role, who) in [LeaseRole::Worker, LeaseRole::Buyer]
                                        .into_iter()
                                        .enumerate()
                                    {
                                        for (j, status) in
                                            [Some(false), Some(true), None].into_iter().enumerate()
                                        {
                                            let observed = closed.spendable(
                                                who,
                                                &wallets[role],
                                                &tree.root(),
                                                &tree,
                                                |_| status,
                                            );
                                            assert_eq!(
                                                observed.map_or(0, |(i, _)| u64::from(i)),
                                                n[18 + role * 3 + j],
                                                "{row}"
                                            );
                                            gates += 1;
                                        }
                                    }
                                }
                                let mut at = u64::from(closed.first_output());
                                for (j, note) in lease
                                    .outputs_at(index, closed.tick())
                                    .unwrap()
                                    .into_iter()
                                    .enumerate()
                                {
                                    let actual = note
                                        .map(|note| {
                                            at += 1;
                                            (note.amount, at - 1)
                                        })
                                        .unwrap_or((0, 0));
                                    assert_eq!(actual, (n[13 + j], n[15 + j]), "{row}");
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    assert_eq!(rows.next(), None);
    println!("30,464 Lean/Rust cases, {accepted} accepted, {gates} wallet gates");
    assert!(accepted > 0);
}
