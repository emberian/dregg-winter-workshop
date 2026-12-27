// SPDX-License-Identifier: AGPL-3.0-or-later
//! Solvency boundary checks on vault `SETTLE` (Rust `solana-squared-sbf` beside Lean
//! `SolanaLift.Vault.Settle` checks 640 and 641): cumulative settled exits must not overflow
//! `u64` or exceed the cumulative deposited sum `D_SUM` of consumed entries.

use super::life::*;
use super::settle::*;
use super::*;
use dsig_solana_wire::bridge_vault::*;
use dsig_solana_wire::claim_run::dg;
use dsig_solana_wire::ledger_run::{Crossing, ZERO};

/// `SETTLE` refuses cumulative exits that overflow `u64` (check 640) or exceed `D_SUM` (check 641)
/// across committee, staker, and entry-queue vaults, while accepting an exact `V_EXITED + exits_total == D_SUM`.
#[test]
fn settle_refuses_exits_exceeding_deposited_sum() {
    for kind in [Kind::Committee, Kind::Stakers, Kind::Entries] {
        let (mut b, of) = checked(kind);
        let h = header(&b, &of);
        let sum = word(&b.get(&sealed::entry(&b, h.inbox - 1)).data, D_SUM);
        assert_eq!(sum, 8_000_000);
        assert_eq!(h.exits_total, 1_500_000);
        assert!(b.get(&b.vault).lamports >= h.exits_total);
        let batch_pda = at(&[BATCH_SEED, b.vault.as_ref(), &0u64.to_le_bytes()]);

        // Cumulative exit overflow (`V_EXITED + exits_total == u64::MAX + 1`): check 640 refuses.
        let overflow_exited = u64::MAX - h.exits_total + 1;
        b.vault_put(V_EXITED, &overflow_exited.to_le_bytes());
        assert_eq!(settle(&mut b, &h), Err(Some(640)), "{kind:?}: u64 exit overflow must fail check 640");
        let v_ov = b.get(&b.vault).data;
        assert_eq!((word(&v_ov, V_SEQ), word(&v_ov, V_EXITED)), (0, overflow_exited));
        assert_eq!(b.get(&batch_pda).lamports, 0);

        // Exact non-overflow boundary (`V_EXITED + exits_total == u64::MAX`): passes check 640, fails check 641.
        // (`Both::send` returns Lean's check number and asserts `rust.is_ok() == lean.is_ok()`; the
        // 1-lamport accepting control below proves both programs reject solely on the exit bound.)
        let max_no_overflow = u64::MAX - h.exits_total;
        b.vault_put(V_EXITED, &max_no_overflow.to_le_bytes());
        assert_eq!(settle(&mut b, &h), Err(Some(641)), "{kind:?}: u64::MAX without overflow must fail check 641, not 640");
        let v_max = b.get(&b.vault).data;
        assert_eq!((word(&v_max, V_SEQ), word(&v_max, V_EXITED)), (0, max_no_overflow));
        assert_eq!(b.get(&batch_pda).lamports, 0);

        // One lamport over deposited `D_SUM` (`V_EXITED + exits_total == D_SUM + 1`): check 641 refuses
        // even though the vault account physically holds at least `h.exits_total`.
        let over = sum - h.exits_total + 1;
        b.vault_put(V_EXITED, &over.to_le_bytes());
        assert_eq!(settle(&mut b, &h), Err(Some(641)), "{kind:?}: exited == sum + 1 must fail check 641");
        let v_over = b.get(&b.vault).data;
        assert_eq!((word(&v_over, V_SEQ), word(&v_over, V_EXITED)), (0, over));
        assert_eq!(b.get(&batch_pda).lamports, 0);

        // Exact solvency boundary (`V_EXITED + exits_total == D_SUM`): both Rust and Lean accept.
        let exact = sum - h.exits_total;
        b.vault_put(V_EXITED, &exact.to_le_bytes());
        settle(&mut b, &h).unwrap();
        let v_ok = b.get(&b.vault).data;
        assert_eq!((word(&v_ok, V_SEQ), word(&v_ok, V_EXITED)), (1, sum));
        assert_eq!(word(&b.get(&batch_pda).data, B_LEFT), h.exits_total);
    }

    // Fresh vault (`V_EXITED == 0`): three deposits sit in the inbox (5M + 3M + 2M = 10M tail `D_SUM`),
    // while the batch consumes only the first two (`D_SUM == 8M`). Settling `8_000_001` must be refused
    // by check 641 (proving `SETTLE` bounds exits by the consumed entry's `D_SUM`, not the unconsumed tail
    // or raw vault lamports), whereas settling `8_000_000` is accepted.
    for kind in [Kind::Committee, Kind::Stakers, Kind::Entries] {
        let mut b = vault(kind, &CIRCUIT);
        b.clock(200, 1_000);
        for (n, k) in [(5_000_000, 1), (3_000_000, 2), (2_000_000, 3)] {
            deposit(&mut b, n, who(k), None).unwrap();
        }
        let consumed_sum = word(&b.get(&sealed::entry(&b, 1)).data, D_SUM);
        let tail_sum = word(&b.get(&sealed::entry(&b, 2)).data, D_SUM);
        assert_eq!(consumed_sum, 8_000_000);
        assert_eq!(tail_sum, 10_000_000);
        assert!(b.get(&b.vault).lamports >= consumed_sum + 1);

        let over_batch = Batch {
            pre: [0x5151; 4],
            post: [0x6161; 4],
            acts: 2,
            claims: ZERO,
            deposits: vec![entry(5_000_000, who(1)), entry(3_000_000, who(2))],
            exits: vec![Crossing::value(dg(who(1).as_ref()), consumed_sum + 1)],
        };
        said(&mut b, &over_batch);
        finished(&mut b);
        told(&mut b, &over_batch, &CIRCUIT).unwrap();
        let h_over = header(&b, &over_batch);
        assert_eq!(h_over.exits_total, consumed_sum + 1);
        assert_eq!(settle(&mut b, &h_over), Err(Some(641)), "{kind:?}: fresh-vault single batch exits > consumed D_SUM must fail check 641");
        assert_eq!((word(&b.get(&b.vault).data, V_SEQ), word(&b.get(&b.vault).data, V_EXITED)), (0, 0));
        assert_eq!(b.get(&at(&[BATCH_SEED, b.vault.as_ref(), &0u64.to_le_bytes()])).lamports, 0);

        // Accepting counterpart on the same fresh vault: `exits_total == consumed_sum` succeeds.
        let exact_batch = Batch {
            exits: vec![Crossing::value(dg(who(1).as_ref()), consumed_sum)],
            ..over_batch
        };
        said(&mut b, &exact_batch);
        finished(&mut b);
        told(&mut b, &exact_batch, &CIRCUIT).unwrap();
        let h_exact = header(&b, &exact_batch);
        assert_eq!(h_exact.exits_total, consumed_sum);
        settle(&mut b, &h_exact).unwrap();
        assert_eq!((word(&b.get(&b.vault).data, V_SEQ), word(&b.get(&b.vault).data, V_EXITED)), (1, consumed_sum));
        assert_eq!(word(&b.get(&at(&[BATCH_SEED, b.vault.as_ref(), &0u64.to_le_bytes()])).data, B_LEFT), consumed_sum);
    }

    // Honest two-batch cumulative accrual (no `vault_put`): batch 0 settles 5M exits out of 8M
    // consumed deposits (`V_EXITED == 5M`); batch 1 with 0 new deposits and 3_000_001 exits is refused
    // by check 641, while 3_000_000 exits brings `V_EXITED` cleanly to 8M.
    let mut b = vault(Kind::Committee, &CIRCUIT);
    b.clock(200, 1_000);
    for (n, k) in [(5_000_000, 1), (3_000_000, 2), (2_000_000, 3)] {
        deposit(&mut b, n, who(k), None).unwrap();
    }
    let batch0 = Batch {
        pre: [0x5151; 4],
        post: [0x6161; 4],
        acts: 2,
        claims: ZERO,
        deposits: vec![entry(5_000_000, who(1)), entry(3_000_000, who(2))],
        exits: vec![Crossing::value(dg(who(1).as_ref()), 5_000_000)],
    };
    said(&mut b, &batch0);
    finished(&mut b);
    told(&mut b, &batch0, &CIRCUIT).unwrap();
    let h0 = header(&b, &batch0);
    settle(&mut b, &h0).unwrap();
    assert_eq!((word(&b.get(&b.vault).data, V_SEQ), word(&b.get(&b.vault).data, V_EXITED)), (1, 5_000_000));
    assert_eq!(word(&b.get(&at(&[BATCH_SEED, b.vault.as_ref(), &0u64.to_le_bytes()])).data, B_LEFT), 5_000_000);

    let batch1_over = Batch {
        pre: batch0.post,
        post: [0x7171; 4],
        acts: 1,
        claims: ZERO,
        deposits: vec![],
        exits: vec![Crossing::value(dg(who(2).as_ref()), 3_000_001)],
    };
    said(&mut b, &batch1_over);
    finished(&mut b);
    told(&mut b, &batch1_over, &CIRCUIT).unwrap();
    let h1_over = header(&b, &batch1_over);
    assert_eq!(settle(&mut b, &h1_over), Err(Some(641)));
    assert_eq!((word(&b.get(&b.vault).data, V_SEQ), word(&b.get(&b.vault).data, V_EXITED)), (1, 5_000_000));
    assert_eq!(b.get(&at(&[BATCH_SEED, b.vault.as_ref(), &1u64.to_le_bytes()])).lamports, 0);

    let batch1_exact = Batch {
        exits: vec![Crossing::value(dg(who(2).as_ref()), 3_000_000)],
        ..batch1_over
    };
    said(&mut b, &batch1_exact);
    finished(&mut b);
    told(&mut b, &batch1_exact, &CIRCUIT).unwrap();
    let h1_exact = header(&b, &batch1_exact);
    settle(&mut b, &h1_exact).unwrap();
    assert_eq!((word(&b.get(&b.vault).data, V_SEQ), word(&b.get(&b.vault).data, V_EXITED)), (2, 8_000_000));
    assert_eq!(word(&b.get(&at(&[BATCH_SEED, b.vault.as_ref(), &1u64.to_le_bytes()])).data, B_LEFT), 3_000_000);
}
