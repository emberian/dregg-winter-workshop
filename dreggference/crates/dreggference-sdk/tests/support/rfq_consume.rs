// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Signed tests of the dual-receipt boundary, independent of the proving wallets.

use super::*;
use dreggference_sdk::coreceipt_flash::{
    ix_execute_pool5_joinsplit, ix_execute_pool5_joinsplit_pair, ix_execute_pool5_rfq,
};
use dreggference_wire::anon_pool::PoolNullifierRecord;
use dreggference_wire::pool5_joinsplit::ExecutePool5JoinSplitArgs;

// First sol_log_data field is the base64-encoded DRGDISC2 tag.
const DISCOVERY: &str = "Program data: RFJHRElTQzI= ";

pub(super) fn shrink(
    svm: &mut LiteSVM,
    verifier: &Address,
    writer: &Keypair,
    stage: &Address,
    proof: &[u8],
    cost: &mut Cost,
) {
    use dreggference_sdk::pool_tab::{ix_zk_shrink_verified, zk_finish_stage_with_proof};
    use dsig_solana_wire::wire::{ERR_NOT_VERIFIED, STAGE_STATE_OFF};
    let payer = writer.pubkey();
    let shrink = ix_zk_shrink_verified(verifier, &payer, stage);
    let full = svm.get_account(stage).unwrap();
    assert!(!zk_stage_verified(&full.data));
    let packet = zk_finish_stage_with_proof(
        verifier,
        stage,
        &full.data[..STAGE_STATE_OFF],
        proof,
        shrink.clone(),
    )
    .unwrap();
    assert_eq!(packet.len(), 2);
    // Unshrunk control. Premature release fails, and final verification
    // alone leaves a header identical to the one retained below.
    let mut control = svm.clone();
    let early = send_err(
        &mut control,
        std::slice::from_ref(&shrink),
        writer,
        &[writer],
    );
    expect_custom(&early, ERR_NOT_VERIFIED, "shrink before verification");
    assert_eq!(control.get_account(stage).unwrap(), full);
    let oracle = send_meta(&mut control, &packet[..1], writer, &[writer]);
    let verified = control.get_account(stage).unwrap();
    assert!(zk_stage_verified(&verified.data));
    let other = Keypair::new();
    control.airdrop(&other.pubkey(), SOL).unwrap();
    let denied = ix_zk_shrink_verified(verifier, &other.pubkey(), stage);
    send_err(&mut control, &[denied], &other, &[&other]);
    assert_eq!(control.get_account(stage).unwrap(), verified);

    let before = svm.get_balance(&payer).unwrap();
    let receipt = cost.send_meta(svm, writer, &packet);
    let retained = svm.get_account(stage).unwrap();
    assert_eq!(retained.data, verified.data[..STAGE_STATE_OFF]);
    assert_eq!(
        retained.lamports,
        svm.minimum_balance_for_rent_exemption(STAGE_STATE_OFF)
    );
    let released = full.lamports - retained.lamports;
    assert_eq!(
        svm.get_balance(&payer),
        Some(before + released - receipt.fee)
    );
    eprintln!("RFQ first stage bytes={} retained={} refund={released} remaining={} plain_cu={} fused_cu={}",
        full.data.len(), retained.data.len(), retained.lamports,
        oracle.compute_units_consumed, receipt.compute_units_consumed);
    // A lost response cannot cause a second refund.
    let mut retry = svm.clone();
    let repeated = send_meta(&mut retry, &[shrink], writer, &[writer]);
    assert_eq!(retry.get_account(stage).unwrap(), retained);
    assert_eq!(
        retry.get_balance(&payer),
        Some(before + released - receipt.fee - repeated.fee)
    );
}

#[allow(clippy::too_many_arguments)]
pub(super) fn settle(
    svm: &mut LiteSVM,
    program: Address,
    verifier: Address,
    writer: &Keypair,
    stages: [Address; 2],
    pool_id: [u8; 32],
    expiry: u64,
    legs: &[ExecutePool5JoinSplitArgs; 2],
    rival_stage: Address,
    rival_ix: Instruction,
    cost: &mut Cost,
) {
    let payer = writer.pubkey();
    let pool = pool5_pda(&program, &pool_id).0;
    let [a, b] = legs;
    let markers =
        [a.nf0, a.nf1, b.nf0, b.nf1].map(|nf| pool5_nullifier_pda(&program, &pool_id, &nf).0);
    let snapshot = |vm: &LiteSVM| {
        (
            [pool, stages[0], stages[1]].map(|key| vm.get_account(&key)),
            markers.map(|key| vm.get_account(&key)),
        )
    };
    let build = |ss, until, pair: &[ExecutePool5JoinSplitArgs; 2]| {
        ix_execute_pool5_rfq(&program, &payer, &verifier, ss, &pool_id, until, pair)
    };
    assert!(build([stages[0]; 2], expiry, legs).is_none());
    assert!(build(stages, expiry, &[*a; 2]).is_none());
    let ix = build(stages, expiry, legs).unwrap();
    assert_eq!(ix.accounts.len(), 10);
    assert_eq!(ix.data.len(), 9 + 2 * ExecutePool5JoinSplitArgs::BODY_LEN);
    let reject = |vm: &mut LiteSVM, ix: Instruction, code: DreggError, label: &str| {
        let before = snapshot(vm);
        let funds = vm.get_balance(&payer).unwrap();
        let failed = send_err(vm, &[ix], writer, &[writer]);
        expect_custom(&failed, code as u32, label);
        assert_eq!(snapshot(vm), before, "non-atomic rejection: {label}");
        assert_eq!(vm.get_balance(&payer), Some(funds - failed.meta.fee));
        assert!(!failed.meta.logs.iter().any(|l| l.starts_with(DISCOVERY)));
        failed
    };
    let mut expired = svm.clone();
    warp_slot(&mut expired, expiry + 1);
    reject(
        &mut expired,
        ix.clone(),
        DreggError::ReceiptExpiredOrSkewed,
        "expired RFQ",
    );

    // A replacement sponsor can upload the proofs afresh, but cannot
    // take the first writer's rent by substituting its refund address.
    let mut alternative = svm.clone();
    let other = Keypair::new();
    alternative.airdrop(&other.pubkey(), SOL).unwrap();
    let mut reroute = ix.clone();
    reroute.accounts[0].pubkey = other.pubkey();
    let original = snapshot(&alternative);
    let denied = send_err(&mut alternative, &[reroute], &other, &[&other]);
    assert_eq!(snapshot(&alternative), original);
    assert_eq!(
        alternative.get_balance(&other.pubkey()),
        Some(SOL - denied.meta.fee)
    );

    // Distinguish the quoted route from the ordinary single and batch paths.
    for (stage, leg) in stages.iter().zip(legs) {
        let solo = ix_execute_pool5_joinsplit(
            &program, &payer, &verifier, stage, &pool_id, &payer, leg, None,
        );
        reject(svm, solo, DreggError::AnonPoolUnprovenOpen, "isolated leg");
    }
    if a.pool_root == b.pool_root {
        let ordinary = ix_execute_pool5_joinsplit_pair(
            &program,
            &payer,
            &verifier,
            &stages[0],
            &pool_id,
            [&payer; 2],
            [a, b],
            None,
        )
        .unwrap();
        reject(
            svm,
            ordinary,
            DreggError::AnonPoolUnprovenOpen,
            "ordinary batch",
        );
    }
    let mut changed = *legs;
    changed[1].memo_hash[0] ^= 1;
    let mut changed_payment = *legs;
    changed_payment[1].cm_out0[4] ^= 1;
    let mut changed_order = *legs;
    changed_order[1].nf1[4] ^= 1;
    let mut changed_output = *legs;
    changed_output[0].cm_out1[31] ^= 1;
    for bad in [
        build(stages, expiry + 1, legs),
        build(stages, expiry, &changed),
        build(stages, expiry, &changed_output),
        build(stages, expiry, &changed_payment),
        build(stages, expiry, &changed_order),
        build([stages[1], stages[0]], expiry, &[*b, *a]),
        build([stages[1], stages[0]], expiry, legs),
        // A valid independent spend is not the second quoted receipt.
        build([stages[0], rival_stage], expiry, legs),
    ] {
        reject(
            svm,
            bad.unwrap(),
            DreggError::AnonPoolUnprovenOpen,
            "quote binding",
        );
    }
    // Bypass SDK checks for malformed wire data.
    let mut reused = ix.clone();
    reused.accounts[2].pubkey = stages[0];
    reject(
        svm,
        reused,
        DreggError::InvalidInstruction,
        "duplicate stage",
    );
    let replace_second = |leg: ExecutePool5JoinSplitArgs| {
        let mut bad = ix.clone();
        bad.data[9 + ExecutePool5JoinSplitArgs::BODY_LEN..]
            .copy_from_slice(&leg.encode_bytes()[1..]);
        bad
    };
    let mut duplicate = *b;
    duplicate.nf0 = a.nf1;
    reject(
        svm,
        replace_second(duplicate),
        DreggError::Pool5Invalid,
        "duplicate across legs",
    );
    let mut public = *b;
    public.relayer_fee = 1;
    reject(
        svm,
        replace_second(public),
        DreggError::InvalidInstruction,
        "nonzero outflow",
    );
    let mut stale = *b;
    stale.pool_root = [0; 32];
    reject(
        svm,
        replace_second(stale),
        DreggError::AnonPoolUnknownRoot,
        "missing root",
    );

    // Rollback after BOTH stage closes and the first leg's effects. Compare
    // the pool bytes, both stage balances and data, and every marker account.
    let mut race = svm.clone();
    send_meta(
        &mut race,
        std::slice::from_ref(&rival_ix),
        writer,
        &[writer],
    );
    assert!(race.get_account(&rival_stage).is_none());
    assert!(markers[..2].iter().all(|k| race.get_account(k).is_none()));
    assert!(markers[2..].iter().any(|k| race.get_account(k).is_some()));
    let failure = reject(
        &mut race,
        ix.clone(),
        DreggError::NullifierAlreadySpent,
        "second leg spent",
    );
    let success = format!("Program {verifier} success");
    assert_eq!(
        failure
            .meta
            .logs
            .iter()
            .filter(|l| l.starts_with(&success))
            .count(),
        2
    );
    assert!(stages
        .iter()
        .all(|s| zk_stage_verified(&race.get_account(s).unwrap().data)));

    // The inclusive deadline itself still permits settlement. Compute all
    // four inserts against the independent host state transition.
    warp_slot(svm, expiry);
    let mut expected = svm.get_account(&pool).unwrap().data;
    {
        let mut mirror = Pool5State::load(expected.as_mut_slice()).unwrap();
        for leg in legs {
            mirror.insert_leaf(leg.cm_out0).unwrap();
            mirror.insert_leaf(leg.cm_out1).unwrap();
        }
    }
    let rent: u64 = stages.iter().map(|k| svm.get_balance(k).unwrap()).sum();
    let before = svm.get_balance(&payer).unwrap();
    let receipt = cost.send_meta(svm, writer, std::slice::from_ref(&ix));
    assert_eq!(svm.get_account(&pool).unwrap().data, expected);
    assert_eq!(
        receipt
            .logs
            .iter()
            .filter(|l| l.starts_with(DISCOVERY))
            .count(),
        2
    );
    assert!(stages.iter().all(|s| svm.get_account(s).is_none()));
    assert!(zk_stage_verified(
        &svm.get_account(&rival_stage).unwrap().data
    ));
    let mut locked = 0;
    for (key, nf) in markers.iter().zip([a.nf0, a.nf1, b.nf0, b.nf1]) {
        let marker = svm.get_account(key).unwrap();
        assert_eq!(marker.owner, program);
        let record = PoolNullifierRecord::unpack(&marker.data).unwrap();
        assert_eq!(
            (record.pool_id, record.nullifier, record.spent_slot),
            (pool_id, nf, expiry)
        );
        locked += marker.lamports;
    }
    assert_eq!(
        svm.get_balance(&payer),
        Some(before + rent - locked - receipt.fee)
    );
    eprintln!(
        "RFQ stage rent returned={rent} marker reserve={locked} CU={} fee={} rival rollback CU={} fee={}",
        receipt.compute_units_consumed, receipt.fee,
        failure.meta.compute_units_consumed, failure.meta.fee
    );
    let settled = snapshot(svm);
    send_err(svm, &[ix], writer, &[writer]);
    assert_eq!(snapshot(svm), settled);
    reject(
        svm,
        rival_ix,
        DreggError::NullifierAlreadySpent,
        "rival after RFQ",
    );
}
