// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Native witness for Dreggference.ClaimOrder. One worker takes the
//! earned prefix before a deputy supplies the next voucher. In the
//! other history the deputy arrives first. Compare both the packed
//! tab and the distribution computed before recipient fallback.
#![cfg(feature = "alloc")]

use dreggference_wire::{
    protocol::{compute_payment_split, DEFAULT_TREASURY_BPS, NATIVE_SOL_MINT},
    receipt::sha256,
    tab_escrow::{
        tab_chain_id, ClaimPqTabArgs, OpenPqTabArgs, TabEscrow, TabEscrowError,
        MIN_CLAIM_GRACE_SLOTS,
    },
    tab_voucher::{keccak256_single_block, CheckpointedTabPayer},
};

#[test]
fn same_checkpoint_different_recipient_totals() {
    let tab = [1; 32];
    let worker = [2; 32];
    let mut terms = OpenPqTabArgs {
        nonce: [3; 32],
        allowance_id: [4; 32],
        pay_root: [0; 32],
        max_ticks: 4,
        unit_price: 4,
        expiry_slot: 5_000,
        claim_grace_slots: MIN_CLAIM_GRACE_SLOTS,
        payer_pq_root: [5; 32],
        worker_ed448_id: [6; 32],
        model_id: 7,
        payment_decimals: 9,
    };
    let chain = tab_chain_id(
        sha256,
        &tab,
        &terms.allowance_id,
        &terms.payer_pq_root,
        &worker,
        &terms.worker_ed448_id,
    );
    let (mut payer, root) =
        CheckpointedTabPayer::new(tab, terms.allowance_id, chain, terms.max_ticks, [7; 32])
            .unwrap();
    terms.pay_root = root;
    assert_eq!(terms.validate(100, &NATIVE_SOL_MINT), Ok(16));
    let mut voucher = |tick| ClaimPqTabArgs {
        tick,
        preimage: payer.issue_tick(tick).unwrap().preimage,
    };
    let (first, second) = (voucher(1), voucher(2));
    let mut staged = TabEscrow::opened(
        sha256,
        &tab,
        [8; 32],
        worker,
        &terms,
        NATIVE_SOL_MINT,
        254,
        0,
    );
    let mut direct = staged;
    let claim = |e: &mut TabEscrow, v: &ClaimPqTabArgs| {
        e.claim(v, |block| keccak256_single_block(block).unwrap())
    };
    let a = claim(&mut staged, &first).unwrap();
    let mut disk = [0; TabEscrow::LEN];
    staged.pack(&mut disk).unwrap();
    let mut resumed = TabEscrow::unpack(&disk).unwrap();
    let b = claim(&mut resumed, &second).unwrap();
    let all = claim(&mut direct, &second).unwrap();
    assert_eq!(
        claim(&mut direct, &first),
        Err(TabEscrowError::StaleOrOutOfRange)
    );
    assert_eq!(resumed, direct);
    assert_eq!(a + b, all);
    assert_eq!(resumed.remaining_deposit(), Ok(8));

    let split = |gross| compute_payment_split(gross, false, DEFAULT_TREASURY_BPS, 0).unwrap();
    let (early, rest, once) = (split(a), split(b), split(all));
    assert_eq!(
        (
            early.worker_payout + rest.worker_payout,
            early.treasury_payout + rest.treasury_payout
        ),
        (8, 0)
    );
    assert_eq!((once.worker_payout, once.treasury_payout), (7, 1));
}
