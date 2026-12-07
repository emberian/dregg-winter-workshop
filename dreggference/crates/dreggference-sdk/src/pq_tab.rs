// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Instruction builders for `DRGTAB01` post-quantum `Tab` escrows (`OPEN_PQ_TAB`,
//! `CLAIM_PQ_TAB_TICKS`, `INITIATE_TAB_EXPIRY`, `FINALIZE_TAB_EXPIRY`).

use dreggference_wire::channel::sha256;
use dreggference_wire::tab_escrow::{
    ix, tab_chain_id, ClaimPqTabArgs, OpenPqTabArgs, MAX_CLAIM_STEP_TICKS, SEED_PQ_TAB,
};
use dreggference_wire::tab_voucher::{keccak256_single_block, payword_input, TabTickVoucher};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_system_interface::program as system_program;

use crate::config_pda;
use crate::ed448_slash::node_id_pda;
use crate::operator_bond_pda;

/// `[SEED_PQ_TAB, payer, nonce]`; the address is also the `PayWord` `tab_id`.
pub fn pq_tab_pda(program: &Address, payer: &Address, nonce: &[u8; 32]) -> (Address, u8) {
    Address::find_program_address(&[SEED_PQ_TAB, payer.as_ref(), nonce], program)
}

/// The `PayWord` `chain_id` the program derives at open; the payer needs it before computing
/// `pay_root`, and the worker pins its `TabTickVerifier` to it.
pub fn pq_tab_chain_id(
    tab: &Address,
    allowance_id: &[u8; 32],
    payer_pq_root: &[u8; 32],
    worker: &Address,
    worker_ed448_id: &[u8; 32],
) -> [u8; 32] {
    tab_chain_id(
        sha256,
        tab.as_array(),
        allowance_id,
        payer_pq_root,
        worker.as_array(),
        worker_ed448_id,
    )
}

/// `OPEN_PQ_TAB`: the payer funds `max_ticks * unit_price` lamports into the escrow.
pub fn ix_open_pq_tab(program: &Address, payer: &Address, worker: &Address, args: &OpenPqTabArgs) -> Instruction {
    let tab = pq_tab_pda(program, payer, &args.nonce).0;
    let mut data = Vec::with_capacity(1 + OpenPqTabArgs::LEN);
    data.push(ix::OPEN_PQ_TAB);
    data.extend_from_slice(&args.encode());
    Instruction {
        program_id: *program,
        accounts: vec![
            AccountMeta::new(*payer, true),
            AccountMeta::new(tab, false),
            AccountMeta::new_readonly(config_pda(program).0, false),
            AccountMeta::new_readonly(operator_bond_pda(program, worker).0, false),
            AccountMeta::new_readonly(node_id_pda(program, worker).0, false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
        data,
    }
}

/// `CLAIM_PQ_TAB_TICKS` for one checkpoint `(tick, preimage)`; needs no signature from anyone.
pub fn ix_claim_pq_tab_ticks(
    program: &Address,
    tab: &Address,
    worker: &Address,
    args: &ClaimPqTabArgs,
) -> Instruction {
    let mut data = Vec::with_capacity(1 + ClaimPqTabArgs::LEN);
    data.push(ix::CLAIM_PQ_TAB_TICKS);
    data.extend_from_slice(&args.encode());
    Instruction {
        program_id: *program,
        accounts: vec![AccountMeta::new(*tab, false), AccountMeta::new(*worker, false)],
        data,
    }
}

/// Split a worker's highest verified voucher into the checkpoint claims the program accepts
/// (each `<= MAX_CLAIM_STEP_TICKS` steps past the previous one), ascending from `settled_tick`.
/// Earlier checkpoint preimages are derived forward from the voucher preimage, so the worker
/// needs to hold only its highest tick.
pub fn pq_tab_claim_checkpoints(
    chain_id: &[u8; 32],
    settled_tick: u32,
    voucher: &TabTickVoucher,
) -> Vec<ClaimPqTabArgs> {
    if voucher.tick <= settled_tick {
        return Vec::new();
    }
    let mut ticks = Vec::new();
    let mut t = voucher.tick;
    loop {
        ticks.push(t);
        if t - settled_tick <= MAX_CLAIM_STEP_TICKS {
            break;
        }
        t -= MAX_CLAIM_STEP_TICKS;
    }
    let mut out = Vec::with_capacity(ticks.len());
    let mut cur = voucher.preimage;
    let mut at = voucher.tick;
    for &tick in &ticks {
        while at > tick {
            cur = keccak256_single_block(&payword_input(&voucher.tab_id, chain_id, &cur))
                .expect("104 B fits one block");
            at -= 1;
        }
        out.push(ClaimPqTabArgs { tick, preimage: cur });
    }
    out.reverse();
    out
}

/// `INITIATE_TAB_EXPIRY` (permissionless).
pub fn ix_initiate_tab_expiry(program: &Address, tab: &Address) -> Instruction {
    Instruction {
        program_id: *program,
        accounts: vec![AccountMeta::new(*tab, false)],
        data: vec![ix::INITIATE_TAB_EXPIRY],
    }
}

/// `FINALIZE_TAB_EXPIRY` (permissionless): refunds the committed payer and closes the escrow.
pub fn ix_finalize_tab_expiry(program: &Address, tab: &Address, payer: &Address) -> Instruction {
    Instruction {
        program_id: *program,
        accounts: vec![AccountMeta::new(*tab, false), AccountMeta::new(*payer, false)],
        data: vec![ix::FINALIZE_TAB_EXPIRY],
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::tab_escrow::TabEscrow;
    use dreggference_wire::tab_voucher::CheckpointedTabPayer;

    #[test]
    fn checkpoints_replay_through_the_escrow_state_machine() {
        let program = Address::new_from_array([9; 32]);
        let payer = Address::new_from_array([1; 32]);
        let worker = Address::new_from_array([2; 32]);
        let mut args = OpenPqTabArgs {
            nonce: [4; 32],
            allowance_id: [5; 32],
            pay_root: [0; 32],
            max_ticks: 3 * MAX_CLAIM_STEP_TICKS,
            unit_price: 3,
            expiry_slot: 10_000,
            claim_grace_slots: 500,
            payer_pq_root: [6; 32],
            worker_ed448_id: [7; 32],
        };
        let (tab, bump) = pq_tab_pda(&program, &payer, &args.nonce);
        let chain = pq_tab_chain_id(&tab, &args.allowance_id, &args.payer_pq_root, &worker, &args.worker_ed448_id);
        let (mut stream, root) =
            CheckpointedTabPayer::new(*tab.as_array(), args.allowance_id, chain, args.max_ticks, [8; 32]).unwrap();
        args.pay_root = root;
        let mut escrow =
            TabEscrow::opened(sha256, tab.as_array(), *payer.as_array(), *worker.as_array(), &args, bump);
        assert_eq!(escrow.chain_id, chain);

        let top = stream.issue_tick(2 * MAX_CLAIM_STEP_TICKS + 7).unwrap();
        let voucher = TabTickVoucher {
            tab_id: top.tab_id,
            allowance_id: top.allowance_id,
            tick: top.tick,
            preimage: top.preimage,
        };
        let claims = pq_tab_claim_checkpoints(&chain, 0, &voucher);
        assert_eq!(claims.len(), 3);
        let host = |i: &[u8; 104]| keccak256_single_block(i).unwrap();
        let mut paid = 0u64;
        for c in &claims {
            paid += escrow.claim(tab.as_array(), c, host).unwrap();
        }
        assert_eq!(escrow.settled_tick, voucher.tick);
        assert_eq!(paid, u64::from(voucher.tick) * 3);
        assert!(pq_tab_claim_checkpoints(&chain, voucher.tick, &voucher).is_empty());

        let ix = ix_open_pq_tab(&program, &payer, &worker, &args);
        assert_eq!(ix.accounts[1].pubkey, tab);
        assert_eq!(ix.data.len(), 1 + OpenPqTabArgs::LEN);
    }
}
