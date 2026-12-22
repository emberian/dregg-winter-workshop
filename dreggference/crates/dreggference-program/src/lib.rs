// SPDX-License-Identifier: AGPL-3.0-or-later
//! Zero-alloc `#![no_std]` Solana SBF program for `dreggference` (`0 B` heap, `pinocchio 0.12.0`):
//! `$DREGG` operator bonds, `PTQ1_0` model registry, `DRGTAB01` post-quantum `Tab` escrows (SOL,
//! Token-2022 `$DREGG`, or SPL) settled by `sol_keccak256` `PayWord` preimage chains, `UserVault` deposits paying any payee through
//! closeable `PayChannel`s settled by one Merkle `PayWord` proof, `Dispute58` bond-direct slashing and the
//! non-interactive column-scan and single-hop (`BF16` / `FP8`) slashes, all gated on an on-chain `ML-DSA-44` receipt
//! verification, `DRGPOOL4`/`DRGPOOL5`/`DRGPNUL1`
//! unlinkable anonymous Merkle pools, and on-chain `Ed448` operator identity with multi-transaction
//! `Ed448` fraud slashing, and the keyless `ZkSpineVault` treasury of an operatorless spine with its
//! optimistic respond-or-slash `SpineTip` bridge.

#![cfg_attr(target_os = "solana", no_std)]
#![allow(clippy::manual_is_multiple_of, clippy::needless_range_loop)]

pub mod bond_dispute;
pub mod coreceipt_flash;
pub mod cpi;
pub mod ed448_slash;
pub mod hop_slash;
pub mod operator_endpoint;
mod origin;
pub mod pay_channel;
pub mod pool5_memo;
pub mod pq_receipt;
pub mod pq_tab;
pub mod processor;
pub mod scan_slash;
pub mod spine_vault;

#[cfg(target_os = "solana")]
mod entrypoint {
    use pinocchio::{
        no_allocator, nostd_panic_handler, program_entrypoint, AccountView, Address, ProgramResult,
    };

    program_entrypoint!(process_instruction);
    no_allocator!();
    nostd_panic_handler!();

    #[inline(always)]
    fn process_instruction(
        program_id: &Address,
        accounts: &mut [AccountView],
        instruction_data: &[u8],
    ) -> ProgramResult {
        crate::processor::process_instruction(program_id, accounts, instruction_data)
    }
}
