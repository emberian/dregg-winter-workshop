// SPDX-License-Identifier: AGPL-3.0-or-later
//! `dreggference` Solana SBF program (zero Anchor bloat, built on `pinocchio`).

#![no_std]
#![allow(clippy::manual_is_multiple_of, clippy::needless_range_loop)]

extern crate alloc;

pub mod channel;
pub mod cpi;
pub mod processor;
pub mod shielded_fba;

#[cfg(feature = "bpf-entrypoint")]
mod entrypoint {
    use pinocchio::{
        default_allocator, nostd_panic_handler, program_entrypoint, AccountView, Address,
        ProgramResult,
    };

    program_entrypoint!(process_instruction);
    default_allocator!();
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
