// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-Copy PDA `Ring71 + OuterLab` (`n0 = 900+`, `0 B` SBF heap) and
//! Batched Multi-Projection `PTQ1_0` Sumcheck + Static-Weight Opening SBF Verifier.

#![cfg_attr(target_os = "solana", no_std)]
#![allow(clippy::manual_is_multiple_of, clippy::needless_range_loop)]

pub use dreggference_wire::{fp, keccak, ring71};
pub mod processor;
pub mod sumcheck;
pub mod zero_copy_olab;

#[cfg(not(target_os = "solana"))]
pub mod client;
#[cfg(not(target_os = "solana"))]
pub mod prover;

#[cfg(target_os = "solana")]
mod entrypoint {
    use pinocchio::{
        no_allocator, nostd_panic_handler, program_entrypoint, AccountView, Address, ProgramResult,
    };

    program_entrypoint!(process, 4);
    nostd_panic_handler!();
    no_allocator!();

    #[inline(always)]
    fn process(
        program_id: &Address,
        accounts: &mut [AccountView],
        instruction_data: &[u8],
    ) -> ProgramResult {
        crate::processor::process_instruction(program_id, accounts, instruction_data)
    }
}
