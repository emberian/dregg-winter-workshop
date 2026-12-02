// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `dreggference-agent-vault`: zero-Anchor `pinocchio` Solana SBF program enforcing
//! deterministic AI agent vault policies:
//! - Closed typed action execution (zero arbitrary instructions / accounts / memos),
//! - Owner-pinned liquidity pool registry and exact oracle slippage floor,
//! - Cumulative drawdown cap from monotonically ratcheted high-water mark,
//! - Per-epoch cumulative notional spend velocity cap,
//! - Convex risk polytope (`A x' <= b`) with exact `i128` primal slack and Farkas
//!   dual consistency witness verification.

#![no_std]

extern crate alloc;

pub mod processor;
pub mod state;
pub mod wire;

#[cfg(all(feature = "bpf-entrypoint", target_os = "solana"))]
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
