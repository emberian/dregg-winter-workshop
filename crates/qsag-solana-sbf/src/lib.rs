//! Reusable, fixed-root Solana PQ treasury on native `sol_keccak256`:
//! - `Everyday80-1TX` (default): 1 single atomic transaction (`<= 1,232 B`, `0` staging PDAs).
//! - `Standard128`: dual-auth Cat-5 (`Jorts` + 1-use `WOTS+C-Guard`), 5 chunks + 1 atomic verify+settle tx.
//! - `Cat1-1TX`: ultra-compact Cat-1, 1 single atomic transaction (`<= 1,232 B`).
#![no_std]
pinocchio::nostd_panic_handler!();
#[cfg(target_os = "solana")]
pinocchio::no_allocator!();
#[cfg(target_os = "solana")]
use treasury::process;
#[cfg(target_os = "solana")]
pinocchio::program_entrypoint!(process, 4);

#[cfg(target_os = "solana")]
mod treasury;
pub mod wire;
