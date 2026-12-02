//! Reusable, fixed-root threshold custody with a program-owned verification cursor.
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
