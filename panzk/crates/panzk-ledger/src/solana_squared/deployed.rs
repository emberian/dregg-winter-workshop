// SPDX-License-Identifier: AGPL-3.0-or-later
//! Solana programs that anybody deploys on a ledger while it runs.
//!
//! **Where one is.** At `address` the ledger has an account under the key [`vk`], whose commitment is the program's [`name`]: the first 32 bytes of the digest
//! `solana-squared.program/v2` with zeros in the place of the address. The address is made of the name ([`home`]), so it cannot be in it, and the state root says which name is at which address. The
//! programs that a chain begins with are in the chain's name instead ([`super::evidence::Chain`]), under their addresses.
//!
//! **Nobody changes one.** [`vk`] is a digest of a text. It is the key of no signer, no one-time tree and no circuit, so there is no leg of such an account and no change of its key. What is at the
//! address in the root that a batch begins with is there after every step of the batch.
//!
//! **An address that is known before the bytes.** A program may have its own address compiled in (`declare_id!`). For it somebody makes an account under a one-time key, builds the program for the
//! address of that, and gives the account the program's name and then the key [`vk`]. The record is the same but for its count.
//!
//! **Its accounts** are made only where nothing came down from above ([`cpi::Came`]), and never leave. When the vault of the ledger freezes, the lamports in them stay in it (Lean
//! `FrozenVaultItems`: another program's account that was made in the ledger has no receipt).

use sha2::{Digest as _, Sha256};
use solana_program_runtime::solana_sbpf::ebpf::hash_symbol_name;

use super::evidence::{Address, BRIDGE_PROGRAM};
use super::step::sbpf_evidence_book::ProgramEntry;
use super::step::{Root, short};
use crate::sbpf_zk_exec::cpi::{self, Program, Reserved};
use crate::sbpf_zk_exec::elf;
use crate::solana_slot::partial_zk::{SPL_TOKEN_PROGRAM_ID, SYSTEM_PROGRAM_ID, TOKEN_2022_PROGRAM_ID};

pub use dsig_solana_wire::deployed::{OVERHEAD, PER_BYTE, home, price, salt, vk};

/// The longest file that is taken.
pub const MOST_ELF: usize = 1 << 20;

/// What the account's commitment is.
pub fn name(p: &Program) -> Root {
    short(&ProgramEntry::of(p).digest(&[0; 32]))
}

/// The syscalls that a ledger answers. The clock is not among them: a ledger has none.
const HERE: [&str; 21] = [
    "abort", "sol_panic_", "sol_log_", "sol_log_64_", "sol_log_compute_units_", "sol_log_pubkey", "sol_log_data", "sol_memcpy_", "sol_memmove_", "sol_memset_", "sol_memcmp_", "sol_sha256",
    "sol_set_return_data", "sol_get_return_data", "sol_get_stack_height", "sol_create_program_address", "sol_try_find_program_address", "sol_get_rent_sysvar", "sol_get_sysvar",
    "sol_invoke_signed_c", "sol_invoke_signed_rust",
];

/// Those that Solana has and a ledger does not: a run that comes to one fails.
const ABOVE_ONLY: [&str; 19] = [
    "sol_get_clock_sysvar", "sol_get_epoch_schedule_sysvar", "sol_get_epoch_rewards_sysvar", "sol_get_fees_sysvar", "sol_get_last_restart_slot", "sol_get_epoch_stake", "sol_get_processed_sibling_instruction",
    "sol_keccak256", "sol_blake3", "sol_sha512", "sol_poseidon", "sol_secp256k1_recover", "sol_curve_validate_point", "sol_curve_group_op", "sol_curve_multiscalar_mul", "sol_curve_pairing_map",
    "sol_alt_bn128_group_op", "sol_alt_bn128_compression", "sol_big_mod_exp",
];

/// The name of the syscall with this number, among `of`.
fn named(n: u32, of: &[&'static str]) -> Option<&'static str> {
    of.iter().find(|s| hash_symbol_name(s.as_bytes()) == n).copied()
}

/// A file that a ledger takes.
#[derive(Clone, Debug)]
pub struct Checked {
    /// To run here.
    pub program: Program,
    pub name: Root,
    /// The SHA-256 of the file.
    pub file: [u8; 32],
    /// The syscalls of Solana that it has in it and no ledger answers.
    pub lacks: Vec<&'static str>,
}

/// Read a program's file as Solana's loader does, and refuse what could never run.
pub fn check(file: &[u8]) -> Result<Checked, String> {
    if file.len() > MOST_ELF {
        return Err(format!("the program has {} bytes, and a ledger takes {MOST_ELF} at most", file.len()));
    }
    if !file.starts_with(b"\x7fELF") {
        return Err("not an ELF file: send the .so that cargo build-sbf writes".into());
    }
    let program = elf::load(file)?;
    let mut lacks = Vec::new();
    let mut code = program.code().iter();
    while let Some(w) = code.next() {
        // An lddw takes two slots, and the second is no instruction.
        if w & 0xff == 0x18 {
            code.next();
        }
        // The loader has written a call inside the program as one of source 1.
        if w & 0xff != 0x85 || w >> 12 & 0xf != 0 {
            continue;
        }
        let n = (w >> 32) as u32;
        if named(n, &HERE).is_some() {
            continue;
        }
        let s = named(n, &ABOVE_ONLY).ok_or_else(|| format!("the program calls a syscall that Solana does not have (its hash is {n:#010x})"))?;
        if !lacks.contains(&s) {
            lacks.push(s);
        }
    }
    let program = program.deployed_here();
    Ok(Checked { name: name(&program), program, file: Sha256::digest(file).into(), lacks })
}

/// Whether no program may be deployed at `at`: the loaders', the System program's, the token programs' and the bridge's own addresses.
pub fn is_reserved(at: &Address) -> bool {
    let r = Reserved::runtime();
    [SYSTEM_PROGRAM_ID, SPL_TOKEN_PROGRAM_ID, TOKEN_2022_PROGRAM_ID, BRIDGE_PROGRAM, cpi::BRIDGE_PROGRAM, r.upgradeable_loader].contains(at) || r.refused.contains(at)
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::*;
    use crate::sbpf_zk_exec::cpi::{INVOKE_SIGNED_C, INVOKE_SIGNED_RUST};
    use crate::sbpf_zk_exec::syscall_number as number;

    const TOKEN: &[u8] = include_bytes!("../../../../../solana-lift/programs/spl_token.so");

    #[test]
    fn the_names_of_syscalls_are_those_of_their_numbers() {
        // Those that the machine answers (`SbpfSyscalls::call`), but for the clock, which no ledger has.
        let answered = [
            number::ABORT, number::PANIC, number::LOG, number::LOG_64, number::LOG_COMPUTE_UNITS, number::LOG_PUBKEY, number::LOG_DATA, number::MEMCPY, number::MEMMOVE, number::MEMSET, number::MEMCMP,
            number::SHA256, number::SET_RETURN_DATA, number::GET_RETURN_DATA, number::GET_STACK_HEIGHT, number::CREATE_PROGRAM_ADDRESS, number::TRY_FIND_PROGRAM_ADDRESS, number::GET_RENT_SYSVAR,
            number::GET_SYSVAR, INVOKE_SIGNED_C, INVOKE_SIGNED_RUST,
        ];
        assert_eq!(HERE.map(|s| hash_symbol_name(s.as_bytes())).into_iter().collect::<BTreeSet<_>>(), answered.into_iter().collect());
        assert_eq!(named(number::GET_CLOCK_SYSVAR, &ABOVE_ONLY), Some("sol_get_clock_sysvar"));
        assert!(ABOVE_ONLY.iter().all(|s| !HERE.contains(s)));
    }

    #[test]
    fn a_name_is_of_the_code_and_not_of_an_address() {
        let c = check(TOKEN).unwrap();
        assert!(c.program.is_native());
        assert_eq!(c.name, name(&elf::load(TOKEN).unwrap()));
        assert_ne!(c.name, short(&ProgramEntry::of(&c.program).digest(&SPL_TOKEN_PROGRAM_ID)), "a chain's own program is named with its address");
        assert_ne!(home(&c.name, 0), home(&c.name, 1));
        assert!(is_reserved(&SPL_TOKEN_PROGRAM_ID) && is_reserved(&SYSTEM_PROGRAM_ID) && !is_reserved(&[7; 32]));
    }

    /// Each file beside the one that is taken, with one thing changed.
    #[test]
    fn a_file_that_cannot_run_is_refused() {
        assert!(check(TOKEN).is_ok());
        let with = |f: &dyn Fn(&mut Vec<u8>)| {
            let mut b = TOKEN.to_vec();
            f(&mut b);
            check(&b).map(drop).unwrap_err()
        };
        assert!(with(&|b| b[48..52].copy_from_slice(&4u32.to_le_bytes())).starts_with("sBPF ELF"), "version 4");
        assert!(with(&|b| b.truncate(60)).starts_with("sBPF ELF"));
        assert!(with(&|b| b[0] = 0).starts_with("not an ELF"));
        assert!(with(&|b| b.resize(MOST_ELF + 1, 0)).contains("at most"));
    }

    /// The same file with one letter changed in the name of a syscall that it calls.
    #[test]
    fn a_syscall_that_nobody_has_is_refused() {
        let at = TOKEN.windows(9).position(|w| w == b"\0sol_log_").expect("the token program logs");
        let mut b = TOKEN.to_vec();
        b[at + 5] = b'k';
        let e = check(&b).map(drop).unwrap_err();
        assert!(e.contains(&format!("{:#010x}", hash_symbol_name(b"sol_kog_"))), "{e}");
    }
}
