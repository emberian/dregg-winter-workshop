// SPDX-License-Identifier: AGPL-3.0-or-later
//! A vault's ledger that runs a program of Solana, as `MOVER` is shown it: the name that the vault has of it, claims that were opened for the vault, and the program sealed.
use dsig_solana_wire::claim_run::{self as run, bytes, dg};
use dsig_solana_wire::crossing::strict_elf;
use dsig_solana_wire::keccak::HostKeccak256 as H;
use dsig_solana_wire::semvm::settle;
use solana_address::Address;

/// Where the claims are, and the sealed program: accounts of the vault's program.
pub const CLAIMS: Address = Address::new_from_array([77; 32]);
pub const SEALED: Address = Address::new_from_array([79; 32]);

pub struct Ledger {
    /// What the vault has at `V_EXECUTION`, and the keys that it is made of beside the ledger's own name.
    pub execution: [u8; 32],
    pub keys: Vec<u8>,
    pub claims: Vec<u8>,
    pub sealed: Vec<u8>,
}

/// The ledger of `vault`, which has `program` with the code `elf`.
pub fn with(vault: &Address, program: &Address, elf: &[u8]) -> Ledger {
    let (code, ro, entry) = strict_elf(elf).unwrap();
    let key = dg(program.as_ref());
    let tail = [ro, &vec![0; ro.len().next_multiple_of(8) - ro.len()]].concat();
    let head: Vec<u8> = [run::PROGRAM_MAGIC, key[0], key[1], key[2], key[3], 3, entry, code.len() as u64 / 8, ro.len() as u64, run::TEXT_BASE].iter().flat_map(|w| w.to_le_bytes()).collect();
    let words = [&head[..], code, &tail].concat();
    let digest = [0x5e; 32];
    let sealed = [&b"WPRGVK01"[..], &[1; 32], &digest, &[1, 0, 0, 0], &(words.len() as u32 + 4).to_le_bytes(), &[0; 4], &[0xff; 4], &words].concat();
    // An account of claims (`claim_run::Head`): of the vault, a ledger's name, a rent, two programs.
    let (inst, keys) = ([21, 22, 23, 24], [[8u8; 32], [9; 32]].concat());
    let mut claims = vec![0; run::HEAD + 2_000];
    let mut word = |i: usize, x: &[u8]| claims[8 * i..8 * i + x.len()].copy_from_slice(x);
    word(0, &run::MAGIC.to_le_bytes());
    word(5, vault.as_ref());
    word(9, bytes(&inst));
    word(430, &run::RENT[..16]);
    word(433, &2u64.to_le_bytes());
    word(434, &[4; 32]);
    word(438, program.as_ref());
    word(450, &digest);
    word(454, &digest);
    Ledger { execution: settle::name(&H, &inst, &keys), keys, claims, sealed }
}
