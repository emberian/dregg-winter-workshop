// SPDX-License-Identifier: AGPL-3.0-or-later
//! The vault's handlers that Lean writes (`solana-lift/lean/SolanaLift/Vault`), in LiteSVM beside the Rust program they stand in for: every transaction here goes to both
//! from the same accounts. Both take it, and every account is the same afterwards to the byte, or neither does.
//!
//! `artifacts/vault_handlers.so` (`scripts/emit-all solift/vault-handlers`, or `LEAN_VAULT_SO`) is the Lean program and `SOLANA_SQUARED_SBF_SO` the Rust one.

use dsig_solana_wire::bridge_vault as v;
use dsig_solana_wire::keccak::HostKeccak256 as H;
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction::Transaction;

#[path = "lean_vault/calls.rs"]
mod calls;
#[path = "lean_vault/claims.rs"]
mod claims;
#[path = "lean_vault/crank.rs"]
mod crank;
#[path = "lean_vault/crossing.rs"]
mod crossing;
#[path = "lean_vault/decider.rs"]
mod decider;
#[path = "lean_vault/guests.rs"]
mod guests;
#[path = "lean_vault/invoke.rs"]
mod invoke;
#[path = "lean_vault/life.rs"]
mod life;
#[path = "lean_vault/lifecycle.rs"]
mod lifecycle;
#[path = "lean_vault/mutants.rs"]
mod mutants;
#[path = "lean_vault/node.rs"]
mod node;
#[path = "lean_vault/orders.rs"]
mod orders;
#[path = "lean_vault/out.rs"]
mod out;
#[path = "lean_vault/sealed.rs"]
mod sealed;
#[path = "lean_vault/settle.rs"]
mod settle;
#[path = "lean_vault/solvency.rs"]
mod solvency;
#[path = "lean_vault/stakers.rs"]
mod stakers;
#[path = "lean_vault/tokens.rs"]
mod tokens;
#[path = "lean_vault/vault_guards.rs"]
mod vault_guards;

const PROGRAM: Address = Address::new_from_array([97; 32]);
const SYSTEM: Address = Address::new_from_array([0; 32]);
/// `ComputeBudget111111111111111111111111111111`.
const COMPUTE_BUDGET: Address = Address::new_from_array([
    3, 6, 70, 111, 229, 33, 23, 50, 255, 236, 173, 186, 114, 195, 155, 231, 188, 140, 229, 187, 197, 247, 18, 107, 44, 67, 155, 58, 64, 0, 0, 0,
]);

/// Where the two programs are, unless a variable says otherwise.
const RUST: (&str, &str) = ("SOLANA_SQUARED_SBF_SO", "../solana-squared-sbf/target/deploy/solana_squared_sbf.so");
const LEAN: (&str, &str) = ("LEAN_VAULT_SO", "artifacts/vault_handlers.so");
/// The features by which an account is a region of its own: `virtual_address_space_adjustments` and `account_data_direct_mapping`.
const LAYOUT: [Address; 2] = [Address::from_str_const("7VgiehxNxu53KdxgLspGQY8myE6f7UokaWa4jsGcaSz"), Address::from_str_const("CR3dVN2Yoo95Y96kLSTaziWDAQT2MNEpiWh5cqVq2pNE")];

fn rw(k: Address) -> AccountMeta {
    AccountMeta::new(k, false)
}
fn ro(k: Address) -> AccountMeta {
    AccountMeta::new_readonly(k, false)
}
fn by(k: Address) -> AccountMeta {
    AccountMeta::new(k, true)
}
fn at(seeds: &[&[u8]]) -> Address {
    Address::find_program_address(seeds, &PROGRAM).0
}
fn word(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(b[at..at + 8].try_into().unwrap())
}

/// The two programs, each on a chain of its own with the same accounts.
struct Both {
    rust: LiteSVM,
    lean: LiteSVM,
    /// Both again, on a chain that hands a program its accounts as Solana did before `virtual_address_space_adjustments` and `account_data_direct_mapping`: in one copied buffer.
    /// `SolanaLift.Layout` proves that a run in today's layout is the same run in that one.
    older: [LiteSVM; 2],
    payer: Keypair,
    vault: Address,
    /// Whether to print what each took, and to ask that every fault is a check's: a mutant may have an account end before the field that is read.
    quiet: bool,
    /// What a mutant has that the transaction it was made from has not.
    changed: Vec<String>,
}

impl Both {
    fn new() -> Self {
        let chain = |var: &str, or: &str, older: bool| {
            let so = std::env::var(var).unwrap_or_else(|_| format!("{}/{or}", env!("CARGO_MANIFEST_DIR")));
            let mut features = LiteSVM::mainnet_feature_set();
            if older {
                LAYOUT.iter().for_each(|f| features.deactivate(f));
            }
            let mut svm = LiteSVM::new().with_feature_set(features).with_builtins().with_precompiles().with_sigverify(true);
            svm.add_program(PROGRAM, &std::fs::read(so).unwrap()).unwrap();
            svm
        };
        let payer = Keypair::new_from_array([2; 32]);
        let (vault, bump) = Address::find_program_address(&[v::VAULT_SEED, payer.pubkey().as_ref(), &[0; 32]], &PROGRAM);
        let mut both = Both {
            rust: chain(RUST.0, RUST.1, false),
            lean: chain(LEAN.0, LEAN.1, false),
            older: [chain(RUST.0, RUST.1, true), chain(LEAN.0, LEAN.1, true)],
            payer, vault,
            quiet: false,
            changed: vec![],
        };
        both.put(both.payer.pubkey(), SYSTEM, 10_000_000_000, vec![]);
        let mut b = vec![0; v::VAULT_SPACE];
        b[..8].copy_from_slice(v::VAULT_SEED);
        b[v::V_AUTHORITY..v::V_NAMESPACE].copy_from_slice(both.payer.pubkey().as_ref());
        b[v::V_BUMP] = bump;
        b[v::V_WIND_SLOTS] = 1;
        both.put(vault, PROGRAM, 50_000_000, b);
        both.clock(100, 1_000);
        both
    }

    /// Every chain that there is.
    fn each(&mut self) -> [&mut LiteSVM; 4] {
        let [rust, lean] = &mut self.older;
        [&mut self.rust, &mut self.lean, rust, lean]
    }
    /// Another Lean program in the place of this one.
    fn lean_is(&mut self, so: &[u8]) {
        for svm in [&mut self.lean, &mut self.older[1]] {
            svm.add_program(PROGRAM, so).unwrap();
        }
    }

    fn put(&mut self, k: Address, owner: Address, lamports: u64, data: Vec<u8>) {
        for svm in self.each() {
            svm.set_account(k, Account { lamports, data: data.clone(), owner, executable: false, rent_epoch: u64::MAX }).unwrap();
        }
    }
    fn clock(&mut self, slot: u64, time: i64) {
        for svm in self.each() {
            svm.set_sysvar(&Clock { slot, unix_timestamp: time, ..Default::default() });
        }
    }
    fn get(&self, k: &Address) -> Account {
        self.lean.get_account(k).unwrap_or_default()
    }
    fn vault_put(&mut self, at: usize, b: &[u8]) {
        let mut a = self.get(&self.vault);
        a.data[at..at + b.len()].copy_from_slice(b);
        self.put(self.vault, a.owner, a.lamports, a.data);
    }

    /// Both take it, or neither. What the Lean program took, or which of its checks said no (`SolanaLift.Vault.refusal`; none where the runtime said it).
    fn send(&mut self, before: &[Instruction], accounts: Vec<AccountMeta>, data: Vec<u8>, signers: &[&Keypair]) -> Result<u64, Option<u64>> {
        self.send_to(PROGRAM, before, accounts, data, signers)
    }
    fn send_to(&mut self, program: Address, before: &[Instruction], accounts: Vec<AccountMeta>, data: Vec<u8>, signers: &[&Keypair]) -> Result<u64, Option<u64>> {
        let limit = Instruction { program_id: COMPUTE_BUDGET, accounts: vec![], data: [&[2][..], &1_400_000u32.to_le_bytes()].concat() };
        let ixs = [&[limit], before, &[Instruction { program_id: program, accounts: accounts.clone(), data }]].concat();
        let signers = [&[&self.payer], signers].concat();
        let run = |svm: &mut LiteSVM| {
            svm.expire_blockhash();
            svm.send_transaction(Transaction::new_signed_with_payer(&ixs, Some(&signers[0].pubkey()), &signers, svm.latest_blockhash()))
        };
        let (rust, lean) = (run(&mut self.rust), run(&mut self.lean));
        let ran = [run(&mut self.older[0]), run(&mut self.older[1])];
        let [older_rust, older_lean] = &mut self.older;
        for (which, now, chain, older, before) in [("rust", &rust, &self.rust, &ran[0], &*older_rust), ("lean", &lean, &self.lean, &ran[1], &*older_lean)] {
            both_layouts(which, &ixs.last().unwrap().data, now, older);
            for k in accounts.iter().map(|a| a.pubkey).chain([self.payer.pubkey(), self.vault]) {
                let [x, y] = [chain, before].map(|svm| svm.get_account(&k).filter(|a| a.lamports != 0));
                assert!(x == y, "{k}: now {x:?}\nin the older layout {y:?}");
            }
        }
        let said = |r: &litesvm::types::TransactionResult| r.as_ref().map_or_else(|e| format!("{:?}\n{}", e.err, e.meta.logs.join("\n")), |m| format!("{} units", m.compute_units_consumed));
        let given = || accounts.iter().enumerate().filter_map(|(i, a)| accounts[..i].iter().position(|b| b.pubkey == a.pubkey).map(|j| (j, i))).collect::<Vec<_>>();
        assert_eq!(rust.is_ok(), lean.is_ok(), "instruction {:?}\nchanged: {:?}\ngiven twice: {:?}\nrust: {}\nlean: {}", ixs.last().unwrap().data, self.changed, given(), said(&rust), said(&lean));
        for k in accounts.iter().map(|a| a.pubkey).chain([self.payer.pubkey(), self.vault]) {
            let [x, y] = [&self.rust, &self.lean].map(|svm| svm.get_account(&k).filter(|a| a.lamports != 0));
            if let (Some(x), Some(y)) = (&x, &y) {
                // Where they part, by words of the account.
                let word = |d: &[u8], i: usize| d.get(8 * i..8 * i + 8).map(|b| u64::from_le_bytes(b.try_into().unwrap()));
                let parts: Vec<_> = (0..x.data.len().max(y.data.len()).div_ceil(8)).filter(|&i| word(&x.data, i) != word(&y.data, i)).map(|i| (i, word(&x.data, i), word(&y.data, i))).collect();
                assert!(parts.is_empty(), "{k}: {} words differ after instruction {}, the first (word, rust, lean): {:x?}", parts.len(), ixs.last().unwrap().data[0], &parts[..parts.len().min(12)]);
            }
            assert!(x == y, "{k}: rust {x:?}\nlean {y:?}");
        }
        match lean {
            Ok(m) => {
                if !self.quiet {
                    println!("units of {}: rust {}, lean {}", ixs.last().unwrap().data[0], rust.unwrap().compute_units_consumed, m.compute_units_consumed);
                }
                Ok(m.compute_units_consumed)
            }
            Err(e) => {
                let log = e.meta.logs.join("\n");
                // The check's number and one is the program's error; an error of a program that it called is that one's, and it may itself be called.
                let ours = format!("Program {PROGRAM} failed: custom program error: 0x");
                let check = log.lines().find(|l| l.contains(" failed: ")).and_then(|l| u64::from_str_radix(l.strip_prefix(&ours)?, 16).ok()?.checked_sub(1));
                assert!(self.quiet || check.is_some() || !log.contains("ccess violation"), "a fault that is no check's: {log}");
                Err(check)
            }
        }
    }
}

/// What goes through in today's layout goes through in the older one, and tells and costs the same (`SolanaLift.Layout.program_follows`); and nothing goes through in the older one alone, as a run does
/// that reads past the end of an account's data (`the_layouts_differ`): both programs ask each record how long it is. So the two programs agree in the older layout as they do in today's.
fn both_layouts(which: &str, data: &[u8], now: &litesvm::types::TransactionResult, older: &litesvm::types::TransactionResult) {
    let tag = data.first().unwrap_or(&0);
    match (now, older) {
        (Ok(a), Ok(b)) => assert_eq!((&a.logs, &a.return_data, a.compute_units_consumed), (&b.logs, &b.return_data, b.compute_units_consumed), "{which} {tag}"),
        (Ok(_), Err(e)) => panic!("{which} {tag}: it goes through, and in the older layout {e:?}"),
        (Err(e), Ok(_)) => panic!("{which} {tag}: it goes through in the older layout alone, so it reads past the end of an account: {:?}\n{}", e.err, e.meta.logs.join("\n")),
        (Err(_), Err(_)) => (),
    }
}
